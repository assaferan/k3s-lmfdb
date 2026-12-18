"""
Figures for the paper from bench_genus_reps.py results.

  sage -python bench/plot_genus_reps.py <results dir> [<results dir> ...] --out <dir>

Reads <dir>/raw/*.csv (or <dir>/raw.tar.xz) of every results directory given,
and writes

  rank.pdf     geometric mean time per genus against the rank, one line per
               method, even and odd genera in two panels (log scale);
  table.tex    total time per rank and method (both signatures together), a
               tabular for \\input; ranks with fewer genera than in the
               full grid of their results directory are marked as sampled;
  det.pdf      cumulative time over all |det| <= D against D, at the ranks given
               by --det-ranks, even and odd genera in two panels (log-log).

Only genera on which every plotted method finished ("ok") are used, so each
point compares the methods on the same genera.
"""
import argparse
import collections
import csv
import io
import math
import os
import sys
import tarfile

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

# Default palette, light mode (validated adjacent-pair; see the dataviz skill's
# references/palette.md): slots 1-4 in fixed order. Slot 4 (yellow) is below 3:1
# contrast on white, so every line is also named at its end.
SERIES = [  # (method, label, colour, marker)
    ("sage", "Sage", "#257de0", "o"),
    ("hanke", "Hanke", "#f47230", "s"),
    ("dh", "Dubey–Holenstein", "#00b894", "^"),
    ("auto", "Split-Representative", "#f2a600", "D"),
]
TEXT, TEXT2, GRID = "#191919", "#666666", "#e6e6e6"


def read_rows(dirs):
    for d in dirs:
        raw = os.path.join(d, "raw")
        if os.path.isdir(raw):
            for f in sorted(os.listdir(raw)):
                if f.endswith(".csv"):
                    with open(os.path.join(raw, f)) as fh:
                        yield from csv.DictReader(fh)
        elif os.path.exists(raw + ".tar.xz"):
            with tarfile.open(raw + ".tar.xz") as tf:
                for m in tf.getmembers():
                    if m.name.endswith(".csv") and not os.path.basename(m.name).startswith("._"):
                        yield from csv.DictReader(io.TextIOWrapper(tf.extractfile(m)))


def collect(dirs, methods):
    """{(rank, n_minus, det, label, only_even, index): {method: seconds}} for genera
    every method finished."""
    t = collections.defaultdict(dict)
    for r in read_rows(dirs):
        if r["method"] in methods and r["status"] == "ok":
            key = (int(r["rank"]), int(r["n_minus"]), int(r["det"]), r["label"],
                   r["only_even"] in ("1", "True"), int(r["index"]))
            t[key][r["method"]] = float(r["seconds"])
    return {k: v for k, v in t.items() if all(m in v for m in methods)}


def parity(keys):
    """{label: is_even}, rebuilding each genus the way bench_genus_reps.py lists it."""
    import genus as g
    out, cache = {}, {}
    for rank, n_minus, det, label, only_even, index in keys:
        c = (rank, n_minus, det, only_even)
        if c not in cache:
            d = det if n_minus % 2 == 0 else -det
            cache[c] = g.all_genus_symbols(rank - n_minus, n_minus, d, only_even=only_even)
        s = cache[c][index]
        assert g.create_genus_label(s) == label, (label, c, index)
        out[label] = s.is_even()
    return out


def style(ax):
    for s in ("top", "right"):
        ax.spines[s].set_visible(False)
    for s in ("left", "bottom"):
        ax.spines[s].set_color(TEXT2)
    ax.tick_params(colors=TEXT2, labelcolor=TEXT, which="both")
    ax.grid(True, which="major", color=GRID, linewidth=0.6)
    ax.set_axisbelow(True)


def label_ends(ax, lines):
    """Name each line at its right end. Labels keep the order of the line ends,
    at least `gap` apart in log-y, and stay inside the y-range: push up from the
    bottom, then, if the top label is out of range, push down from the top."""
    ends = sorted(((math.log10(y[-1]), name, x[-1]) for name, x, y in lines))
    lo, hi = (math.log10(v) for v in ax.get_ylim())
    gap = (hi - lo) * 0.09
    pos = [e[0] for e in ends]
    for i in range(1, len(pos)):
        pos[i] = max(pos[i], pos[i - 1] + gap)
    top = hi - gap / 2
    if pos[-1] > top:
        pos[-1] = top
        for i in range(len(pos) - 2, -1, -1):
            pos[i] = min(pos[i], pos[i + 1] - gap)
    for (_, name, x_end), py in zip(ends, pos):
        ax.annotate(name, (x_end, 10 ** py), xytext=(8, 0), textcoords="offset points",
                    va="center", fontsize=7.5, color=TEXT, annotation_clip=False)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("dirs", nargs="+")
    ap.add_argument("--out", required=True)
    ap.add_argument("--det-ranks", default="10", help="ranks for det.pdf, comma separated")
    args = ap.parse_args()

    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    plt.rcParams.update({"font.size": 8, "pdf.fonttype": 42, "axes.titlesize": 8.5,
                         "axes.titlecolor": TEXT, "axes.labelcolor": TEXT})

    methods = [m for m, *_ in SERIES]
    data = collect(args.dirs, methods)
    if not data:
        sys.exit("no genus has results for every method")
    even = parity(data.keys())
    os.makedirs(args.out, exist_ok=True)
    gm = lambda v: math.exp(sum(map(math.log, v)) / len(v))

    # rank.pdf
    fig, axes = plt.subplots(1, 2, figsize=(6.3, 2.5), sharey=True)
    for ax, ev in zip(axes, (True, False)):
        sub = [(k, v) for k, v in data.items() if even[k[3]] == ev]
        ranks = sorted({k[0] for k, _ in sub})
        lines = []
        for m, name, col, mk in SERIES:
            ys = [gm([v[m] for k, v in sub if k[0] == r]) for r in ranks]
            ax.plot(ranks, ys, color=col, marker=mk, markersize=4.5, linewidth=1.5,
                    markeredgecolor="white", markeredgewidth=0.8)
            lines.append((name, ranks, ys))
        ax.set_yscale("log")
        from matplotlib.ticker import LogLocator, FuncFormatter
        ax.yaxis.set_major_locator(LogLocator(base=10, subs=(1, 2, 5)))
        ax.yaxis.set_major_formatter(FuncFormatter(lambda v, _: f"{v:g}"))
        ax.yaxis.set_minor_formatter(FuncFormatter(lambda v, _: ""))
        ax.set_xticks([r for r in ranks if r % 4 == 0])
        ax.set_xlabel("rank $n$")
        n_gen = len(sub)
        ax.set_title(f"{'even' if ev else 'odd'} genera ({n_gen})", loc="left")
        style(ax)
        ax.set_xlim(ranks[0] - 0.5, ranks[-1] + 0.5)
        label_ends(ax, lines)
    axes[0].set_ylabel("time per genus (s), geometric mean")
    fig.tight_layout(w_pad=6)
    fig.savefig(os.path.join(args.out, "rank.pdf"))
    fig.savefig(os.path.join(args.out, "rank.png"), dpi=200)

    # det.pdf
    for rank in [int(r) for r in args.det_ranks.split(",")]:
        fig, axes = plt.subplots(1, 2, figsize=(6.3, 2.5), sharey=True)
        for ax, ev in zip(axes, (True, False)):
            sub = [(k, v) for k, v in data.items() if even[k[3]] == ev and k[0] == rank]
            dets = sorted({k[2] for k, _ in sub})
            for m, name, col, mk in SERIES:
                cum, ys = 0.0, []
                for D in dets:
                    cum += sum(v[m] for k, v in sub if k[2] == D)
                    ys.append(cum)
                marks = [i for i, D in enumerate(dets) if D & (D - 1) == 0]  # D = 1, 2, 4, ...
                ax.plot(dets, ys, color=col, linewidth=1.5, marker=mk, markevery=marks,
                        markersize=4.5, markeredgecolor="white", markeredgewidth=0.8, label=name)
            ax.set_xscale("log", base=2)
            ax.set_yscale("log")
            ax.set_xticks([2 ** i for i in range(7) if 2 ** i <= dets[-1]])
            ax.set_xticklabels([str(2 ** i) for i in range(7) if 2 ** i <= dets[-1]])
            ax.set_xlabel("$D$")
            ax.set_title(f"rank {rank}, {'even' if ev else 'odd'} genera", loc="left")
            style(ax)
        axes[0].set_ylabel("cumulative time (s)")
        fig.legend(*axes[0].get_legend_handles_labels(), loc="upper center", ncol=4,
                   frameon=False, fontsize=7.5, handlelength=2.2, bbox_to_anchor=(0.5, 1.0))
        fig.tight_layout(w_pad=3, rect=(0, 0, 1, 0.9))
        fig.savefig(os.path.join(args.out, f"det_rank{rank}.pdf"))
        fig.savefig(os.path.join(args.out, f"det_rank{rank}.png"), dpi=200)
    # table.tex
    sampled = {int(r["rank"]) for r in read_rows([d for d in args.dirs if "sampled" in d])}
    rows = []
    for rank in sorted({k[0] for k in data}):
        sub = [v for k, v in data.items() if k[0] == rank]
        rows.append((rank, len(sub), [sum(v[m] for v in sub) for m in methods]))
    names = " & ".join(name for _, name, _, _ in SERIES)
    lines = [r"\begin{tabular}{rr" + "r" * len(SERIES) + "}", r"\toprule",
             r"$n$ & genera & " + names + r" \\", r"\midrule"]
    for rank, n_gen, tot in rows:
        mark = r"$^*$" if rank in sampled else ""
        lines.append(f"{rank}{mark} & {n_gen} & " + " & ".join(f"{t:.1f}" for t in tot) + r" \\")
    lines.append(r"\midrule")
    tot = [sum(r[2][i] for r in rows) for i in range(len(SERIES))]
    lines.append(f"total & {sum(r[1] for r in rows)} & " + " & ".join(f"{t:.1f}" for t in tot) + r" \\")
    lines += [r"\bottomrule", r"\end{tabular}", ""]
    with open(os.path.join(args.out, "table.tex"), "w") as fh:
        fh.write("\n".join(lines))
    print(f"{len(data)} genera; figures and table in {args.out}")


if __name__ == "__main__":
    main()

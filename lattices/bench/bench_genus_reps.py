"""
Reproducible timing benchmark for producing one lattice in each genus.

It compares the methods discussed in "Efficient enumeration of quadratic lattices"
(arXiv:2601.18990):

  sage     Sage's GenusSymbol_global_ring.representative(): Brandhorst's
           implementation of Kirschmer's method, with Sage's own maximal_overlattice.
  hanke    The same representative(), with maximal_overlattice replaced by
           hanke_full.maximal_overlattice_2 (Hanke, arXiv:1208.2481, Alg. 4.6).
           This is what the pipeline's listing stage runs (genus.py).
  hanke_split  'hanke' after splitting off the unimodular diagonal part <1,...,1> that the
           genus symbol allows (lasVegas.reduceGenus + removeTrivialTerms, the same
           preprocessing 'dh' does), computing a representative of the smaller genus,
           and adding the identity block back.
  auto     genus_representative.representative: split off the largest unimodular
           I_{a,b} or U^j + E8^i the symbol allows, then Hanke on the rest.
  dh       Dubey-Holenstein (arXiv:1409.6913), lasVegas.dubeyHolensteinLatticeRepresentative.
           For rank <= 3 it falls back to Sage's representative(), so its rank <= 3
           numbers are not a measurement of Dubey-Holenstein.
  maxover  Maximal-overlattice micro-benchmark: for each even genus, Sage's
           maximal_overlattice() and maximal_overlattice_2() on the same input lattice
           (Sage's representative of the genus). Both return the maximal even
           overlattice, and maximal even lattices in a quadratic space form one genus,
           so the two outputs are checked to have equal genera.

Every method runs in its own process, because 'hanke' monkey-patches a Sage class and
Sage caches representatives on the genus symbol. Each timed call has its own timeout.
Each output is checked outside the timed region (Genus(rep) == symbol), so a fast wrong
answer counts as a failure, not as a fast run.

Usage (from lattices/):

  sage -python bench/bench_genus_reps.py run --ranks 4:8 --dets 1:64 --nminus 0,1 \\
      --methods sage,hanke,dh,maxover --timeout 120 -j 4 --out bench/results/run1
  sage -python bench/bench_genus_reps.py summarize bench/results/run1

'run' writes one CSV per (method, signature, det) cell under <out>/raw/, and skips
cells whose CSV already exists, so an interrupted run resumes where it stopped.
'summarize' writes summary.md, summary.tex and scaling.md into <out>.
"""
import argparse
import csv
import json
import math
import os
import platform
import statistics
import subprocess
import sys
import time
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
LATTICES = os.path.dirname(HERE)

METHODS = ("sage", "hanke", "hanke_split", "auto", "dh", "maxover")
FIELDS = ["method", "rank", "n_plus", "n_minus", "det", "only_even", "index", "label",
          "seconds", "status", "max_entry", "detail"]


# --------------------------------------------------------------------------- worker

def _label(s):
    """A label for the genus symbol: the LMFDB label if it can be computed, else the key."""
    import genus as g
    try:
        return g.create_genus_label(s)
    except Exception:
        import lasVegas
        return repr(lasVegas.genusKey(s))


def _timed(fn, timeout):
    """Run fn() with a cysignals alarm. Returns (result, seconds, status, detail)."""
    from cysignals.alarm import alarm, cancel_alarm, AlarmInterrupt
    t0 = time.perf_counter()
    try:
        if timeout > 0:
            alarm(timeout)
        try:
            res = fn()
        finally:
            cancel_alarm()
        return res, time.perf_counter() - t0, "ok", ""
    except AlarmInterrupt:
        return None, time.perf_counter() - t0, "timeout", ""
    except Exception as e:  # report the failure, keep benchmarking
        return None, time.perf_counter() - t0, "error", (type(e).__name__ + ": " + str(e))[:200]


def _max_entry(M):
    try:
        return max(abs(int(x)) for x in M.list())
    except Exception:
        return ""


def _sample(items, k):
    """k evenly spaced items, deterministic (the symbol list is ordered by local data)."""
    if not k or k >= len(items):
        return list(enumerate(items))
    gap = len(items) / k
    return [(int(i * gap), items[int(i * gap)]) for i in range(k)]


def _split_rep(s):
    """Representative of s via the unimodular split: s = <1>^k + s', with s' from
    lasVegas.removeTrivialTerms after scaling by the content (lasVegas.reduceGenus).
    The representative of s' is computed with whatever representative() is installed."""
    import lasVegas
    from sage.all import identity_matrix, block_diagonal_matrix, ZZ
    rg, c = lasVegas.reduceGenus(s)
    small = lasVegas.removeTrivialTerms(rg)
    k = s.dimension() - small.dimension()
    if small.dimension() == 0:
        return c * identity_matrix(ZZ, k)
    if k == 0:
        return c * small.representative()
    return c * block_diagonal_matrix(identity_matrix(ZZ, k), small.representative())


def worker(args):
    sys.path.insert(0, LATTICES)
    os.chdir(LATTICES)  # lasVegas/genus import relative files
    from sage.all import ZZ, IntegralLattice
    from sage.quadratic_forms.genera.genus import Genus
    import genus as g

    method = args.method
    n_plus, n_minus, det = args.n_plus, args.n_minus, args.det
    rank = n_plus + n_minus
    sdet = det if n_minus % 2 == 0 else -det
    only_even = args.only_even or method == "maxover"

    if method in ("hanke", "hanke_split", "auto"):
        from hanke_full import install_fast_maximal_overlattice
        install_fast_maximal_overlattice()
    if method in ("dh", "hanke_split"):
        import lasVegas
    if method == "maxover":
        from hanke_full import maximal_overlattice_2
    # Warm up every method once, on a genus outside the grid's cell, so one-time costs
    # (imports, PARI's qfsolve.gp, Sage's lazy initialisation) are not charged to the
    # first genus measured. Symbols are fresh objects, so this caches no representative.
    warm = g.all_genus_symbols(5, 1, -12)[0]  # even, so maxover can use it
    if method == "dh":
        lasVegas.dubeyHolensteinLatticeRepresentative(warm)
    elif method == "hanke_split":
        _split_rep(warm)
    elif method == "auto":
        from genus_representative import representative
        representative(warm)
    else:
        Lw = IntegralLattice(warm.representative())
        if method == "maxover":
            Lw.maximal_overlattice()
            maximal_overlattice_2(Lw, do_asserts=False)

    syms = g.all_genus_symbols(n_plus, n_minus, sdet, only_even=only_even)
    rows = []
    base = dict(rank=rank, n_plus=n_plus, n_minus=n_minus, det=det, only_even=int(only_even))
    for idx, s in _sample(syms, args.sample):
        label = _label(s)
        if method in ("sage", "hanke", "hanke_split", "auto", "dh"):
            if method == "dh":
                fn = lambda: lasVegas.dubeyHolensteinLatticeRepresentative(s)
            elif method == "hanke_split":
                fn = lambda: _split_rep(s)
            elif method == "auto":
                from genus_representative import representative
                fn = lambda: representative(s)
            else:
                fn = s.representative
            M, sec, status, detail = _timed(fn, args.timeout)
            if status == "ok":
                try:
                    G = Genus(M)
                    # Sage's == ignores the signature (Genus(E8) == Genus(-E8)).
                    if G != s or G.signature_pair() != s.signature_pair():
                        status, detail = "wrong", "Genus(rep) != symbol"
                except Exception as e:
                    status, detail = "error", "check: " + str(e)[:150]
            rows.append(dict(base, method=method, index=idx, label=label, seconds=f"{sec:.6f}",
                             status=status, max_entry=_max_entry(M) if M is not None else "",
                             detail=detail))
        else:  # maxover: both implementations on the same input
            rep, _, st, detail = _timed(s.representative, args.timeout)
            if st != "ok":
                for impl in ("maxover_sage", "maxover_hanke"):
                    rows.append(dict(base, method=impl, index=idx, label=label, seconds="",
                                     status="skipped", max_entry="",
                                     detail="no input lattice: representative() " + st))
                continue
            L = IntegralLattice(rep)
            outs = {}
            for impl, fn in (("maxover_sage", L.maximal_overlattice),
                             ("maxover_hanke", lambda: maximal_overlattice_2(L, do_asserts=False))):
                Lmax, sec, status, detail = _timed(fn, args.timeout)
                outs[impl] = Lmax
                rows.append(dict(base, method=impl, index=idx, label=label, seconds=f"{sec:.6f}",
                                 status=status,
                                 max_entry=_max_entry(Lmax.gram_matrix()) if Lmax is not None else "",
                                 detail=detail))
            a, b = outs["maxover_sage"], outs["maxover_hanke"]
            if a is not None and b is not None:
                try:
                    if Genus(a.gram_matrix()) != Genus(b.gram_matrix()):
                        rows[-1]["status"] = "wrong"
                        rows[-1]["detail"] = "genus differs from Sage's maximal overlattice"
                except Exception as e:
                    rows[-1]["status"], rows[-1]["detail"] = "error", "check: " + str(e)[:150]

    tmp = args.csv + ".part"
    with open(tmp, "w", newline="") as f:
        w = csv.DictWriter(f, FIELDS)
        w.writeheader()
        w.writerows(rows)
    os.replace(tmp, args.csv)  # a cell's CSV exists only once the cell is complete


# --------------------------------------------------------------------------- driver

def _range(spec):
    a, _, b = spec.partition(":")
    return list(range(int(a), int(b or a) + 1))


def _environment():
    # The Sage the workers will import: the interpreter running this script, not
    # whichever `sage` is first on PATH.
    sage_version = "SageMath " + subprocess.run(
        [sys.executable, "-c", "from sage.version import version; print(version)"],
        capture_output=True, text=True).stdout.strip()
    commit = subprocess.run(["git", "-C", LATTICES, "rev-parse", "HEAD"],
                            capture_output=True, text=True).stdout.strip()
    dirty = subprocess.run(["git", "-C", LATTICES, "status", "--porcelain", "--", "."],
                           capture_output=True, text=True).stdout.strip() != ""
    return dict(sage=sage_version, commit=commit, dirty=dirty, python=platform.python_version(),
                machine=platform.machine(), system=platform.system(),
                processor=platform.processor(), cpus=os.cpu_count(),
                started=time.strftime("%Y-%m-%dT%H:%M:%S%z"))


def run(args):
    methods = args.methods.split(",")
    for m in methods:
        assert m in METHODS, f"unknown method {m}; choose from {METHODS}"
    raw = os.path.join(args.out, "raw")
    os.makedirs(raw, exist_ok=True)
    meta = dict(vars(args), func=None, environment=_environment())
    with open(os.path.join(args.out, "run.json"), "a") as f:
        f.write(json.dumps(meta) + "\n")

    cells = []
    for rank in _range(args.ranks):
        for n_minus in (int(x) for x in args.nminus.split(",")):
            if n_minus > rank // 2:
                continue
            for det in _range(args.dets):
                for m in methods:
                    tag = f"{m}_{rank}_{rank - n_minus}_{n_minus}_{det}_{'even' if args.only_even else 'all'}"
                    cells.append((m, rank - n_minus, n_minus, det, os.path.join(raw, tag + ".csv")))
    todo = [c for c in cells if not os.path.exists(c[4])]
    print(f"{len(cells)} cells, {len(cells) - len(todo)} already done, {len(todo)} to run")

    def one(c):
        m, n_plus, n_minus, det, out = c
        cmd = [sys.executable, os.path.abspath(__file__), "_worker", "--method", m,
               "--n-plus", str(n_plus), "--n-minus", str(n_minus), "--det", str(det),
               "--timeout", str(args.timeout), "--sample", str(args.sample), "--csv", out]
        if args.only_even:
            cmd.append("--only-even")
        p = subprocess.run(cmd, capture_output=True, text=True)
        if p.returncode != 0:
            with open(out + ".err", "w") as f:
                f.write(p.stdout + p.stderr)
            return f"FAILED {os.path.basename(out)} (see .err)"
        return None

    done = 0
    with ThreadPoolExecutor(max_workers=args.jobs) as ex:
        for res in ex.map(one, todo):
            done += 1
            if res:
                print(res, flush=True)
            if done % 10 == 0 or done == len(todo):
                print(f"{done}/{len(todo)}", flush=True)


# --------------------------------------------------------------------------- summary

def _load(out):
    raw = os.path.join(out, "raw")
    rows = []
    for fn in sorted(os.listdir(raw)):
        if fn.endswith(".csv"):
            with open(os.path.join(raw, fn)) as f:
                rows.extend(csv.DictReader(f))
    return rows


def _stats(rs):
    ok = [float(r["seconds"]) for r in rs if r["status"] == "ok"]
    cnt = lambda st: sum(r["status"] == st for r in rs)
    return dict(n=len(rs), ok=len(ok), timeout=cnt("timeout"), error=cnt("error"),
                wrong=cnt("wrong"), total=sum(ok),
                median=statistics.median(ok) if ok else float("nan"),
                max=max(ok) if ok else float("nan"),
                size=statistics.median([int(r["max_entry"]) for r in rs
                                        if r["status"] == "ok" and r["max_entry"]] or [0]))


def _paired_speedup(rows, base, other):
    """Geometric mean of time(base)/time(other) over genera where both succeeded."""
    t = defaultdict(dict)
    for r in rows:
        if r["status"] == "ok" and r["method"] in (base, other):
            key = (r["n_plus"], r["n_minus"], r["det"], r["only_even"], r["index"])
            t[key][r["method"]] = float(r["seconds"])
    ratios = [v[base] / v[other] for v in t.values() if base in v and other in v and v[other] > 0]
    if not ratios:
        return float("nan"), 0
    return math.exp(sum(math.log(x) for x in ratios) / len(ratios)), len(ratios)


def summarize(args):
    rows = _load(args.out)
    if not rows:
        sys.exit("no results")
    sigs = sorted({(int(r["rank"]), int(r["n_minus"])) for r in rows})
    methods = [m for m in ("sage", "hanke", "hanke_split", "auto", "dh", "maxover_sage", "maxover_hanke")
               if any(r["method"] == m for r in rows)]
    group = defaultdict(list)
    for r in rows:
        group[(int(r["rank"]), int(r["n_minus"]), r["method"])].append(r)

    md = ["# Genus representative benchmark", ""]
    meta_path = os.path.join(args.out, "run.json")
    if os.path.exists(meta_path):
        with open(meta_path) as f:
            last = json.loads(f.read().strip().splitlines()[-1])
        env = last["environment"]
        md += [f"- Sage: {env['sage']}", f"- Commit: `{env['commit'][:10]}`" +
               (" (uncommitted changes)" if env["dirty"] else ""),
               f"- Machine: {env['system']} {env['machine']}, {env['cpus']} CPUs",
               f"- Dets {last['dets']}, timeout {last['timeout']}s, jobs {last['jobs']}, "
               f"sample {last['sample'] or 'all'}, {'even genera only' if last['only_even'] else 'all genera'}",
               ""]
    md += ["Times are seconds over genera that succeeded. 'fail' counts timeouts + errors + "
           "wrong answers (wrong = Genus(output) differs from the input symbol). 'median max "
           "entry' is the median over genera of the largest |entry| of the output Gram "
           "matrix: dh LLL-reduces its output, sage and hanke do not.", "",
           "| rank | sig | method | genera | ok | fail (t/e/w) | total s | median s | max s | median max entry |",
           "|---:|:---:|:---|---:|---:|:---:|---:|---:|---:|---:|"]
    tex = [r"\begin{tabular}{rlrrrrr}", r"\toprule",
           r"$n$ & sig. & method & genera & total (s) & median (s) & max (s) \\", r"\midrule"]
    for rank, n_minus in sigs:
        for m in methods:
            rs = group.get((rank, n_minus, m))
            if not rs:
                continue
            s = _stats(rs)
            sig = f"({rank - n_minus},{n_minus})"
            md.append(f"| {rank} | {sig} | {m} | {s['n']} | {s['ok']} | "
                      f"{s['timeout']}/{s['error']}/{s['wrong']} | {s['total']:.2f} | "
                      f"{s['median']:.4f} | {s['max']:.3f} | {s['size']:g} |")
            name = m.replace("_", r"\_")
            tex.append(f"{rank} & ${sig}$ & {name} & {s['n']} & {s['total']:.2f} & "
                       f"{s['median']:.4f} & {s['max']:.3f} \\\\")
        tex.append(r"\midrule")
    tex[-1] = r"\bottomrule"
    tex.append(r"\end{tabular}")

    md += ["", "## Paired speedups", "",
           "Geometric mean of time(baseline) / time(method) over genera where both succeeded.", "",
           "| rank | sig | comparison | speedup | pairs |", "|---:|:---:|:---|---:|---:|"]
    pairs = [("sage", "hanke"), ("sage", "dh"), ("hanke", "dh"), ("hanke", "hanke_split"),
             ("dh", "hanke_split"), ("hanke_split", "auto"), ("dh", "auto"), ("sage", "auto"),
             ("maxover_sage", "maxover_hanke")]
    for rank, n_minus in sigs + [(None, None)]:
        sub = rows if rank is None else [r for r in rows if int(r["rank"]) == rank
                                         and int(r["n_minus"]) == n_minus]
        for a, b in pairs:
            sp, k = _paired_speedup(sub, a, b)
            if k:
                where = ("all", "") if rank is None else (rank, f"({rank - n_minus},{n_minus})")
                md.append(f"| {where[0]} | {where[1]} | {a} / {b} | {sp:.2f}x | {k} |")

    bad = [r for r in rows if r["status"] in ("error", "wrong")]
    if bad:
        md += ["", "## Errors and wrong answers", "",
               "| method | sig | det | label | status | detail |", "|---|---|---:|---|---|---|"]
        for r in bad[:200]:
            md.append(f"| {r['method']} | ({r['n_plus']},{r['n_minus']}) | {r['det']} | "
                      f"`{r['label']}` | {r['status']} | {r['detail'].replace('|', '/')} |")

    # Empirical scaling: cumulative time to handle every genus with det <= D, at fixed
    # rank and signature, against D. Only meaningful for runs over a full det range
    # 1..D without sampling. The slope of log(time) against log(D) can be set beside
    # Theorem 1.2's bound O(n^4 D^(alpha+1) ...), alpha+1 ~ 2.833; an upper bound
    # is not a prediction, so this is context, not a test.
    sc = ["# Empirical scaling in D", "",
          "Least-squares slope of log(cumulative seconds for all genera with det <= D) against "
          "log D, for D in the upper half of the det range. Only methods with no failures in "
          "the cell are fitted.", "",
          "| rank | sig | method | D range | slope |", "|---:|:---:|:---|:---:|---:|"]
    for rank, n_minus in sigs:
        for m in methods:
            rs = group.get((rank, n_minus, m))
            if not rs or any(r["status"] != "ok" for r in rs):
                continue
            per_det = defaultdict(float)
            for r in rs:
                per_det[int(r["det"])] += float(r["seconds"])
            ds = sorted(per_det)
            if len(ds) < 4 or ds[0] != 1:
                continue
            cum, acc = [], 0.0
            for d in ds:
                acc += per_det[d]
                cum.append((d, acc))
            pts = [(math.log(d), math.log(c)) for d, c in cum[len(cum) // 2:] if c > 0]
            if len(pts) < 3:
                continue
            mx = sum(x for x, _ in pts) / len(pts)
            my = sum(y for _, y in pts) / len(pts)
            slope = (sum((x - mx) * (y - my) for x, y in pts) /
                     sum((x - mx) ** 2 for x, _ in pts))
            sc.append(f"| {rank} | ({rank - n_minus},{n_minus}) | {m} | "
                      f"{cum[len(cum) // 2][0]}..{ds[-1]} | {slope:.2f} |")

    for name, lines in (("summary.md", md), ("summary.tex", tex), ("scaling.md", sc)):
        with open(os.path.join(args.out, name), "w") as f:
            f.write("\n".join(lines) + "\n")
    print("\n".join(md))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)

    r = sub.add_parser("run")
    r.add_argument("--ranks", default="4:8", help="a:b inclusive")
    r.add_argument("--dets", default="1:32", help="|det| range a:b inclusive")
    r.add_argument("--nminus", default="0,1", help="comma-separated n_minus values (<= rank/2)")
    r.add_argument("--methods", default="sage,hanke,dh,maxover")
    r.add_argument("--only-even", action="store_true", help="even genera only (maxover always is)")
    r.add_argument("--timeout", type=int, default=120, help="seconds per call; 0 = none")
    r.add_argument("--sample", type=int, default=0, help="at most this many genera per cell; 0 = all")
    r.add_argument("-j", "--jobs", type=int, default=1,
                   help="cells in parallel; >1 adds timing noise, keep it below the core count")
    r.add_argument("--out", required=True)

    s = sub.add_parser("summarize")
    s.add_argument("out")

    w = sub.add_parser("_worker")
    w.add_argument("--method", required=True)
    w.add_argument("--n-plus", type=int, required=True)
    w.add_argument("--n-minus", type=int, required=True)
    w.add_argument("--det", type=int, required=True)
    w.add_argument("--only-even", action="store_true")
    w.add_argument("--timeout", type=int, default=120)
    w.add_argument("--sample", type=int, default=0)
    w.add_argument("--csv", required=True)

    args = ap.parse_args()
    {"run": run, "summarize": summarize, "_worker": worker}[args.cmd](args)


if __name__ == "__main__":
    main()

# k3s-lmfdb

Code and data for the K3 surfaces and integral lattices sections of the
[LMFDB](https://www.lmfdb.org).

- [`lattices/`](lattices): the pipeline that computes the integral lattice
  tables (`lat_genera`, `lat_lattices`, `lat_inclusions`). Its
  [README](lattices/README.md) covers installation, the pipeline stages and the
  tests.
- [`schemas/`](schemas): column-by-column schemas of the database tables.
- [`magma/`](magma), [`toric/`](toric): data and code for K3 surfaces.

## One lattice in every genus

The algorithm of *Efficient enumeration of quadratic lattices* (Assaf, Chen,
Garg, Wang; [arXiv:2601.18990](https://arxiv.org/abs/2601.18990)) runs on its own
with only SageMath installed:

```sh
cd lattices
sage -python representatives.py --rank 4 --det 12
```

See [Quick start](lattices/README.md#quick-start) for more options, and
[`lattices/bench/`](lattices/bench) for the timing benchmark that compares it with
Sage's own implementation and with Dubey–Holenstein.

## License

This program is free software; you can redistribute it and/or modify it under the
terms of the GNU General Public License as published by the Free Software
Foundation; either version 2 of the License, or (at your option) any later
version. See [`LICENSE`](LICENSE). This matches the license of the
[LMFDB](https://github.com/LMFDB/lmfdb) itself.

The git submodules under `lattices/` are separate projects with their own
licenses: [FiniteGroups](https://github.com/roed314/FiniteGroups) (GPLv2+),
[Parallel.magma](https://github.com/edgarcosta/Parallel.magma) (GPLv3) and
[lattools](https://github.com/assaferan/lattools) (ISC).

## AI usage

Parts of the code in this repository were written or modified with the help of
an AI coding agent (Claude Code, by Anthropic), directed and reviewed by the
human contributors. Only Eran Assaf used it; the contributions of Victor
Chen, Rohan Garg and Benny Wang were written without AI tools. Its work includes the bug fixes to `lattices/hanke_full.py` and
its integration into the listing stage (July–September 2026), the continuous
integration setup, `lattices/representatives.py`, and the benchmark in
`lattices/bench/`. The git history records each change, and
[`lattices/CLAUDE.md`](lattices/CLAUDE.md) holds the notes the agent works from.

## Contributors

Eran Assaf, Victor Chen, Edgar Costa, Noam D. Elkies, Rohan Garg, Adam Logan,
David Roe, Xavier Roulleau, Anthony Várilly-Alvarado, Robin Visser, John Voight,
Benny Wang.

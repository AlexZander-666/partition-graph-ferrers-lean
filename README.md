# A Lean verification of stability and edge counts for partition graphs

Bowen Zuo and Xiaojuan Luo (corresponding author), East China University of Science and Technology.
Bowen Zuo provided the ideas, decisions and methods. AI assisted with writing code and related work.

This project verifies all four statements of [Lyudogovskiy, Conjecture 6.1](https://arxiv.org/pdf/2612.35794v1#page=6).
The mathematical conclusions were already established by [Stone](https://github.com/blakestone-x/math/tree/1a5ff73907beb22aa692b8c997d853f5a03e0374/Combinatorics/Lyudogovskiy-Conjecture6-1-Partition-Graph-Stabilization-Edge-Jumps-1542) and [Eucaristo](https://github.com/Matthew-Eucaristo/math-problems/tree/82acf6bb549fc7f4d48611d720b9f7eaf6f13335/problems/partition-offsets).
See also [He, Theorems 2 and 3](https://worldresearchstate.com/research/papers/WRS-P011455/v/1/) on a fixed profile.
The contribution here is a verification starting from Ferrers diagrams, including the passage to unordered edges and the count via intersections and unions.

Read [Readback.lean](formal/Readback.lean) first. The theorem `Readback.original : Readback.Original` quantifies over arbitrary allowed levels. An edge is an unordered pair of distinct vertices at total symmetric difference two. The vertices retain the order of the two diagrams. The differences are integers. The two thresholds are h+2 and h+1. The respective jumps are 2h²+h+1 for h ≥ 0 and 4h²−2h+2 for h ≥ 1. The proof needs no external certificate or assumption from a larger graph.

## Reproduction

Use Linux, Git, Python 3.10+ and Lean 4.33.1. For the audit, supply the root of the Lean distribution and a directory with the nine built Git checkouts named and pinned in formal/lake-manifest.json. Each checkout needs its compiled library in .lake/build/lib/lean. The dependency cache is separate from this project. A conventional Lake installation can prepare dependencies in formal with `lake exe cache get` and `lake build` using the supplied lock. Keep the lock unchanged. Set TOOLCHAIN to the output of `lean --print-prefix` in formal and PACKAGES to the absolute path of formal/.lake/packages or an equivalent prepared directory.

From this repository root with a new output directory, run

```sh
set -eu
sha256sum -c SHA256SUMS
python3 -IB first.py > first.out
cmp first.log first.out
python3 -IB check.py > check.out
cmp check.log check.out
python3 -IB formal/verify.py fresh --toolchain "$TOOLCHAIN" --packages "$PACKAGES"
```

The finite checks cover 19 levels. The last command compiles and replays all 19 project modules with a fresh output path, checks the types and transitive axioms of 268 explicitly named declarations and runs two expected failures. Inspect fresh/log/build-Audit.txt and fresh/log/build-Readback.txt. Allowed logical axioms are propext, Classical.choice and Quot.sound. A successful run ends with "PASS contract and negative controls". Only the original code in this project is licensed under Apache-2.0. The paper is separately copyrighted by its authors.

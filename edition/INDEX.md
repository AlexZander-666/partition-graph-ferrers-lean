# A Lean verification of stability and edge counts for partition graphs

Bowen Zuo and Xiaojuan Luo (corresponding author), East China University of Science and Technology. Version 1.0.0.

[Paper](main.pdf) and [LaTeX](main.tex). We verify all four statements of [Lyudogovskiy's Conjecture 6.1](https://arxiv.org/pdf/2612.35794v1#page=6) directly for Ferrers diagrams. The square and product thresholds are h+2 and h+1, respectively. The boundary edge losses are 2h²+h+1 for h ≥ 0 and 4h²−2h+2 for h ≥ 1, respectively. Stone and Eucaristo previously proved the conclusions. He treated the fixed-profile graph. [JuryBu](https://github.com/JuryBu/swarm_math/tree/b621e2f29b21565848b9329273eb0908a5eba979/results/69_lyudogovskiy_staircase_conj61_lean4) already supplied Lean code for all four conclusions on raw partitions. This is an independent Mathlib verification using intersections and unions of pairs of Young diagrams. We claim no priority for the conclusions or their formalization.

The fixed repository links below are intended for publication after remote verification. The included archives and Git bundle provide the same objects offline.

* [Source S](https://github.com/AlexZander-666/partition-graph-ferrers-lean/blob/4de7964b19a8a5b9bb4bdc24d600cf58ad46479f/formal/Readback.lean) · [source archive](S.zip). The proof is Readback.original of Readback.Original.
* [Verification V](https://github.com/AlexZander-666/partition-graph-ferrers-lean/blob/fb773303900cb6965bba542908fdf654dd115b1c/evidence/run.json) · [source with evidence](V.zip) · [Git history](SV.bundle).
* For verification, extract V.zip into a new directory and follow its README. To recover both commits use `git clone -b main SV.bundle proof` locally. The verification log records a clean project build with prebuilt pinned dependencies. Lean type-checks the project. The audit records the types of 268 explicitly named declarations and checks their transitive axioms. It tests the final proof against Readback.Original. It does not compare every auxiliary type with a separate specification. Neither a finite enumeration nor an external certificate is a premise of the theorem.

The original software is available under Apache-2.0. Copyright in the paper remains with its authors. Bowen Zuo provided the ideas, decisions and methods. AI assisted with writing code and related work.

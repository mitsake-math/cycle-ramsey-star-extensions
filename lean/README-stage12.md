# A5 Lean: reduction to Hamiltonian pancyclicity / 仅余哈密顿稠密图泛圈性

**Main theorem.** `A5.mainFromHamiltonian` has the same conclusion as the original star-extension theorem. Its only external mathematical hypothesis is now `A5.HFSPancyclicInput V`: a Hamiltonian nonbipartite simple graph of order N with more than (N−1)²/4+1 edges has a cycle of every length from 3 to N (Häggkvist–Faudree–Schelp, 1981). This hypothesis is explicit, not a new axiom or an unconditional result.
**主定理。** `A5.mainFromHamiltonian` 保持原星扩张定理结论。唯一外部前提现为 Häggkvist–Faudree–Schelp（1981）：N 点哈密顿非二部简单图若有严格多于 (N−1)²/4+1 条边，则包含从 3 到 N 的每种长度的圈。此处列为参数；并未将它冒充已有的 Lean 定理。

**New checked reduction.** `A5.brandtFromHamiltonian` proves all of Brandt's non-Hamiltonian induction, using the unconditional low-degree vertex off a designated longest cycle. Removing it maintains the strict density bound. If the leftover graph is bipartite, there are neighbours on both sides. Exact missing-edge accounting and `A5.denseBalancedPath` produce a spanning path between prescribed opposite-side endpoints in a balanced subgraph; putting the deleted vertex back creates a cycle strictly longer than the designated longest cycle. No bipartite Hamiltonicity theorem or triangle-density result was imported.
**新完成。** 已证明从哈密顿情形推出 Brandt 完整弱泛圈定理。最长圈外删去一个小度点不破坏严格密度条件；若剩余图变二部，被删点在两侧都有邻点。精确计数缺边，再证明平衡二部子图可在指定的异侧端点间拉出一条生成路径，加回原点便构成严格更长的圈，矛盾。未借用未形式化的二部图哈密顿性或三角形密度定理。

**Reproduce.** In the unzipped A5-Lean directory run `python verify_current.py` with official Lean 4.19.0 on PATH. Only bundled Lean source and standard library are required; no native evaluator, external solver, Mathlib or nonstandard axioms. See AUDIT-current.txt, SHA256SUMS and manuscript-scope.md. The proof of the main theorem is not a claim that the entire manuscript is formalized.
**复现。** 解压后使用官方 Lean 4.19.0 运行 `python verify_current.py`。仅需标准库及本包源代码；不需外部求解器、Mathlib 或非标准公理。逐项内核审计见 AUDIT-current.txt，内容校验见 SHA256SUMS。主定理的完成度不等同于整篇论文的覆盖程度。


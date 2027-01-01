# A5 Lean: global circumference and the first Brandt lemma / 全阶周长与 Brandt 引理 1
The main result still has only one mathematical hypothesis, `A5.BrandtInput V`; see `A5.mainFromBrandt`. It has not become unconditional. This checkpoint adds:
主结果 `A5.mainFromBrandt` 依然只需一个数学前提 `A5.BrandtInput V`，并未改为无条件。此次新增：

- `A5.complementCircFromEvenRamsey` for every order N≥6, and `A5.complementCircFromBrandt` by the independent shorter-target induction in stage 10. The cases N=6 and 7 use kernel proofs of ordinary R(C4,C4) ≤ 6 and a monochromatic cycle of length 5, 6 or 7 on seven vertices. The finite certificates are expanded into ordinary Lean propositions and checked by the kernel, not treated as external computation.
- 对所有 N≥6 完整导出图/补图周长界。前一入口仅用偶圈 Ramsey 上界，后一入口通过第十阶段严格递减的独立推导，改为仅用 Brandt。六点、七点的边界情况分别有单色四圈与单色 5/6/7 圈内核证书，不将外部计算当作证明。

- `A5.brandtLowOutside` proves Brandt (1997), Lemma 1, *without* any pancyclicity, Bondy or Dirac theorem input. For each longest proper cycle in a finite induced graph there is a vertex outside that very cycle with degree at most (N−1)/2. The proof saturates the graph using Ore closure; if all exterior degrees were high, its exterior would be a clique. An exterior clique path gives a rim interval forbidden to another exterior vertex; independent-neighbour counting on the remaining interval contradicts the high degree.
- `A5.brandtLowOutside` 无条件证明 Brandt（1997）引理 1：对给定的每条非生成最长圈，在该圈外都有度至多 (N−1)/2 的顶点。证明用已证 Ore 闭包，不调用 Brandt、Bondy 或 Dirac 定理。若圈外点均为高度，则在极大反例中圈外是完全图。利用圈外路径，得到另一圈外点不可接触的一段弧；剩余路径上的独立性计数与其高度矛盾。

Rebuild with official Lean 4.19.0 and `python verify_current.py` in the extracted A5-Lean directory. The formalization uses only the Lean standard library and the bundled kernel-checkable source. Full paper coverage is documented separately in manuscript-scope.md.
解压后在 A5-Lean 目录运行 `python verify_current.py`，使用官方 Lean 4.19.0。只用标准库和本包的 Lean 源代码；论文逐项覆盖情况见 manuscript-scope.md。

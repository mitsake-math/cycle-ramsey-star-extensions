# A5 Lean: circumference closure / 周长闭包
The main theorem still takes exactly two classical hypotheses: Brandt and the graph/complement circumference inequality. Check `A5.mainFromBrandtAndComplement` in `A5DensityClosure.lean`. This stage establishes a genuine independent reduction for the latter inequality; it does not claim to prove it. Run `python verify_current.py` (official Lean 4.19.0).
主定理依然仅有 Brandt 与图/补图周长界两个外部数学条件，见 `A5DensityClosure.lean` 的 `A5.mainFromBrandtAndComplement`。本阶段为后者证明独立的必要归约，没有宣称该定理已证完。复验：用官方 Lean 4.19.0 运行 `python verify_current.py`。

1. `oreCycleFromPath`: a simple path of order m≥3 with endpoints' degree sum at least the host order yields a cycle of order m or m+1.
2. `circumferenceClosure`: inserting a missing qualifying edge cannot create a larger circumference threshold. More precisely, an m-cycle after insertion gives an original m- or (m+1)-cycle.
3. `saturatedCounterexample`: any counterexample can be replaced by one with a maximal red graph and blue degree sum at least N−1 on every blue edge. This eliminates the edge-maximality and degree-sum part of the Faudree–Lesniak–Schiermeyer argument without assuming the goal or importing their proof.

1. 若一条简单路有 m≥3 个顶点、端点度数和至少为宿主阶数，则有 m 圈或 m+1 圈。
2. 加入符合度数和条件的缺边不改变“存在不少于某阶的圈”；新增后的 m 圈给出原图的 m 或 m+1 圈。
3. 对图/补图周长界的任何反例，都可以选一个红边数极大、每条蓝边的蓝度数和至少 N−1 的反例。这一步已内核验证，不需要预设 Ramsey 或待证定理。剩余的最长圈外部结构情况未闭合；普通 Ramsey 上界相对于这个周长界的阶段七推导不能反向用来证明自己。

Primary mathematical reference: R. J. Faudree, L. Lesniak, I. Schiermeyer, *On the circumference of a graph and its complement*, https://doi.org/10.1016/j.disc.2008.05.041. Kernel-checked Lean is new. Earlier results and scope: README-stage8.md, manuscript-scope.md.
数学参考文献见上；Lean 代码为独立实现。上阶段结果与整稿覆盖范围见 README-stage8.md、manuscript-scope.md。

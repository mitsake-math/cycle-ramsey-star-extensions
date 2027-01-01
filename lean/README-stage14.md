# A5 Lean: all critical orders through 12 / 临界阶至 12 全部验证

For any prescribed graph on a critical host with **at most 12 vertices**, `A5.mainForOrderAtMostTwelve` proves the full main star-extension conclusion with no external graph theorem. This is not restricted to the empty prescription. For larger hosts, `A5.mainFromPenultimate` still requires the single dense nonbipartite Hamiltonian (N−1)-cycle existence statement. No cutoff beyond 12 or general unconditional result is claimed.

对临界宿主至多 **12 个顶点**的每一个指定图，`A5.mainForOrderAtMostTwelve` 无条件证明完整的主定理，不限于空指定图。更大阶数的统一定理 `A5.mainFromPenultimate` 仍显式依赖一个稠密非二部哈密顿图的 N−1 圈存在命题，未将有限阶外推。

For the empty prescription, the triples **(ordinary Ramsey number, largest safe added-star degree, star-critical Ramsey number)** are (12,5,6) for (10,6), (13,5,6) for (11,6), and (11,6,7) for (8,8). The final component is one more than the safe maximum, not the critical host size. See `A5.ordinaryTenSix`, `A5.ordinaryElevenSix`, and `A5.ordinaryEightEight`. Ordinary Ramsey order includes both an avoiding colouring and the universal upper bound for all larger hosts.

空指定图的三元组 **（普通 Ramsey 数、可安全添加的最大星度、星临界 Ramsey 数）** 在 (10,6)、(11,6)、(8,8) 下分别为 (12,5,6)、(13,5,6)、(11,6,7)。最后一个数是最大安全度加一。普通 Ramsey 阶数的形式定义同时包括避免着色下界，以及对更大宿主通用的上界。

The finite proof labels the Hamiltonian rim canonically. Supposing a counterexample gives concrete constraints on parity, total edge count and forbidden (N−1)-cycles. Short-chord instances already give a contradiction for each N=4,…,12. The distributed source contains ordinary Lean proofs of the finite implications; search/solver output is not trusted and no solver is called by the verifier.

有限证明按哈密顿圈为顶点编号。反例必须满足奇偶约束、总边数下界和 N−1 圈禁例。在每一个 N=4,…,12，部分弦数较少的禁例已经矛盾。每一步有限逻辑推导均为普通过核 Lean 代码；无需信任或运行外部求解器。

Section 4's matching extremum is now formal: with m=k−1, j=max(1,2p−2−m), the greatest number of edges of a rank-admissible graph containing a matching of p edges is C(m−j+2,2)+j, and a clique with j disjoint additional edges and isolates attains it. The rank theorem is unconditional; the corresponding all-order feasibility upper bound uses the same single classical parameter. See `A5.Fib.matchingRankExtremum` and `A5.Fib.matchingFeasibleExtremum`.

第 4 节匹配极值也已形式化：令 m=k−1、j=max(1,2p−2−m)，含 p 边匹配且满足秩判据的指定图，最多有 C(m−j+2,2)+j 条边；一个团与 j 条独立边及孤点达到上界。秩版本无条件；将判据替换为一般阶数的实际可行性时，上界仍使用上述唯一文献条件。

Run `python verify_current.py` in the extracted A5-Lean directory with official Lean 4.19.0 on PATH. The program checks SHA256SUMS, rebuilds from a fresh temporary directory with warnings as errors, and audits declared theorem dependencies. No mathlib or third-party proof code is required. See manuscript-scope.md for matters not claimed.

解压后进入 A5-Lean 目录，使用官方 Lean 4.19.0（在 PATH 中）运行 `python verify_current.py`。程序核对文件哈希，在新临时目录严格重编译，逐项审查关键定理的公理依赖。无须 Mathlib 或第三方证明代码；未覆盖内容见 manuscript-scope.md。

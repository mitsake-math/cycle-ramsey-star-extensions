# A5 · checked Lean checkpoint 2 (2026-12-30)

**Current entry point: `A5Latest.lean`, `A5.mainFromResidual`.** The fully closed finite specialization is **`A5.sixDiagonalComplete` in `A5ClosedSix.lean`**. It treats every prescribed simple graph on any seven-vertex host. It proves feasibility iff the rank test holds and, if feasible, all degree-tier implications, including the ordinary six-cycle upper bound. It does not claim that the rest of the paper is formalized.
**当前入口：`A5Latest.lean` 中的 `A5.mainFromResidual`。** 七顶点宿主上任意指定简单图的 (6,6) 情形已无待证图论输入：可行性等价于秩判据，且可行时满足全部度数分层（含普通六圈上界）。这不是整篇论文已关闭的声明。

## Reproduce / 复验

Install the official Lean **4.19.0** release, have `lean` and Python 3.9+ on PATH, unpack the directory, and run **`python verify_full.py`**. This script rebuilds *every* module into a fresh temporary directory in dependency order; no network, Mathlib, discovery solver or precompiled project data is needed. It treats warnings as errors, rejects nonempty stderr, checks declared imports and restricted proof markers, and requires the specified axiom audits. Large generated modules intentionally compile in small batches and need time and free disk space. Historical entry points `verify.py` and `verify_next.py` check only earlier milestones. SHA256SUMS lists the exact file hashes.

安装官方 Lean **4.19.0**，确保命令行能找到 lean 和 Python 3.9+，解压后运行上述命令。所有模块均在全新的临时目录中从源文件构建，不需要联网、第三方引理库或开发时的求解器。脚本严格检查警告、错误、非预期依赖与关键定理的公理；证书拆分成较多小模块，请预留磁盘与时间。旧入口不验证这次的新增结果。

## What was proved / 已证明

1. The ordinary upper bound: K8 minus one edge has a monochromatic six-cycle under any two-colour covering, including overlapping colours. As a consequence, on any seven-vertex safe host there is no degree-six avoiding star. See the earlier README-next description for the reduction.
1. 普通上界：K₈ 减一条边，在允许重色边的任意红蓝覆盖下必含单色六圈；由此排除安全七顶点宿主的六度避圈星扩张。
2. Seven-vertex structural classification: an arbitrary symmetric pair of covering colour relations avoiding both six-cycles admits a (5,2) partition in one orientation, with each outside vertex having at most one inside neighbour in the selected colour. The constraint encoding uses two independent permissions for every pair; it does **not** restrict to ordinary complementary colourings. A family of kernel-checked propositional deductions proves the finite contradiction. The bridge constructs this partition in the user's original Host, not just on a finite ordinal. Existing formal lemmas then derive the necessary I/II/III restrictions and all degree tiers.
2. 七顶点结构分类：对任意规避红蓝六圈的对称覆盖关系，必有一个颜色方向及 (5,2) 分区，每个外点跨部该色邻点至多一个。编码保留每条边两个独立许可，没有把带 wild 边的问题偷换为普通染色。有限反证及重标号还原都在 Lean 内检查。再从该分区推出主定理所需 I/II/III 限制及度数分层。
3. General orders: proved both odd-target bipartite branches, the full cycle-switch lemma (both orientations), the borderline alternating-blue-cycle lemma for **all** k≥3, and promotion of a red (n−2)-cycle to (n−1) under the manuscript's size/safety conditions. Around a one-short cycle with no next longer cycle, its outside order and parity range follow, and when each outside vertex has at most one old red neighbour the raw partition follows.
3. 一般参数：已证奇数目标两种二分情形、附录 A 的完整双向换圈引理、对所有 k≥3 的临界交替蓝圈引理；并证明在相应条件下可将短两个顶点的红圈提升到短一个顶点，以及后者圈外点的精确数量与参数范围。
4. Every finite certificate theorem is a regular Lean proof term. CaDiCaL as bundled with the official Lean distribution was used only to *discover* finite propositional refutations. Its code, return code, and computations are not part of any theorem's trust base. No SMT oracle, native evaluator, custom assumption or third-party theorem is imported.
4. 两套有限证书都是普通 Lean 证明项。开发时配套求解器只用于寻找证书，求解器及其运行结果不属于最终定理的信任前提。

## Exact remaining boundary / 尚未完成

For n≥7, `mainFromResidual` assumes **`ResidualPartition F n k`**, defined in `A5Remaining.lean`. In the odd case the outstanding existence assertion is restricted to colourings in which *neither* graph is bipartite. In the even case the partition existence assertion is still open; on the larger diagonal the choice of colour is allowed. An arbitrary prescribed simple graph and the paper's critical host order are explicit premises, as in the original statement. A computation in a fixed numerical case is not a proof of this unbounded assertion. In particular, general cycle existence/density inputs from the cited literature and the remaining configurations around near-longest cycles have not all been proved in Lean. Classification converse and enumeration/remaining-cycle-pair appendices are not claimed complete. The historical source and README are retained unchanged for provenance.

对 n≥7，主定理目前仍需要在 `A5Remaining.lean` 明确写出的 **`ResidualPartition F n k`**。奇数目标仅余红图与蓝图都非二分图；偶数一般分区仍开放，较大对角允许交换颜色。图简单及临界宿主阶仍与原题一样显式给出。一般圈存在性与密度定理、接近最长圈附近其余构型等尚未全部形式化；不能用若干具体阶的计算代替。未声称完整结构逆命题、计数推导和其他圈对附录已经完成。包里没有论文，也没有自动发布。

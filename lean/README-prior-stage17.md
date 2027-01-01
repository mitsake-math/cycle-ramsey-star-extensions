# A5 Lean: all critical hosts through 14 / 临界宿主至 14 点

**What is unconditional.** For any critical host of order ≤14 and every prescribed simple graph F, `A5.mainForOrderAtMostFourteen` proves the complete feasibility and safe-star maximum conclusion. This covers all twelve parameter rows in the manuscript's table. The result about F is stronger than checking those rows numerically, but it does not independently prove their labelled counts. Exact ordinary (Ramsey number, largest feasible star, star-critical Ramsey number) triples: (10,6)→(12,5,6); (11,6)→(13,5,6); (8,8)→(11,6,7).

**无条件部分。** 在任意不超过 14 点的临界宿主上，对于每一个指定简单图 F，`A5.mainForOrderAtMostFourteen` 给出完整的可行性判据与最大安全星度，涵盖论文表格全部十二组参数。这强于只核对表内数值，但并非独立证明标号计数。三个普通配对的（Ramsey 数、最大安全星度、星临界 Ramsey 数）分别为 (10,6)→(12,5,6)、(11,6)→(13,5,6)、(8,8)→(11,6,7)。

**How the finite proof works.** Label a Hamiltonian rim, assume there is no penultimate cycle, and take actual forbidden cycles using at most three non-rim chords. Split on a few chords. At a leaf, certain edges are absent, and many remaining edges can be grouped into disjoint pairs of which at most one is present. The groups certify the required total-edge contradiction. Lean checks each cycle, the group constraints, the partition of all unordered pairs, and arithmetic. Orders 13 and 14 require only 55 and 77 branch-tree nodes, respectively. There is no solver, external proof oracle, or native-evaluation shortcut at verification time.

**有限证明。** 沿哈密顿圈编号，反设没有 N−1 圈。普通 Lean 证明逐个核验使用至多三条弦的禁圈，对少量弦分情况。叶结点处，部分边必缺，其余潜在边中有许多能成对分组、每对至多取一条。内核校验禁圈、分组和算术，并核验每个无序点对恰好被记入一次。13 点和 14 点分别只需 55、77 个分支树结点。复现不调用 SAT 求解器，也不使用原生计算公理。

**General-order boundary.** `A5.mainFromPenultimate` retains the single published classical existence statement. The sharper `A5.mainFromTightSkip` requires it only for N≥15, and only when the maximum degree sum of the two neighbours of a skipped rim vertex lies in {N−1,N}. The high-sum case follows directly by deleting the vertex and closing a Hamiltonian path (Ore); the lower end is forced by the density threshold, the handshake identity and cyclic averaging. The remaining general case is **not** proved.

**一般阶的界限。** `A5.mainFromPenultimate` 保留唯一的经典存在性条件。更窄的 `A5.mainFromTightSkip` 只需在 N≥15 且圈上隔一点的两端度和之最大值属于 {N−1,N} 时补出 N−1 圈。高于 N 时删去中间点，用 Ore 路径闭合即可；不低于 N−1 则由密度、握手恒等式及循环平均得到。这个剩余的一般情形 **还没有证明**。

**Other manuscript results.** Section 4’s matching extremum including its attaining construction is checked; the all-order rank version is unconditional, the feasibility version uses the same general parameter beyond 14. Section 5.2’s S-part and orientation uniqueness outside (6,6), T-part uniqueness up to swapping sides, and fixed-orientation disjointness are checked. For one fixed balanced partition, every T template has a unique mark, every mark gives a safe template, and its exact weight sum, using the actual wild-edge count, is 1+(1+w)(2k−1)². The factor for the number of unordered balanced partitions has not been connected to this identity. Appendix B’s (3,3) and (4,4) rows are complete on arbitrary labelled five-point hosts: feasibility iff no wild edge, R=6, maximum safe degree 4, star-critical number 5. The full labelled/weighted counting derivations, orbit enumeration, and remaining Appendix B cases are not asserted here.

**其他覆盖。** 第 4 节含指定匹配的极值已有上下界和实现图；秩版本对所有阶无条件，实际可行图在超过 14 点时仍保留同一条件。第 5.2 节已证 (6,6) 以外 S 分区及颜色方向唯一、T 的无序二分唯一、固定颜色方向的 S/T 互斥。固定一个平衡分区时，T 模板与合法标记之间已有双向对应；按实际 wild 边数加权的和为 1+(1+w)(2k−1)²。无序平衡分区的数量因子尚未与之连接。附录 B 的 (3,3)、(4,4) 在任意标号五点宿主上完整闭合：无 wild 边当且仅当可行，R=6，最大安全星度 4，星临界数 5。一般标号/加权计数、轨道枚举与附录 B 其他行不在完整验证声明之内。

**Reproduce.** With official Lean 4.19.0 on PATH, extract the ZIP and run `python verify_current.py` from A5-Lean. The program checks SHA256SUMS, starts from an empty temporary directory, rebuilds all modules with warnings as errors, and audits the named theorems for axioms (only standard propext, Classical.choice and Quot.sound allowed). The default schedules three independent compilations when possible; set A5_JOBS=1 to use one. No Mathlib or third-party code is required.

**复现。** 安装官方 Lean 4.19.0 并加入 PATH，解压后进入 A5-Lean 运行 `python verify_current.py`。程序检查 SHA256SUMS，从空临时目录开始，将警告视为错误重编全部模块，并核对关键定理的公理依赖（只允许标准 propext、Classical.choice、Quot.sound）。有独立依赖时默认并行三路；设 A5_JOBS=1 可单路运行。不依赖 Mathlib 或第三方证明代码。


Optional: `python generate_packing.py --out new-packing 13 14` regenerates the exact finite proof modules for those orders into a new or empty directory. It is not called by the verifier. Regenerating an order beyond 14 is experimental and is not evidence of verification.
可选：`python generate_packing.py --out new-packing 13 14` 将这两个阶数的有限证明源文件重新生成到新建或空目录；默认验证不需先生成。超过 14 点属于实验，不据此声称已经验证。

Previous milestones / 历史检查点: README-stage7.md, README-stage6.md, README-initial.md.

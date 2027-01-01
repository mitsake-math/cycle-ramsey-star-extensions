# A5: A5 paper-level theorems / A5 论文级定理

**Current map:** [Manuscript / Lean cross-reference](manuscript-scope.md). One import, `A5Manuscript`, exposes the paper-level endpoints. The remaining README entries are historical checkpoints.

**当前对照：** [论文命题与 Lean 入口](manuscript-scope.md)。`import A5Manuscript` 可访问论文级结论。以下旧版条目保留作阶段记录。

The structural theorem is now an exact biconditional for the full range n ≥ 2k ≥ 6, including both directions of the literal paper case III on seven vertices when (n,2k)=(6,6), rather than only the weaker sufficient abstraction used to bound extensions. A III witness has the two distinct missing crossings, three remaining core vertices carrying at least two blue edges, and no red edge among those three when the two outside vertices are red-adjacent. For the reverse implication the genuine red and blue graphs embed into one of three explicit seven-vertex supergraphs; the kernel checks that none admits a simple hexagon. Endpoints: `A5.paperStructure` and `A5.exactSixStructure`.

结构定理现为全范围的严格双向等价，包括七点 (6,6) 的论文原 III 型，不是只采用为星度上界服务的弱化表述。III 型有两条端点互异的失蓝交叉边；剩余三个大部顶点上至少有两条蓝边；若两外点红相邻，这三个顶点之间无红边。反方向把真实图嵌入明确的七点控制图，由 Lean 核验无简单六圈。

The actual minimal-infeasibility theorem `A5.Components.minimalPaper` now states the paper's obstruction list literally: a forest with exactly k+1 edges, or a bridgeless graph of rank k in which deleting any edge creates a bridge. It derives the equality between edge count and graphic rank for every finite forest, rather than confusing them by definition.

`A5.Components.minimalPaper` 对真正的不可行性逐边定义极小性，并按原文字面证明：恰有 k+1 条边的森林，或秩 k 且每条边都落在某个二边割中的无桥图。有限森林边数等于图秩单独证明，没有把二者定义成同一个量。

---

# A5: Ordinary colouring catalogues / 普通染色同构类

The two additional historical numbers in section 5.3 concern *ordinary colourings*, not wild graphs. The new endpoint `A5.FiniteCheck.ordinaryClassCounts` proves exactly 24 classes for (8,6) and 26 for (9,6) under vertex relabellings fixing the colour roles. It proves all 50 representative graphs safe (40 type I, 8 type II, 2 balanced), their pairwise distinction, every labelled orbit size and exhaustiveness. The labelled totals are 113,472 and 247,446. Exact orbit weights follow by saturation: a stabilizer chain gives rigorous lower bounds on the orbit sizes, and their sum reaches the independently proved zero-wild coefficient of the complete template polynomial. Class counts for ordinary colourings here are distinct from the already certified 127 wild-graph classes.

第 5.3 节最后两个历史计数现已独立形式验证：固定颜色、仅允许顶点重标号，(8,6) 有 24 个普通染色同构类，(9,6) 有 26 个。逐一证明 50 个代表安全、同组内两两不同构、标号轨道大小正确且没有遗漏。对照零野边多项式，两个标号总数为 113,472 和 247,446。证明不是形式上信赖历史搜索程序，也不要与 127 个野边图同构类混淆。

`A5.nestedEndpointsIff` proves equivalence of the safe template formulation with two ordinary colourings having nested red sets, exactly the prescribed difference and identical new stars. `A5.degreesThroughMaximum` proves every degree up to the maximum is attained and none above it is attained.

`A5.nestedEndpointsIff` 证明两端普通染色与预设模板的表述等价；`A5.degreesThroughMaximum` 证明不只最大值可达，从零到最大值的每个度都可达，超过最大值均不可达。

**Current manuscript coverage:** see [scope](manuscript-scope.md) for current theorem names and coverage, superseding historical status notes. / 当前完整核验范围见[论文对照表](manuscript-scope.md)，以下旧版条目保留作历史记录。

---

# A5: Complete certified orbit catalogues / 八组完整轨道目录

The eight labelled prescription catalogues in §5.3 are now fully certified as actual *isomorphism-class catalogues*, not merely checked lists of degree examples. For each of the 127 representatives the calculation proves the true degree and proves that its recorded weight is exactly the number of isomorphic labelled graphs. Representatives within each parameter pair are pairwise non-isomorphic, and every feasible labelled graph is in exactly one of their orbits. The sum of the 127 orbit sizes is 1,972,539. The generic proof constructs finite permutations, checks an exact automorphism counter (with an isolated-vertex factorial shortcut), proves orbit-stabilizer on actual labelled graphs, and proves transport of feasible stars in both directions. For this data the graph invariant sum_v (sum_{u adjacent v} 2^deg(u))^2 separates every representative in each individual catalogue. No external graph library or graph-isomorphism solver is trusted.

第 5.3 节的八组预设图现已核验为真正的同构类全集，而非仅核验若干实例。127 个代表逐个得到真实的最大星扩张度和正确的标号轨道大小；同参数组内两两不同构，任意可行标号图都恰属一个代表。轨道大小总和为 1,972,539。形式证明涵盖有限置换、考虑孤点阶乘的自同构计数、真实图的轨道-稳定子计数，以及最大星扩张在重标号下不变。在这八份目录中，仅凭逐点邻居度指数和的平方再求和，就已足够区分所有不同的类；没有信任第三方图同构工具。

In addition, the unmodified original C# search was rebuilt with Microsoft .NET SDK 8.0.428 and all 22 input parameter sets from the historical run.ps1 were executed. Every line of each output agrees with its own archived log, up to CRLF/LF convention. Run python replay_original_orbits.py to repeat all 22 comparisons using a local SDK. These execution results are distinct from the Lean mathematical proofs: no claim of a C# language-semantics verification is made. The separate 24/26 counts of *ordinary red colourings* are not to be confused with the 127 prescribed wild graphs.

另外，微软 .NET SDK 8.0.428 新编译未修改的历史 C# 枚举内核，已按 run.ps1 指定的全部 22 个参数组重跑，每个输出除换行外逐行匹配存档。可运行 python replay_original_orbits.py 复验全部 22 组。此为实跑结果，不等同于对 C# 语言实现逐行做形式验证。文中另外的 24/26 两个数字计的是普通红图，不能与 127 个野边预设图混为一谈。

---

# A5: 127 prescribed degrees and paper examples / 127 项度数与正文例子

For all eight historical orbit searches in the article, all 127 recorded representative prescriptions now have their individual true maximum extension degrees certified independently in Lean. The algorithm is general for n≥2k≥6: it computes reachability, rank, support, bridges and both exceptional tests from the supplied graph bits, and translates its answer to existence of an actual feasible template and the exact universal upper bound (A5.FiniteCheck.scoreCorrect). Each representative's bit masks and reported degree are checked against the original orbit input files by orbit_data_audit.py. The 1,972,539 total labelled prescriptions were independently proved previously. At this stage the individual historical orbit weights are transcribed and reconciled but their orbit-stabilizer interpretation and the implementation of the old search are NOT being asserted as kernel-verified.

论文前八组历史轨道搜索记录的 127 项代表，其每一个真实最大星扩张度均已在 Lean 中独立核验。算法适用于 n≥2k≥6，用各图的实际邻接位计算连通、秩、支撑、桥和 A/B 判据，并证明结果给出可行模板存在性以及真实最大度。orbit_data_audit.py 核对录入数据与原始轨道日志；1,972,539 个带标号预设图的总数另有先前的独立证明。此处单项轨道权重只作为历史数据核对，尚不宣称内核证明了历史程序逐步正确，或这些权重等于各代表的轨道大小。

Figure 1: on ten vertices (8,8), the four-edge matching, five-vertex path and triangle have exact degrees 4, 5 and 6. In fact the *only* graphs in the degree-four bin consist of four independent edges plus two isolates. Any optimal six-edge extension of a safe (8,8) template meets every active wild vertex, hence all three vertices of a prescribed triangle. In (10,10), the two triangles joined by a bridge and the diamond with a two-edge tail both have six active vertices, seven edges, rank five, and matching number exactly three, but give different maxima: 5 and 6.

图 1：(8,8) 的十点底图中，四边匹配、五点路径和三角形分别达到且只能达到 4、5、6；整个最低度 4 类别恰为四条不交边加两个孤点。任何达到度 6 的最优扩张都触及每个野边端点，对三角形即三个点全触及。(10,10) 的双三角加桥以及五边菱形加二边尾，支撑点数 6、边数 7、秩 5、匹配数 3 全部相同，但最大度分别为 5、6。

**Additional program reproduction.** The original unmodified `Audit.cs` was built by the official Microsoft .NET SDK 8.0.428. The eight paper cases were rerun in an isolated directory. Every line equalled its historical record (Windows/Linux newline convention aside). Reproduce independently with `python replay_original_orbits.py` under .NET 8; this is an execution check, not a formal proof about the C# implementation.

**追加程序实跑。** 使用微软官方 .NET SDK 8.0.428，在隔离目录重新编译未修改的原始 C# 内核并实跑正文八组。除 Windows/Linux 换行约定外，每一行输出与历史存档相同。可用 .NET 8 运行 `python replay_original_orbits.py` 复验；程序实际输出吻合与 C# 的逐语义形式证明是不同的结论。

---

# A5: Fast bridge-tree recurrence / 无桥图的快速桥树递推

Section 5.1: the *paper's own* fast recurrence for labelled connected bridgeless graphs is now proved at all positive orders. This is in addition to, not in place of, the earlier independently certified edge-cut algorithm. The key theorems are A5.BridgeTree.markedCount (the P_a recursion counts the actual labelled marks), bridgeTreeRecurrence (mathematical b_j recursion), fastBCorrect (executable recursion), and bridgeAlgorithmsAgree (the two finite algorithms provably agree for every positive order).

第 5.1 节：论文原用的快速无桥连通图计数递推现已对所有正阶证明；它新增于已独立核验的边割枚举，而非替换后者。markedCount 证明 P_a 计数真实的带标记分支，bridgeTreeRecurrence 证明 b_j 的数学递推，fastBCorrect 给出可执行算法正确性，bridgeAlgorithmsAgree 证明两种算法对所有正阶相等。

In any labelled connected graph, the root block is unambiguously the set of vertices still reachable from the root after deletion of any one edge. Its induced graph is connected and bridgeless. Every component of its complement has exactly one attachment edge with unique endpoints. The assembly/fibre theorems explicitly reconstruct both the graph and all its data. Repeating the decomposition at the first remaining label explains the factor a*i in the branch recurrence without an assumption of independent choices.

任意带标号连通图中，根块是删除任一条边后仍可从根到达的点集；其诱导图连通、无桥。补集的每个连通分量恰有一条接入根块的边，两个端点亦唯一。形式化证明给出有效分解和重建的互逆过程，再按首个剩余标号拆出连通分支，得到恰好 a*i 种端点选择。

Original public files are unchanged. The twelve-row table, exceptional polynomial, matching classes and Appendix B already have independent kernel-checked proofs. The historical orbit implementation is a separate software artefact, not declared formally verified here.

原有公开文件未作改动。十二行表、例外多项式、匹配同构类和附录 B 均保留先前独立的内核证明。历史轨道枚举实现是另一个软件产物，此处不宣称它已得到逐程序的形式验证。

---

# A5: Exact extremal matching template orbits / 极值匹配模板的精确同构类

Section 4: when the rank feasibility test applies (including odd equality) and the prescription is k disjoint wild edges plus arbitrary isolates on the prescribed critical host, there is exactly one safe-template class if k≥4 and exactly two if k=3. Equivalence means a genuine bijection of the full labelled vertex sets preserving both edge relations; exchanging colours is allowed only on the diagonal. A5.Equality.exactlyOne and exactlyTwo give explicit safe representatives and prove exhaustiveness. In the second result the two representatives are inequivalent even if swapping colours is allowed unconditionally. This is not just a count of shape-case names.

第 4 节：在适用秩可行性判据的参数范围（含奇数等号）内，预设野边为 k 条互不相交的边并补孤立点。在规定临界阶上，k≥4 时安全模板恰有一类，k=3 时恰有两类。等价指完整标号顶点集之间保两色边关系的双射，只有对角情形允许换色。A5.Equality.exactlyOne、exactlyTwo 给出显式安全代表和穷尽证明；后一种情形即使无条件准许交换颜色，两代表仍不同构。这不是仅对结构类型的名字计数。

Type I puts precisely one matching edge in the large clique and the other k−1 at distinct outside/root pairs. Type II can occur only for k=3 and has two internal pairs (one meeting z) and one outside pair. Type III and the balanced alternative cannot accommodate the specified matching. For k=3 the two Type-I outside vertices alone have red degree one, and no vertex has blue degree one; Type II has no red-degree-one vertex, and only z has blue degree one. The Lean invariants formally establish the corresponding at-most-one-neighbour predicates directly.

I 型有且只有一条匹配边位于大团，另外 k−1 条边分配给不同的外点与根。II 型只在 k=3 出现：两对在团内，其中一对碰 z，另一对在团外。III 型和平衡结构均装不下这份匹配。k=3 的两种代表在低度顶点数上有不同的颜色不变量；Lean 直接证明了相应的“至多一个邻点”判定。

All earlier main results, both enumerations and all Appendix B rows are retained. The manuscript's separate fast scalar bridge-tree recurrence for computing bridgeless connected graph counts, and any line-level equivalence to the historical C# orbit implementation, are not included as proved claims at this checkpoint.

原有主结论、两套枚举与附录 B 全表均保留。此检查点尚不声称证明了论文用于快速计算无桥连通图数的另一条标量桥树递推，或与历史 C# 轨道程序逐步等价。

---

# A5: All Appendix B parameter families / 附录 B 全部参数族

Appendix B now covers every displayed parameter family, including n≥6,s=4. On an n-vertex host a prescribed simple wild graph is feasible exactly when it is a matching (possibly empty), or the disjoint union of a matching and a three-vertex path, with isolates permitted. The ordinary Ramsey number is n+1, and the ordinary star-critical number is 5 (maximum safe degree 4). See A5.Quad.appendixQuadrilateral. The stronger odd-short-cycle result remains unchanged.

附录 B 的所有参数行现已完成，包括 n≥6、s=4。在 n 个顶点上，简单预设野边图可行，当且仅当它是某个匹配（可空），或一个匹配与三顶点路径的不交并；均可补孤立点。普通 Ramsey 数为 n+1，普通星临界数为 5（最大安全扩星度为 4）。奇数短圈族之前的加强结论不变。

For n≥8 the small-degree-vertex step is proved via Hamiltonian closure and disjoint common-neighbour counting in C₄-free complements. The n=6,7 base cases and the six-vertex star upper use exhaustive finite proof trees certified by Lean, not a trust in a search program. For n≥7 the star upper uses a separately proved Ore-type path lemma; one explicit colouring attains four for all n≥6. The comparison result in Y. Wu, Y. Sun and S. P. Radziszowski, Discrete Applied Mathematics 186 (2015), 260–271, DOI 10.1016/j.dam.2015.01.003 was consulted; the project imports neither an axiom for it nor third-party proof code. Readers can inspect the certificates or rebuild them from included Lean source.

n≥8 的低度顶点由哈密顿闭包及无四圈补图的共同邻点计数推出。n=6,7 的边界及六点扩星上界由 Lean 核验完整的有限分支证明，不需信任搜索程序。n≥7 的星度上界通过独立证明的 Ore 型路径引理实现；全部 n≥6 的下界均有显式染色。曾对照 Wu、Sun、Radziszowski 2015 年的结果（同上 DOI），未把该定理作为公理，亦未导入他人的证明代码。

Sections 5.1–5.2, the twelve spectra and the main unconditional theorems remain in the bundle. This does not claim the separate extremal-template multiplicity proof, the paper’s faster scalar bridge recurrence, or code-line correspondence with its historical C# implementation.

本压缩包保留第 5.1、5.2 节、12 行分布与无条件主定理。不据此宣称等号模板重数、论文所述更快的桥树标量递推或历史 C# 逐行对应已经完成。

---

# A5: Odd-cycle Appendix B, general family / 附录 B 奇数短圈一般族

Appendix B, odd short cycles: for n≥4, 3≤s≤n, s odd, the ordinary critical host has 2n−2 vertices (Ramsey number 2n−1). On any such host a simple prescription is feasible exactly when it has at most one edge. Every feasible prescription even has exact maximum avoiding star degree n (ordinary star-critical number n+1). The statement is uniform in the host, n and s, not obtained by finite sampling.

附录 B 奇数短圈族：对于 n≥4、3≤s≤n 且 s 为奇数，普通临界阶为 2n−2，Ramsey 数为 2n−1。在任意这一阶数的顶点集上，简单预设图 F 可行当且仅当 F 至多一条边。每个可行 F 的最大安全扩星度均为 n（普通星临界数 n+1）。结论对任意顶点集及全部参数成立，并非通过有限取值猜测。

The proof derives the bipartition and the balanced n−1/n−1 clique structure, proves uniqueness of a possible exceptional crossing, constructs the lower bound, and deals separately with forbidden alternating paths for s≥5 and the missing-crossing case s=3. Look for AppOdd.oddPairFeasible, oddPairMaximum and oddOrdinaryOrder. All previous general histograms, twelve numerical spectra and template polynomials are included unchanged. Still separate are the n≥6,s=4 family, extremal template multiplicities, the paper’s fast scalar bridge-tree counting algorithm (an exact alternative is already proved) and the historical orbit code correspondence.

证明从密度导出二分及等大双团结构、至多一个例外交叉，给出下界构造；上界单独处理 s≥5 的交错路与 s=3 的缺边。原有一般直方图、12 个数值分布和模板多项式均原样保留。尚待完成的独立内容包括 n≥6、s=4 一般族、等号模板重数、更快的无桥图标量递推（已有另一种确切算法）和历史轨道代码的逐步对应。

---

# A5: All twelve spectra and the general histogram / 十二行完整分布与一般直方图

All twelve labelled feasible-prescription distributions in Table 1 are now kernel checked, not just the row totals or the printed arithmetic. The endpoint A5.Components.allTwelveSpectra asserts a count of the true DegreeEvent for every natural degree, so all zero bins are included. In particular (10,10) gives 11,475,750 at D=5, 71,606,535 at D=6 and 30,538 at D=7. The (8,8), (10,8) and (12,8) bottom bins are respectively 4,725, 51,975 and 315,315.

表 1 全部 12 个参数的真实带标号可行图度分布现已逐档过核，不只是总和或表格算式。A5.Components.allTwelveSpectra 覆盖一切自然数度，包括零档。(10,10) 的 D=5、6、7 档依次为 11,475,750、71,606,535、30,538；(8,8)、(10,8)、(12,8) 的最低档依次为 4,725、51,975、315,315。

The general endpoint A5.Components.allDegreeHistogram applies for every k≥3, n≥2k and every labelled host of the correct size; it covers regular, odd-equality and odd-below-equality cases. All S₀ slot coefficients are derived from true graph families, including m=2 and the m=3 double-count correction (on six fixed labels there are ten anchored partitions and 15 admissible pairs per partition). The preceding leaf inclusion–exclusion, low/high/bridge rank counts, concentration and Section 5.2 remain included.

一般终点 A5.Components.allDegreeHistogram 对 k≥3、n≥2k 及正确阶数的任意标号顶点集逐档给出真实计数，包括奇数的两个边界情形。S₀ 所有插槽系数均从真实图族推导，含 m=2 与 m=3 的重复计数修正（六个固定标签，10 个带锚划分，每个划分有 15 个合法配对）。此前叶子容斥、低阶/高阶/桥秩计数、渐近集中和完整 §5.2 均保留。

Bridgeless counts b_j enter the universal histogram via proved finite graph-to-cut enumeration for all j and a proved rank recurrence, not via an unproved axiom. The paper's separate scalar Hanlon–Robinson bridge-tree recurrence for computing b_j faster is not yet certified as that particular algorithm. Remaining distinct work includes extremal-template multiplicities, the independent historical orbit program correspondence, and the two general families in Appendix B. This is not a claim of end-to-end verification of the entire manuscript.

一般直方图使用的无桥连通数 b_j 已有对任意 j 成立的图—割枚举算法及秩递推证明，不依赖未证公理；但论文另述的快速 Hanlon–Robinson 桥树标量递推本身尚未形式化。等号模板重数、历史轨道程序的逐步对应以及附录 B 两个一般参数族仍应分列，不声称整篇论文已经全覆盖。

---

# A5: Eight complete tabulated spectra / 八个参数的完整度分布

This checkpoint is cumulative and supersedes older status notes below. All twelve rows of Table 1 have their total counts proved for actual feasible labelled graphs. For all six rows with s=6 and the two odd-below-equality s=8 rows, the entire distribution by degree is proved, including zeros. Four s=8,10 rows still lack the whole bin-by-bin semantic identification. The finite values of the connected bridgeless graph count through b₆=11,968 are proved via the graph-to-cut criterion, independently of using the paper’s scalar bridge-block recurrence. The exact falling-factorial count (N)₂ₖ /(2ᵏ k!) of maximal-support feasible prescriptions has now also been established by a labelled matching bijection, so the caveat on this particular item in the previous checkpoint is obsolete. Test A is now also proved equivalent, in both directions, to a leaf on a connected (k+1)-vertex core or a disjoint K₂ beside a connected k-vertex core. Likewise, Test B is equivalent to a connected (k−1)-vertex core with either a disjoint three-vertex path or two disjoint external edges. On at least three vertices, prescribed leaves are pairwise nonadjacent and deleting them preserves connectedness of the remaining core. For any i specified leaf labels among j≥3, with at least one other label, the actual connected-graph count is (j−i)^i c_(j−i), by a delete/graft bijection. Finite differences and a proved Pascal transform yield the signed binomial inclusion–exclusion formula for the true number of connected labelled graphs possessing at least one leaf (leafInclusion). The complete A_N formula (testACount) now follows, with disjoint true graph families, unique exterior K₂, and both support-choice factors proved. The earlier all-parameter main theorem, Section 5.2 and the concentration estimate remain included. No external Lean library or custom axioms.

本包累计包含此前的全部结果。表 1 十二行的真实可行标号图总数均已核验。s=6 的六行，以及 s=8 的两个奇数低于等号行，含零档的完整度分布均已证明；另外四行仍不声称完整分档。有限连通无桥数已独立证明至 b₆=11,968；所用判据为每个非平凡割上至少有两条边。最大支撑可行图的精确下降阶乘计数 (N)₂ₖ /(2ᵏ k!) 也经带标号匹配双射证明，取代旧检查点对此项的保留。删除桥后测试 A 已双向等价到两种图结构：k+1 个顶点上的连通带叶图，或 k 顶点连通图外加孤立的一条边。测试 B 也已双向等价到 k−1 顶点的连通核心外加三点路或双独立边。至少三顶点时，指定叶子彼此不邻接且同时删除后剩余核心保持连通，也经内核验证。此外，通过可逆的叶子删除与接回双射，指定 i 个叶子时的真实图数 (j−i)^i c_(j−i) 已证。有限差分和帕斯卡变换的证明进一步导出至少有一个叶子的连通图的精确带符号二项容斥公式。一般 A_N 的两项公式亦通过：真实两族由支撑大小区分，外接 K₂ 唯一，两个标号选择因子均有证明。一般主定理、完整 §5.2、渐近概率界均保留。

Still separate: semantic derivation of the general scalar bridge-tree and remaining B-slot enumeration in §5.1, the four unfinished finite distributions, full orbit-search correspondence, the exact multiplicity of extremal templates, and the two general cycle families in Appendix B. A finite count/different proof route does not silently verify the cited formula or historical program.

仍分列：§5.1 一般桥树及剩余 B 插槽标量递推的完整推导；剩余四项具体分布；轨道搜索的全流程对应；等号模板的细致重数；附录 B 两个一般参数族。有限数值或其他证明路线不替代被引用公式、历史枚举代码各自的验真。

---

# A5: All template counts / 全部模板计数

All of §5.2, including (6,6), is now unconditional: A5.Components.paperPolynomial combines the exceptional result below with the complete regular formula. Previous historical checkpoint notes below do not override this latest scope.

§5.2（含 (6,6)）加权公式现已全部无条件形式化。以下保留的旧版记录按时间阅读，本段为最新范围。

The probability statement at the end of §5.1 is also proved: in the regular range, the fraction of feasible prescriptions not attaining the predicted degree (k when k≥4, 4 when k=3) is bounded by an explicit constant depending only on k divided by N. The theorem concentration uses an integer count inequality. This proof needs just one canonical matching per 2k-element support and does not purport to prove the separate exact factorial matching multiplicity. Three further odd-below-equality table rows already have complete distributions.

§5.1 末尾的概率结论也已严格化：concentration 用整数计数不等式给出，常规范围内偏离预测度（k≥4 时为 k，k=3 时为 4）的可行图概率不超过仅依赖 k 的显式常数除以 N。下界只需每个 2k 元支撑上构造一个匹配，没有顺带声称精确的阶乘匹配重数已经证明。另三条奇数低于等号的表行有完整分布。

Actual bridge counts are now J=G(N,k;c)−G(N,k;b) with correct graph semantics for both recurrences. A second, independent exhaustive algorithm computes connected bridgeless b_j from the two-crossing-edges cut criterion; b_1 through b_5 are 1,0,1,10,253. Eight regular Table 1 feasible row totals are certified (the allocation of each total among all degree bins is a separate statement). All other shapes except maximum-support matchings obey an explicit constant times N^(2k−1) upper bound. The branch factor P_a and the bridge-block recursion for b_j, the general scalar A/B slot enumeration and the remaining Appendix B families are not claimed.

J 已与 G(N,k;c)−G(N,k;b) 两个真实图秩递推对应。独立的割判据有限算法可计算连通无桥数；b₁…b₅ 已穷尽得 1、0、1、10、253。八个常规表行的可行标号图总数已核验，不等于各度档的完整细分。除达到最大支撑的匹配外，所有其他可行图总数有显式常数乘 N^(2k−1) 的上界。本包不把桥块 P_a 标量递推、一般 A/B 插槽标量计数或附录 B 剩余族声称为已证。

The ordinary graph rank recurrence G(t,r;c) counts the actual, duplicate-free class of labelled graphs at rank r, including isolates. Its low-rank sum is L. On the regular range, including the two lower bins at odd equality, actual degree-bin cardinalities are J−S₀ and L−H+S₀. Here J and S₀ are the actual bridge and slot family cardinalities; the paper’s separate scalar bridge-block and leaf formulae for these two numbers are not being assumed as verified.

普通图秩递推 G(t,r;c) 与包括孤点在内的真实标号图数量对应，且无重无漏；低秩总和为 L。常规范围（含奇数等号的两个较低档）的真实度档数量为 J−S₀ 和 L−H+S₀；这里 J、S₀ 指桥族与插槽族的实际基数，没有把论文独立给出的标量桥块、叶子递推当作已证明。

**Kernel-checked numerical endpoint.** The unconditional theorem `A5.Interval.Seven.sixSixWeighted` proves the actual no-duplicate labelled template polynomial on seven vertices, for every natural w: 34,104 + 93,912w + 86,100w² + 28,770w³ + 2,100w⁴. The explicit finite two-endpoint recurrence certifies 335,912 nontrivial paired states; dead states are discharged generically and terms above degree four vanish.

**已核验的数值终点。** 无条件定理 `A5.Interval.Seven.sixSixWeighted` 给出了七个标号顶点上无重无漏的真实安全模板多项式；各系数按 0 至 4 条野边依次是 34,104、93,912、86,100、28,770、2,100。335,912 个非平凡配对状态逐条验真，死状态由一般引理消去，更高次项同时证明为零。

**What is checked.** All 420 ordinary six-cycle representatives are verified to cover every injective ordered six-cycle. For all 2²¹ ordinary colourings, a checked binary decision table accepts exactly the graphs with neither a red nor a blue six-cycle. A ternary graph is safe exactly when its two extreme ordinary resolutions are safe. `exactReduction` counts actual graph templates, not just machine words: no repetition, exhaustive, and weight w to the true number of wild edges.

**证明内容。** 420 个代表环覆盖所有六个互异顶点的有序环；对全部 2²¹ 个普通染色，判定表恰好识别红蓝均无六圈的图。三色图安全当且仅当它的两个极端纯色化都安全。最终归约的左边是真实模板列表，无重无漏，以真实野边数作 w 的指数。

**Reproduction.** Use the pinned official Lean 4.19.0 compiler and `python verify_current.py`. No external Lean packages or generated-object trust are necessary. On a memory-constrained machine, set `A5_JOBS=1` or 2. The literature outside this checkpoint remains separate.

**复验。** 使用固定的官方 Lean 4.19.0，执行 `python verify_current.py`；不依赖第三方 Lean 包，也不必信任预编译对象。内存较小时请把 `A5_JOBS` 设为 1 或 2。未在此声明的论文内容不算已经完成。

---

# A5: Actual rank recurrence and degree tiers / 实际图秩递推与度档计数

The ordinary graph rank recurrence G(t,r;c) counts the actual, duplicate-free class of labelled graphs at rank r, including isolates. Its low-rank sum is L. On the regular range, including the two lower bins at odd equality, actual degree-bin cardinalities are J−S₀ and L−H+S₀. Here J and S₀ are the actual bridge and slot family cardinalities; the paper’s separate scalar bridge-block and leaf formulae for these two numbers are not being assumed as verified.

普通图秩递推 G(t,r;c) 与包括孤点在内的真实标号图数量对应，且无重无漏；低秩总和为 L。常规范围（含奇数等号的两个较低档）的真实度档数量为 J−S₀ 和 L−H+S₀；这里 J、S₀ 指桥族与插槽族的实际基数，没有把论文独立给出的标量桥块、叶子递推当作已证明。

All previous archived results remain available below. The exceptional diagonal coefficients are not claimed in this release.

七点例外的数值系数不在本版本声明范围中。

---

# A5: Prescription ranks and top bins / 预设图的秩与最高常规档

**§5.1 progress.** `rankFeasibility` gives feasibility with the actual graph rank N minus the number of walk-connected components, isolates included. The connected-simple-graph numbers cⱼ and no-isolate graph numbers Qⱼ satisfy the stated scalar recurrences and are lengths of exhaustive duplicate-free lists of ordinary graphs. `prescriptionTopBin` and `equalityTopFamily` prove the regular highest-degree counts H and the odd equality adjustment H minus 1 minus binom(N,2). `finiteTopBins` checks 22,37,56,67,526,947 for six concrete largest regular bins. These are bins, not the complete six rows. Bridge-block counting, lower-tier counting, and the full appendix remain separate.

**§5.1 已覆盖部分。** 可行性现在直接用实际图的秩（顶点数减连通分量数，计孤立点）表达。连通简单图数 cⱼ、无孤立点简单图数 Qⱼ 的递推都已对应到真实无重无漏的图列表；常规最高档 H 及奇数等号扣除空图与单边的修正也已证明。六个具体最高档计数 22、37、56、67、526、947 都已内核验算；不是说六行的其余档也算完。桥块与较低档计数及附录仍单列。

**New theorem.** `A5.Components.regularPolynomial` identifies the sum over the single canonical list of all true safe labelled red-blue-wild templates (ordered colours, no duplicates) with the full T-plus-S formula of §5.2, for every finite critical host and every n ≥ 2k, k ≥ 3 other than (n,k)=(6,3). This includes proper inclusion and exclusion of each sector and the odd equality where both contribute. The polynomial is tested at all natural w, not interpolated samples.

**新增定理。** 除 (6,6) 外，所有临界阶有限宿主上的真实安全标号模板，加权总和都已等于 §5.2 完整的 T+S 公式。包括两个扇区同时出现的奇数等号情形，也包括只能取一种的范围。左边是固定、无重、穷尽的实际图列表，不是两个编码数量直接相加；对所有自然数权值成立。

**Structural statement.** `A5.allTemplateShapes` proves both directions of the structural theorem for n ≥ 7. The T code list is now transported bijectively to actual graphs with their actual number of wild edges. The exceptional seven-vertex graph-to-machine theorem is also included below; its coefficients are not claimed in this release.

**结构部分。** 从 n ≥ 7 起，分型与安全性双向等价；T 类编码也已双射到带真实野边权的实际图。下文包含例外七点图判定表的严格归约，但此版本仍不把其五个数值系数声称为已证。

**Not a coefficient claim.** This checkpoint proves the exact reduction of the true labelled exceptional graph polynomial to a concrete finite recurrence. Its full numerical coefficient evaluation is not part of this checkpoint.

**不把数值当作已证。** 这个版本已把真实七点带标号例外图多项式无条件化为一个完全确定的有限递推；本检查点不宣称各个系数的数值已经内核验过。

**What is checked.** All 420 ordinary six-cycle representatives are verified to cover every injective ordered six-cycle. For all 2²¹ ordinary colourings, a checked binary decision table accepts exactly the graphs with neither a red nor a blue six-cycle. A ternary graph is safe exactly when its two extreme ordinary resolutions are safe. `exactReduction` counts actual graph templates, not just machine words: no repetition, exhaustive, and weight w to the true number of wild edges.

**证明内容。** 420 个代表环覆盖所有六个互异顶点的有序环；对全部 2²¹ 个普通染色，判定表恰好识别红蓝均无六圈的图。三色图安全当且仅当它的两个极端纯色化都安全。最终归约的左边是真实模板列表，无重无漏，以真实野边数作 w 的指数。

**Reproduction.** Use the pinned official Lean 4.19.0 compiler and `python verify_current.py`. No external Lean packages or generated-object trust are necessary. On a memory-constrained machine, set `A5_JOBS=1` or 2. The literature outside this checkpoint remains separate.

**复验。** 使用固定的官方 Lean 4.19.0，执行 `python verify_current.py`；不依赖第三方 Lean 包，也不必信任预编译对象。内存较小时请把 `A5_JOBS` 设为 1 或 2。未在此声明的论文内容不算已经完成。

---

# A5: the S-sector polynomial / A5 的 S 类计数多项式

**New result.** `A5.Components.sSectorPolynomial` proves the paper's entire weighted S-sector expression in §5.2, excluding exactly the exceptional diagonal (6,6). It produces an actual exhaustive list of labelled full ternary graphs on the finite host, without repetitions. The membership equivalence is to the project's original graph-theoretic `Large` structure (with a colour exchange allowed only on the diagonal). Weights are w raised to the actual number of wild edges in each full graph. The result holds for all natural weights w, k≥3, n≥2k, and a host with (n−1)+(k−1) vertices, not just tabulated parameter pairs.

**新增结论。** §5.2 中整个 S 类带权公式已经核验，唯一明确排除的对角参数是 (6,6)。主声明输出无重无漏的实际带标号完整三色图列表；成员资格等价于原工程的图论结构 `Large`（仅对角线允许交换颜色）。每项用真实 wild 边数作为 w 的指数，不是只验证递推之间的代数关系。适用于所有自然数 w、k≥3、n≥2k 及具有 (n−1)+(k−1) 个顶点的宿主。

**What the proof counts.** `scalarCorrect` and `decorScalarCorrect` identify the two binomial recurrences C′ and T with true weighted rooted-component counts. The full-graph assembly proves the internal, external and crossing wild-edge costs add. Type II adds exactly the case of two distinct internal blue edges, one incident to the unique inaccessible core vertex and one avoiding it. The proof multiplies by the binomial number of canonical small subsets and, only on the diagonal, by two distinct colour orientations. The balanced T-sector result in `A5.TCount.globalTWeight` is also included. The exceptional (6,6) polynomial, broader §5.1 graph-counting and asymptotics, all matching-equality template multiplicities, and the remaining Appendix B general families are not asserted complete.

**证明数的是什么。** C′、T 两条二项式递推均对应红分量的真实带权计数；重组为完整图后，内部、外部及交叉部分实际 wild 边数相加。II 类仅额外计入核心恰有两条蓝边，且一条关联唯一不可达核心点、另一条避开它的情形。规范小部保证分区数等于相应二项式系数；对角线上的两种颜色朝向互不重复。既有平衡 T 类权重公式也在此包中。尚不宣称 (6,6) 例外多项式、§5.1 的其他真实图枚举/渐近、匹配取等的全部重数或附录 B 剩余一般族已完成。

**Also verified.** The full general pointwise main theorem, ordinary order and star threshold, sharp matching-constrained extremum, and three complete actual Table 1 rows ((7,6), (9,8), (11,8)) plus the highest bin for (9,6). Historical conditional declarations remain as intermediate derivations. Only official Lean 4.19.0 and Python 3 are required; run `python verify_current.py` after unzipping. All new source modules are original and the existing base Lean files are unchanged.

**另外已证。** 无条件一般逐图主定理、普通临界阶与星阈值、带匹配约束的精确极值、表 1 的三条真实整行及 (9,6) 的最高档。历史条件声明作为推导记录保留。解压后用官方 Lean 4.19.0 与 Python 3 执行上述复验入口，新增源码均为本工程自写，无第三方证明代码依赖。本包包含下面主定理工程的全部原始源码；下文未覆盖 S 类完整公式的历史范围说明已被本页顶部进展取代。

---

# A5 Lean: the general pointwise theorem / A5 Lean：无条件逐图主定理

**What is proved.** For every finite critical host, every prescribed simple wild graph F, every k≥3 and n≥2k, Lean proves the paper's feasibility characterization and all three sharp star-extension tiers, including both odd exceptional ranges. `A5.HFS.mainUnconditional` has **no external graph-theoretic premise**. The ordinary critical order, the empty-prescription threshold, and the sharp matching-constrained maximum number of wild edges follow as `A5.ordinaryOrderUnconditional`, `A5.ordinaryStarUnconditional`, and `A5.Fib.matchingUnconditional`. In the sources, `Maximum … d` means the maximum safe degree; the star-critical forcing threshold is d+1.

**已经证明。** 对所有有限临界宿主、每个预指定简单 wild 图 F 与所有 k≥3、n≥2k，Lean 已无条件推出论文的可行性判据与三档精确最大安全延伸度，含两个奇数例外区间。主声明不再要求任何外部图论前提。另可无条件推出普通临界阶数、空预指定时的星临界阈值，以及带匹配限制时的 wild 边数上界和达到例。注意最大安全度 d 与强迫阈值 d+1 不同。

**Why the last external input is gone.** The project now gives an independent Lean proof of the necessary dense-graph penultimate-cycle theorem. Its large-order part follows the framework of [Häggkvist, Faudree & Schelp (1981)](https://digitalcommons.memphis.edu/speccoll-faudreerj/90/), pp. 39–46. For low exterior degree sum, a 256-pattern potential certificate handles both parities simultaneously; for even order and middle exterior degree sum, a 24-state invariant forces alternating neighbourhood parity, and explicit cycle splices exclude all within-side edges. Both finite certificates are proved with the kernel's ordinary `decide`; neither substitutes a size-limited graph search for a universally quantified claim. The archive contains original Lean derivations, not the scanned paper.

**最后的外部前提如何消掉。** 稠密图存在倒数第二长圈的结果已用 Lean 独立证明。两种低度数和情形共用 256 个局部位型的势函数；偶数阶中间情形用 24 状态不变量证明邻域奇偶对齐，再用显式的圈改接排除同侧边。两个有限证书都由 Lean 内核普通 `decide` 验证，并不限制图的阶数。

**What is separate.** Partial results on enumeration include the full balanced-sector weighted polynomial, free template and crossing factors, and three small Appendix B rows. The complete §5.1 counting bijections/asymptotics, the complete §5.2 S-sector recurrence, the (6,6) exceptional polynomial, full orbit/enumeration correspondence, all matching-equality template multiplicities, and the other Appendix B general families are **not claimed** by this archive. This is formal verification of the main theorem, not the entire paper and not a claim of novelty. Historical conditional declarations remain to document the derivation.

**不同范围。** 整个 T 类权多项式、自由模板与跨边基本因子、附录 B 的三组小参数已核验。此包不宣称 §5.1 的全套计数对应与渐近、§5.2 的完整 S 类递推、(6,6) 例外多项式、轨道计数完整性、匹配等号的全部模板重数或附录 B 其余一般族均已核验。主定理形式化不等于全篇形式化或独创性认证；历史条件声明予以保留。

**Verification.** Unzip, enter `A5-Lean`, put official Lean 4.19.0 and Python 3 on PATH, and run `python verify_current.py`. It verifies hashes, builds from source in an empty directory, makes warnings fatal, rejects nonstandard imports and placeholders, and audits dependencies on a strict whitelist: propext, Classical.choice and Quot.sound. The only external software needed is Lean's official distribution and Python, not Mathlib or a solver. The build defaults to 3 concurrent modules; `A5_JOBS=1` uses less memory.

**复验。** 解压进入 A5-Lean，使用官方 Lean 4.19.0 与 Python 3 执行上述命令。它检查文件摘要，在空目录编译，把警告作为错误，拒绝占位与非标准导入，主要声明只准许 Lean 的三个标准基础公理。编译无需 Mathlib 或任何外部求解器。默认最多并发三个模块。

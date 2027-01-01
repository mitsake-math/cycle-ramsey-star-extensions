# A5 manuscript: current verification scope / A5 稿件当前核验范围

This document supersedes the historical status reports included for provenance. The following claims have actual Lean theorems and were checked with official Lean 4.19.0 / Std without third-party libraries. Statements use ordinary mathematical hypotheses (simple graphs, finite hosts, vertex counts and parameter ranges), not unproved literature implications.
本文取代旧版进度说明。以下项目都有对应的 Lean 命题，使用官方 Lean 4.19.0 及其标准库，无第三方 Lean 依赖。命题保留正常的数学假设（简单图、有限宿主和参数范围），不再以未经证明的文献结论或计算日志为输入。

| Manuscript / 稿件位置 | Verified content / 已验证内容 | Representative Lean endpoint / 代表入口 |
|---|---|---|
| §1 | Nested ordinary endpoint interpretation; all degrees up to the maximum / 两端普通染色等价；从零至最大值均可达 | `A5.nestedEndpointsIff`, `A5.degreesThroughMaximum` |
| §§1–3 & App. A | Feasibility and sharp degree for every n ≥ 2k ≥ 6; ordinary critical host order and star threshold; structural classification with exceptional diagonal / 全参数可行性与精确星度、普通临界阶与星阈值、包含例外对角情形的结构分类 | `A5.HFS.mainUnconditional`, `A5.ordinaryOrderUnconditional`, `A5.ordinaryStarUnconditional`, `A5.paperStructure`, `A5.exactSixStructure` (literal case III on seven vertices) |
| §4 | Minimal obstructions, matching-constrained sharp edge maximum, extremal matching templates / 极小障碍、限制匹配数的边数极值及构造、极值匹配模板 | `A5.Components.minimalPaper`, `A5.Fib.matchingUnconditional`, `A5.Equality.exactlyOne`, `A5.Equality.exactlyTwo` |
| §5.1 | General degree histogram for feasible labelled prescriptions, connected/bridgeless counts including the fast bridge-tree recurrence / 一般标号星度分布及连通、无桥计数，含稿件快速桥树递推 | `A5.Components.regularSpectrum`, `A5.SingleCount.balancedSpectrum`, `A5.BridgeTree.fastBCorrect`, `A5.BridgeTree.bridgeAlgorithmsAgree` (see grouping in audit modules) |
| §5.2 | Complete weighted template polynomial, exceptional (6,6) included / 全参数标号模板多项式，含 (6,6) 的全部系数 | `A5.Components.paperPolynomial`, `A5.Interval.Seven.sixSixWeighted` |
| §5.3 | Twelve Table 1 spectra, all eight prescription catalogues (127 orbits, 1,972,539 labelled graphs), and the two ordinary colouring catalogues (24/26 orbits); true orbit weights, separation and coverage / 表一十二行，八组预设图的 127 个轨道，及两组普通染色的 24/26 个轨道，均含实际轨道权重及完整性 | `A5.Components.allTwelveSpectra`; `A5.FiniteCheck.Hist8x8Complete` and siblings; `A5.FiniteCheck.ordinaryClassCounts` |
| App. B | Odd short cycles including triangles; (3,3),(4,4),(5,4); quadrilaterals for all n≥6; ordinary critical order and star thresholds in the stated ranges / 含三角形的奇短圈族、小阶配对、任意 n≥6 的短四圈族 | A5AppendixOddAudit.lean, A5QuadrilateralAudit.lean and small-pair modules |

The package also contains the original finite enumeration program and comparison records for reruns of all 22 archived C# parameter sets. Agreement of logs is supplemental computational evidence. The mathematical endpoints above do not trust C# or Python. This is not a proof of C#/Python runtime semantics, historical attribution, priority, or the accuracy of every sentence or diagram in the manuscript. Formalization verifies its precisely stated Lean counterparts, not the quality of the exposition or peer review.
同时保留原始枚举程序及重跑历史 C# 全部 22 组的逐行对照记录，作为补充性复算。上述数学定理不依赖 C# 或 Python 的输出。未声称形式验证 C#/Python 语言运行时语义、文献归属、优先权，或论文每一句措辞和每张图。Lean 结论按其精确定义理解，不等于外部同行评审。

Historical audit logs and chapter-specific status documents lower in the README record earlier milestones; where they say a later-completed fact remains open, this table and the actual Lean theorem statements take precedence. Run `python verify_current.py` with the pinned Lean toolchain to do a clean source-only build (no project .olean objects are distributed). An exhaustive kernel build can take hours; A5_JOBS=2 keeps memory use moderate.
旧 README 的下层条目和历史审计文件是阶段快照；如写有“待完成”但后续已经证明，以本表和实际 Lean 命题为准。请用指定编译器运行 `python verify_current.py` 从纯源码复建，不分发项目预编译 .olean。完全重建可能耗时数小时；可取 A5_JOBS=2 控制内存。


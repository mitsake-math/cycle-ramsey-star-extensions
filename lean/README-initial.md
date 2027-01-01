# A5 · Lean 4.19.0

本包接续 Hexagon 稿附录中的 Lean 工程。入口为 `A5.mainConditional`。**给定所列的结构与普通染色输入，定理 1 的可行性和全部度数分支都已证明。** 这仍是条件定理。仅凭公理检查无法看出尚未证明的数学前提，请同时检查 `A5.Inputs` 和主定理的类型。

## 复验

解压后从本目录运行。只需 Lean 标准库，无需 Mathlib、Lake 或预编译的项目文件。

```sh
lean -DwarningAsError=true A5.lean
```

也可运行 `python verify.py`（Python 3.9 以上）。脚本重新调用 Lean，再与 `lean.log` 逐项对照 105 条公理报告。日志末尾展开了关键定义和主定理类型。源文件使用 UTF-8，Windows 下可在 PowerShell 运行上述命令。

## 证明范围

令 s = 2k，n ≥ 2k ≥ 6。宿主顶点数是显式假设 `H.all.length = CriticalSize n k`，沿用论文引用的 Ramsey 数值公式。未证明这个数是 Ramsey 数减一。图为对称无环关系，顶点表不重复且覆盖全体顶点。

| 条件 | 输入 | 仍需证明的内容 |
|---|---|---|
| n ≥ 7 | `PartitionTheorem` | 每个安全旧模板在允许的参数范围内有 T 型或 I、II 型分区，包括对角线换色。仅需结构定理的必要方向。 |
| n = 6 且野边至少两条 | `SixPartition` | 安全模板有 I、II 或 III 型分区，可换色。III 型使用只含所需性质的 `Triple`。 |
| n = 6 且野边至多一条 | `OrdinarySix` | 在七个旧顶点的普通无野边情形，安全新星的度数至多为 5。对应论文引用的外部上界。 |

这三行按条件调用。没有把它们声明成 Lean 公理。尤其是，输入中没有一般的星度数公式、A/B 判据、Hamilton 连通性或 `PairInput`。最后一行是唯一仍需提供的星度数上界。由野边模板化为普通二染色的一步见 `resolveWild`。

## 读代码的顺序

| 内容 | 主要声明 |
|---|---|
| 结构输入及参数范围 | `Inputs`, `PartitionTheorem`, `TypeI`, `TypeII`, `Triple`, `TShape` |
| 分量、桥、秩与有限游走 | `labels`, `connectedIff`, `wideIff`, `bridgeIff` |
| 路径转环、红图缺边、交替填隙 | `closeChain`, `closeStar`, `densePath`, `shorter`, `weave` |
| 从分区推出禁对 | `tPairs`, `sPairs`, `crossForbidden` |
| 取等与多根排除 | `seats`, `upperSupport`, `uniqueRoot`, `middleNecessary` |
| 秩为 k 时的分量判据 | `TestA`, `TestB`, `testsIff` |
| 特例、总定理 | `sixBound`, `prescribedStar`, `mainConditional` |

`Wide F t` 表示分量数至少为 t，计入孤立点。在秩公式适用的宿主阶数下，`Wide F (n-1)` 等价于秩至多 k−1。`SmallSupport F (n-1)` 表示至少 n−1 个孤立点。`TestA` 删除一条桥后所有边落在一个连通的 k 点集内。`TestB` 删除两条不同外部边后所有边落在一个连通的 k−1 点集内。两条边可共享端点。形式化用 `z ≠ d ∧ z ≠ e` 选择第一条边的方向。

`Tiers` 依次给出 k+2、k+1、k+1、k 四档最大安全度数。`Maximum` 包含实际可达的构造和对任意安全扩展的上界。奇数 n = 3k 且野边至多一条的覆盖分支给出 2k。奇数 n < 3k 时，可行性等价于至多一条野边，可行时也为 2k。

## 下一步

优先处理结构定理的必要方向。可以先证从跨边红度限制到 I、II、III 的归约，再接附录 A 的分区与换环论证。普通六圈上界可以独立完成。结构定理的充分方向、命题 5、两类计数的组合推导、轨道搜索和附录 B 也没有完整形式化。原文件的 12 行递推计算与最小障碍判据已保留。递推求值并不证明递推的组合解释。

## Suggested manuscript scope statement

The ancillary Lean file uses Lean 4.19.0 and its standard library. It proves a conditional version of Theorem 1 for all stated parameter ranges, including the path constructions, the equality analysis, and the equivalence of the two component tests with the intermediate-degree certificate at rank k. The critical host order is supplied by the cycle Ramsey formula. For n at least seven the proof assumes the necessary direction of the template classification. At (6,6) it uses the corresponding structural restrictions for two or more wild edges and the ordinary star upper bound for at most one wild edge. These inputs are explicit hypotheses of the development. The file also verifies the minimal obstruction criterion and evaluates the Section 5.1 recurrences for the twelve tabulated cases. The classification itself, the combinatorial derivations of the enumerations, and the orbit search remain outside this verification.

The package is a standalone replacement candidate for the ancillary Lean source. The manuscript and existing submission archive have not been changed.

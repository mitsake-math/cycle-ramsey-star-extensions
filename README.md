# Star extensions of cycle Ramsey colourings with prescribed wild edges (A5)

This repository archives the paper and computational/formal reproduction files for A5, an AI-assisted Vibe Mathing investigation of cycle Ramsey colourings with prescribed, possibly intersecting wild edges. The two endpoint colourings must permit a common star extension. The current English manuscript is the public preprint [Hexagon 2612.12140v1](https://hexagonmath.org/2612.12140v1) (30 December 2026, 13 pages), contributed by m1tsake. It has not undergone conventional peer review. No priority claim is made.

本仓库归档 AI 辅助 Vibe Mathing 项目 A5 的论文、计算复现与形式化证明材料，研究带指定（可相交）万能边的环 Ramsey 染色中，两种端点染色允许共同星扩张的问题。当前英文论文是已公开的预印本 [Hexagon 2612.12140v1](https://hexagonmath.org/2612.12140v1)（2026 年 12 月 30 日，13 页），贡献者为 m1tsake；尚未经传统同行评审，不作首创性声明。

## Paper and formalization / 论文及形式化

| Material / 材料 | Current version / 当前版本 |
| --- | --- |
| English paper / 英文论文 | [PDF](paper/A5-EN.pdf) · [TeX](paper/A5-EN.tex), exact published v1 / 与公开 v1 一致 |
| Chinese translation / 中文译稿 | [PDF](paper/A5-ZH.pdf) · [TeX](paper/A5-ZH.tex), updated from the reviewed English v1 / 据审定英文 v1 更新，供阅读 |
| Lean project / Lean 源码 | [lean/](lean/) · [theorem cross-reference / 定理论文对照](lean/manuscript-scope.md) |
| Build evidence / 冷构建证据 | [receipt / 凭证](evidence/lean-build/README.txt) · [log / 日志](evidence/lean-build/clean-build.log) · [axiom audit / 公理审计](evidence/lean-build/required-axiom-audits.txt) |
| Historical reviews / 历史审查 | [review materials / 审查材料](evidence/review/) |

The complete source-only project has **1,919 Lean 4.19.0 modules and 631 required axiom checks**. The preserved independent cold-build receipt verifies 2,020 source-package files, all modules and theorem audits using only the official standard library. Standard axioms allowed: `propext`, `Classical.choice`, `Quot.sound`. This is a verification of the formal statements, not certification of informal prose, bibliographic attribution, search software, or novelty. The current theorem map takes precedence over historical checkpoint READMEs.

完整纯源码项目包含 **1,919 个 Lean 4.19.0 模块和 631 项必查公理审计**。所附独立冷构建凭证记录了 2,020 个源码包文件哈希、全部模块及公理审计通过，仅使用官方标准库，允许基础公理 `propext`、`Classical.choice`、`Quot.sound`。这一核验针对形式化陈述，不等于自然语言证明、文献归属、搜索程序或新颖性认证。以当前定理对照表为准，旧阶段 README 仅为历史记录。

Install official Lean 4.19.0 and Python 3.10+; from the repository:

安装官方 Lean 4.19.0 与 Python 3.10 或更新版后，从仓库根目录：

```sh
cd lean
sha256sum -c SHA256SUMS
python -X utf8 verify_current.py
```

The source project here is the expanded, byte-identical original A5-Lean-paper-theorems source archive (SHA-256 `8aeb7cc301c38b507bc34e178c57c77b9d3fe9f9d983cc60a42d59ee593af655`). Hexagon publicly distributes the same 1,951 build inputs in its ancillary JSON Lines files; there is no need to duplicate those compressed encodings here. The original archived build receipt is unmodified. A full rebuild may take hours.

本仓库展开的是原始 A5-Lean-paper-theorems 源码包，逐文件保持原字节（原 ZIP SHA-256 如上）。Hexagon 的 JSON Lines 附件公开了同一组 1,951 个构建输入，无需在仓库重复另存这些编码。原始冷构建凭证保持不变，完整复建可能耗时数小时。

## Reproduction / 复现

The final manuscript companion computation is `audit.js` (Node.js 18+, no dependencies). It evaluates 12 parameter rows using component recurrences and independently enumerates 8 of those cases (at most 12 old vertices). Compare the output with `audit.log`. The special diagonal (6,6) polynomial is an enumeration-based regression reference, not an independent analytic formula.

最新版论文配套计算为 `audit.js`（Node.js 18+，无依赖）。对 12 组参数做分量递推，其中 8 组另做独立枚举（旧图至多 12 个顶点），输出与 `audit.log` 比较。特殊对角 (6,6) 的多项式是枚举所得的回归基准，而非独立解析公式。

```sh
node audit.js
```

The final-review package includes 22 original C# enumeration logs, `Audit.cs`, `run.ps1`, and the independent Python post-search check. Run Python 3.10+ without `-O`. The recorded check reports 355 prescribed-graph types (counted with multiplicity across parameter cases) and 46,263 cover orbits.

终审复现文件含 22 组 C# 原始枚举记录、`Audit.cs`、`run.ps1` 和独立的 Python 后验检查。使用 Python 3.10+，不要加 `-O`。历史核验共计 355 个指定图类型（按参数组分别计数）及 46,263 个覆盖轨道。

```sh
python check.py
```

The original C# search can be regenerated using PowerShell 7.4+ and .NET 8+. This overwrites the `run-n-s.txt` outputs; the (10,10) and (12,8) examples may take substantially longer. The code is bounded to the supplied sizes.

完整 C# 穷举可使用 PowerShell 7.4+ 和 .NET 8+ 重新生成，会覆盖 `run-n-s.txt`；(10,10) 和 (12,8) 用例计算量较大。程序的数值范围仅针对所附规模核验。

```sh
pwsh -NoProfile -File ./run.ps1
python check.py
```

Earlier independent JavaScript and Python checks are retained for reproducibility: `expansion.js` and `page-log.txt` are the original version; `audit-fixed.js` and `fixed-log.txt` correct the special C6 diagonal recurrence and use exact BigInt arithmetic. `compare.py` checks the historical `results.txt` against component counts, and `six.py` independently enumerates small connected graphs. Compare with `compare.txt` and `six.txt`. These checks overlap and should not be added as disjoint totals.

保留早期独立 JS/Python 检查供复现：`expansion.js` 与 `page-log.txt` 为原版本；`audit-fixed.js` 与 `fixed-log.txt` 修正六环对角特例并使用 BigInt 精确计算。`compare.py` 基于分量计数复核历史 `results.txt`，`six.py` 独立枚举小阶连通图；与 `compare.txt`、`six.txt` 对照。各组核验存在重叠，不能加总为互不相交的证书数量。

```sh
node expansion.js
node audit-fixed.js
python compare.py
python six.py
sha256sum -c SHA256SUMS.txt
```

The exact recurrence checker published with Hexagon v1 is preserved as `check-hexagon-v1.py` (the earlier C# post-search checker remains `check.py`). Its expected output is `recurrence-hexagon-v1.log`. The adjacent root `audit.log` is already byte-identical to the public version.

Hexagon v1 随附的精确递推核验脚本保留为 `check-hexagon-v1.py`（原 C# 搜索后验脚本仍为 `check.py`），期望输出见 `recurrence-hexagon-v1.log`。根目录原有 `audit.log` 与公开版本逐字节相同。

```sh
python check-hexagon-v1.py
```

## Prior work and attribution / 前人工作与署名

The bibliography is provided in `A5-sources.bib`. Ordinary star-critical cycle Ramsey numbers, known critical-colouring classifications, and wild maximum-matching Ramsey results precede this investigation. See Dzido (2023, Theorem 17), Sun–Zhang (2026), Shao–Jiang (2026, Appendix A), and Gallego Chacón (v2.0.2), among others; the known ordinary cases serve as regression tests rather than novelty claims.

文献索引见 `A5-sources.bib`。普通环的星临界 Ramsey 数、已知临界染色分类以及万能最大匹配 Ramsey 结果均已有前人工作。参见 Dzido（2023，定理 17）、Sun–Zhang（2026）、Shao–Jiang（2026，附录 A）及 Gallego Chacón（v2.0.2）等；已知普通情形仅作为回归测试，不作新颖性声明。

Research archive maintained by m1tsake (Vibe Mathing). OpenAI ChatGPT/Codex was extensively involved in mathematical arguments, literature search, writing, reviewing, computations and formalization. The human contributor understands parts of the work; no claim is made of independent human verification of the whole paper.

由 m1tsake（Vibe Mathing）维护；OpenAI ChatGPT/Codex 深度参与论证、文献检索、撰稿、审查、计算与形式化。人类贡献者理解部分内容，不声称独立核验全文。

## License / 许可

Original computational code retains [MIT + NO CLAUDE (MITNC-1.0)](LICENSE-MITNC-1.0.txt). The manuscript, its translation, the original Lean formal statements/proofs released with Hexagon v1, documentation and verification records are available under [CC BY 4.0](LICENSE-CC-BY-4.0.txt). Existing third-party works and the explicitly licensed historical reproduction code retain their respective terms.

原始计算代码继续使用 [MIT + NO CLAUDE (MITNC-1.0)](LICENSE-MITNC-1.0.txt)；论文、中文译稿、与 Hexagon v1 同步发布的原创 Lean 陈述与证明、文档和核验记录采用 [CC BY 4.0](LICENSE-CC-BY-4.0.txt)。第三方作品和已有明确许可的历史复现代码保留各自条款。

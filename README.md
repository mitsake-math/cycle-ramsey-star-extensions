# Star extensions of cycle Ramsey colourings with prescribed wild edges (A5)

This repository archives the computational reproduction files for an AI-assisted Vibe Mathing investigation of cycle Ramsey colourings with prescribed, possibly intersecting wild edges. The two endpoint colourings must permit a common star extension. The archive contains code, enumeration records and cross-checks, not the manuscript. The candidate mathematical results have not been formally verified or peer reviewed; numerical checks do not establish a general theorem or priority.

本仓库归档 AI 辅助 Vibe Mathing 项目 A5 的计算复现文件，研究带指定（可相交）万能边的环 Ramsey 染色中，两种端点染色允许共同星扩张的问题。仅提供程序、枚举记录和交叉核验，不发布论文。候选数学结论未经形式化验证或同行评审；有限计算不能代替一般证明，也不构成首创性声明。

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

## Prior work and attribution / 前人工作与署名

The bibliography is provided in `A5-sources.bib`. Ordinary star-critical cycle Ramsey numbers, known critical-colouring classifications, and wild maximum-matching Ramsey results precede this investigation. See Dzido (2023, Theorem 17), Sun–Zhang (2026), Shao–Jiang (2026, Appendix A), and Gallego Chacón (v2.0.2), among others; the known ordinary cases serve as regression tests rather than novelty claims.

文献索引见 `A5-sources.bib`。普通环的星临界 Ramsey 数、已知临界染色分类以及万能最大匹配 Ramsey 结果均已有前人工作。参见 Dzido（2023，定理 17）、Sun–Zhang（2026）、Shao–Jiang（2026，附录 A）及 Gallego Chacón（v2.0.2）等；已知普通情形仅作为回归测试，不作新颖性声明。

Research archive maintained by m1tsake (Vibe Mathing), with substantial OpenAI ChatGPT/Codex assistance in mathematical analysis and computational checks, including GPT-6.3 Astra.

由 m1tsake（Vibe Mathing）维护；数学分析与计算核验使用了 OpenAI ChatGPT/Codex（包括 GPT-6.3 Astra）的重要辅助。

## License / 许可

Code: [MIT + NO CLAUDE (MITNC-1.0)](LICENSE-MITNC-1.0.txt). Documentation and verification records: [CC BY 4.0](LICENSE-CC-BY-4.0.txt). Third-party works retain their respective terms.

代码：[MIT + NO CLAUDE (MITNC-1.0)](LICENSE-MITNC-1.0.txt)；文档和核验记录：[CC BY 4.0](LICENSE-CC-BY-4.0.txt)。第三方作品保留各自许可。

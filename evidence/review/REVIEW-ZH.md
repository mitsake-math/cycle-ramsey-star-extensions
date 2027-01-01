# A5 投稿前审稿记录

2026-12-30　|　Star extensions of cycle Ramsey colourings with prescribed wild edges

**结论为小修后可进入投稿确认。** 本轮未发现推翻主定理、结构定理或表 1 的问题。尚未在 Hexagon 创建草稿或提交。平台执行筛查，接收不代表同行评审或数学认证。

## 数学与叙述

| 位置 | 审查结论及处理 |
| --- | --- |
| 摘要、定理 1 | 原摘要对奇数边界交代不充分。现区分奇数 n < 3k 的可行性与奇数 n ≤ 3k 时至多一条预设边的特殊最大度 2k。其余可行情况只取 k、k+1、k+2。没有改动定理。 |
| §1–3 | 检查准确交集、两端普通染色、分割方向、六环 III 型、桥删除及两根构造。补出多根情形中排除不可达点后为何只能在大部连两点。核对 (8,8) 三个例子的最大度 4、5、6。 |
| §4 | 明确满匹配外任一新增边连接不同分量，补出五点连通图有桥必有叶的两种切分。核对了匹配约束的极值公式及适用区域。 |
| §5 | 逐个字段比对排版源码与递推输出。八组中 127 类指预设图，各参数对分开计数，合计 1,972,539 个带标号实例。24、26 指固定颜色角色下两组普通染色，标号总数分别为 113,472 和 247,446。 |
| 附录 A、B | 核对环换边、Hall 条件、长圈和奇数短圈分类。补出周长引理阶数、路径长度范围、异侧两条边如何成圈，以及三角形特殊情形。 |
| 第 13 页 | 删除早期单文件 Lean 的过时说明，列出当前入口、两个主定理名、复建范围与操作。保留 AI 深度参与、人类理解部分内容且未声称独立核完全文。 |

## 核验证据

- 由本轮运行的 Python 递推与表 1 的 12 行全一致。Node.js 24.22.3 重新枚举前八组，完整标准输出与 audit.log 逐字节一致。六环对角多项式在 Python 中写成常数，独立证据来自枚举和 Lean，不能把该常数自检视作另一份推导。
- 本轮核对原始 Lean ZIP 的 SHA-256 与回执绑定值，并核验源码清单 2,020 项、回执清单 4 项。干净构建日志中 1,919 个模块连续且各出现一次，与实际模块表一致。要求检查的 631 个名字与验收脚本一致。源码的显式外部依赖仅有 Std，未发现验收程序禁止的占位、原生判定或自定义公理标记。两份目录核对脚本均在原版和还原版通过。
- **完整 Lean 编译依据 Lean 组此次交付的 Linux 干净复建回执。** 本机未安装对应 Lean，审稿组没有另跑一遍内核构建。回执记录允许的基础公理为 propext、Classical.choice 和 Quot.sound。形式化证明针对精确定义，不能据此宣布自然语言逐句无误、优先权成立或所有程序语义已验证。旧 C# 的 22 组复跑记录留在原始归档，本轮未重新运行该 SDK。
- 核心入口包括 A5.HFS.mainUnconditional、A5.paperStructure、A5.exactSixStructure、A5.Components.minimalPaper、A5.Fib.matchingUnconditional、A5.Components.paperPolynomial、A5.Components.allTwelveSpectra、A5.FiniteCheck.ordinaryClassCounts。完整对应表见源码包内 manuscript-scope.md。

## 投稿与文献

依据 [Hexagon 平台说明](https://hexagonmath.org/about) 和 [接口字段说明](https://hexagonmath.org/api/v1/openapi.json) 核对。主文件为 pdfLaTeX，只有 main.tex 在附件目录外，附录、图和文献都在同一源文件内。使用 TeX Live 2026 的 pdfTeX 和本机 TeX Live 2019 宏包，关闭 shell escape，从解压件连续编译三遍。最终 13 页，无未定义引用、未定义文献、缺字或越界框警告。平台编译环境可能造成分页变化。

投稿包内共 27 个文件。源清单的接口模型给出 102 个条目上限，故将其余 1,918 个 Lean 模块按文件名与原文放入可读 JSONL，在 anc/ 直接保留 A5Manuscript.lean 和工具链。无需联网即可恢复全部 1,951 个构建输入。未夹带二级 ZIP、预编译对象、个人路径、原始对话或内部审稿笔记。ZIP 约 6.93 MiB，连解压内容约 54.4 MiB，最大单文件低于 4 MiB。未做服务器端上传测试。

18 个文献键均有引用。重点核对 [Dzido 推论 16 与定理 17](https://annals-csis.org/Volume_37/drp/pdf/8192.pdf)、[Zhang 等的经典引理](https://ris.utwente.nl/ws/portalfiles/portal/6412631/DAMpaper-Ramsey2016.pdf)、[Shao 与 Jiang 的 24/26 类](https://arxiv.org/abs/2609.39508)、[紫边模型](https://arxiv.org/abs/2505.01034)、[最大匹配模型](https://arxiv.org/abs/2612.40025)、[四圈星临界结果](https://doi.org/10.1016/j.dam.2015.01.003)及 [Sun 与 Zhang 的范围](https://doi.org/10.7151/dmgt.2599)。本文主问题为固定任意 F 后的共同星扩张，保留既有最大匹配结果的归属。此次无法重开 [Gallego Chacón 的 Zenodo 记录](https://zenodo.org/records/25691504) 和部分 OEIS 页面，沿用前轮查重记录，未声称对全部文献逐页重核或取得首发优先权。

## 提交者仍需确认

ORCID 及真实贡献者、具体许可、权利、正确性、社区价值与引用声明由提交者确认。Some 的含义包括人类检查且理解了部分内容，实际情况应与选项一致。未替提交者勾选任何声明。

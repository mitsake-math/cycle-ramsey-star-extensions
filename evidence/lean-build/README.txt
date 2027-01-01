A5 — independent source-only build receipt / 完整纯源码复建凭证
================================================================
Status: PASS. / 结果：通过。
Exact source archive: A5-Lean-paper-theorems.zip
SHA-256: 8aeb7cc301c38b507bc34e178c57c77b9d3fe9f9d983cc60a42d59ee593af655
Final-log timestamp, UTC: 2026-12-30T05:35:05+00:00
Compiler: Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)
Command: A5_JOBS=2 python3 verify_current.py

The named ZIP was extracted into a new directory; the packaged entry point was left unmodified. It verified all 2,020 file digests and both historical catalogue transcriptions. Its temporary compilation directory contained no prior project objects. All 1,919 project modules compiled with warnings treated as errors, and all 631 required theorem-axiom checks passed. No third-party Lean packages were installed or imported. The permitted foundational axioms were propext, Classical.choice and Quot.sound; this does not mean each theorem uses all three.
对上述校验值确定的 ZIP 另行解压，运行未经修改的验收入口。程序先核对 2,020 个文件的哈希及两项历史目录输入转录，随后在不含任何预编译项目对象的临时目录从头重建；1,919 个源模块全部编译通过（警告也视为失败），631 个必查声明的公理审计通过。未引用第三方 Lean 包。仅接受三个基础公理 propext、Classical.choice、Quot.sound，并非每个定理都用到了这三个。

The direct project source contains 489,440 physical lines, including generated finite certificates, comments and blanks. Its only explicit external import root is Std. The official environment import header for Init + Std contains 528 distinct source modules (289 Init; 239 Std). The 528 files have 199,733 physical lines (113,231 Init; 86,502 Std), for a combined 2,447 files and 689,173 lines. This whole-file count is not the size of a minimal proof slice or of a recursively inlined proof term. Source code for the Lean executable, elaborator and tactic implementation is not automatically a proof-module import.
项目的 489,440 行包含自动生成的有限证书、注释和空行。外部显式导入入口只有 Std；按官方编译器所读的模块头对 Init + Std 递归去重，再按相应源码逐文件计行，共 528 个依赖文件、199,733 行（Init 289 个 113,231 行，Std 239 个 86,502 行）。与项目合计 2,447 个源文件、689,173 行，不是按证明项逐处内联展开后的大小，也不计整个 Lean 编译器源码。

clean-build.log: exact stdout of the successful unmodified entry point, with one OK record per module.
required-axiom-audits.txt: the 631 mandatory theorem names from the packaged verification manifest.
standard-imports.tsv: distinct imported standard modules, source line counts.
This is evidence of machine checking, not novelty, peer review, automatic verification of natural-language prose, or a proof of the historical C#/Python runtime semantics.
这是一份机器核验凭证，不是查新或同行评审意见，也不等于对所有自然语言措辞或历史 C#/Python 语言运行时做证明。

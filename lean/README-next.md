# A5 formalization checkpoint · 2026-12-30
**Entry point: `A5.mainFromRawPartitions` in `A5Audit.lean`.** The conclusions and parameter range of the original theorem are unchanged. This is not a fully formalized manuscript.
**入口：`A5Audit.lean` 中的 `A5.mainFromRawPartitions`。** 原定理全部结论及参数范围保持不变；整篇论文仍未完全形式化。

With Lean 4.19.0 and Python 3.9+ on PATH, run `python verify_next.py`. This uses a temporary directory, rebuilds all modules from source, treats warnings as errors, and checks the axiom reports. No network, external solver, Mathlib, or precompiled project object is required. RAM/time depend on the host; the 53 tiny certificate modules are built sequentially. `verify.py` continues to test only the original baseline.
把 Lean 4.19.0 与 Python 3.9+ 加入 PATH 后运行上述命令。全部源码在临时目录依次构建，警告视为错误，检查公理依赖；不需要联网、SAT 工具、Mathlib 或项目缓存。旧入口只验证原始基线。

- **OrdinarySix:** unconditionally proved for a listed seven-vertex host. Six star neighbours plus a seventh old vertex embed a copy of the complete eight-vertex graph minus a single edge. The latter always contains a monochromatic six-cycle. The finite contradiction was discovered using the CaDiCaL solver shipped with the standard Lean distribution; the shipped proof is first-order Lean proof terms for all required clauses and implications, checked by the normal kernel, not an oracle, native evaluator, or imported third-party proof. Changing any equation or invalid inference invalidates the associated Lean proof.
- **七点普通上界：** 六个星邻点加上第七个旧点，与新点组成 K₈ 减一边。任何红蓝覆盖必有单色六圈。求解器只在开发时寻找证书，交付版本独立使用普通 Lean 证明项验证。宿主为任意类型，不局限于枚举标签。
- **Structure from a raw partition:** once the correct bipartition and cross-degree bound are given, all necessary I/II/III restrictions used by the main theorem now follow from safety. Included: simple paths inside red components, shorter paths in a nearly complete part, greedy alternating blue cycles, a removable outside vertex, the inaccessible branch, and the exceptional three-vertex support and red-edge exclusion for (6,6).
- **从原始分区到结构：** 给定分区大小且每个外点至多一个跨部红邻点，安全性现能推出主定理所用 I/II/III 的必要限制，含六圈例外。代码没有假设这三个类型之一已经成立。
- **Outstanding:** `PartitionStart` for general sizes and `SixStart` at the diagonal still require the existence of a suitable partition (or the exceptional balanced alternative with its range). The critical host order remains supplied by the classical Ramsey formula. The full sufficiency/classification, enumeration derivations, matching extremals, and all remaining-cycle cases are not certified by this checkpoint. Standard classical axioms are allowed, no project axioms or placeholders.
- **未完成：** 一般及六圈的原始分区存在性；一般奇数平衡型的选择与适用范围仍属输入。临界宿主大小仍显式给定。尚未覆盖完整结构充分性、计数组合解释、匹配极值与其他圈对的全部证明。

The original `A5.lean`, `lean.log`, and `verify.py` are unmodified. See `README.md` for the historical baseline only. No paper or publication is included.
原始源码、日志及复验脚本未改。旧 README 仅记录前序基线；本包不含论文，也未自动发布。

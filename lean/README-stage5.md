# A5 · Lean checkpoint 5 / 第五阶段

**Latest entry: `A5.mainFromClassicalAndTouching` (`A5Touching.lean`).** It keeps the full original main claim and further reduces the single remaining diagonal hypothesis. As before, `A5.sixDiagonalComplete` is unconditional and the full general theorem is not.
**最新入口：`A5Touching.lean` 中的 `A5.mainFromClassicalAndTouching`。** 保留完整主结论，进一步缩小一般对角分支的前提。(6,6) 全结论不需额外数学输入；一般情形仍是条件定理。

**Run `python verify_current.py` after extracting the ZIP, with official Lean 4.19.0 on PATH.** All project objects are rebuilt from source. The package includes its file-hash manifest, strict import whitelist, warning and proof-hole checks, and actual axiom report. Dependencies: Lean standard library only, no external solver or unverified proof imports.
**复验：** 解压后使用 PATH 中的官方 Lean 4.19.0 与 Python 3，运行上面的唯一最新入口。本包只依赖 Lean 标准库；交付的是需由内核重编的源码，附哈希、导入白名单、警告及占位禁用检查和实际公理清单。

**Newly proved:** the borderline Hall equality on the real gap lists of the red cycle (`diagonalHallEquation`); the common maximum independent set in the absence of adjacent external neighbourhoods (`noNextBase`); the shifted blue cliques covering its complement with one possible missing edge (`blueCoreOneFault`); and the fixed-end spanning paths required for a colour exchange (`oneFaultJoin`, `noAdjacentTripleRaw`). The fixed-end proof inserts exterior vertices directly rather than assuming a Hamilton-connectedness criterion.
**新增证据：** 对实际圈上空隙证明了临界 Hall 等式；当外邻域之间在圈上不相邻时，证明分享同一个极大尺寸的独立集，补集由两个移位蓝团覆盖且至多缺一条边，并构造了可指定两端的生成路径，完成实际蓝分区。路径构造没有假设额外的 Hamilton 连通性定理。

**Outstanding:** (i) the equal-target case k≥4 where a vertex with a triple has a neighbour immediately before/after another exterior vertex's neighbour along the longest cycle. (ii) Four explicitly named classical inputs: Brandt weak pancyclicity, Erdős–Gallai circumference, the ordinary even/even cycle Ramsey upper bound, and Faudree–Lesniak–Schiermeyer graph/complement circumference. Other cycle pairs and supplementary enumerations are distinct from the main statement and not claimed complete. No paper or public posting is included.
**剩余：**（i）k≥4、目标相等，某最长圈外顶点具有至少三邻点，且它的某个邻点与另一个外顶点的邻点在圈上紧邻；（ii）四项具名经典定理仍是显式参数，不是已经引入的 Lean 定理或公理。单列的其他圈对和附录计算不在主定理完成声明中。未发布论文或公共仓库。

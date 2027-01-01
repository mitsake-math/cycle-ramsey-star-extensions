# A5 Lean: only the penultimate cycle remains / 仅余 N−1 圈存在性

The exact original star-extension conclusion is `A5.mainFromPenultimate`. Its one explicit mathematical parameter, `A5.DensePenultimateInput V`, asks only for an (N−1)-cycle in a nonbipartite Hamiltonian simple graph of order N≥4 with more than (N−1)²/4+1 edges. It does **not** ask for cycles of all lengths. We have not proved this remaining existence statement; it follows from the published Häggkvist–Faudree–Schelp theorem, but no literature statement is used as a formal proof.
原星扩张主定理的准确入口为 `A5.mainFromPenultimate`。唯一数学参数只要求：N≥4 点非二部哈密顿简单图如严格超过 (N−1)²/4+1 条边，存在一条 N−1 圈。不再将所有长度的泛圈性作为假设。最后这个存在性仍未无条件证明；文献定理推出它，但未用文献引述冒充形式证明。

`A5.brandtTriangle` proves the sharp triangle result without assuming any pre-existing cycle. In a triangle-free graph all neighbourhoods are independent and the ends of an edge have disjoint neighbourhoods. If both ends have degree at least N/2 the graph is bipartite. Otherwise deleting a low-degree vertex preserves the density threshold. If deletion makes the graph bipartite, the absent edges between the vertex's neighbours on opposite sides charge at least its degree minus one, contradicting the original edge count.
`A5.brandtTriangle` 无条件证明严格边数阈值下非二部图必有三角形。无三角形时，相邻端点有不相交的独立邻域；若两端度均至少 N/2，它们的邻域即成二部分割。低度点删除保持密度。若删点后二部，原点在两侧的邻点迫使缺失的跨边至少为被删点的度减一，与总边界冲突。

`A5.hfsFromPenultimate` establishes the rest of Hamiltonian pancyclicity from a penultimate cycle, descending to smaller orders. A heavy exterior point gives every length by two overlapping translates of its neighbour set on the rim. If it has low degree, removal preserves density. For a bipartite remainder we prove `A5.balancedPathsOfLength`: opposite-side endpoints in a balanced bipartite graph missing at most m−2 edges admit paths with 2r vertices for **every** 2≤r≤m. Closing these paths supplies even lengths, and reinserting the exterior point supplies odd lengths.
`A5.hfsFromPenultimate` 通过严格降阶，将 N−1 圈补全为全部长度：若圈外一点邻接过半，则其邻集与圈上任意平移有交；若为低度点，删点保持密度。若剩图为二部，两侧各 m 点且缺边不超过 m−2 时，任意指定异侧端点之间都有恰含 2r 个顶点的路径（所有 2≤r≤m）。闭合路径给出偶圈，绕回圈外点给出奇圈。

Run `python verify_current.py` after extracting A5-Lean, with official Lean 4.19.0 on PATH. No Maple, SAT solver, Mathlib, or nonstandard axiom is required. SHA256SUMS and AUDIT-current.txt cover the package; manuscript-scope.md distinguishes the main result from peripheral results and appendices.
复现请在解压后的 A5-Lean 目录运行 `python verify_current.py`，使用官方 Lean 4.19.0。无需外部求解器、Mathlib 或非标准公理。文件校验与内核审计见 SHA256SUMS、AUDIT-current.txt；论文外围命题及附录覆盖情况见 manuscript-scope.md。


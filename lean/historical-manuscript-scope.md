# Manuscript coverage / 论文范围

The main star-extension theorem, the ordinary critical Ramsey order (lower AND upper), and the ordinary maximum star degree now share precisely one named classical parameter: the dense nonbipartite Hamiltonian (N−1)-cycle existence claim. On critical hosts up to 14 vertices this parameter is proved and all of these conclusions are unconditional. The structural partition and switches actually needed by these proofs are internal. This does not separately certify a bijective or converse enumeration of every displayed template type and orientation.
星扩张主定理、普通临界 Ramsey 阶（同时包括上下界）和普通最大安全星度在一般情形仅余一个显式的稠密非二部哈密顿图 N−1 圈存在命题。临界宿主至多 14 点时，此条件及上述结论均已无条件核验。实际用到的结构分区与换圈已内部证明；不等同于逐种模板类型、方向的双射或逆向分类验证。

Section 4: minimal obstructions for the rank test, the matching-size bound and equality rigidity, and the sharp matching-constrained edge extremum including its witness are formal. The edge extremum for the rank predicate is unconditional; passing to arbitrary-order feasible graphs uses the one parameter in the upper bound, not in the construction.
第 4 节：秩判据的极小障碍、匹配规模及等号刚性、含指定规模匹配的精确边数上界及其实现图均有形式证明。秩极值不依赖外部定理；转为所有阶数的实际可行图时，仅上界使用上述参数，构造本身不使用。

Section 5.1: exact numerical recurrence checks for the twelve printed rows, not a proof of a general labelled-enumeration bijection, limiting probability or asymptotic statement. Section 5.2: the general weighted template polynomial and orbit-classification correspondence are not certified by those numerical evaluations.
第 5.1 节已核对表中十二行递推数值；不是一般标号计数双射、极限概率或渐近命题的证明。第 5.2 节的一般加权模板多项式和轨道分类对应关系，不由这些数值检查代替。

Appendix A: structural consequences used by the main theorem are internal, subject only to the general classical dependency noted above. Appendix B: remaining odd and short-target cases not fully formalized. This release is not a blanket verification of the paper.
附录 A 供主定理实际使用的结构推导已内部化，一般情形保留上列文献条件。附录 B 中其他奇数圈与短圈情形尚未全部完成。不能把本包表述为整篇论文已验证。


Section 5.2: S large part/orientation uniqueness, unordered T uniqueness and their disjointness at fixed orientation are now internal proofs. Appendix B: the (3,3) and (4,4) rows include feasibility if and only if the wild graph is empty, the full ordinary R=6 threshold, and sharp safe star maximum 4. Other rows are not automatically included.
第 5.2 节的上述唯一性与不交性已形式化；附录 B 首行两个配对的可行性充要、普通 Ramsey 数及精确安全星度已完成。其他行不据此外推。

For each fixed balanced T partition, encoding/decoding and the weight sum using the actual wild-edge cardinality are verified (TCount.encodeT, TCount.allMarksSafe, TCount.trueFixedWeight). Multiplication by the number of unordered balanced partitions and the S-sector weighted recurrence are not yet formally derived.

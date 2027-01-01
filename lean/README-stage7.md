# A5 Lean: stage 7 / 第七阶段
Run `python verify_current.py` with official Lean 4.19.0 on PATH. It checks file hashes, builds every source in an empty directory and audits the allowed axioms.
用官方 Lean 4.19.0 运行 `python verify_current.py`。程序会校验文件哈希、从空目录逐个编译，并检查公理清单。

`A5.evenRamseyFromCircumference` proves the even/even Ramsey upper bound **relative to** Brandt and the graph/complement circumference inequality. Diagonal: complement circumference gives a long monochromatic cycle; off-diagonal: induction on the longer target and two successive cycle promotions. There is no appeal to the ordinary Ramsey bound in this proof.
`A5.evenRamseyFromCircumference` 相对于 Brandt 定理和图/补图周长界推出偶偶 Ramsey 上界。对角取长单色圈；不等长情形对较长目标归纳并两次延长。此推导本身不调用普通 Ramsey 上界。

`A5.mainFromDensityAndCircumference` now takes three named mathematical hypotheses: Brandt, Erdős–Gallai, and graph/complement circumference. They are explicit parameters, not axioms or claims of verification. A proof of the last inequality invoking even Ramsey cannot be combined circularly with the present derivation.
主定理的外部数学条件减为三个：Brandt、Erdős–Gallai、图/补图周长界。它们是定理的参数，不是公理或已完成证明。若采用依赖偶偶 Ramsey 上界的文献证明来处理最后一条，不能与本阶段的推导循环依赖。

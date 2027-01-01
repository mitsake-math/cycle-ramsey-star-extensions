import A5SmallCirc
namespace A5.App
set_option maxHeartbeats 6000000
theorem wild5C4 (R B:Graph (Fin 5))
 (rs:∀ x y,R x y → R y x) (bs:∀x y,B x y → B y x)
 (cover:∀x y,x ≠ y → R x y ∨ B x y)
 (r01:R 0 1) (b01:B 0 1)
 (nr:∀ a b c d,[a,b,c,d].Nodup → R a b → R b c → R c d → R d a → False)
 (nb:∀ a b c d,[a,b,c,d].Nodup → B a b → B b c → B c d → B d a → False)
 : False:=by
  rcases cover 0 2 (by decide) with r02|b02
  · rcases cover 0 3 (by decide) with r03|b03
    · rcases cover 0 4 (by decide) with r04|b04
      · rcases cover 1 2 (by decide) with r12|b12
        · rcases cover 1 3 (by decide) with r13|b13
          · exact nr 0 2 1 3 (by decide) r02 (rs _ _ r12) r13 (rs _ _ r03)
          · rcases cover 1 4 (by decide) with r14|b14
            · exact nr 0 2 1 4 (by decide) r02 (rs _ _ r12) r14 (rs _ _ r04)
            · rcases cover 2 3 (by decide) with r23|b23
              · exact nr 0 1 2 3 (by decide) r01 r12 r23 (rs _ _ r03)
              · rcases cover 2 4 (by decide) with r24|b24
                · exact nr 0 1 2 4 (by decide) r01 r12 r24 (rs _ _ r04)
                · exact nb 1 3 2 4 (by decide) b13 (bs _ _ b23) b24 (bs _ _ b14)
        · rcases cover 1 3 (by decide) with r13|b13
          · rcases cover 1 4 (by decide) with r14|b14
            · exact nr 0 3 1 4 (by decide) r03 (rs _ _ r13) r14 (rs _ _ r04)
            · rcases cover 2 3 (by decide) with r23|b23
              · exact nr 0 1 3 2 (by decide) r01 r13 (rs _ _ r23) (rs _ _ r02)
              · rcases cover 2 4 (by decide) with r24|b24
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 0 1 3 4 (by decide) r01 r13 r34 (rs _ _ r04)
                  · exact nb 1 2 3 4 (by decide) b12 b23 b34 (bs _ _ b14)
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 0 1 3 4 (by decide) r01 r13 r34 (rs _ _ r04)
                  · exact nb 1 2 3 4 (by decide) b12 b23 b34 (bs _ _ b14)
          · rcases cover 1 4 (by decide) with r14|b14
            · rcases cover 2 3 (by decide) with r23|b23
              · rcases cover 2 4 (by decide) with r24|b24
                · exact nr 0 1 4 2 (by decide) r01 r14 (rs _ _ r24) (rs _ _ r02)
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 0 1 4 3 (by decide) r01 r14 (rs _ _ r34) (rs _ _ r03)
                  · exact nb 1 2 4 3 (by decide) b12 b24 (bs _ _ b34) (bs _ _ b13)
              · rcases cover 2 4 (by decide) with r24|b24
                · exact nr 0 1 4 2 (by decide) r01 r14 (rs _ _ r24) (rs _ _ r02)
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 0 1 4 3 (by decide) r01 r14 (rs _ _ r34) (rs _ _ r03)
                  · exact nb 1 2 4 3 (by decide) b12 b24 (bs _ _ b34) (bs _ _ b13)
            · rcases cover 2 3 (by decide) with r23|b23
              · rcases cover 2 4 (by decide) with r24|b24
                · exact nr 0 3 2 4 (by decide) r03 (rs _ _ r23) r24 (rs _ _ r04)
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 0 2 3 4 (by decide) r02 r23 r34 (rs _ _ r04)
                  · exact nb 1 2 4 3 (by decide) b12 b24 (bs _ _ b34) (bs _ _ b13)
              · rcases cover 2 4 (by decide) with r24|b24
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 0 2 4 3 (by decide) r02 r24 (rs _ _ r34) (rs _ _ r03)
                  · exact nb 1 2 3 4 (by decide) b12 b23 b34 (bs _ _ b14)
                · exact nb 1 3 2 4 (by decide) b13 (bs _ _ b23) b24 (bs _ _ b14)
      · rcases cover 1 2 (by decide) with r12|b12
        · rcases cover 1 3 (by decide) with r13|b13
          · exact nr 0 2 1 3 (by decide) r02 (rs _ _ r12) r13 (rs _ _ r03)
          · rcases cover 1 4 (by decide) with r14|b14
            · rcases cover 2 3 (by decide) with r23|b23
              · exact nr 0 1 2 3 (by decide) r01 r12 r23 (rs _ _ r03)
              · rcases cover 2 4 (by decide) with r24|b24
                · exact nr 0 1 4 2 (by decide) r01 r14 (rs _ _ r24) (rs _ _ r02)
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 0 1 4 3 (by decide) r01 r14 (rs _ _ r34) (rs _ _ r03)
                  · exact nb 0 1 3 4 (by decide) b01 b13 b34 (bs _ _ b04)
            · rcases cover 2 3 (by decide) with r23|b23
              · exact nr 0 1 2 3 (by decide) r01 r12 r23 (rs _ _ r03)
              · rcases cover 2 4 (by decide) with r24|b24
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 0 2 4 3 (by decide) r02 r24 (rs _ _ r34) (rs _ _ r03)
                  · exact nb 0 1 3 4 (by decide) b01 b13 b34 (bs _ _ b04)
                · exact nb 1 3 2 4 (by decide) b13 (bs _ _ b23) b24 (bs _ _ b14)
        · rcases cover 1 3 (by decide) with r13|b13
          · rcases cover 1 4 (by decide) with r14|b14
            · rcases cover 2 3 (by decide) with r23|b23
              · exact nr 0 1 3 2 (by decide) r01 r13 (rs _ _ r23) (rs _ _ r02)
              · rcases cover 2 4 (by decide) with r24|b24
                · exact nr 0 1 4 2 (by decide) r01 r14 (rs _ _ r24) (rs _ _ r02)
                · exact nb 0 1 2 4 (by decide) b01 b12 b24 (bs _ _ b04)
            · rcases cover 2 3 (by decide) with r23|b23
              · exact nr 0 1 3 2 (by decide) r01 r13 (rs _ _ r23) (rs _ _ r02)
              · rcases cover 2 4 (by decide) with r24|b24
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 0 2 4 3 (by decide) r02 r24 (rs _ _ r34) (rs _ _ r03)
                  · exact nb 1 2 3 4 (by decide) b12 b23 b34 (bs _ _ b14)
                · exact nb 0 1 2 4 (by decide) b01 b12 b24 (bs _ _ b04)
          · rcases cover 1 4 (by decide) with r14|b14
            · rcases cover 2 3 (by decide) with r23|b23
              · rcases cover 2 4 (by decide) with r24|b24
                · exact nr 0 1 4 2 (by decide) r01 r14 (rs _ _ r24) (rs _ _ r02)
                · exact nb 0 1 2 4 (by decide) b01 b12 b24 (bs _ _ b04)
              · rcases cover 2 4 (by decide) with r24|b24
                · exact nr 0 1 4 2 (by decide) r01 r14 (rs _ _ r24) (rs _ _ r02)
                · exact nb 0 1 2 4 (by decide) b01 b12 b24 (bs _ _ b04)
            · rcases cover 2 3 (by decide) with r23|b23
              · rcases cover 2 4 (by decide) with r24|b24
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 0 2 4 3 (by decide) r02 r24 (rs _ _ r34) (rs _ _ r03)
                  · exact nb 0 1 3 4 (by decide) b01 b13 b34 (bs _ _ b04)
                · exact nb 0 1 2 4 (by decide) b01 b12 b24 (bs _ _ b04)
              · rcases cover 2 4 (by decide) with r24|b24
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 0 2 4 3 (by decide) r02 r24 (rs _ _ r34) (rs _ _ r03)
                  · exact nb 0 1 3 4 (by decide) b01 b13 b34 (bs _ _ b04)
                · exact nb 0 1 2 4 (by decide) b01 b12 b24 (bs _ _ b04)
    · rcases cover 0 4 (by decide) with r04|b04
      · rcases cover 1 2 (by decide) with r12|b12
        · rcases cover 1 3 (by decide) with r13|b13
          · rcases cover 1 4 (by decide) with r14|b14
            · exact nr 0 2 1 4 (by decide) r02 (rs _ _ r12) r14 (rs _ _ r04)
            · rcases cover 2 3 (by decide) with r23|b23
              · exact nr 0 1 3 2 (by decide) r01 r13 (rs _ _ r23) (rs _ _ r02)
              · rcases cover 2 4 (by decide) with r24|b24
                · exact nr 0 1 2 4 (by decide) r01 r12 r24 (rs _ _ r04)
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 0 1 3 4 (by decide) r01 r13 r34 (rs _ _ r04)
                  · exact nb 0 1 4 3 (by decide) b01 b14 (bs _ _ b34) (bs _ _ b03)
          · rcases cover 1 4 (by decide) with r14|b14
            · exact nr 0 2 1 4 (by decide) r02 (rs _ _ r12) r14 (rs _ _ r04)
            · rcases cover 2 3 (by decide) with r23|b23
              · rcases cover 2 4 (by decide) with r24|b24
                · exact nr 0 1 2 4 (by decide) r01 r12 r24 (rs _ _ r04)
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 0 2 3 4 (by decide) r02 r23 r34 (rs _ _ r04)
                  · exact nb 0 1 4 3 (by decide) b01 b14 (bs _ _ b34) (bs _ _ b03)
              · rcases cover 2 4 (by decide) with r24|b24
                · exact nr 0 1 2 4 (by decide) r01 r12 r24 (rs _ _ r04)
                · exact nb 1 3 2 4 (by decide) b13 (bs _ _ b23) b24 (bs _ _ b14)
        · rcases cover 1 3 (by decide) with r13|b13
          · rcases cover 1 4 (by decide) with r14|b14
            · rcases cover 2 3 (by decide) with r23|b23
              · exact nr 0 1 3 2 (by decide) r01 r13 (rs _ _ r23) (rs _ _ r02)
              · exact nb 0 1 2 3 (by decide) b01 b12 b23 (bs _ _ b03)
            · rcases cover 2 3 (by decide) with r23|b23
              · exact nr 0 1 3 2 (by decide) r01 r13 (rs _ _ r23) (rs _ _ r02)
              · exact nb 0 1 2 3 (by decide) b01 b12 b23 (bs _ _ b03)
          · rcases cover 1 4 (by decide) with r14|b14
            · rcases cover 2 3 (by decide) with r23|b23
              · rcases cover 2 4 (by decide) with r24|b24
                · exact nr 0 1 4 2 (by decide) r01 r14 (rs _ _ r24) (rs _ _ r02)
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 0 2 3 4 (by decide) r02 r23 r34 (rs _ _ r04)
                  · exact nb 1 2 4 3 (by decide) b12 b24 (bs _ _ b34) (bs _ _ b13)
              · exact nb 0 1 2 3 (by decide) b01 b12 b23 (bs _ _ b03)
            · rcases cover 2 3 (by decide) with r23|b23
              · rcases cover 2 4 (by decide) with r24|b24
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 0 2 3 4 (by decide) r02 r23 r34 (rs _ _ r04)
                  · exact nb 0 1 4 3 (by decide) b01 b14 (bs _ _ b34) (bs _ _ b03)
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 0 2 3 4 (by decide) r02 r23 r34 (rs _ _ r04)
                  · exact nb 0 1 4 3 (by decide) b01 b14 (bs _ _ b34) (bs _ _ b03)
              · exact nb 0 1 2 3 (by decide) b01 b12 b23 (bs _ _ b03)
      · rcases cover 1 2 (by decide) with r12|b12
        · rcases cover 1 3 (by decide) with r13|b13
          · rcases cover 1 4 (by decide) with r14|b14
            · rcases cover 2 3 (by decide) with r23|b23
              · exact nr 0 1 3 2 (by decide) r01 r13 (rs _ _ r23) (rs _ _ r02)
              · rcases cover 2 4 (by decide) with r24|b24
                · exact nr 0 1 4 2 (by decide) r01 r14 (rs _ _ r24) (rs _ _ r02)
                · exact nb 0 3 2 4 (by decide) b03 (bs _ _ b23) b24 (bs _ _ b04)
            · rcases cover 2 3 (by decide) with r23|b23
              · exact nr 0 1 3 2 (by decide) r01 r13 (rs _ _ r23) (rs _ _ r02)
              · rcases cover 2 4 (by decide) with r24|b24
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 1 2 4 3 (by decide) r12 r24 (rs _ _ r34) (rs _ _ r13)
                  · exact nb 0 1 4 3 (by decide) b01 b14 (bs _ _ b34) (bs _ _ b03)
                · exact nb 0 3 2 4 (by decide) b03 (bs _ _ b23) b24 (bs _ _ b04)
          · rcases cover 1 4 (by decide) with r14|b14
            · rcases cover 2 3 (by decide) with r23|b23
              · rcases cover 2 4 (by decide) with r24|b24
                · exact nr 0 1 4 2 (by decide) r01 r14 (rs _ _ r24) (rs _ _ r02)
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 1 2 3 4 (by decide) r12 r23 r34 (rs _ _ r14)
                  · exact nb 0 1 3 4 (by decide) b01 b13 b34 (bs _ _ b04)
              · rcases cover 2 4 (by decide) with r24|b24
                · exact nr 0 1 4 2 (by decide) r01 r14 (rs _ _ r24) (rs _ _ r02)
                · exact nb 0 3 2 4 (by decide) b03 (bs _ _ b23) b24 (bs _ _ b04)
            · exact nb 0 3 1 4 (by decide) b03 (bs _ _ b13) b14 (bs _ _ b04)
        · rcases cover 1 3 (by decide) with r13|b13
          · rcases cover 1 4 (by decide) with r14|b14
            · rcases cover 2 3 (by decide) with r23|b23
              · exact nr 0 1 3 2 (by decide) r01 r13 (rs _ _ r23) (rs _ _ r02)
              · exact nb 0 1 2 3 (by decide) b01 b12 b23 (bs _ _ b03)
            · rcases cover 2 3 (by decide) with r23|b23
              · exact nr 0 1 3 2 (by decide) r01 r13 (rs _ _ r23) (rs _ _ r02)
              · exact nb 0 1 2 3 (by decide) b01 b12 b23 (bs _ _ b03)
          · rcases cover 1 4 (by decide) with r14|b14
            · rcases cover 2 3 (by decide) with r23|b23
              · rcases cover 2 4 (by decide) with r24|b24
                · exact nr 0 1 4 2 (by decide) r01 r14 (rs _ _ r24) (rs _ _ r02)
                · exact nb 0 1 2 4 (by decide) b01 b12 b24 (bs _ _ b04)
              · exact nb 0 1 2 3 (by decide) b01 b12 b23 (bs _ _ b03)
            · exact nb 0 3 1 4 (by decide) b03 (bs _ _ b13) b14 (bs _ _ b04)
  · rcases cover 0 3 (by decide) with r03|b03
    · rcases cover 0 4 (by decide) with r04|b04
      · rcases cover 1 2 (by decide) with r12|b12
        · rcases cover 1 3 (by decide) with r13|b13
          · rcases cover 1 4 (by decide) with r14|b14
            · exact nr 0 3 1 4 (by decide) r03 (rs _ _ r13) r14 (rs _ _ r04)
            · rcases cover 2 3 (by decide) with r23|b23
              · exact nr 0 1 2 3 (by decide) r01 r12 r23 (rs _ _ r03)
              · rcases cover 2 4 (by decide) with r24|b24
                · exact nr 0 1 2 4 (by decide) r01 r12 r24 (rs _ _ r04)
                · exact nb 0 1 4 2 (by decide) b01 b14 (bs _ _ b24) (bs _ _ b02)
          · rcases cover 1 4 (by decide) with r14|b14
            · rcases cover 2 3 (by decide) with r23|b23
              · exact nr 0 1 2 3 (by decide) r01 r12 r23 (rs _ _ r03)
              · exact nb 0 1 3 2 (by decide) b01 b13 (bs _ _ b23) (bs _ _ b02)
            · rcases cover 2 3 (by decide) with r23|b23
              · exact nr 0 1 2 3 (by decide) r01 r12 r23 (rs _ _ r03)
              · exact nb 0 1 3 2 (by decide) b01 b13 (bs _ _ b23) (bs _ _ b02)
        · rcases cover 1 3 (by decide) with r13|b13
          · rcases cover 1 4 (by decide) with r14|b14
            · exact nr 0 3 1 4 (by decide) r03 (rs _ _ r13) r14 (rs _ _ r04)
            · rcases cover 2 3 (by decide) with r23|b23
              · rcases cover 2 4 (by decide) with r24|b24
                · exact nr 0 3 2 4 (by decide) r03 (rs _ _ r23) r24 (rs _ _ r04)
                · exact nb 0 1 4 2 (by decide) b01 b14 (bs _ _ b24) (bs _ _ b02)
              · rcases cover 2 4 (by decide) with r24|b24
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 0 1 3 4 (by decide) r01 r13 r34 (rs _ _ r04)
                  · exact nb 1 2 3 4 (by decide) b12 b23 b34 (bs _ _ b14)
                · exact nb 0 1 4 2 (by decide) b01 b14 (bs _ _ b24) (bs _ _ b02)
          · rcases cover 1 4 (by decide) with r14|b14
            · rcases cover 2 3 (by decide) with r23|b23
              · rcases cover 2 4 (by decide) with r24|b24
                · exact nr 0 3 2 4 (by decide) r03 (rs _ _ r23) r24 (rs _ _ r04)
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 0 1 4 3 (by decide) r01 r14 (rs _ _ r34) (rs _ _ r03)
                  · exact nb 1 2 4 3 (by decide) b12 b24 (bs _ _ b34) (bs _ _ b13)
              · exact nb 0 1 3 2 (by decide) b01 b13 (bs _ _ b23) (bs _ _ b02)
            · rcases cover 2 3 (by decide) with r23|b23
              · rcases cover 2 4 (by decide) with r24|b24
                · exact nr 0 3 2 4 (by decide) r03 (rs _ _ r23) r24 (rs _ _ r04)
                · exact nb 0 1 4 2 (by decide) b01 b14 (bs _ _ b24) (bs _ _ b02)
              · exact nb 0 1 3 2 (by decide) b01 b13 (bs _ _ b23) (bs _ _ b02)
      · rcases cover 1 2 (by decide) with r12|b12
        · rcases cover 1 3 (by decide) with r13|b13
          · rcases cover 1 4 (by decide) with r14|b14
            · rcases cover 2 3 (by decide) with r23|b23
              · exact nr 0 1 2 3 (by decide) r01 r12 r23 (rs _ _ r03)
              · rcases cover 2 4 (by decide) with r24|b24
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 0 1 4 3 (by decide) r01 r14 (rs _ _ r34) (rs _ _ r03)
                  · exact nb 0 2 3 4 (by decide) b02 b23 b34 (bs _ _ b04)
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 0 1 4 3 (by decide) r01 r14 (rs _ _ r34) (rs _ _ r03)
                  · exact nb 0 2 3 4 (by decide) b02 b23 b34 (bs _ _ b04)
            · rcases cover 2 3 (by decide) with r23|b23
              · exact nr 0 1 2 3 (by decide) r01 r12 r23 (rs _ _ r03)
              · rcases cover 2 4 (by decide) with r24|b24
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 1 2 4 3 (by decide) r12 r24 (rs _ _ r34) (rs _ _ r13)
                  · exact nb 0 2 3 4 (by decide) b02 b23 b34 (bs _ _ b04)
                · exact nb 0 1 4 2 (by decide) b01 b14 (bs _ _ b24) (bs _ _ b02)
          · rcases cover 1 4 (by decide) with r14|b14
            · rcases cover 2 3 (by decide) with r23|b23
              · exact nr 0 1 2 3 (by decide) r01 r12 r23 (rs _ _ r03)
              · exact nb 0 1 3 2 (by decide) b01 b13 (bs _ _ b23) (bs _ _ b02)
            · rcases cover 2 3 (by decide) with r23|b23
              · exact nr 0 1 2 3 (by decide) r01 r12 r23 (rs _ _ r03)
              · exact nb 0 1 3 2 (by decide) b01 b13 (bs _ _ b23) (bs _ _ b02)
        · rcases cover 1 3 (by decide) with r13|b13
          · rcases cover 1 4 (by decide) with r14|b14
            · rcases cover 2 3 (by decide) with r23|b23
              · rcases cover 2 4 (by decide) with r24|b24
                · exact nr 1 3 2 4 (by decide) r13 (rs _ _ r23) r24 (rs _ _ r14)
                · exact nb 0 1 2 4 (by decide) b01 b12 b24 (bs _ _ b04)
              · rcases cover 2 4 (by decide) with r24|b24
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 0 1 4 3 (by decide) r01 r14 (rs _ _ r34) (rs _ _ r03)
                  · exact nb 0 2 3 4 (by decide) b02 b23 b34 (bs _ _ b04)
                · exact nb 0 1 2 4 (by decide) b01 b12 b24 (bs _ _ b04)
            · exact nb 0 2 1 4 (by decide) b02 (bs _ _ b12) b14 (bs _ _ b04)
          · rcases cover 1 4 (by decide) with r14|b14
            · rcases cover 2 3 (by decide) with r23|b23
              · rcases cover 2 4 (by decide) with r24|b24
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 0 1 4 3 (by decide) r01 r14 (rs _ _ r34) (rs _ _ r03)
                  · exact nb 0 1 3 4 (by decide) b01 b13 b34 (bs _ _ b04)
                · exact nb 0 1 2 4 (by decide) b01 b12 b24 (bs _ _ b04)
              · exact nb 0 1 3 2 (by decide) b01 b13 (bs _ _ b23) (bs _ _ b02)
            · exact nb 0 2 1 4 (by decide) b02 (bs _ _ b12) b14 (bs _ _ b04)
    · rcases cover 0 4 (by decide) with r04|b04
      · rcases cover 1 2 (by decide) with r12|b12
        · rcases cover 1 3 (by decide) with r13|b13
          · rcases cover 1 4 (by decide) with r14|b14
            · rcases cover 2 3 (by decide) with r23|b23
              · rcases cover 2 4 (by decide) with r24|b24
                · exact nr 0 1 2 4 (by decide) r01 r12 r24 (rs _ _ r04)
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 0 1 3 4 (by decide) r01 r13 r34 (rs _ _ r04)
                  · exact nb 0 2 4 3 (by decide) b02 b24 (bs _ _ b34) (bs _ _ b03)
              · rcases cover 2 4 (by decide) with r24|b24
                · exact nr 0 1 2 4 (by decide) r01 r12 r24 (rs _ _ r04)
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 0 1 3 4 (by decide) r01 r13 r34 (rs _ _ r04)
                  · exact nb 0 2 4 3 (by decide) b02 b24 (bs _ _ b34) (bs _ _ b03)
            · rcases cover 2 3 (by decide) with r23|b23
              · rcases cover 2 4 (by decide) with r24|b24
                · exact nr 0 1 2 4 (by decide) r01 r12 r24 (rs _ _ r04)
                · exact nb 0 1 4 2 (by decide) b01 b14 (bs _ _ b24) (bs _ _ b02)
              · rcases cover 2 4 (by decide) with r24|b24
                · exact nr 0 1 2 4 (by decide) r01 r12 r24 (rs _ _ r04)
                · exact nb 0 1 4 2 (by decide) b01 b14 (bs _ _ b24) (bs _ _ b02)
          · rcases cover 1 4 (by decide) with r14|b14
            · rcases cover 2 3 (by decide) with r23|b23
              · rcases cover 2 4 (by decide) with r24|b24
                · exact nr 0 1 2 4 (by decide) r01 r12 r24 (rs _ _ r04)
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 1 2 3 4 (by decide) r12 r23 r34 (rs _ _ r14)
                  · exact nb 0 2 4 3 (by decide) b02 b24 (bs _ _ b34) (bs _ _ b03)
              · exact nb 0 1 3 2 (by decide) b01 b13 (bs _ _ b23) (bs _ _ b02)
            · rcases cover 2 3 (by decide) with r23|b23
              · rcases cover 2 4 (by decide) with r24|b24
                · exact nr 0 1 2 4 (by decide) r01 r12 r24 (rs _ _ r04)
                · exact nb 0 1 4 2 (by decide) b01 b14 (bs _ _ b24) (bs _ _ b02)
              · exact nb 0 1 3 2 (by decide) b01 b13 (bs _ _ b23) (bs _ _ b02)
        · rcases cover 1 3 (by decide) with r13|b13
          · rcases cover 1 4 (by decide) with r14|b14
            · rcases cover 2 3 (by decide) with r23|b23
              · rcases cover 2 4 (by decide) with r24|b24
                · exact nr 1 3 2 4 (by decide) r13 (rs _ _ r23) r24 (rs _ _ r14)
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 0 1 3 4 (by decide) r01 r13 r34 (rs _ _ r04)
                  · exact nb 0 2 4 3 (by decide) b02 b24 (bs _ _ b34) (bs _ _ b03)
              · exact nb 0 1 2 3 (by decide) b01 b12 b23 (bs _ _ b03)
            · rcases cover 2 3 (by decide) with r23|b23
              · rcases cover 2 4 (by decide) with r24|b24
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 0 1 3 4 (by decide) r01 r13 r34 (rs _ _ r04)
                  · exact nb 0 1 4 3 (by decide) b01 b14 (bs _ _ b34) (bs _ _ b03)
                · exact nb 0 1 4 2 (by decide) b01 b14 (bs _ _ b24) (bs _ _ b02)
              · exact nb 0 1 2 3 (by decide) b01 b12 b23 (bs _ _ b03)
          · exact nb 0 2 1 3 (by decide) b02 (bs _ _ b12) b13 (bs _ _ b03)
      · rcases cover 1 2 (by decide) with r12|b12
        · rcases cover 1 3 (by decide) with r13|b13
          · rcases cover 1 4 (by decide) with r14|b14
            · rcases cover 2 3 (by decide) with r23|b23
              · rcases cover 2 4 (by decide) with r24|b24
                · exact nr 1 3 2 4 (by decide) r13 (rs _ _ r23) r24 (rs _ _ r14)
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 1 2 3 4 (by decide) r12 r23 r34 (rs _ _ r14)
                  · exact nb 0 2 4 3 (by decide) b02 b24 (bs _ _ b34) (bs _ _ b03)
              · rcases cover 2 4 (by decide) with r24|b24
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 1 2 4 3 (by decide) r12 r24 (rs _ _ r34) (rs _ _ r13)
                  · exact nb 0 2 3 4 (by decide) b02 b23 b34 (bs _ _ b04)
                · exact nb 0 3 2 4 (by decide) b03 (bs _ _ b23) b24 (bs _ _ b04)
            · rcases cover 2 3 (by decide) with r23|b23
              · rcases cover 2 4 (by decide) with r24|b24
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 1 2 4 3 (by decide) r12 r24 (rs _ _ r34) (rs _ _ r13)
                  · exact nb 0 1 4 3 (by decide) b01 b14 (bs _ _ b34) (bs _ _ b03)
                · exact nb 0 1 4 2 (by decide) b01 b14 (bs _ _ b24) (bs _ _ b02)
              · rcases cover 2 4 (by decide) with r24|b24
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 1 2 4 3 (by decide) r12 r24 (rs _ _ r34) (rs _ _ r13)
                  · exact nb 0 1 4 3 (by decide) b01 b14 (bs _ _ b34) (bs _ _ b03)
                · exact nb 0 1 4 2 (by decide) b01 b14 (bs _ _ b24) (bs _ _ b02)
          · rcases cover 1 4 (by decide) with r14|b14
            · rcases cover 2 3 (by decide) with r23|b23
              · rcases cover 2 4 (by decide) with r24|b24
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 1 2 3 4 (by decide) r12 r23 r34 (rs _ _ r14)
                  · exact nb 0 1 3 4 (by decide) b01 b13 b34 (bs _ _ b04)
                · rcases cover 3 4 (by decide) with r34|b34
                  · exact nr 1 2 3 4 (by decide) r12 r23 r34 (rs _ _ r14)
                  · exact nb 0 1 3 4 (by decide) b01 b13 b34 (bs _ _ b04)
              · exact nb 0 1 3 2 (by decide) b01 b13 (bs _ _ b23) (bs _ _ b02)
            · exact nb 0 3 1 4 (by decide) b03 (bs _ _ b13) b14 (bs _ _ b04)
        · rcases cover 1 3 (by decide) with r13|b13
          · rcases cover 1 4 (by decide) with r14|b14
            · rcases cover 2 3 (by decide) with r23|b23
              · rcases cover 2 4 (by decide) with r24|b24
                · exact nr 1 3 2 4 (by decide) r13 (rs _ _ r23) r24 (rs _ _ r14)
                · exact nb 0 1 2 4 (by decide) b01 b12 b24 (bs _ _ b04)
              · exact nb 0 1 2 3 (by decide) b01 b12 b23 (bs _ _ b03)
            · exact nb 0 2 1 4 (by decide) b02 (bs _ _ b12) b14 (bs _ _ b04)
          · exact nb 0 2 1 3 (by decide) b02 (bs _ _ b12) b13 (bs _ _ b03)
end A5.App

import A5SmallCirc
namespace A5.App
set_option maxHeartbeats 6000000
theorem ordinary6C3 (R B:Graph (Fin 6))
 (rs:∀ x y,R x y → R y x) (bs:∀x y,B x y → B y x)
 (cover:∀x y,x ≠ y → R x y ∨ B x y)
 (nr:∀ a b c,[a,b,c].Nodup → R a b → R b c → R c a → False)
 (nb:∀ a b c,[a,b,c].Nodup → B a b → B b c → B c a → False)
 : False:=by
  rcases cover 0 1 (by decide) with r01|b01
  · rcases cover 0 2 (by decide) with r02|b02
    · rcases cover 0 3 (by decide) with r03|b03
      · rcases cover 0 4 (by decide) with r04|b04
        · rcases cover 0 5 (by decide) with r05|b05
          · rcases cover 1 2 (by decide) with r12|b12
            · exact nr 0 1 2 (by decide) r01 r12 (rs _ _ r02)
            · rcases cover 1 3 (by decide) with r13|b13
              · exact nr 0 1 3 (by decide) r01 r13 (rs _ _ r03)
              · rcases cover 1 4 (by decide) with r14|b14
                · exact nr 0 1 4 (by decide) r01 r14 (rs _ _ r04)
                · rcases cover 1 5 (by decide) with r15|b15
                  · exact nr 0 1 5 (by decide) r01 r15 (rs _ _ r05)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
          · rcases cover 1 2 (by decide) with r12|b12
            · exact nr 0 1 2 (by decide) r01 r12 (rs _ _ r02)
            · rcases cover 1 3 (by decide) with r13|b13
              · exact nr 0 1 3 (by decide) r01 r13 (rs _ _ r03)
              · rcases cover 1 4 (by decide) with r14|b14
                · exact nr 0 1 4 (by decide) r01 r14 (rs _ _ r04)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
        · rcases cover 0 5 (by decide) with r05|b05
          · rcases cover 1 2 (by decide) with r12|b12
            · exact nr 0 1 2 (by decide) r01 r12 (rs _ _ r02)
            · rcases cover 1 3 (by decide) with r13|b13
              · exact nr 0 1 3 (by decide) r01 r13 (rs _ _ r03)
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · exact nr 0 1 5 (by decide) r01 r15 (rs _ _ r05)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
                · rcases cover 1 5 (by decide) with r15|b15
                  · exact nr 0 1 5 (by decide) r01 r15 (rs _ _ r05)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
          · rcases cover 1 2 (by decide) with r12|b12
            · exact nr 0 1 2 (by decide) r01 r12 (rs _ _ r02)
            · rcases cover 1 3 (by decide) with r13|b13
              · exact nr 0 1 3 (by decide) r01 r13 (rs _ _ r03)
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
      · rcases cover 0 4 (by decide) with r04|b04
        · rcases cover 0 5 (by decide) with r05|b05
          · rcases cover 1 2 (by decide) with r12|b12
            · exact nr 0 1 2 (by decide) r01 r12 (rs _ _ r02)
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · exact nr 0 1 4 (by decide) r01 r14 (rs _ _ r04)
                · rcases cover 1 5 (by decide) with r15|b15
                  · exact nr 0 1 5 (by decide) r01 r15 (rs _ _ r05)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
              · rcases cover 1 4 (by decide) with r14|b14
                · exact nr 0 1 4 (by decide) r01 r14 (rs _ _ r04)
                · rcases cover 1 5 (by decide) with r15|b15
                  · exact nr 0 1 5 (by decide) r01 r15 (rs _ _ r05)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
          · rcases cover 1 2 (by decide) with r12|b12
            · exact nr 0 1 2 (by decide) r01 r12 (rs _ _ r02)
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · exact nr 0 1 4 (by decide) r01 r14 (rs _ _ r04)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
              · rcases cover 1 4 (by decide) with r14|b14
                · exact nr 0 1 4 (by decide) r01 r14 (rs _ _ r04)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
        · rcases cover 0 5 (by decide) with r05|b05
          · rcases cover 1 2 (by decide) with r12|b12
            · exact nr 0 1 2 (by decide) r01 r12 (rs _ _ r02)
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · exact nr 0 1 5 (by decide) r01 r15 (rs _ _ r05)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                · rcases cover 1 5 (by decide) with r15|b15
                  · exact nr 0 1 5 (by decide) r01 r15 (rs _ _ r05)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · exact nr 0 1 5 (by decide) r01 r15 (rs _ _ r05)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
                · rcases cover 1 5 (by decide) with r15|b15
                  · exact nr 0 1 5 (by decide) r01 r15 (rs _ _ r05)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
          · rcases cover 1 2 (by decide) with r12|b12
            · exact nr 0 1 2 (by decide) r01 r12 (rs _ _ r02)
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · rcases cover 3 5 (by decide) with r35|b35
                            · exact nr 1 3 5 (by decide) r13 r35 (rs _ _ r15)
                            · exact nb 0 3 5 (by decide) b03 b35 (bs _ _ b05)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · rcases cover 3 5 (by decide) with r35|b35
                            · exact nr 1 3 5 (by decide) r13 r35 (rs _ _ r15)
                            · exact nb 0 3 5 (by decide) b03 b35 (bs _ _ b05)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · rcases cover 3 5 (by decide) with r35|b35
                            · rcases cover 4 5 (by decide) with r45|b45
                              · exact nr 2 4 5 (by decide) r24 r45 (rs _ _ r25)
                              · exact nb 0 4 5 (by decide) b04 b45 (bs _ _ b05)
                            · exact nb 0 3 5 (by decide) b03 b35 (bs _ _ b05)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · rcases cover 3 5 (by decide) with r35|b35
                            · exact nr 2 3 5 (by decide) r23 r35 (rs _ _ r25)
                            · exact nb 0 3 5 (by decide) b03 b35 (bs _ _ b05)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · rcases cover 3 5 (by decide) with r35|b35
                            · rcases cover 4 5 (by decide) with r45|b45
                              · exact nr 1 4 5 (by decide) r14 r45 (rs _ _ r15)
                              · exact nb 0 4 5 (by decide) b04 b45 (bs _ _ b05)
                            · exact nb 0 3 5 (by decide) b03 b35 (bs _ _ b05)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · rcases cover 3 5 (by decide) with r35|b35
                            · exact nr 2 3 5 (by decide) r23 r35 (rs _ _ r25)
                            · exact nb 0 3 5 (by decide) b03 b35 (bs _ _ b05)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
    · rcases cover 0 3 (by decide) with r03|b03
      · rcases cover 0 4 (by decide) with r04|b04
        · rcases cover 0 5 (by decide) with r05|b05
          · rcases cover 1 2 (by decide) with r12|b12
            · rcases cover 1 3 (by decide) with r13|b13
              · exact nr 0 1 3 (by decide) r01 r13 (rs _ _ r03)
              · rcases cover 1 4 (by decide) with r14|b14
                · exact nr 0 1 4 (by decide) r01 r14 (rs _ _ r04)
                · rcases cover 1 5 (by decide) with r15|b15
                  · exact nr 0 1 5 (by decide) r01 r15 (rs _ _ r05)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
            · rcases cover 1 3 (by decide) with r13|b13
              · exact nr 0 1 3 (by decide) r01 r13 (rs _ _ r03)
              · rcases cover 1 4 (by decide) with r14|b14
                · exact nr 0 1 4 (by decide) r01 r14 (rs _ _ r04)
                · rcases cover 1 5 (by decide) with r15|b15
                  · exact nr 0 1 5 (by decide) r01 r15 (rs _ _ r05)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
          · rcases cover 1 2 (by decide) with r12|b12
            · rcases cover 1 3 (by decide) with r13|b13
              · exact nr 0 1 3 (by decide) r01 r13 (rs _ _ r03)
              · rcases cover 1 4 (by decide) with r14|b14
                · exact nr 0 1 4 (by decide) r01 r14 (rs _ _ r04)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
            · rcases cover 1 3 (by decide) with r13|b13
              · exact nr 0 1 3 (by decide) r01 r13 (rs _ _ r03)
              · rcases cover 1 4 (by decide) with r14|b14
                · exact nr 0 1 4 (by decide) r01 r14 (rs _ _ r04)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
        · rcases cover 0 5 (by decide) with r05|b05
          · rcases cover 1 2 (by decide) with r12|b12
            · rcases cover 1 3 (by decide) with r13|b13
              · exact nr 0 1 3 (by decide) r01 r13 (rs _ _ r03)
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · exact nr 0 1 5 (by decide) r01 r15 (rs _ _ r05)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                · rcases cover 1 5 (by decide) with r15|b15
                  · exact nr 0 1 5 (by decide) r01 r15 (rs _ _ r05)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · rcases cover 3 5 (by decide) with r35|b35
                            · exact nr 0 3 5 (by decide) r03 r35 (rs _ _ r05)
                            · exact nb 1 3 5 (by decide) b13 b35 (bs _ _ b15)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · rcases cover 3 5 (by decide) with r35|b35
                            · exact nr 0 3 5 (by decide) r03 r35 (rs _ _ r05)
                            · exact nb 1 3 5 (by decide) b13 b35 (bs _ _ b15)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
            · rcases cover 1 3 (by decide) with r13|b13
              · exact nr 0 1 3 (by decide) r01 r13 (rs _ _ r03)
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · exact nr 0 1 5 (by decide) r01 r15 (rs _ _ r05)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · rcases cover 3 5 (by decide) with r35|b35
                            · exact nr 0 3 5 (by decide) r03 r35 (rs _ _ r05)
                            · exact nb 1 3 5 (by decide) b13 b35 (bs _ _ b15)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
                · rcases cover 1 5 (by decide) with r15|b15
                  · exact nr 0 1 5 (by decide) r01 r15 (rs _ _ r05)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
          · rcases cover 1 2 (by decide) with r12|b12
            · rcases cover 1 3 (by decide) with r13|b13
              · exact nr 0 1 3 (by decide) r01 r13 (rs _ _ r03)
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · rcases cover 3 5 (by decide) with r35|b35
                            · rcases cover 4 5 (by decide) with r45|b45
                              · exact nr 2 4 5 (by decide) r24 r45 (rs _ _ r25)
                              · exact nb 0 4 5 (by decide) b04 b45 (bs _ _ b05)
                            · exact nb 1 3 5 (by decide) b13 b35 (bs _ _ b15)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
            · rcases cover 1 3 (by decide) with r13|b13
              · exact nr 0 1 3 (by decide) r01 r13 (rs _ _ r03)
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · rcases cover 3 5 (by decide) with r35|b35
                            · exact nr 2 3 5 (by decide) r23 r35 (rs _ _ r25)
                            · rcases cover 4 5 (by decide) with r45|b45
                              · exact nr 1 4 5 (by decide) r14 r45 (rs _ _ r15)
                              · exact nb 0 4 5 (by decide) b04 b45 (bs _ _ b05)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · rcases cover 3 5 (by decide) with r35|b35
                            · exact nr 2 3 5 (by decide) r23 r35 (rs _ _ r25)
                            · exact nb 1 3 5 (by decide) b13 b35 (bs _ _ b15)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
      · rcases cover 0 4 (by decide) with r04|b04
        · rcases cover 0 5 (by decide) with r05|b05
          · rcases cover 1 2 (by decide) with r12|b12
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · exact nr 0 1 4 (by decide) r01 r14 (rs _ _ r04)
                · rcases cover 1 5 (by decide) with r15|b15
                  · exact nr 0 1 5 (by decide) r01 r15 (rs _ _ r05)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
              · rcases cover 1 4 (by decide) with r14|b14
                · exact nr 0 1 4 (by decide) r01 r14 (rs _ _ r04)
                · rcases cover 1 5 (by decide) with r15|b15
                  · exact nr 0 1 5 (by decide) r01 r15 (rs _ _ r05)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · rcases cover 3 5 (by decide) with r35|b35
                            · exact nr 2 3 5 (by decide) r23 r35 (rs _ _ r25)
                            · exact nb 1 3 5 (by decide) b13 b35 (bs _ _ b15)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · rcases cover 3 5 (by decide) with r35|b35
                            · rcases cover 4 5 (by decide) with r45|b45
                              · exact nr 0 4 5 (by decide) r04 r45 (rs _ _ r05)
                              · exact nb 1 4 5 (by decide) b14 b45 (bs _ _ b15)
                            · exact nb 1 3 5 (by decide) b13 b35 (bs _ _ b15)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · exact nr 0 1 4 (by decide) r01 r14 (rs _ _ r04)
                · rcases cover 1 5 (by decide) with r15|b15
                  · exact nr 0 1 5 (by decide) r01 r15 (rs _ _ r05)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · rcases cover 3 5 (by decide) with r35|b35
                            · exact nr 2 3 5 (by decide) r23 r35 (rs _ _ r25)
                            · rcases cover 4 5 (by decide) with r45|b45
                              · exact nr 0 4 5 (by decide) r04 r45 (rs _ _ r05)
                              · exact nb 1 4 5 (by decide) b14 b45 (bs _ _ b15)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
              · rcases cover 1 4 (by decide) with r14|b14
                · exact nr 0 1 4 (by decide) r01 r14 (rs _ _ r04)
                · rcases cover 1 5 (by decide) with r15|b15
                  · exact nr 0 1 5 (by decide) r01 r15 (rs _ _ r05)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
          · rcases cover 1 2 (by decide) with r12|b12
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · exact nr 0 1 4 (by decide) r01 r14 (rs _ _ r04)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
              · rcases cover 1 4 (by decide) with r14|b14
                · exact nr 0 1 4 (by decide) r01 r14 (rs _ _ r04)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · rcases cover 3 5 (by decide) with r35|b35
                            · exact nr 2 3 5 (by decide) r23 r35 (rs _ _ r25)
                            · exact nb 0 3 5 (by decide) b03 b35 (bs _ _ b05)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · exact nr 0 1 4 (by decide) r01 r14 (rs _ _ r04)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · rcases cover 3 5 (by decide) with r35|b35
                            · exact nr 1 3 5 (by decide) r13 r35 (rs _ _ r15)
                            · exact nb 0 3 5 (by decide) b03 b35 (bs _ _ b05)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · rcases cover 3 5 (by decide) with r35|b35
                            · exact nr 2 3 5 (by decide) r23 r35 (rs _ _ r25)
                            · exact nb 0 3 5 (by decide) b03 b35 (bs _ _ b05)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
              · rcases cover 1 4 (by decide) with r14|b14
                · exact nr 0 1 4 (by decide) r01 r14 (rs _ _ r04)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
        · rcases cover 0 5 (by decide) with r05|b05
          · rcases cover 1 2 (by decide) with r12|b12
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · exact nr 0 1 5 (by decide) r01 r15 (rs _ _ r05)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
                · rcases cover 1 5 (by decide) with r15|b15
                  · exact nr 0 1 5 (by decide) r01 r15 (rs _ _ r05)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · exact nr 0 1 5 (by decide) r01 r15 (rs _ _ r05)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
                · rcases cover 1 5 (by decide) with r15|b15
                  · exact nr 0 1 5 (by decide) r01 r15 (rs _ _ r05)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · exact nr 0 1 5 (by decide) r01 r15 (rs _ _ r05)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
                · rcases cover 1 5 (by decide) with r15|b15
                  · exact nr 0 1 5 (by decide) r01 r15 (rs _ _ r05)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · exact nr 0 1 5 (by decide) r01 r15 (rs _ _ r05)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
                · rcases cover 1 5 (by decide) with r15|b15
                  · exact nr 0 1 5 (by decide) r01 r15 (rs _ _ r05)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
          · rcases cover 1 2 (by decide) with r12|b12
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 2 3 4 (by decide) r23 r34 (rs _ _ r24)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
  · rcases cover 0 2 (by decide) with r02|b02
    · rcases cover 0 3 (by decide) with r03|b03
      · rcases cover 0 4 (by decide) with r04|b04
        · rcases cover 0 5 (by decide) with r05|b05
          · rcases cover 1 2 (by decide) with r12|b12
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
          · rcases cover 1 2 (by decide) with r12|b12
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                  · exact nb 0 1 5 (by decide) b01 b15 (bs _ _ b05)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                  · exact nb 0 1 5 (by decide) b01 b15 (bs _ _ b05)
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                  · exact nb 0 1 5 (by decide) b01 b15 (bs _ _ b05)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                  · exact nb 0 1 5 (by decide) b01 b15 (bs _ _ b05)
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                  · exact nb 0 1 5 (by decide) b01 b15 (bs _ _ b05)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
                  · exact nb 0 1 5 (by decide) b01 b15 (bs _ _ b05)
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
                  · exact nb 0 1 5 (by decide) b01 b15 (bs _ _ b05)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
                  · exact nb 0 1 5 (by decide) b01 b15 (bs _ _ b05)
        · rcases cover 0 5 (by decide) with r05|b05
          · rcases cover 1 2 (by decide) with r12|b12
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                · exact nb 0 1 4 (by decide) b01 b14 (bs _ _ b04)
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · rcases cover 3 5 (by decide) with r35|b35
                            · exact nr 0 3 5 (by decide) r03 r35 (rs _ _ r05)
                            · exact nb 2 3 5 (by decide) b23 b35 (bs _ _ b25)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · rcases cover 3 5 (by decide) with r35|b35
                            · exact nr 0 3 5 (by decide) r03 r35 (rs _ _ r05)
                            · exact nb 1 3 5 (by decide) b13 b35 (bs _ _ b15)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                · exact nb 0 1 4 (by decide) b01 b14 (bs _ _ b04)
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · rcases cover 3 5 (by decide) with r35|b35
                            · exact nr 0 3 5 (by decide) r03 r35 (rs _ _ r05)
                            · exact nb 2 3 5 (by decide) b23 b35 (bs _ _ b25)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                · exact nb 0 1 4 (by decide) b01 b14 (bs _ _ b04)
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
                · exact nb 0 1 4 (by decide) b01 b14 (bs _ _ b04)
          · rcases cover 1 2 (by decide) with r12|b12
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                  · exact nb 0 1 5 (by decide) b01 b15 (bs _ _ b05)
                · exact nb 0 1 4 (by decide) b01 b14 (bs _ _ b04)
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · rcases cover 3 5 (by decide) with r35|b35
                            · rcases cover 4 5 (by decide) with r45|b45
                              · exact nr 1 4 5 (by decide) r14 r45 (rs _ _ r15)
                              · exact nb 0 4 5 (by decide) b04 b45 (bs _ _ b05)
                            · exact nb 2 3 5 (by decide) b23 b35 (bs _ _ b25)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                  · exact nb 0 1 5 (by decide) b01 b15 (bs _ _ b05)
                · exact nb 0 1 4 (by decide) b01 b14 (bs _ _ b04)
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · rcases cover 3 5 (by decide) with r35|b35
                            · exact nr 1 3 5 (by decide) r13 r35 (rs _ _ r15)
                            · rcases cover 4 5 (by decide) with r45|b45
                              · exact nr 1 4 5 (by decide) r14 r45 (rs _ _ r15)
                              · exact nb 0 4 5 (by decide) b04 b45 (bs _ _ b05)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · rcases cover 3 5 (by decide) with r35|b35
                            · exact nr 1 3 5 (by decide) r13 r35 (rs _ _ r15)
                            · exact nb 2 3 5 (by decide) b23 b35 (bs _ _ b25)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                  · exact nb 0 1 5 (by decide) b01 b15 (bs _ _ b05)
                · exact nb 0 1 4 (by decide) b01 b14 (bs _ _ b04)
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 0 2 3 (by decide) r02 r23 (rs _ _ r03)
                    · exact nb 1 2 3 (by decide) b12 b23 (bs _ _ b13)
                  · exact nb 0 1 5 (by decide) b01 b15 (bs _ _ b05)
                · exact nb 0 1 4 (by decide) b01 b14 (bs _ _ b04)
      · rcases cover 0 4 (by decide) with r04|b04
        · rcases cover 0 5 (by decide) with r05|b05
          · rcases cover 1 2 (by decide) with r12|b12
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · rcases cover 3 5 (by decide) with r35|b35
                            · exact nr 1 3 5 (by decide) r13 r35 (rs _ _ r15)
                            · exact nb 2 3 5 (by decide) b23 b35 (bs _ _ b25)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · rcases cover 3 5 (by decide) with r35|b35
                            · rcases cover 4 5 (by decide) with r45|b45
                              · exact nr 0 4 5 (by decide) r04 r45 (rs _ _ r05)
                              · exact nb 1 4 5 (by decide) b14 b45 (bs _ _ b15)
                            · exact nb 2 3 5 (by decide) b23 b35 (bs _ _ b25)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
              · exact nb 0 1 3 (by decide) b01 b13 (bs _ _ b03)
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · rcases cover 3 5 (by decide) with r35|b35
                            · exact nr 1 3 5 (by decide) r13 r35 (rs _ _ r15)
                            · rcases cover 4 5 (by decide) with r45|b45
                              · exact nr 0 4 5 (by decide) r04 r45 (rs _ _ r05)
                              · exact nb 2 4 5 (by decide) b24 b45 (bs _ _ b25)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
              · exact nb 0 1 3 (by decide) b01 b13 (bs _ _ b03)
          · rcases cover 1 2 (by decide) with r12|b12
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                  · exact nb 0 1 5 (by decide) b01 b15 (bs _ _ b05)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · rcases cover 3 5 (by decide) with r35|b35
                            · exact nr 1 3 5 (by decide) r13 r35 (rs _ _ r15)
                            · exact nb 0 3 5 (by decide) b03 b35 (bs _ _ b05)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                  · exact nb 0 1 5 (by decide) b01 b15 (bs _ _ b05)
              · exact nb 0 1 3 (by decide) b01 b13 (bs _ _ b03)
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · rcases cover 3 5 (by decide) with r35|b35
                            · exact nr 1 3 5 (by decide) r13 r35 (rs _ _ r15)
                            · exact nb 0 3 5 (by decide) b03 b35 (bs _ _ b05)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · rcases cover 3 5 (by decide) with r35|b35
                            · exact nr 1 3 5 (by decide) r13 r35 (rs _ _ r15)
                            · exact nb 0 3 5 (by decide) b03 b35 (bs _ _ b05)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                  · exact nb 0 1 5 (by decide) b01 b15 (bs _ _ b05)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 0 2 4 (by decide) r02 r24 (rs _ _ r04)
                      · exact nb 1 2 4 (by decide) b12 b24 (bs _ _ b14)
                  · exact nb 0 1 5 (by decide) b01 b15 (bs _ _ b05)
              · exact nb 0 1 3 (by decide) b01 b13 (bs _ _ b03)
        · rcases cover 0 5 (by decide) with r05|b05
          · rcases cover 1 2 (by decide) with r12|b12
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                · exact nb 0 1 4 (by decide) b01 b14 (bs _ _ b04)
              · exact nb 0 1 3 (by decide) b01 b13 (bs _ _ b03)
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 0 2 5 (by decide) r02 r25 (rs _ _ r05)
                        · exact nb 1 2 5 (by decide) b12 b25 (bs _ _ b15)
                · exact nb 0 1 4 (by decide) b01 b14 (bs _ _ b04)
              · exact nb 0 1 3 (by decide) b01 b13 (bs _ _ b03)
          · rcases cover 1 2 (by decide) with r12|b12
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                  · exact nb 0 1 5 (by decide) b01 b15 (bs _ _ b05)
                · exact nb 0 1 4 (by decide) b01 b14 (bs _ _ b04)
              · exact nb 0 1 3 (by decide) b01 b13 (bs _ _ b03)
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 1 3 4 (by decide) r13 r34 (rs _ _ r14)
                          · exact nb 0 3 4 (by decide) b03 b34 (bs _ _ b04)
                  · exact nb 0 1 5 (by decide) b01 b15 (bs _ _ b05)
                · exact nb 0 1 4 (by decide) b01 b14 (bs _ _ b04)
              · exact nb 0 1 3 (by decide) b01 b13 (bs _ _ b03)
    · rcases cover 0 3 (by decide) with r03|b03
      · rcases cover 0 4 (by decide) with r04|b04
        · rcases cover 0 5 (by decide) with r05|b05
          · rcases cover 1 2 (by decide) with r12|b12
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · rcases cover 3 5 (by decide) with r35|b35
                            · exact nr 0 3 5 (by decide) r03 r35 (rs _ _ r05)
                            · exact nb 2 3 5 (by decide) b23 b35 (bs _ _ b25)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · rcases cover 3 5 (by decide) with r35|b35
                            · exact nr 0 3 5 (by decide) r03 r35 (rs _ _ r05)
                            · rcases cover 4 5 (by decide) with r45|b45
                              · exact nr 0 4 5 (by decide) r04 r45 (rs _ _ r05)
                              · exact nb 1 4 5 (by decide) b14 b45 (bs _ _ b15)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · rcases cover 3 5 (by decide) with r35|b35
                            · exact nr 0 3 5 (by decide) r03 r35 (rs _ _ r05)
                            · exact nb 2 3 5 (by decide) b23 b35 (bs _ _ b25)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · rcases cover 3 5 (by decide) with r35|b35
                            · exact nr 0 3 5 (by decide) r03 r35 (rs _ _ r05)
                            · rcases cover 4 5 (by decide) with r45|b45
                              · exact nr 0 4 5 (by decide) r04 r45 (rs _ _ r05)
                              · exact nb 2 4 5 (by decide) b24 b45 (bs _ _ b25)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · rcases cover 3 5 (by decide) with r35|b35
                            · exact nr 0 3 5 (by decide) r03 r35 (rs _ _ r05)
                            · exact nb 1 3 5 (by decide) b13 b35 (bs _ _ b15)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · rcases cover 3 5 (by decide) with r35|b35
                            · exact nr 0 3 5 (by decide) r03 r35 (rs _ _ r05)
                            · exact nb 1 3 5 (by decide) b13 b35 (bs _ _ b15)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 2 3 4 (by decide) b23 b34 (bs _ _ b24)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
                        · rcases cover 3 4 (by decide) with r34|b34
                          · exact nr 0 3 4 (by decide) r03 r34 (rs _ _ r04)
                          · exact nb 1 3 4 (by decide) b13 b34 (bs _ _ b14)
            · exact nb 0 1 2 (by decide) b01 b12 (bs _ _ b02)
          · rcases cover 1 2 (by decide) with r12|b12
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                  · exact nb 0 1 5 (by decide) b01 b15 (bs _ _ b05)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                  · exact nb 0 1 5 (by decide) b01 b15 (bs _ _ b05)
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                  · exact nb 0 1 5 (by decide) b01 b15 (bs _ _ b05)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                      · rcases cover 2 5 (by decide) with r25|b25
                        · exact nr 1 2 5 (by decide) r12 r25 (rs _ _ r15)
                        · exact nb 0 2 5 (by decide) b02 b25 (bs _ _ b05)
                  · exact nb 0 1 5 (by decide) b01 b15 (bs _ _ b05)
            · exact nb 0 1 2 (by decide) b01 b12 (bs _ _ b02)
        · rcases cover 0 5 (by decide) with r05|b05
          · rcases cover 1 2 (by decide) with r12|b12
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                · exact nb 0 1 4 (by decide) b01 b14 (bs _ _ b04)
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                · exact nb 0 1 4 (by decide) b01 b14 (bs _ _ b04)
            · exact nb 0 1 2 (by decide) b01 b12 (bs _ _ b02)
          · rcases cover 1 2 (by decide) with r12|b12
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                  · exact nb 0 1 5 (by decide) b01 b15 (bs _ _ b05)
                · exact nb 0 1 4 (by decide) b01 b14 (bs _ _ b04)
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                    · rcases cover 2 4 (by decide) with r24|b24
                      · exact nr 1 2 4 (by decide) r12 r24 (rs _ _ r14)
                      · exact nb 0 2 4 (by decide) b02 b24 (bs _ _ b04)
                  · exact nb 0 1 5 (by decide) b01 b15 (bs _ _ b05)
                · exact nb 0 1 4 (by decide) b01 b14 (bs _ _ b04)
            · exact nb 0 1 2 (by decide) b01 b12 (bs _ _ b02)
      · rcases cover 0 4 (by decide) with r04|b04
        · rcases cover 0 5 (by decide) with r05|b05
          · rcases cover 1 2 (by decide) with r12|b12
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
              · exact nb 0 1 3 (by decide) b01 b13 (bs _ _ b03)
            · exact nb 0 1 2 (by decide) b01 b12 (bs _ _ b02)
          · rcases cover 1 2 (by decide) with r12|b12
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
                  · exact nb 0 1 5 (by decide) b01 b15 (bs _ _ b05)
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
                  · exact nb 0 1 5 (by decide) b01 b15 (bs _ _ b05)
              · exact nb 0 1 3 (by decide) b01 b13 (bs _ _ b03)
            · exact nb 0 1 2 (by decide) b01 b12 (bs _ _ b02)
        · rcases cover 0 5 (by decide) with r05|b05
          · rcases cover 1 2 (by decide) with r12|b12
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
                · exact nb 0 1 4 (by decide) b01 b14 (bs _ _ b04)
              · exact nb 0 1 3 (by decide) b01 b13 (bs _ _ b03)
            · exact nb 0 1 2 (by decide) b01 b12 (bs _ _ b02)
          · rcases cover 1 2 (by decide) with r12|b12
            · rcases cover 1 3 (by decide) with r13|b13
              · rcases cover 1 4 (by decide) with r14|b14
                · rcases cover 1 5 (by decide) with r15|b15
                  · rcases cover 2 3 (by decide) with r23|b23
                    · exact nr 1 2 3 (by decide) r12 r23 (rs _ _ r13)
                    · exact nb 0 2 3 (by decide) b02 b23 (bs _ _ b03)
                  · exact nb 0 1 5 (by decide) b01 b15 (bs _ _ b05)
                · exact nb 0 1 4 (by decide) b01 b14 (bs _ _ b04)
              · exact nb 0 1 3 (by decide) b01 b13 (bs _ _ b03)
            · exact nb 0 1 2 (by decide) b01 b12 (bs _ _ b02)
end A5.App

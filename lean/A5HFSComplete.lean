import A5HFSPhaseEdges
namespace A5.HFS
variable {V:Type} [DecidableEq V]
theorem phaseBipartite {G:Graph V}(sg:Simple G){U:List V}{n:Nat}(big:15≤n)(f:RimFrame G U n)(p:Phase f)
    (supp:∀x y,G x y→x∈U ∧ y∈U)(mid:exteriorSum f=n-2)(ban:¬Nonempty (Cycle G (n-1))):BipartiteOn G:=by
  let a:=f.a;let b:=f.b;let c:=f.c
  let col(t:V):Bool:=if t=a then true else if t=b then false else p.side t
  have ab:a≠b:=f.ne
  have ca:col a=true:=by simp [col]
  have cb:col b=false:=by simp [col,Ne.symm ab]
  have cr(x:V)(m:x∈c.s):col x=p.side x:=by
    have oa:a∉c.s:=f.oa;have ob:b∉c.s:=f.ob
    have xa:x≠a:=fun e=>oa (e ▸ m);have xb:x≠b:=fun e=>ob (e ▸ m);simp [col,xa,xb]
  have casesU(x:V)(m:x∈U):x=a ∨ x=b ∨ x∈c.s:=by simpa only [List.mem_cons] using f.part.mem_iff.mpr m
  have cut(x y:V)(mx:x∈c.s)(my:y∈c.s)(ed:G x y):p.side x≠p.side y:=by
    intro eq;cases sx:p.side x with
    | false=>exact noFalseEdge sg big f p mid ban mx my sx (sx ▸ eq.symm) ed
    | true=>
      let rev:=swapPair sg f;let r:=swapPhase sg p
      have mid':exteriorSum rev=n-2:=(Nat.add_comm ..).trans mid
      have sy:p.side y=true:=eq.symm.trans sx
      apply noFalseEdge sg big rev r mid' ban mx my _ _ ed
      · change (!p.side x)=false;rw [sx];rfl
      · change (!p.side y)=false;rw [sy];rfl
  refine ⟨col,?_⟩;intro x y ed
  obtain ⟨mx,my⟩:=supp _ _ ed
  rcases casesU x mx with rfl|rfl|xi <;> rcases casesU y my with rfl|rfl|yi
  · exact (sg.1 _ ed).elim
  · simp [ca,cb]
  · simp [ca,cr _ yi,p.sideA _ yi ed]
  · simp [ca,cb]
  · exact (sg.1 _ ed).elim
  · simp [cb,cr _ yi,p.sideB _ yi ed]
  · simp [ca,cr _ xi,p.sideA _ xi (sg.2 _ _ ed)]
  · simp [cb,cr _ xi,p.sideB _ xi (sg.2 _ _ ed)]
  · rw [cr _ xi,cr _ yi];exact cut _ _ xi yi ed
theorem evenCertified:EvenFiveInput V:=by
  intro G U sg _ supp big non _ f _ _ even mid
  apply Classical.byContradiction;intro ban
  obtain ⟨t,mt,st⟩:=someStitch sg big f ban
  rcases st with ⟨a,b⟩|⟨b,a⟩
  · obtain ⟨p⟩:=directedPhase sg big even f ban mid mt a b
    exact non (phaseBipartite sg big f p supp mid ban)
  · let g:=swapPair sg f
    have mid':exteriorSum g=U.length-2:=(Nat.add_comm ..).trans mid
    obtain ⟨p⟩:=directedPhase sg big even g ban mid' mt b a
    exact non (phaseBipartite sg big g p supp mid' ban)
theorem hfsFiveCertified:LemmaFiveInput V:=residualOne evenCertified
theorem hfsPenultimateCertified:DensePenultimateInput V:=penultimateOfLemmaFive hfsFiveCertified
#print axioms evenCertified
#print axioms hfsFiveCertified
#print axioms hfsPenultimateCertified
end A5.HFS

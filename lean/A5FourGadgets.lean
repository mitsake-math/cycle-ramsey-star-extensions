import A5PathGadgets
namespace A5.Components
variable {V:Type} [DecidableEq V]
theorem fourPerfectForm{G:Graph V}{T:List V}(nd:T.Nodup)(sz:T.length=4)(p:Perfect G T):
  ∃a b c d,a≠b ∧ c≠d ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧
  (∀x,x∈T ↔ x=a ∨ x=b ∨ x=c ∨ x=d) ∧ ∀x y,G x y ↔ Pair a b x y ∨ Pair c d x y:=by
  classical
  cases T with
  | nil=>simp at sz
  | cons a t=>
    have sg:=p.1;have mt:=p.2.2.1
    obtain ⟨b,ab⟩:=p.2.2.2 a List.mem_cons_self
    have ne:a≠b:=fun q=>sg.1 _ (q ▸ ab)
    have bt:b∈t:=(List.mem_cons.mp (p.2.1 _ _ ab).2).resolve_left (Ne.symm ne)
    let R:=t.erase b
    have size:R.length=2:=by change (t.erase b).length=2;rw [List.length_erase_of_mem bt];simp only [List.length_cons] at sz;omega
    obtain ⟨c,d,eq⟩:=pairExtract size
    have cm:c∈R:=by rw [eq];simp
    have dm:d∈R:=by rw [eq];simp
    have cl:=cellsSides nd bt c |>.mp cm;have dl:=cellsSides nd bt d |>.mp dm
    have cn:c≠d:=by have nr:R.Nodup:=(List.nodup_cons.mp nd).2.erase b;simpa [eq] using nr
    have parts(x:V):x∈a::t ↔ x=a ∨ x=b ∨ x=c ∨ x=d:=by
      constructor
      · intro m;by_cases xa:x=a;exact .inl xa;by_cases xb:x=b;exact .inr (.inl xb)
        have z:x∈R:=(cellsSides nd bt x).mpr ⟨m,xa,xb⟩
        rw [eq] at z;exact .inr (.inr (by simpa using z))
      · rintro (rfl|rfl|rfl|rfl);exact List.mem_cons_self;exact List.mem_cons_of_mem _ bt;exact cl.1;exact dl.1
    let D:=dropEdge G a b;have pd:=shrinkPerfect nd bt p ab
    obtain ⟨y,cy⟩:=pd.2.2.2 c cm
    have my:y∈R:=(pd.2.1 _ _ cy).2;rw [eq] at my
    have yd:y=d:=(show y=c ∨ y=d by simpa using my).resolve_left (fun q=>sg.1 _ (q ▸ cy.1))
    have cd:G c d:=yd ▸ cy.1
    refine ⟨a,b,c,d,ne,cn,Ne.symm cl.2.1,Ne.symm dl.2.1,Ne.symm cl.2.2,Ne.symm dl.2.2,parts,?_⟩
    intro x z;constructor
    · intro g
      have mem:=(parts x).mp (p.2.1 _ _ g).1;rcases mem with rfl|rfl|rfl|rfl
      · exact .inl (.inl ⟨rfl,mt _ _ _ g ab⟩)
      · exact .inl (.inr ⟨rfl,mt _ _ _ g (sg.2 _ _ ab)⟩)
      · exact .inr (.inl ⟨rfl,mt _ _ _ g cd⟩)
      · exact .inr (.inr ⟨rfl,mt _ _ _ g (sg.2 _ _ cd)⟩)
    · rintro ((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩));exact ab;exact sg.2 _ _ ab;exact cd;exact sg.2 _ _ cd
theorem familyFour(T:List V)(nd:T.Nodup)(sz:T.length=4):
    ∃F:List (Graph V),F.Nodup ∧ F.length=3 ∧ ∀G,G∈F ↔ Simple G ∧ Supported G T ∧ Perfect G T:=by
  refine ⟨perfects T nd,perfectsND nd,perfectCount 2 T nd sz,?_⟩
  intro G;rw [perfectsIff];exact ⟨fun p=>⟨p.1,p.2.1,p⟩,fun h=>h.2.2⟩
#print axioms fourPerfectForm
#print axioms familyFour
end A5.Components

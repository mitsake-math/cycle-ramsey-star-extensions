import A5ComponentProduct
namespace A5.Components
variable {V:Type} [DecidableEq V]
def starThree(T:List V)(b:V):Graph V:=fun x y=>x∈T ∧ y∈T ∧ x≠y ∧ (x=b ∨ y=b)
def IsPthree(G:Graph V)(T:List V):Prop:=∃b,b∈T ∧ G=starThree T b
omit [DecidableEq V] in
theorem starGood(T:List V)(b:V):Simple (starThree T b) ∧ Supported (starThree T b) T:=by
  refine ⟨⟨fun x e=>e.2.2.1 rfl,fun x y e=>⟨e.2.1,e.1,Ne.symm e.2.2.1,e.2.2.2.elim Or.inr Or.inl⟩⟩,fun x y e=>⟨e.1,e.2.1⟩⟩
theorem familyThree(T:List V)(nd:T.Nodup)(size:T.length=3):
    ∃F:List (Graph V),F.Nodup ∧ F.length=3 ∧ ∀G,G∈F ↔ Simple G ∧ Supported G T ∧ IsPthree G T:=by
  classical
  let F:=T.map (starThree T)
  have unique:F.Nodup:=by
    apply List.pairwise_map.mpr;apply nd.imp_of_mem;intro a b am bm ne e
    have ext:∃c,c∈T ∧ c≠a ∧ c≠b:=by
      apply Classical.byContradiction;intro no
      have sub:T⊆[a,b]:=by intro c cm;by_cases ca:c=a;simp [ca];by_cases cb:c=b;simp [cb];exact False.elim (no ⟨c,cm,ca,cb⟩)
      have c:=size_le nd sub;change T.length≤2 at c;omega
    obtain ⟨c,cm,ca,cb⟩:=ext
    have edge:starThree T a a c:=⟨am,cm,Ne.symm ca,.inl rfl⟩
    rw [e] at edge;exact edge.2.2.2.elim ne cb
  refine ⟨F,unique,by simpa [F] using size,?_⟩;intro G;constructor
  · intro m;obtain ⟨b,bm,rfl⟩:=List.mem_map.mp m;exact ⟨(starGood T b).1,(starGood T b).2,b,bm,rfl⟩
  · rintro ⟨_,_,b,bm,rfl⟩;exact List.mem_map.mpr ⟨b,bm,rfl⟩
theorem markedThree{T:List V}(nd:T.Nodup)(size:T.length=3){b:V}(bm:b∈T):
    ∃a c,a≠b ∧ a≠c ∧ b≠c ∧ ∀x,x∈T ↔ x=a ∨ x=b ∨ x=c:=by
  have le:(T.erase b).length=2:=by rw [List.length_erase_of_mem bm,size]
  obtain ⟨a,c,eq⟩:=pairExtract le
  have ne:a≠c:=by have h:=nd.erase b;simpa [eq] using h
  have ab:a≠b:=fun p=>by have t:=nd.not_mem_erase (a:=b);rw [eq] at t;exact t (by simp [p])
  have bc:b≠c:=fun p=>by have t:=nd.not_mem_erase (a:=b);rw [eq] at t;exact t (by simp [p])
  refine ⟨a,c,ab,ne,bc,?_⟩;intro x;constructor
  · intro m;by_cases xb:x=b;exact .inr (.inl xb)
    have u:=(List.mem_erase_of_ne xb).mpr m;rw [eq] at u
    rcases List.mem_cons.mp u with h|h;exact .inl h;exact .inr (.inr (List.mem_singleton.mp h))
  · rintro (rfl|rfl|rfl)
    · exact List.mem_of_mem_erase (show x∈T.erase b by rw [eq];simp)
    · exact bm
    · exact List.mem_of_mem_erase (show x∈T.erase b by rw [eq];simp)
omit [DecidableEq V] in
theorem starThreeEdges{T:List V}{a b c:V}(ab:a≠b)(bc:b≠c)(mem:∀x,x∈T ↔ x=a ∨ x=b ∨ x=c)(x y:V):
    starThree T b x y ↔ Pair a b x y ∨ Pair b c x y:=by
  constructor
  · rintro ⟨mx,my,ne,xb|yb⟩
    · subst x;rcases (mem y).mp my with ya|yb|yc
      · exact .inl (.inr ⟨rfl,ya⟩)
      · exact False.elim (ne yb.symm)
      · exact .inr (.inl ⟨rfl,yc⟩)
    · subst y;rcases (mem x).mp mx with xa|xb|xc
      · exact .inl (.inl ⟨xa,rfl⟩)
      · exact False.elim (ne xb)
      · exact .inr (.inr ⟨xc,rfl⟩)
  · rintro ((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)) <;> simp [starThree,mem,ab,bc,Ne.symm ab,Ne.symm bc]
#print axioms familyThree
#print axioms starThreeEdges
end A5.Components

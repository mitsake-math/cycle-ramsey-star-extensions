import A5BinomialCuts
import A5TrueWeight
namespace A5.TCount
variable {V:Type} [DecidableEq V]
def anchored (a:V) (l:List V) (s:Nat):List (List V):=(subs l s).map (a::·)
def rest (l u:List V):List V:=l.filter (fun v=>decide (v∉u))
omit [DecidableEq V] in
theorem anchoredNodup {a:V} {l:List V} {s:Nat} (nd:(a::l).Nodup):
    (anchored a l s).Nodup:=mapDistinct (fun _ _ e=>List.cons.inj e|>.2) (subsNodup (List.nodup_cons.mp nd).2 s)
theorem balancedBinom (s:Nat):2*binom (s+s+1) s=binom ((s+1)+(s+1)) (s+1):=by
  have sym:binom (s+s+1) s=binom (s+s+1) (s+1):=by
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using binomSym s (s+1)
  rw [show s+1+(s+1)=(s+s+1)+1 by omega]
  change 2*binom (s+s+1) s=binom (s+s+1) s+binom (s+s+1) (s+1);omega
omit [DecidableEq V] in
theorem anchoredSize {a:V} {l u:List V} {s:Nat} (h:u∈anchored a l s):
    u.length=s+1 ∧ a∈u ∧ u.Sublist (a::l):=by
  obtain ⟨v,m,rfl⟩:=List.mem_map.mp h
  have sound:=subsSound m
  exact ⟨by simp [sound.2],List.mem_cons_self ..,sound.1.cons₂ _⟩
theorem anchoredCanonical {a:V} {l u:List V} {s:Nat} (nd:(a::l).Nodup) (h:u∈anchored a l s):
    (a::l).filter (fun x=>decide (x∈u))=u:=by
  obtain ⟨v,m,rfl⟩:=List.mem_map.mp h
  obtain ⟨no,nl⟩:=List.nodup_cons.mp nd
  have q:l.filter (fun i=>decide (i∈a::v))=l.filter (fun i=>decide (i∈v)):=by
    apply List.filter_congr;intro i mi;have ne:i≠a:=fun z=>no (z ▸ mi);simp [ne]
  rw [List.filter_cons_of_pos (by simp),q,subsCanonical nl m]
theorem anchoredPart (H:Host V) {a:V} {l u:List V} {s:Nat} (eq:H.all=a::l)
    (size:l.length=s+s+1) (h:u∈anchored a l s):
    Nonempty (Split V (s+1) (s+1)):=by
  have c:=anchoredSize h
  have nu:=H.nd;rw [eq] at nu
  let z:=rest (a::l) u
  have zr:z.Nodup:=nu.sublist List.filter_sublist
  have mem (v:V):v∈z ↔ v∉u:=by have mv:=H.full v;rw [eq] at mv;simp [z,rest,mv]
  have plen:=cutLength (a::l) (fun v=>decide (v∈u))
  rw [anchoredCanonical nu h] at plen
  have eql:(a::l).filter (fun i=> !(decide (i∈u)))=z:=by simp [z,rest]
  rw [eql,c.1,List.length_cons,size] at plen
  exact ⟨⟨u,z,c.1,by omega,c.2.2.nodup nu,zr,mem⟩⟩
theorem anchoredFields (H:Host V) {a:V} {l u:List V} {s:Nat} (eq:H.all=a::l)
    (size:l.length=s+s+1) (h:u∈anchored a l s):
    ∃p:Split V (s+1) (s+1),p.u=u ∧ p.x=rest H.all u:=by
  have c:=anchoredSize h
  have nu:=H.nd;rw [eq] at nu
  let z:=rest (a::l) u
  have zr:z.Nodup:=nu.sublist List.filter_sublist
  have mem (v:V):v∈z ↔ v∉u:=by have mv:=H.full v;rw [eq] at mv;simp [z,rest,mv]
  have plen:=cutLength (a::l) (fun v=>decide (v∈u));rw [anchoredCanonical nu h] at plen
  have eql:(a::l).filter (fun i=> !(decide (i∈u)))=z:=by simp [z,rest]
  rw [eql,c.1,List.length_cons,size] at plen
  exact ⟨⟨u,z,c.1,by omega,c.2.2.nodup nu,zr,mem⟩,rfl,by rw [eq]⟩
theorem canonSide (H:Host V) {a:V} {l u:List V} {s:Nat} (eq:H.all=a::l)
    (nu:u.Nodup) (mu:a∈u) (lu:u.length=s+1):
    ∃v,v∈anchored a l s ∧ ∀i,i∈v ↔ i∈u:=by
  let f (x:V):=decide (x∈u)
  let vs:=l.filter f
  let key:=a::vs
  have full (x:V):x∈a::l:=eq ▸ H.full x
  have mm (x:V):x∈key ↔ x∈u:=by
    by_cases ia:x=a
    · subst x;simp [key,mu]
    have ml:x∈l:=(List.mem_cons.mp (full _)).resolve_left ia
    simp [key,vs,f,ia,ml]
  have nd: key.Nodup:=by
    have q:=H.nd;rw [eq] at q
    obtain ⟨na,nl⟩:=List.nodup_cons.mp q
    exact List.nodup_cons.mpr ⟨fun h=>na (List.mem_filter.mp h).1,nl.sublist List.filter_sublist⟩
  have cap:=size_le nd (w:=u) (fun i mi=>(mm i).mp mi)
  have bot:=size_le nu (w:=key) (fun i mi=>(mm i).mpr mi)
  have len:key.length=vs.length+1:=rfl
  have vl:vs.length=s:=by omega
  have m:vs∈subs l s:=vl ▸ subsFilter l f
  exact ⟨key,List.mem_map.mpr ⟨vs,m,rfl⟩,mm⟩
theorem anchoredExt {a:V} {l u v:List V} {s:Nat} (nd:(a::l).Nodup) (mu:u∈anchored a l s) (mv:v∈anchored a l s)
    (same:∀x,x∈u ↔ x∈v):u=v:=by
  rw [←anchoredCanonical nd mu,←anchoredCanonical nd mv]
  apply List.filter_congr;intro x _;simp only [decide_eq_decide];exact same x
#print axioms anchoredFields
#print axioms canonSide
end A5.TCount


import A5AnchoredParts
namespace A5.TCount
variable {V:Type} [DecidableEq V]
def Codes (all:List V) (a:V) (l:List V) (s:Nat) : List (List V×Option (Mark V)):=
  (anchored a l s).flatMap (fun u=>(allMarks u (rest all u)).map (fun e=>(u,e)))
def represents (all:List V) (k:Nat) (u:List V) (e:Option (Mark V)) (R B:Graph V):Prop:=
  ∃p:Split V (2*k-1) (2*k-1),p.u=u ∧ p.x=rest all u ∧ compatible p e R B
theorem memCodes (all:List V) (a:V) (l:List V) (s:Nat) (u:List V) (e:Option (Mark V)):
    (u,e)∈Codes all a l s ↔ u∈anchored a l s ∧ e∈allMarks u (rest all u):=by
  constructor
  · rintro h;obtain ⟨v,mv,m⟩:=List.mem_flatMap.mp h;obtain ⟨z,mz,c⟩:=List.mem_map.mp m
    obtain ⟨rfl,rfl⟩:=Prod.mk.inj c;exact ⟨mv,mz⟩
  · rintro ⟨uok,eok⟩;exact List.mem_flatMap.mpr ⟨u,uok,List.mem_map.mpr ⟨e,eok,rfl⟩⟩
omit [DecidableEq V] in
theorem marksOK {q m:Nat} (p:Split V q m) (e:Option (Mark V)): e∈allMarks p.u p.x ↔ OK p e:=by
  cases e with|none=>simp [allMarks,OK]|some a=>exact memSomeAllMarks _ _ _
theorem splitOfKey (H:Host V) {a:V} {l u:List V} {k:Nat} (hk:1≤k) (ord:H.all=a::l)
    (len:l.length=(2*k-2)+(2*k-2)+1) (m:u∈anchored a l (2*k-2)):
    ∃p:Split V (2*k-1) (2*k-1),p.u=u ∧ p.x=rest H.all u:=by
  have eq:2*k-1=(2*k-2)+1:=by omega
  rw [eq];exact anchoredFields H ord len m
theorem codesNodup (H:Host V) {a:V} {l:List V} {k:Nat} (hk:1≤k) (ord:H.all=a::l)
    (len:l.length=(2*k-2)+(2*k-2)+1):(Codes H.all a l (2*k-2)).Nodup:=by
  have nd:=H.nd;rw [ord] at nd
  refine List.pairwise_flatMap.mpr ⟨?_,?_⟩
  · intro u mu
    obtain ⟨p,pu,px⟩:=splitOfKey H hk ord len mu
    apply mapDistinct (fun e g eq=>congrArg Prod.snd eq)
    rw [←px,←pu];exact allMarksNodup p.nu p.nx
  · refine (anchoredNodup nd).imp (fun uv a' ma b' mb e=>uv ?_)
    obtain ⟨_,_,rfl⟩:=List.mem_map.mp ma;obtain ⟨_,_,rfl⟩:=List.mem_map.mp mb
    exact congrArg Prod.fst e
omit [DecidableEq V] in
theorem fieldsExt {q m:Nat} {p z:Split V q m} (u:p.u=z.u) (x:p.x=z.x) : p=z:=by
  cases p;cases z;simp_all
omit [DecidableEq V] in
theorem realizeShape {R B:Graph V} {k:Nat} (hk:1≤k) (p:Split V (2*k-1) (2*k-1))
    (e:Option (Mark V)) (ok:OK p e) (c:compatible p e R B) : ∃t:TShape R B k,t.p=p:=by
  obtain ⟨z,eq⟩:=anyMarkShape hk p e ok
  refine ⟨⟨p,z.c,z.d,?_,?_⟩,rfl⟩
  · exact fun i j same r=>z.pure _ _ (by rw [eq];exact same) ((c.1 _ _).mp r)
  · exact fun i j mi mj b=>z.cross _ _ (by rw [eq];exact mi) (by rw [eq];exact mj) ((c.2 _ _).mp b)
omit [DecidableEq V] in
theorem sameShape {R B:Graph V} {k:Nat} (t:TShape R B k) (p:Split V (2*k-1) (2*k-1))
    (mm:∀v,v∈p.u ↔ v∈t.p.u):∃z:TShape R B k,z.p=p:=by
  refine ⟨⟨p,t.c,t.d,?_,?_⟩,rfl⟩
  · intro i j h;exact t.pure _ _ (((mm i).symm.trans h).trans (mm j))
  · intro i j mi mj b;apply t.cross _ _ ((mm _).mp mi) _ b
    exact (t.p.mem _).mpr (fun z=>(p.mem _).mp mj ((mm _).mpr z))
omit [DecidableEq V] in
theorem flipShape {F R B:Graph V} {k:Nat} (o:Old F R B) (t:TShape R B k)
    (p:Split V (2*k-1) (2*k-1)) (mm:∀v,v∈p.u ↔ v∈t.p.x):∃z:TShape R B k,z.p=p:=by
  classical
  have neg (v:V):(v∈p.u ↔ v∉t.p.u):=(mm v).trans (t.p.mem _)
  refine ⟨⟨p,t.d,t.c,?_,?_⟩,rfl⟩
  · intro i j h r;apply t.pure _ _ _ r
    have ne: (i∉t.p.u ↔ j∉t.p.u):=((neg _).symm.trans h).trans (neg _)
    exact ⟨fun mi=>Classical.byContradiction (fun nj=>(ne.mpr nj) mi),fun mj=>Classical.byContradiction (fun ni=>(ne.mp ni) mj)⟩
  · intro i j mi mj b
    have ju:j∈t.p.u:=Classical.byContradiction (fun n=>(p.mem _).mp mj ((neg j).mpr n))
    have h:=t.cross j i ju ((mm i).mp mi) (o.2.1.2 _ _ b)
    exact ⟨h.2,h.1⟩
theorem oneAnchor (H:Host V) {a:V} {l:List V} {k:Nat} (hk:2≤k) (ord:H.all=a::l)
    (len:l.length=(2*k-2)+(2*k-2)+1) {F R B:Graph V} (o:Old F R B) (t:TShape R B k):
    ∃u,u∈anchored a l (2*k-2) ∧ ∃p:Split V (2*k-1) (2*k-1),
      p.u=u ∧ p.x=rest H.all u ∧ ∃z:TShape R B k,z.p=p:=by
  by_cases am:a∈t.p.u
  · obtain ⟨u,mu,side⟩:=canonSide (s:=2*k-2) H ord t.p.nu am (by rw [t.p.lu];omega)
    obtain ⟨p,pu,px⟩:=splitOfKey H (by omega:k≥1) ord len mu
    exact ⟨u,mu,p,pu,px,sameShape t p (fun v=>by rw [pu];exact side v)⟩
  · obtain ⟨u,mu,side⟩:=canonSide (s:=2*k-2) H ord t.p.nx ((t.p.mem _).mpr am) (by rw [t.p.lx];omega)
    obtain ⟨p,pu,px⟩:=splitOfKey H (by omega:k≥1) ord len mu
    exact ⟨u,mu,p,pu,px,flipShape o t p (fun v=>by rw [pu];exact side v)⟩
end A5.TCount


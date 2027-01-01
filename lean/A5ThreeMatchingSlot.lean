import A5MatchingSupportCount
namespace A5.Components
variable {V:Type} [DecidableEq V]
theorem threeMatchingB(H:Host V){G:Graph V}(sg:Simple G)(mt:MatchingEdges G)(sz:(supportKey H.all G).length=6):TestB G 3:=by
  classical
  let S:=supportKey H.all G;have nd:S.Nodup:=H.nd.filter _
  have live(x:V):x∈S ↔ Active G x:=by simp [S,supportLive,H.full]
  have other(l:List V)(le:l.length<6):∃x∈S,x∉l:=by
    apply Classical.byContradiction;intro no;have sub:S⊆l:=fun x m=>Classical.byContradiction (fun h=>no ⟨x,m,h⟩)
    have c:=size_le nd sub;change S.length=6 at sz;omega
  obtain ⟨a,ma,_⟩:=other [] (by simp);obtain ⟨b,ab⟩:=(live a).mp ma
  have ba:=sg.2 _ _ ab;have abn:a≠b:=fun h=>sg.1 _ (h ▸ ab)
  have mb: b∈S:=(live b).mpr ⟨a,ba⟩
  obtain ⟨z,mz,out⟩:=other [a,b] (by simp)
  have za:z≠a ∧ z≠b:=by simpa using out
  obtain ⟨t,zt⟩:=(live z).mp mz;have tz:=sg.2 _ _ zt
  have tan:t≠a:=fun eq=>za.2 (mt a z b (eq ▸ tz) ab)
  have tbn:t≠b:=fun eq=>za.1 (mt b z a (eq ▸ tz) ba)
  have tzn:t≠z:=fun eq=>sg.1 _ (eq ▸ tz)
  have tm:t∈S:=(live t).mpr ⟨z,tz⟩
  obtain ⟨d,md,outd⟩:=other [a,b,z,t] (by simp)
  have dn:d≠a ∧ d≠b ∧ d≠z ∧ d≠t:=by simpa using outd
  obtain ⟨e,de⟩:=(live d).mp md;have ed:=sg.2 _ _ de
  have en:e≠a ∧ e≠b ∧ e≠z ∧ e≠t ∧ e≠d:=
    ⟨fun q=>dn.2.1 (mt a d b (q ▸ ed) ab),fun q=>dn.1 (mt b d a (q ▸ ed) ba),
     fun q=>dn.2.2.2 (mt z d t (q ▸ ed) zt),fun q=>dn.2.2.1 (mt t d z (q ▸ ed) tz),fun q=>sg.1 _ (q ▸ ed)⟩
  have em:e∈S:=(live e).mpr ⟨d,ed⟩
  let L:=[e,d,t,z,a,b]
  have nl:L.Nodup:=by simp [L,en.1,en.2.1,en.2.2.1,en.2.2.2.1,en.2.2.2.2,dn.1,dn.2.1,dn.2.2.1,dn.2.2.2,tan,tbn,tzn,za.1,za.2,abn]
  have cover:S⊆L:=by
    have sub:L⊆S:=by intro x mx;simp [L] at mx;rcases mx with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    exact fullBySize nl nd sub (by change 6=S.length;exact sz.symm)
  let D:=dropEdge (dropEdge G z t) d e
  have left(x y:V)(h:D x y):x∈[a,b]:=by
    have raw:=h.1.1;have cl: x∈L:=cover ((live x).mpr ⟨y,raw⟩)
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at cl
    rcases cl with rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim (h.2 (.inr ⟨rfl,mt _ _ _ raw ed⟩))
    · exact False.elim (h.2 (.inl ⟨rfl,mt _ _ _ raw de⟩))
    · exact False.elim (h.1.2 (.inr ⟨rfl,mt _ _ _ raw tz⟩))
    · exact False.elim (h.1.2 (.inl ⟨rfl,mt _ _ _ raw zt⟩))
    · simp
    · simp
  have sd:=simpleDrop (simpleDrop sg z t) d e
  have xab:D a b:=⟨⟨ab,by simp [Pair,Ne.symm za.1,Ne.symm tan]⟩,by simp [Pair,Ne.symm dn.1,Ne.symm en.1]⟩
  refine ⟨z,t,d,e,[a,b],by simp [abn],rfl,out,by simp [tan,tbn],by simp [dn.1,dn.2.1],by simp [en.1,en.2.1],Ne.symm dn.2.2.1,Ne.symm en.2.2.1,zt,de,fun x y h=>⟨left x y h,left y x (sd.2 _ _ h)⟩,?_⟩
  intro f inv x y mx my;have eq:=inv a b xab
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mx my;rcases mx with rfl|rfl <;> rcases my with rfl|rfl <;> simp_all
theorem threeMatchingDegree(H:Host V){n:Nat}(hn:6≤n)(ord:H.all.length=CriticalSize n 3)
    (range:¬(n%2=1 ∧ n<9)){G:Graph V}(sg:Simple G)(ok:Feasible G n 3)(sz:(supportKey H.all G).length=6):Maximum G n 6 4:=by
  classical
  have h:=feasibleSupport H (k:=3) (by decide) hn ord range sg ok
  obtain ⟨rank,mt⟩:=h.2 sz
  have cap:H.all.length=(n-1)+2:=by unfold CriticalSize at ord;split at ord <;> omega
  have ns:¬SmallSupport G (n-1):=by rw [smallByKey H];omega
  have low:¬LowR H G 3:=by unfold LowR;omega
  have br:BridgedR H G 3:=((rankFeasibility H sg (by decide) hn ord range).mp ok).resolve_left low
  have sl:InSlot H G 3:=⟨br,.inr (threeMatchingB H sg mt sz)⟩
  have ex:¬(n%2=1 ∧ n=3*3 ∧ Single G):=fun q=>by have c:=singleSupport H q.2.2;omega
  have d:=numericalDegree H sg (by decide) hn ord range ex ok;simpa [layerD,ns,sl] using d
#print axioms threeMatchingDegree
end A5.Components

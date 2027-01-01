import A5BridgeRootRetraction
namespace A5.BridgeTree
open Components TCount
set_option linter.unusedSectionVars false
variable {V:Type} [DecidableEq V]
noncomputable def block (G:Graph V)(r:V)(S:List V):List V:=by
  classical exact S.filter (fun x=>decide (Stable G r x))
theorem memBlock (G:Graph V)(r x:V)(S:List V):x∈block G r S ↔ x∈S ∧ Stable G r x:=by classical simp [block]
theorem blockAnchored (G:Graph V)(r:V)(l:List V):block G r (r::l)∈keysOf r l:=by
  classical
  have h:Stable G r r:=fun _ _=>.refl
  have e:block G r (r::l)=r::l.filter (fun x=>decide (Stable G r x)):=by simp [block,h]
  apply keyIff.mpr;simp only [e,List.length_cons,Nat.add_sub_cancel]
  exact List.mem_map.mpr ⟨_,subsFilter l _,rfl⟩
structure Rooted (G:Graph V)(S K:List V):Prop where
  robust:ConnectedOn (OnSet G K) K ∧ ¬HasBridge (OnSet G K)
  branch:Branches G K (rest S K)
theorem actualBlock {G:Graph V}(sg:Simple G){S:List V}(sp:Supported G S)(con:ConnectedOn G S)
    {r:V}(mr:r∈S):Rooted G S (block G r S):=by
  have m: r∈block G r S:=(memBlock ..).mpr ⟨mr,fun _ _=>.refl⟩
  have bs:=canonicalBranches sg sp con mr (fun x=>memBlock G r x S) (fun _=>restIff)
  exact ⟨coreRobust sg sp bs m (fun _ q=>((memBlock ..).mp q).2) (fun _=>restIff),bs⟩
theorem assembledConnected {G:Graph V}(sg:Simple G){r:V}{S K:List V}(d:Rooted G S K)(rk:r∈K):ConnectedOn G S:=by
  have paths(x:V)(m:x∈S):Walk G r x:=by
    have into(u:V)(um:u∈K):Walk G r u:=walkMap (fun _ _ e=>e.2.2) ((connectedIff (simpleOnSet sg K) K).mp d.robust.1 r u rk um)
    by_cases xm:x∈K
    · exact into x xm
    obtain ⟨a,u,_,uk,edge,path⟩:=d.branch.exists_attach x (restIff.mpr ⟨m,xm⟩)
    exact ((into u uk).step (sg.2 _ _ edge)).concat ((walkMap (fun _ _ e=>e.2.2) path).flip sg)
  exact (connectedIff sg S).mpr (fun x y mx my=>((paths x mx).flip sg).concat (paths y my))
theorem assemblyFiber {G:Graph V}(sg:Simple G){r:V}{l:List V}(sp:Supported G (r::l))(nd:(r::l).Nodup)(X:Key r l):
    Rooted G (r::l) X.val ↔ ConnectedOn G (r::l) ∧ block G r (r::l)=X.val:=by
  have root:=(anchoredSize (valid X)).2.1
  constructor
  · intro d;refine ⟨assembledConnected sg d root,?_⟩
    classical
    have hh:=blockIff sg sp d.branch d.robust (fun _=>restIff) (incl X) root
    rw [←anchoredCanonical nd (valid X)]
    unfold block;apply List.filter_congr
    intro x m;apply decide_eq_decide.mpr;exact ⟨fun h=>(hh x).mpr ⟨m,h⟩,fun k=>((hh x).mp k).2⟩
  · rintro ⟨co,h⟩;rw [←h];exact actualBlock sg sp co (List.mem_cons_self ..)
#print axioms actualBlock
#print axioms assemblyFiber
end A5.BridgeTree

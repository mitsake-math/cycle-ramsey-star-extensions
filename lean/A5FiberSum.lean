import A5RankConvex
namespace A5
namespace Fib
set_option grind.warning false
variable {V:Type} [DecidableEq V]

def labels (f:V→V) : List V→List V
  | []=>[]
  | a::l=>if f a∈labels f l then labels f l else f a::labels f l
theorem labelsNodup (f:V→V) (l:List V):(labels f l).Nodup:=by
  induction l with
  | nil=>exact .nil
  | cons a l ih=>unfold labels;split;exact ih;exact List.nodup_cons.mpr ⟨by assumption,ih⟩
theorem labelsMem (f:V→V) (l:List V) (x:V):x∈labels f l ↔ ∃a,a∈l ∧ f a=x:=by
  induction l with
  | nil=>simp [labels]
  | cons a l ih=>
    unfold labels;split
    · rename_i had;rw [ih];constructor
      · rintro ⟨b,m,e⟩;exact ⟨b,by simp [m],e⟩
      · rintro ⟨b,m,e⟩;rcases List.mem_cons.mp m with rfl|m
        · exact ih.mp (e ▸ had)
        · exact ⟨b,m,e⟩
    · rw [List.mem_cons,ih];constructor
      · rintro (rfl|⟨b,m,e⟩);exact ⟨a,by simp,rfl⟩;exact ⟨b,by simp [m],e⟩
      · rintro ⟨b,m,e⟩;rcases List.mem_cons.mp m with rfl|m;exact .inl e.symm;exact .inr ⟨b,m,e⟩

def fiber (f:V→V) (l:List V) (t:V):=l.filter (fun x=>decide (f x=t))
@[simp] theorem fiberMem {f:V→V} {l:List V} {x t:V}:x∈fiber f l t ↔ x∈l ∧ f x=t:=by simp [fiber]
omit [DecidableEq V] in
theorem sumZero (l:List V):sumOn l (fun _=>0)=0:=by induction l <;> simp_all [sumOn]
theorem sumOneMark (l:List V) (nd:l.Nodup) (t:V) (z:Nat) :
    sumOn l (fun i=>if t=i then z else 0)=(if t∈l then z else 0) :=by
  induction l with
  | nil=>simp [sumOn]
  | cons a l ih=>
    obtain ⟨nin,nl⟩:=List.nodup_cons.mp nd
    change (if t=a then z else 0)+sumOn l _=_
    rw [ih nl];by_cases e:t=a <;> simp_all

theorem sumFibers (l labs:List V) (nl:labs.Nodup) (f:V→V) (cover:∀i,i∈l → f i∈labs) (g:V→Nat):
    sumOn labs (fun t=>sumOn (fiber f l t) g)=sumOn l g :=by
  induction l with
  | nil=>change sumOn labs (fun _=>0)=0;exact sumZero _
  | cons a l ih=>
    have h (t:V):sumOn (fiber f (a::l) t) g=(if f a=t then g a else 0)+sumOn (fiber f l t) g:=by
      by_cases e:f a=t <;> simp [fiber,e,sumOn]
    rw [sumCong labs (fun t _=>h t),sumAdd,sumOneMark labs nl,if_pos (cover a (by simp)),ih (fun i m=>cover i (by simp [m]))];rfl

omit [DecidableEq V] in
theorem sumMonotone (l:List V) (f g:V→Nat) (b:∀x,x∈l → f x≤g x):sumOn l f≤sumOn l g:=by
  induction l with
  | nil=>exact Nat.le_refl _
  | cons a l ih=>exact Nat.add_le_add (b a (by simp)) (ih (fun x m=>b x (by simp [m])))
omit [DecidableEq V] in
theorem sumOnes (l:List V):sumOn l (fun _=>1)=l.length:=by induction l <;> simp_all [sumOn,Nat.add_comm]
theorem sumFiberSizes (l:List V) (f:V→V) :
    sumOn (labels f l) (fun i=>(fiber f l i).length)=l.length:=by
  have k:=sumFibers l (labels f l) (labelsNodup ..) f (fun i m=>(labelsMem ..).mpr ⟨i,m,rfl⟩) (fun _=>1)
  simpa only [sumOnes] using k

theorem fiberDensity {G:Graph V} (sg:Simple G) {f:V→V} (inv:Invariant G f) (l:List V):
    edgeCount G l≤sumOn (labels f l) (fun i=>pairsN (fiber f l i).length) :=by
  have deg (t x:V) (m:x∈fiber f l t) : degOn G x (fiber f l t)=degOn G x l:=by
    apply congrArg List.length
    simp only [fiber,List.filter_filter];apply List.filter_congr
    intro y _
    by_cases e:G x y
    · have ft:f y=t:=(inv _ _ e).symm.trans (fiberMem.mp m).2;simp [flagEdge,e,ft]
    · simp [flagEdge,e]
  let L:=labels f l
  have eq (t:V):sumOn (fiber f l t) (fun x=>degOn G x l)=2*edgeCount G (fiber f l t):=by
    rw [←handshake G sg];exact sumCong _ (fun i m=>(deg t i m).symm)
  have k:=sumFibers l L (labelsNodup ..) f (fun i m=>(labelsMem ..).mpr ⟨i,m,rfl⟩) (fun x=>degOn G x l)
  rw [handshake G sg,sumCong L (fun i _=>eq i)] at k
  have two (w:List V) (a:V→Nat):sumOn w (fun i=>2*a i)=2*sumOn w a:=by
    have c:=sumAdd w a a;simpa only [Nat.two_mul] using c
  rw [two] at k
  have z:=sumMonotone L (fun i=>edgeCount G (fiber f l i)) _ (fun i _=>edgesBound G (fiber f l i))
  change edgeCount G l≤sumOn L _;omega
#print axioms fiberDensity
end Fib
end A5



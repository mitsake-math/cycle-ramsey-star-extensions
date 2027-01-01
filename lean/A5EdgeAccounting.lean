import A5RamseyClosure
namespace A5
set_option grind.warning false
variable {V : Type}
noncomputable def degOn (G : Graph V) (t : V) (l : List V) : Nat := (l.filter (flagEdge G t)).length
def sumOn (l : List V) (f : V→Nat) := (l.map f).sum

@[simp] theorem degNil (G : Graph V) (t : V) : degOn G t []=0 := rfl
theorem degCons (G : Graph V) (a b : V) (l : List V) :
    degOn G a (b::l)=(if flagEdge G a b then 1 else 0)+degOn G a l := by
  cases h : flagEdge G a b <;> simp [degOn,List.filter_cons,h,Nat.add_comm]
theorem degreeAppend (G : Graph V) (a : V) (l r : List V) : degOn G a (l++r)=degOn G a l+degOn G a r:=by
  simp [degOn]
theorem degPerm (G : Graph V) (a : V) {l w : List V} (p : l.Perm w) : degOn G a l=degOn G a w :=
  (p.filter (flagEdge G a)).length_eq
theorem flagSymm (G : Graph V) (s : Simple G) (a b : V) : flagEdge G a b=flagEdge G b a := by
  classical
  simp only [flagEdge,decide_eq_decide];exact ⟨s.2 _ _,s.2 _ _⟩
theorem edgesPerm (G : Graph V) (s : Simple G) {l w : List V} (p : l.Perm w) : edgeCount G l=edgeCount G w := by
  induction p with
  | nil => rfl
  | cons x p ih => change degOn G x _+_=degOn G x _+_;rw [degPerm G x p,ih]
  | swap a b l =>
    change degOn G b (a::l)+(degOn G a l+edgeCount G l)=degOn G a (b::l)+(degOn G b l+edgeCount G l)
    rw [degCons,degCons,flagSymm G s b a];omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sumAdd (l : List V) (f g : V→Nat) : sumOn l (fun t => f t+g t)=sumOn l f+sumOn l g := by
  induction l with
  | nil => rfl
  | cons x l ih => change f x+g x+sumOn l _=f x+sumOn l f+(g x+sumOn l g);rw [ih];omega
theorem sumCong (l : List V) {f g : V→Nat} (e : ∀ t,t∈l → f t=g t) : sumOn l f=sumOn l g := by
  apply congrArg List.sum; exact List.map_congr_left e
theorem sumConstantLe (l : List V) (f : V→Nat) (k : Nat) (b : ∀ t,t∈l → f t≤k) : sumOn l f≤l.length*k := by
  induction l with
  | nil => simp [sumOn]
  | cons t l ih =>
    have w := ih (fun i mi => b i (by simp [mi])); have h := b t (by simp)
    change f t+sumOn l f≤(l.length+1)*k;rw [Nat.add_mul];omega
theorem indicatorSum (G : Graph V) (s : Simple G) (a : V) (l : List V) :
    sumOn l (fun t => if flagEdge G t a then 1 else 0)=degOn G a l := by
  induction l with
  | nil => rfl
  | cons x l ih => change (if flagEdge G x a then 1 else 0)+sumOn l _=degOn G a (x::l);rw [degCons,←ih,flagSymm G s x a]
theorem handshake (G : Graph V) (s : Simple G) (l : List V) :
    sumOn l (fun t => degOn G t l)=2*edgeCount G l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have f : flagEdge G a a=false := by simpa [flagEdge] using s.1 a
    change degOn G a (a::l)+sumOn l (fun t => degOn G t (a::l))=2*(degOn G a l+edgeCount G l)
    rw [degCons,f]
    have x := sumCong l (fun t _ => degCons G t a l)
    rw [x,sumAdd,indicatorSum G s,ih];simp;omega
theorem edgesAppend (G : Graph V) (l r : List V) :
    edgeCount G (l++r)=edgeCount G l+edgeCount G r+sumOn l (fun t => degOn G t r) := by
  induction l with
  | nil => simp [edgeCount,sumOn]
  | cons a l ih =>
    change degOn G a (l++r)+edgeCount G (l++r)=degOn G a l+edgeCount G l+edgeCount G r+(degOn G a r+sumOn l _)
    rw [degreeAppend,ih];omega

/-- Exact doubled edge cost of removing a whole batch of vertices. -/
theorem batchCost (G : Graph V) (s : Simple G) {U E C : List V} (p : (E++C).Perm U) :
    2*edgeCount G U=2*edgeCount G C+sumOn E (fun t => degOn G t U+degOn G t C) := by
  have h (t : V) : degOn G t U = degOn G t E+degOn G t C := (degPerm G t p).symm.trans (degreeAppend G t E C)
  have eq := sumCong E (f:=fun t => degOn G t U+degOn G t C) (g:=fun t => (degOn G t E+degOn G t C)+degOn G t C)
    (fun t _ => congrArg (· + degOn G t C) (h t))
  rw [eq,sumAdd,sumAdd,handshake G s,←edgesPerm G s p,edgesAppend];omega
#print axioms batchCost
end A5


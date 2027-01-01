import A5BinomialCuts
import A5Density
namespace A5.ColourWords
inductive Hue | red | blue | wild deriving DecidableEq
def words : Nat→List (List Hue)
| 0=>[[]]
| n+1=>(words n).map (.red::·)++(words n).map (.blue::·)++(words n).map (.wild::·)
def nWild (l:List Hue):Nat:=(l.filter (·==.wild)).length
theorem memWords (l:List Hue) (n:Nat):l∈words n ↔ l.length=n:=by
  induction n generalizing l with
  | zero=>simp [words]
  | succ n ih=>
    cases l with
    | nil=>simp [words]
    | cons a q=>cases a <;> simp [words,ih]
theorem wordsND (n:Nat):(words n).Nodup:=by
  induction n with
  | zero=>simp [words]
  | succ n ih=>
    have part(c:Hue):((words n).map (c::·)).Nodup:=mapDistinct (fun _ _ e=>List.cons.inj e|>.2) ih
    unfold List.Nodup at *
    simp only [words,List.pairwise_append]
    refine ⟨⟨part _,part _,?_⟩,part _,?_⟩
    · intro x mx y my eq;simp only [List.mem_map] at mx my;obtain ⟨_,_,rfl⟩:=mx;obtain ⟨_,_,rfl⟩:=my;cases eq
    · intro x mx y my eq;rcases List.mem_append.mp mx with m|m <;> simp only [List.mem_map] at m my <;> obtain ⟨_,_,rfl⟩:=m <;> obtain ⟨_,_,rfl⟩:=my <;> cases eq
def weight (w:Nat)(c:List Hue):Nat:=w^nWild c
private theorem plusSum (a b:List Nat):(a++b).sum=a.sum+b.sum:=by induction a with|nil=>simp|cons x l ih=>simp [ih,Nat.add_assoc]
private theorem timesSum (l:List Nat)(w:Nat):(l.map (w*·)).sum=w*l.sum:=by induction l with|nil=>simp|cons a t ih=>simp [ih,Nat.mul_add]
theorem wordsWeight (w n:Nat):((words n).map (weight w)).sum=(2+w)^n:=by
  induction n with
  | zero=>simp [words,weight,nWild]
  | succ n ih=>
    have wild (l:List Hue):weight w (.wild::l)=w*weight w l:=by simp [weight,nWild,Nat.pow_succ,Nat.mul_comm]
    have rd (l:List Hue):weight w (.red::l)=weight w l:=by simp [weight,nWild]
    have bl (l:List Hue):weight w (.blue::l)=weight w l:=by simp [weight,nWild]
    simp only [words,List.map_append,List.map_map,Function.comp_def,rd,bl,wild,plusSum]
    rw [show ((words n).map (fun l=>w*weight w l))=((words n).map (weight w)).map (w*·) by simp [List.map_map,Function.comp_def],timesSum,ih,Nat.pow_succ];rw [Nat.mul_comm ((2+w)^n),Nat.add_mul];omega
variable {V:Type}
def edges : List V→List (V×V)
| []=>[]
| a::l=>l.map (a,·)++edges l
theorem edgeLength (l:List V):(edges l).length=pairsN l.length:=by induction l with|nil=>rfl|cons a l ih=>simp [edges,pairsN,ih]
def hit (a b:V) (e:V×V):Prop:=Pair e.1 e.2 a b
theorem hitSymm (a b:V)(e:V×V):hit a b e ↔ hit b a e:=by unfold hit Pair; constructor <;> rintro (⟨x,y⟩|⟨x,y⟩) <;> first | exact .inl ⟨y,x⟩ | exact .inr ⟨y,x⟩
theorem keyMem {l:List V} {e:V×V} (m:e∈edges l):e.1∈l ∧ e.2∈l:=by
  induction l with
  | nil=>simp [edges] at m
  | cons a l ih=>
    rcases List.mem_append.mp m with h|h
    · obtain ⟨q,mq,rfl⟩:=List.mem_map.mp h;exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ mq⟩
    · obtain ⟨u,v⟩:=ih h;simp [u,v]
theorem keys:{l:List V}→l.Nodup→(edges l).Pairwise (fun e f=>¬hit e.1 e.2 f)
| [],_=>by simp [edges]
| a::l,n=>by
  have ⟨na,nd⟩:=List.nodup_cons.mp n
  simp only [edges,List.pairwise_append,List.pairwise_map]
  refine ⟨nd.imp (fun {x y} h t=>?_),keys nd,?_⟩
  · rcases t with ⟨_,t⟩|⟨t,s⟩
    · exact h t
    · exact h (s.trans t)
  · intro x hx y hy t;obtain ⟨x,m,rfl⟩:=List.mem_map.mp hx;obtain ⟨i,j⟩:=keyMem hy
    rcases t with ⟨e,_⟩|⟨e,_⟩
    · change a=y.1 at e;exact na (e.symm ▸ i)
    · change a=y.2 at e;exact na (e.symm ▸ j)
theorem keyNe {l:List V}(nd:l.Nodup){e:V×V} (m:e∈edges l):e.1≠e.2:=by
  induction l with
  | nil=>simp [edges] at m
  | cons a l ih=>
    have ⟨na,nl⟩:=List.nodup_cons.mp nd
    rcases List.mem_append.mp m with h|h
    · obtain ⟨x,mx,rfl⟩:=List.mem_map.mp h;change a≠x;exact fun e=>na (e.symm ▸ mx)
    · exact ih nl h
theorem keyCovers {l:List V} {a b:V} (am:a∈l)(bm:b∈l)(ne:a≠b):∃ e∈edges l,hit a b e:=by
  induction l with
  | nil=>simp at am
  | cons c l ih=>
    rcases List.mem_cons.mp am with rfl|ma
    · have mb: b∈l:=(List.mem_cons.mp bm).resolve_left (Ne.symm ne)
      exact ⟨(a,b),List.mem_append_left _ (List.mem_map.mpr ⟨b,mb,rfl⟩),.inl ⟨rfl,rfl⟩⟩
    · rcases List.mem_cons.mp bm with rfl|mb
      · exact ⟨(b,a),List.mem_append_left _ (List.mem_map.mpr ⟨a,ma,rfl⟩),.inr ⟨rfl,rfl⟩⟩
      · obtain ⟨e,me,h⟩:=ih ma mb;exact ⟨e,List.mem_append_right _ me,h⟩
end A5.ColourWords

import A5FreeWeight
namespace A5.ColourWords
variable {V:Type}
private theorem allBlueWeight (w n:Nat):weight w (List.replicate n Hue.blue)=1:=by simp [weight,nWild]
private theorem hasBlue (n:Nat):List.replicate n Hue.blue∈words n:=(memWords ..).mpr (by simp)
def activeWords (n:Nat):List (List Hue):=(words n).filter (fun z=> z != List.replicate n Hue.blue)
def choices (roots:List V)(n:Nat):List (Option (V×List Hue)):=none::roots.flatMap (fun r=>(activeWords n).map (fun c=>some (r,c)))
def crossWeight (w:Nat):Option (V×List Hue)→Nat | none=>1 | some (_,c)=>weight w c
private theorem sumCat (x y:List Nat):(x++y).sum=x.sum+y.sum:=by induction x with|nil=>simp|cons a l ih=>simp [ih,Nat.add_assoc]
private theorem cutOneWeight (l:List (List Hue)) (n:Nat) (w:Nat)(nd:l.Nodup) (mem:List.replicate n Hue.blue∈l):
    ((l.filter (fun z=>z != List.replicate n Hue.blue)).map (weight w)).sum+1=(l.map (weight w)).sum:=by
  induction l with
  | nil=>simp at mem
  | cons a l ih=>
    obtain ⟨na,nn⟩:=List.nodup_cons.mp nd
    by_cases eq:a=List.replicate n Hue.blue
    · subst a
      have keep:l.filter (fun z=>z != List.replicate n Hue.blue)=l:=by
        apply List.filter_eq_self.mpr;intro z mz;have ne:z≠List.replicate n Hue.blue:=fun h=>na (h ▸ mz);simpa using ne
      simp [keep,allBlueWeight,Nat.add_comm]
    · have inc:List.replicate n Hue.blue∈l:=(List.mem_cons.mp mem).resolve_left (Ne.symm eq)
      have sub:=ih nn inc
      simp [List.filter_cons,eq,beq_iff_eq,Ne.symm eq] at *;omega
theorem activeWeight (n w:Nat):((activeWords n).map (weight w)).sum=(2+w)^n-1:=by
  have p:=cutOneWeight (words n) n w (wordsND n) (hasBlue n);rw [wordsWeight] at p;unfold activeWords;omega
theorem totalCrossWeight (roots:List V)(n w:Nat):
    ((choices roots n).map (crossWeight w)).sum=1+roots.length*((2+w)^n-1):=by
  let f(r:V):=(activeWords n).map (fun c=>some (r,c))
  have part (r:V):((f r).map (crossWeight w)).sum=(2+w)^n-1:=by
    simpa [f,List.map_map,crossWeight,Function.comp_def] using activeWeight n w
  have tot:((roots.flatMap f).map (crossWeight w)).sum=roots.length*((2+w)^n-1):=by
    induction roots with
    | nil=>simp
    | cons a l ih=>simp [sumCat,part,ih,Nat.add_mul,Nat.add_comm]
  change 1+((roots.flatMap f).map (crossWeight w)).sum=_;rw [tot]
theorem choiceND (roots:List V)(nd:roots.Nodup)(n:Nat):(choices roots n).Nodup:=by
  let f(r:V):=(activeWords n).map (fun c=>some (r,c))
  have nda:(activeWords n).Nodup:=(wordsND n).sublist List.filter_sublist
  have nf(r:V):(f r).Nodup:=by
    change ((activeWords n).map (fun c=>some (r,c))).Nodup
    apply mapDistinct _ nda
    intro x y e;exact congrArg Prod.snd (Option.some.inj e)
  have cat:(roots.flatMap f).Nodup:=by
    induction roots with
    | nil=>simp
    | cons r l ih=>
      obtain ⟨nr,nl⟩:=List.nodup_cons.mp nd
      refine List.pairwise_append.mpr ⟨nf r,ih nl,?_⟩
      intro x mx y my eq
      obtain ⟨z,_,rfl⟩:=List.mem_map.mp mx
      obtain ⟨r',m,zz⟩:=List.mem_flatMap.mp my
      obtain ⟨t,_,rfl⟩:=List.mem_map.mp zz;have er:r=r':=congrArg Prod.fst (Option.some.inj eq);exact nr (er.symm ▸ m)
  change (none::roots.flatMap f).Nodup
  refine List.nodup_cons.mpr ⟨?_,cat⟩;intro h;obtain ⟨r,_,m⟩:=List.mem_flatMap.mp h;obtain ⟨_,_,e⟩:=List.mem_map.mp m;cases e
#print axioms totalCrossWeight
end A5.ColourWords

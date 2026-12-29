import QuaternaryA4118.SliceBounds.Three
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace SliceBounds
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}


variable {T X : List V} {D U : List PV} {v P : V} {N : Int}

def Level (C : Code) (n k : Int) := ∀ {T : List V} {D : List PV},
    Rays C T → T.Pairwise Sep → Basis T D → (D.length:Int) ≤ n → (T.length:Int) ≤ k

theorem restrictRank (g : Basis T D) (h : Basis X U) (sub : ∀ v, v ∈ X → v ∈ T)
    (f : ∀ v, v ∈ X → Orth v P) (p : Lit T P) : (U.length:Int)+1 ≤ (D.length:Int) := by
  obtain ⟨v,hv,o⟩ := p
  have k := snoc U (v,P) h.good o (fun q hq => h.rows _ hq _ f)
  have a := g.maximal k (by
    intro q hq z hz
    rcases last_mem U (v,P) q hq with m|m
    · exact h.rows q m _ (fun _ t => hz _ (sub _ t))
    rw [m]; exact hz _ hv)
  rw [appendOne,Int.natCast_succ] at a
  exact a

theorem zeros (r : Rays C T) : (∃ v, v ∈ T ∧ Zero v) ∨ (∀ v, v ∈ T → Sep nullV v) := by
  induction T with
  | nil => exact .inr (fun _ e => nomatch e)
  | cons v T ih =>
    rcases r _ (.head _) with h|⟨x,y,_,_,f,e,a⟩
    · exact .inl ⟨_,.head _,h⟩
    rcases ih (fun _ g => r _ (.tail _ g)) with ⟨z,h,k⟩|k
    · exact .inl ⟨_,.tail _ h,k⟩
    right; intro u hu
    cases hu with
    | tail _ d => exact k _ d
    | head =>
      obtain ⟨i,hi,n,_⟩ := spare f f f
      refine sepRev ⟨probe i (coord i x),fun d => shines f e hi n.symm ((a _).mp ?_)⟩
      rw [diff_eq,null_left] at d
      exact tmove d ⟨0,rfl⟩

theorem litCost (r : Rays C T) (s : T.Pairwise Sep) (g : Basis T D) (k : (D.length:Int) ≤ n+1)
    (l : Level C n N) (p : Lit T P) : (T.length:Int)-N ≤ lsum T (nz P) := by
  obtain ⟨X,h,f,t⟩ := chargeProbe (T:=T) P s
  obtain ⟨U,b⟩ := basis X
  have d := restrictRank g b (fun _ a => (f _ a).1) (fun _ a => (f _ a).2) p
  have m := l (fun v hv => r _ (f v hv).1) h b (by zlin zle_trans d k)
  zlin zadd_le_add t m

theorem someQuiet {a b c : Nat} (r : Rays C T) (hv : v ∈ T) (hi : i < 11)
    (ha : a < 4) (hb : b < 4) (hc : c < 4) (x : a ≠ b) (y : a ≠ c) (z : b ≠ c) :
    Orth v (probe i a) ∨ Orth v (probe i b) ∨ Orth v (probe i c) := by
  obtain ⟨p,q,h⟩ := thinBlock r hv hi
  have avoid : ∀ {d}, d < 4 → d = p ∨ d = q ∨ Orth v (probe i d) := by
    intro d hd
    cases a : Nat.beq d p with
    | true => exact .inl (nbeq_eq a)
    | false =>
      cases e : Nat.beq d q with
      | true => exact .inr (.inl (nbeq_eq e))
      | false => exact .inr (.inr (h _ hd (nbeq_ne a) (nbeq_ne e)))
  rcases avoid ha with u|u|u
  case inr.inr => exact .inl u
  all_goals
    rcases avoid hb with j|j|j
    case inr.inr => exact .inr (.inl j)
    all_goals
      rcases avoid hc with l|l|l
      all_goals first | exact .inr (.inr l) | exact False.elim (x (u.trans j.symm)) |
        exact False.elim (y (u.trans l.symm)) | exact False.elim (z (j.trans l.symm))

theorem sumQuiet (o : ∃ v, v ∈ T ∧ Zero v) (p q r : V)
    (h : ∀ v, v ∈ T → Orth v p ∨ Orth v q ∨ Orth v r) :
    lsum T (nz p)+lsum T (nz q)+lsum T (nz r)+2 ≤ 2*(T.length:Int) := by
  obtain ⟨v,hv,z⟩ := o
  have a := singleNN hv (f:=fun u => 2-(nz p u+nz q u+nz r u)) (by
    intro u hu
    rcases h _ hu with e|e|e
    · rw [nzO e]; zlin zadd_le_add (nzBounds q u).2 (nzBounds r u).2
    · rw [nzO e]; zlin zadd_le_add (nzBounds p u).2 (nzBounds r u).2
    rw [nzO e]; zlin zadd_le_add (nzBounds p u).2 (nzBounds q u).2)
  rw [lsum_sub,lsum_const,lsum_add,lsum_add,nzO (z p),nzO (z q),nzO (z r)] at a
  zlin a

theorem withZero (hc : Valid C) (l : Level C n N) (r : Rays C T) (s : T.Pairwise Sep)
    (g : Basis T D) (k : (D.length:Int) ≤ n+1) (o : ∃ v, v ∈ T ∧ Zero v)
    (m : 3 < (T.length:Int)) : (T.length:Int) ≤ 3*N-2 := by
  obtain ⟨i,a,b,c,hi,ha,hb,hc',x,y,z,p,q,t⟩ := three hc r s m
  have w := sumQuiet o _ _ _ (fun _ hv => someQuiet r hv hi ha hb hc' x y z)
  zlin zadd_le_add w (zadd_le_add (litCost r s g k l p)
    (zadd_le_add (litCost r s g k l q) (litCost r s g k l t)))

theorem upLevel (hc : Valid C) (l : Level C n N) (a : 3 ≤ 3*N-2) : Level C (n+1) (3*N-2) := by
  intro T D r s g k
  rcases zle_or_lt (T.length:Int) 3 with u|u
  · exact zle_trans u a
  rcases zeros r with o|o
  · exact withZero hc l r s g k o u
  have b : Basis (nullV::T) D := by
    refine ⟨g.good,fun _ h _ y => g.rows _ h _ (fun _ j => y _ (.tail _ j)),?_⟩
    intro z h v hv
    cases hv with
    | head => exact zero _
    | tail _ t => exact g.full _ h _ t
  have p : Rays C (nullV::T) := by
    intro v hv; cases hv with
    | head => exact .inl zero
    | tail _ t => exact r _ t
  have t := withZero hc l p (.cons o s) b k ⟨_,.head _,zero⟩ (by
    change (3:Int) < (T.length:Int)+1; apply zlt_of_add_one_le; zlin zadd_le_add (zadd_one_le_of_lt u) zzero_le_one)
  change (T.length:Int)+1 ≤ _ at t
  zlin zadd_le_add t zzero_le_one

theorem level1 (C : Code) : Level C 1 3 := fun _ s g k => zle_trans (g.size s) (pow_mono (n:=1) k)
theorem level2 (hc : Valid C) : Level C 2 7 := upLevel hc (level1 C) (by decide)
theorem level3 (hc : Valid C) : Level C 3 19 := upLevel hc (level2 hc) (by decide)
theorem level4 (hc : Valid C) : Level C 4 55 := upLevel hc (level3 hc) (by decide)
end
end SliceBounds
#print axioms SliceBounds.restrictRank
#print axioms SliceBounds.zeros
#print axioms SliceBounds.litCost
#print axioms SliceBounds.someQuiet
#print axioms SliceBounds.sumQuiet
#print axioms SliceBounds.withZero
#print axioms SliceBounds.upLevel
#print axioms SliceBounds.level1
#print axioms SliceBounds.level2
#print axioms SliceBounds.level3
#print axioms SliceBounds.level4

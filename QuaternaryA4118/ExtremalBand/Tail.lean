import QuaternaryA4118.ExtremalBand.Forest
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace ExtremalBand
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace
noncomputable section

variable {C A B : Code} {i j k : Nat} {x y : W} {d b p t m e r : Int}

variable {D U : List PV} {R T : List V} {s k' : Int}

theorem psize (u : Piece A B p t m e r) : e = 0 ∨ 3 ≤ m := by
  cases u with
  | pair => exact .inl rfl
  | tri => exact .inl rfl
  | @tail n r j c v _ _ _ =>
    cases c with
    | @path x B n w =>
      cases n with
      | zero => exact .inl rfl
      | succ n =>
        cases n with
        | zero => exact False.elim (v.2 rfl rfl)
        | succ n => exact .inr (by simp only [Int.natCast_succ]; zlin znn_ofNat n)
    | @cycle x y B n hx d hy e w c =>
      exact .inr (by simp only [Int.natCast_succ]; zlin znn_ofNat n)

theorem fsize (u : Forest B p t m e r) : e = 0 ∨ 3 ≤ m := by
  induction u with
  | nil => exact .inl rfl
  | cons _ z f ih =>
    rcases psize z.shape with v|v
    · rcases ih with k|k
      · exact .inl (by rw [v,k]; rfl)
      exact .inr (by zlin zadd_le_add z.nn.2.2.1 k)
    exact .inr (by zlin zadd_le_add v f.totals.nn.2.2.1)

theorem sixPressure (v : Model C B d b p t m e r D U R T) (g : count C = 108)
    (u : Border108 C) (c : cc C = 6) :
    42 ≤ 6*d+2*b+2*t+m ∧ 38 ≤ 10*d+2*b+m := by
  have w : W2 C = 4 := by
    rcases u.1 with q|q
    · exact q.2
    exact absurd (c.symm.trans q.1) (by decide)
  have a : Top C := ⟨v.valid,v.mass57,v.no,by rw [g,c,w]; rfl⟩
  exact a.pressure4 w v.trace v.rank.parts

theorem wide108 : Wide108 := by
  intro C B d b p t m e r D U R T v g u _ _ y
  obtain ⟨c,_,_,i,j,k,_⟩ := y
  have a := (sixPressure v g u c).2
  rw [i,j,k] at a
  exact absurd a (by decide)

theorem tailSize (h : Border C d b p t m e r k' s) (k : k' = 24) (w : 2 ≤ e)
    (l : 3 ≤ m) (s5 : 5 ≤ s) : d+b ≤ 7 := by
  have r' := h.budget.1
  have lo := h.lower; rw [k] at lo
  have y := zmul_le_mul_left (by decide : (0:Int) ≤ 3) lo
  rw [r'] at y
  rcases zle_or_lt e 3 with z|z
  · have a := zle_trans (h.shortRank z) (show 34 ≤ 34 from zle_refl _)
    rcases zle_or_lt r 0 with q|q
    · zlin zadd_le_add (zadd_le_add y (zmul_le_mul_left (by decide : (0:Int) ≤ 3) q)) (zadd_le_add w l)
    have eq : 3*(p+t+m) = 60+d+b+m+e := by lin_eq r'
    have lim : p+t+m ≤ 24 := by zlin zadd_le_add a (zmul_le_mul_left (by decide : (0:Int) ≤ 2) s5)
    have lim' := zmul_le_mul_left (by decide : (0:Int) ≤ 3) lim; rw [eq] at lim'
    zlin zadd_le_add lim' (zadd_le_add l w)
  rcases zle_or_lt r 1 with q|q
  · rcases zle_or_lt m 3 with u|u
    · exact False.elim (absurd (zle_trans (zadd_one_le_of_lt z) (zle_trans h.cost u)) (by decide))
    zlin zadd_le_add (zadd_le_add y (zmul_le_mul_left (by decide : (0:Int) ≤ 3) q))
      (zadd_le_add (zadd_one_le_of_lt z) (zadd_one_le_of_lt u))
  have a := zle_trans (zmul_le_mul_left (by decide : (0:Int) ≤ 3) (zadd_one_le_of_lt q)) h.points
  zlin zadd_le_add (zadd_le_add y h.edges) (zle_trans (by decide : (5:Int) ≤ 6) a)

theorem tail108 : Tail108 := by
  intro C B d b p t m e r D U R T v g u _ h y
  obtain ⟨c,s,_,w,k,_,_⟩ := y
  have x := (sixPressure v g u c).2
  have l := (fsize v.rank.parts).resolve_left (fun z => by rw [z] at w; exact absurd w (by decide))
  have a := tailSize h k w l (zle_of_eq s.symm)
  have hd2 : d ≤ 2 := by zlin zadd_le_add a h.b5
  have m' := (h.large (zle_of_eq s.symm)).1
  exact absurd (show (38:Int) ≤ 35 by
    zlin zadd_le_add (zadd_le_add x m') (zadd_le_add a (zmul_le_mul_left (by decide : (0:Int) ≤ 8) hd2))) (by decide)

end
end ExtremalBand
#print axioms ExtremalBand.psize
#print axioms ExtremalBand.fsize
#print axioms ExtremalBand.sixPressure
#print axioms ExtremalBand.wide108
#print axioms ExtremalBand.tailSize
#print axioms ExtremalBand.tail108

import QuaternaryA4118.SliceBounds.Moment
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace SliceBounds
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}


variable {T : List V} {U : List PV}

theorem pricedEffort (hc : Valid C) (r : Rays C T) (s : T.Pairwise Sep) (g : Basis T U)
    (k : (U.length:Int) ≤ 4) :
    ((T.length:Int)-19)*units (active T) ≤ lsum T effort := by
  unfold effort units; rw [lsum_S,← S_mul]; apply S_le; intro i _
  rw [lsum_S,← S_mul]; apply S_le; intro b _
  unfold EdgeProfiles.active
  cases e : decide (0 < lsum T (nz (probe i b))) with
  | false =>
    rw [ind_false,rmul_zero]; exact lsum_nonneg (fun _ _ => (nzBounds _ _).1)
  | true =>
    rw [ind_true,rmul_one]
    rcases silentOr T (probe i b) with t|t
    · have l := of_decide_eq_true e
      rw [lsum_congr (g:=fun _ => 0) (fun _ h => nzO (t _ h)),lsum_zero] at l
      exact absurd l (zlt_irrefl _)
    exact litCost r s g k (level3 hc) t

theorem cost18 (r : Rays C T) (h : ∀ v, v ∈ T → Orth v centerV) (o : nullV ∈ T) :
    lsum T effort ≤ 18*((T.length:Int)-1) := by
  have u : ∀ v, v ∈ T → 0 ≤ 18-effort v := by
    intro v hv
    rcases r v hv with z|⟨x,y,_,_,f,e,t⟩
    · have l : effort v = 0 := S_eq_zero (fun _ _ => S_eq_zero (fun _ _ => nzO (z _)))
      rw [l]; decide
    have d : effort v = effort (radical x y) := by
      apply S_congr; intro i _
      apply S_congr; intro b _
      rcases orthoOr v (probe i b) with j|j
      · rw [nzO j,nzO ((t _).mp j)]
      rw [nzN j,nzN (fun l => j ((t _).mpr l))]
    have p := (t _).mp (h _ hv)
    rw [d]
    rcases values f e with c|c
    · unfold Orth radical at p
      rw [symmetric,centerDot,c] at p
      exact absurd p (notTriGap 7 22 (by decide) (by decide))
    have q := edgeCost f e (.inl rfl)
    rw [c] at q; zlin q
  have g := singleNN o u
  have l : effort nullV = 0 := S_eq_zero (fun _ _ => S_eq_zero (fun _ _ => nzO (zero _)))
  rw [l,lsum_sub,lsum_const] at g
  zlin g

theorem capMask (a : 26 ≤ n) (q : (2*n-18)*w ≤ 36*n) : w ≤ 27 := by
  rcases zle_or_lt w 27 with b|b
  · exact b
  have h : 0 ≤ 2*n-18 := by
    zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) a) (by decide : (18:Int) ≤ 2*26)
  have r := zle_trans (zmul_le_mul_left h (zadd_one_le_of_lt b)) q
  exact absurd (show (20*26:Int) ≤ 18*28 by zlin zadd_le_add r (zmul_le_mul_left (by decide : (0:Int) ≤ 20) a)) (by decide)
end
end SliceBounds
#print axioms SliceBounds.pricedEffort
#print axioms SliceBounds.cost18
#print axioms SliceBounds.capMask

import QuaternaryA4118.Peeling.High
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Peeling
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells
noncomputable section



theorem table29 : allN 12 (fun c => allN 29 (fun w => allN 12 (fun t => allN 12 (fun u =>
    ptOK (c : Int) (w : Int) (t : Int) (u : Int))))) = true := by decide +kernel

theorem pt29_get {c w t u : Nat} (hc : c < 12) (hw : w < 29) (ht : t < 12) (hu : u < 12) :
    ptOK (c : Int) (w : Int) (t : Int) (u : Int) = true :=
  allN_sound 12 _ (allN_sound 12 _ (allN_sound 29 _ (allN_sound 12 _ table29 c hc) w hw) t ht) u hu

theorem core28 {C : Code} (hc : IsCode 4 11 8 C) (h57 : mass C = 57) (no16 : No16 C)
    (hw28 : W2 C ≤ 28) :
    ∃ x0, x0 ∈ C ∧ (∀ x, x ∈ C → tx C x ≤ tx C x0) ∧ tx C x0 ≤ cc C ∧
      2 * ((cc C - tx C x0) * (tx C x0 - 2)) ≤ W2 C ∧
      (cc C - sval (cc C) (W2 C) (tx C x0)) *
          (3 * cc C * cc C - 15 * cc C - W2 C - tx C x0 * (tx C x0 - 2)) ≤
        sval (cc C) (W2 C) (tx C x0) * (4 * W2 C - (cc C - tx C x0) * (tx C x0 - 2)) := by
  have hw0 := W2_nonneg hc h57 no16
  have hc0 := cc_nonneg C
  have hc1 := cc_le C
  have hne : C ≠ [] := fun h => by
    rw [h] at h57; exact absurd h57 (by decide)
  obtain ⟨x0, hx0, hmax⟩ := exists_max' (tx C) hne
  have ht0 := tx_nonneg C x0
  have htc := tx_le_cc C x0
  have l0 := lam_lb hc h57 no16 hx0
  have hxw : 2 * ((cc C - tx C x0) * (tx C x0 - 2)) ≤ W2 C :=
    zle_trans (zmul_le_mul_left (show (0:Int) ≤ 2 by decide) l0) (lam_W hc h57 no16 x0)
  obtain ⟨cn, hcn0⟩ := (znn_iff _).1 hc0
  obtain ⟨wn, hwn0⟩ := (znn_iff _).1 hw0
  obtain ⟨tn, htn0⟩ := (znn_iff _).1 ht0
  have hcn : cc C = (cn : Int) := hcn0
  have hwn : W2 C = (wn : Int) := hwn0
  have htn : tx C x0 = (tn : Int) := htn0
  have hcn12 : cn < 12 := nat_lt_of 11 hcn hc1
  have hwn29 : wn < 29 := nat_lt_of 28 hwn hw28
  have htn12 : tn < 12 := nat_lt_of 11 htn (zle_trans htc hc1)
  have hpt : ∀ x, x ∈ C → ptOK (cc C) (W2 C) (tx C x0) (tx C x) = true := by
    intro x hx
    obtain ⟨un, hun0⟩ := (znn_iff _).1 (tx_nonneg C x)
    have hun : tx C x = (un : Int) := hun0
    have hun12 : un < 12 := nat_lt_of 11 hun (zle_trans (tx_le_cc C x) hc1)
    rw [hcn, hwn, htn, hun]
    exact pt29_get hcn12 hwn29 htn12 hun12
  have P0 := pt_dec (hpt x0 hx0) htc
  have I1 := ineq1 hc h57 no16 hx0 hmax (sval (cc C) (W2 C) (tx C x0)) P0.1 P0.2.1
    (fun x hx hok => (pt_dec (hpt x hx) htc).2.2 hok)
  rw [BB_eq] at I1
  exact ⟨x0, hx0, hmax, htc, hxw, I1⟩

theorem nat29 {C : Code} (hc : IsCode 4 11 8 C) (h57 : mass C = 57) (no16 : No16 C)
    (hw28 : W2 C ≤ 28) (x0 : W) :
    ∃ cn wn tn : Nat, cc C = (cn : Int) ∧ W2 C = (wn : Int) ∧ tx C x0 = (tn : Int) ∧
      cn < 12 ∧ wn < 29 ∧ tn < 12 := by
  obtain ⟨cn, hcn0⟩ := (znn_iff _).1 (cc_nonneg C)
  obtain ⟨wn, hwn0⟩ := (znn_iff _).1 (W2_nonneg hc h57 no16)
  obtain ⟨tn, htn0⟩ := (znn_iff _).1 (tx_nonneg C x0)
  have hcn : cc C = (cn : Int) := hcn0
  have hwn : W2 C = (wn : Int) := hwn0
  have htn : tx C x0 = (tn : Int) := htn0
  exact ⟨cn, wn, tn, hcn, hwn, htn, nat_lt_of 11 hcn (cc_le C), nat_lt_of 28 hwn hw28,
    nat_lt_of 11 htn (zle_trans (tx_le_cc C x0) (cc_le C))⟩

def bound110 (c w t : Int) : Bool :=
  !(decide (t ≤ c) && decide (w + 22 ≤ 4 * c) && decide (2 * ((c - t) * (t - 2)) ≤ w) &&
      decide ((c - sval c w t) * (3 * c * c - 15 * c - w - t * (t - 2)) ≤
        sval c w t * (4 * w - (c - t) * (t - 2)))) ||
    decide ((c = 6 ∧ w ≤ 2 ∧ t = 6) ∨ (c = 8 ∧ w = 10 ∧ t = 8))

theorem table110 : allN 12 (fun c => allN 29 (fun w => allN 12 (fun t =>
    bound110 (c : Int) (w : Int) (t : Int)))) = true := by decide +kernel

theorem bound_get {c w t : Nat} (hc : c < 12) (hw : w < 29) (ht : t < 12) :
    bound110 (c : Int) (w : Int) (t : Int) = true :=
  allN_sound 12 _ (allN_sound 29 _ (allN_sound 12 _ table110 c hc) w hw) t ht

theorem bound_dec {c w t : Int} (h : bound110 c w t = true) (htc : t ≤ c) (hw : w + 22 ≤ 4 * c)
    (hx : 2 * ((c - t) * (t - 2)) ≤ w)
    (h1 : (c - sval c w t) * (3 * c * c - 15 * c - w - t * (t - 2)) ≤
      sval c w t * (4 * w - (c - t) * (t - 2))) : (c = 6 ∧ w ≤ 2 ∧ t = 6) ∨ (c = 8 ∧ w = 10 ∧ t = 8) := by
  unfold bound110 at h
  have h2 := or_r h (by
    rw [decide_eq_true htc, decide_eq_true hw, decide_eq_true hx, decide_eq_true h1]; rfl)
  exact of_decide_eq_true h2


theorem far_other {C : Code} (hc : IsCode 4 11 8 C) {o x : W} (ho : o ∈ C) (hx : x ∈ C)
    (d : diag o x = 0) : Far 8 o x := by
  rcases code_two hc o ho x hx with h|h
  · unfold diag at d; rw [h,nbeq_refl,ind_true] at d; exact absurd d (by decide)
  · exact h

theorem no_ge110 {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    (g : 110 ≤ count C) : False := by
  have u : W2 C + 22 ≤ 4*cc C := by zlin zadd_le_add g (count_le hc hm hn)
  have v : W2 C ≤ 28 := by
    zlin zadd_le_add (zadd_le_add u (zmul_le_mul_left (by decide : (0:Int) ≤ 4) (cc_le C)))
      (by decide : (0:Int) ≤ 6)
  obtain ⟨o,ho,_,a,b,f⟩ := core28 hc hm hn v
  obtain ⟨cn,wn,tn,h1,h2,h3,h4,h5,h6⟩ := nat29 hc hm hn v o
  have h : bound110 (cc C) (W2 C) (tx C o) = true := by
    rw [h1,h2,h3]; exact bound_get h4 h5 h6
  rcases bound_dec h a u b f with ⟨c,w,t⟩|⟨c,w,t⟩
  · apply no_six hc hm hn c w g ho
    intro x hx d
    have m := tx_pair C o x (low (far_other hc ho hx d))
    rw [c,t] at m
    rcases zle_or_lt (tx C x) 2 with e|e
    · exact e
    have r : tx C x = 3 := zle_antisymm (by zlin m) (zadd_one_le_of_lt e)
    have s := zle_trans (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (lam_lb hc hm hn hx))
      (zle_trans (lam_W hc hm hn x) w)
    rw [c,r] at s; exact absurd s (by decide)
  · exact no_eight hc hm hn c (by rw [w]; decide) ho t

instance n108 (ρ : List Int) : Reify ρ (108 : Int) (.num 108) ρ := reifyNum ρ 108

theorem upper108 {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) : count C ≤ 108 := by
  have hn := no16_of_gap hc hm gap16_closed
  obtain ⟨e,a⟩ := count_even hc
  rw [a]
  rcases zle_or_lt e (6*9) with h|h
  · zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) h
  · exact False.elim (no_ge110 hc hm hn (by rw [a]; zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt h)))

end
end Peeling
#print axioms Peeling.table29
#print axioms Peeling.pt29_get
#print axioms Peeling.core28
#print axioms Peeling.nat29
#print axioms Peeling.table110
#print axioms Peeling.bound_get
#print axioms Peeling.bound_dec
#print axioms Peeling.far_other
#print axioms Peeling.no_ge110
#print axioms Peeling.upper108

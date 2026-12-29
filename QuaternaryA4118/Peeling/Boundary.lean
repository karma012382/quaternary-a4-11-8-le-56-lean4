import QuaternaryA4118.Peeling.Star
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Peeling
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells
noncomputable section

def bound108 (c w t : Int) : Bool :=
  !(decide (t ≤ c) && decide (w + 20 ≤ 4 * c) && decide (2 * ((c - t) * (t - 2)) ≤ w) &&
      decide ((c - sval c w t) * (3 * c * c - 15 * c - w - t * (t - 2)) ≤
        sval c w t * (4 * w - (c - t) * (t - 2)))) ||
    decide ((c = 5 ∨ (c = 6 ∧ t = 6) ∨ (c = 7 ∧ t = 7 ∧ 7 ≤ w) ∨ (c = 7 ∧ t = 6 ∧ w = 8) ∨ (c = 8 ∧ t = 7 ∧ w = 12) ∨ (c = 8 ∧ t = 8) ∨ (c = 9 ∧ t = 9)))

theorem table108 : allN 12 (fun c => allN 29 (fun w => allN 12 (fun t =>
    bound108 (c : Int) (w : Int) (t : Int)))) = true := by decide +kernel

theorem b108_get {c w t : Nat} (hc : c < 12) (hw : w < 29) (ht : t < 12) :
    bound108 (c : Int) (w : Int) (t : Int) = true :=
  allN_sound 12 _ (allN_sound 29 _ (allN_sound 12 _ table108 c hc) w hw) t ht

theorem b108_dec {c w t : Int} (h : bound108 c w t = true) (htc : t ≤ c) (hw : w + 20 ≤ 4 * c)
    (hx : 2 * ((c - t) * (t - 2)) ≤ w)
    (h1 : (c - sval c w t) * (3 * c * c - 15 * c - w - t * (t - 2)) ≤
      sval c w t * (4 * w - (c - t) * (t - 2))) : (c = 5 ∨ (c = 6 ∧ t = 6) ∨ (c = 7 ∧ t = 7 ∧ 7 ≤ w) ∨ (c = 7 ∧ t = 6 ∧ w = 8) ∨ (c = 8 ∧ t = 7 ∧ w = 12) ∨ (c = 8 ∧ t = 8) ∨ (c = 9 ∧ t = 9)) := by
  unfold bound108 at h
  have h2 := or_r h (by
    rw [decide_eq_true htc, decide_eq_true hw, decide_eq_true hx, decide_eq_true h1]; rfl)
  exact of_decide_eq_true h2


theorem triple_lower {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    (u : W2 C + 20 ≤ 4*cc C) {o : W} (ho : o ∈ C) (high : cc C ≤ tx C o + 1) :
    3*cc C*cc C-15*cc C-W2 C-tx C o*(tx C o-2) ≤ lsum C (rich C 1) := by
  have s : ∀ x, x ∈ Drop C o → tx C x ≤ 3 := by
    intro x hx
    have a := tx_pair C o x (low (farDrop hc ho hx))
    have b : tx C x ≤ 4 := by zlin zadd_le_add a high
    rcases zle_or_lt (tx C x) 3 with v|v
    · exact v
    have q := zle_antisymm b (show 4 ≤ tx C x from zadd_one_le_of_lt v)
    have f := zle_trans (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (lam_lb hc hm hn (subDrop hx)))
      (lam_W hc hm hn x)
    rw [q] at f
    exact absurd (show (4:Int) ≤ 0 by zlin zadd_le_add f u) (by decide)
  have t := BB_eq C
  unfold BB at t
  rw [sumDrop hc ho] at t
  rw [← t,sumDrop hc ho (rich C 1)]
  have z : 0 ≤ rich C 1 o := zmul_nonneg (ind_nonneg _) (tx_nonneg _ _)
  zlin zadd_le_add z (lsum_le (L:=Drop C o) (fun x hx => triple_weight (s x hx)))

theorem common_bound {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    (g : count C = 108) (u : W2 C + 20 ≤ 4*cc C)
    {o : W} (ho : o ∈ C) (t : tx C o = cc C) (lo : 3 ≤ tx C o) (high : cc C < 11) :
    lsum C (rich C 1) ≤ cc C := by
  obtain ⟨k,hk,nk⟩ := notC_exists high
  rcases zle_or_lt (4*cc C-20) (W2 C) with w|w
  · have h := tight_rich hc hm hn g (zle_antisymm (by zlin u) w) ho lo hk nk (a:=1) (.inr ⟨rfl,t⟩)
    zlin h
  · apply disjoint_sum hc hm hn hc (fun _ h => h) hk nk (fun _ _ _ _ => .inl rfl)
    apply zlt_of_add_one_le; zlin zadd_one_le_of_lt w

theorem shape108 {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    (g : count C = 108) :
    (cc C = 6 ∨ (cc C = 7 ∧ 7 ≤ W2 C)) ∧ ∃ o, o ∈ C ∧ tx C o = cc C := by
  have u : W2 C + 20 ≤ 4*cc C := by have p := count_le hc hm hn; rw [g] at p; zlin p
  have v : W2 C ≤ 28 := by
    zlin zadd_le_add (zadd_le_add u (zmul_le_mul_left (by decide : (0:Int) ≤ 4) (cc_le C)))
      (by decide : (0:Int) ≤ 4)
  obtain ⟨o,ho,_,a,b,f⟩ := core28 hc hm hn v
  obtain ⟨cn,wn,tn,h1,h2,h3,h4,h5,h6⟩ := nat29 hc hm hn v o
  have h : bound108 (cc C) (W2 C) (tx C o) = true := by
    rw [h1,h2,h3]; exact b108_get h4 h5 h6
  have lb := triple_lower hc hm hn u ho
  rcases b108_dec h a u b f with c|⟨c,t⟩|⟨c,t,w⟩|⟨c,t,w⟩|⟨c,t,w⟩|⟨c,t⟩|⟨c,t⟩
  · exact False.elim (no_five_108 hc hm hn g c)
  · exact ⟨.inl c,o,ho,t.trans c.symm⟩
  · exact ⟨.inr ⟨c,w⟩,o,ho,t.trans c.symm⟩
  · have r := zle_trans (lb (by rw [c,t]; decide)) (star_bound hc hm hn g c w ho t)
    rw [c,t,w] at r; exact absurd r (by decide)
  · obtain ⟨k,hk,nk⟩ := notC_exists (show cc C < 11 by rw [c]; decide)
    have r := zle_trans (lb (by rw [c,t]; decide)) (tight_rich hc hm hn g
      (by rw [c,w]; decide) ho (by rw [t]; decide) hk nk (a:=0) (.inl rfl))
    rw [c,t,w] at r; exact absurd r (by decide)
  · have r := zle_trans (lb (by rw [c,t]; decide)) (common_bound hc hm hn g u ho
      (t.trans c.symm) (by rw [t]; decide) (by rw [c]; decide))
    rw [c,t] at r; rw [c] at u
    exact absurd (show (4:Int) ≤ 0 by zlin zadd_le_add r u) (by decide)
  · have r := zle_trans (lb (by rw [c,t]; decide)) (common_bound hc hm hn g u ho
      (t.trans c.symm) (by rw [t]; decide) (by rw [c]; decide))
    rw [c,t] at r; rw [c] at u
    exact absurd (show (20:Int) ≤ 0 by zlin zadd_le_add r u) (by decide)

end
end Peeling
#print axioms Peeling.table108
#print axioms Peeling.b108_get
#print axioms Peeling.b108_dec
#print axioms Peeling.triple_lower
#print axioms Peeling.common_bound
#print axioms Peeling.shape108

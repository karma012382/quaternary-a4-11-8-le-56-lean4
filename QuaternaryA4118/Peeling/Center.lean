import QuaternaryA4118.Peeling.Five
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Peeling
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells
noncomputable section

theorem must_contain {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    (top : count C = 88+4*cc C) (co : cc C = 5) (w : W2 C = 0)
    {o : W} (ho : o ∈ C) (t : tx C o = 5) (u : ∀ x, x ∈ Drop C o → tx C x ≤ 2)
    (l : lsum (Drop C o) (remW C) ≤ 15) {k b : Nat} (a : Clean C k b) : coord k o = b := by
  cases h : Nat.beq (coord k o) b with
  | true => exact nbeq_eq h
  | false =>
    let f := fun x => remW C x - ind (Nat.beq (coord k x) b)*remW C x
    have n : ∀ x, x ∈ Drop C o → 0 ≤ f x := by
      intro x _; unfold f
      zlin zmul_le_mul_right (rem_nonneg C x) (ind_le_one (Nat.beq (coord k x) b))
    have v : ∀ x, x ∈ Drop C o → f x ≤ tx C x := by
      intro x _; unfold f
      zlin zadd_le_add (rem_le C x) (zmul_nonneg (ind_nonneg (Nat.beq (coord k x) b)) (rem_nonneg C x))
    have r : lsum (Drop C o) f ≤ 4 := by
      have p := a.five hc hm hn co w
      rw [cell_split hc ho,h,ind_false] at p
      unfold f; rw [lsum_sub,← filterSum]
      unfold cell at p; zlin zadd_le_add l p
    have q := pay_le hc ho (t.trans co.symm) f n v
    have s : S 11 (fun j => 2*(1-cind C j) - ind (Nat.beq j k)*2) ≤
        S 11 (fun j => (1-cind C j)*lsum (cell (Drop C o) j (coord j o)) f) := by
      apply S_le; intro j hj
      cases g : Nat.beq j k with
      | true =>
        rw [nbeq_eq g,ind_true,show cind C k = 0 by unfold cind; rw [a.nb]; rfl]
        zlin lsum_nonneg (L:=cell (Drop C o) k (coord k o)) (f:=f)
          (fun x hx => n x (subcell _ _ _ x hx))
      | false =>
        rw [ind_false]
        cases cj : isC C j with
        | true =>
          rw [show cind C j = 1 by unfold cind; rw [cj]; rfl]
          exact zle_of_eq (by ring)
        | false =>
          obtain ⟨e,d⟩ := all_clean hc hm hn top hj cj
          have z := removed hc hm hn co w ho t u a d (nbeq_ne g)
          have eq : coord j o = e := by
            cases y : Nat.beq (coord j o) e with
            | true => exact nbeq_eq y
            | false =>
              exact absurd (zle_trans (z.2 (nbeq_ne y)) (zle_trans (in_sub _ f n j e) r)) (by decide)
          rw [show cind C j = 0 by unfold cind; rw [cj]; rfl,eq]
          zlin (show 2 ≤ lsum (cell (Drop C o) j e) f from z.1)
    have e : S 11 (fun j => ind (Nat.beq j k)*2) = 2 := S_beq a.hk (fun _ => 2)
    rw [S_sub,S_mul,S_sub,S_const,e,show S 11 (cind C) = 5 from co] at s
    exact absurd (zle_trans s (zle_trans q (zmul_le_mul_left (by decide) r))) (by decide)

theorem no_five_center {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    (top : count C = 88+4*cc C) (co : cc C = 5) (w : W2 C = 0)
    {o : W} (ho : o ∈ C) (t : tx C o = 5) (u : ∀ x, x ∈ Drop C o → tx C x ≤ 2) : False := by
  have p := BB_eq C
  unfold BB at p; rw [sumDrop hc ho,t,co,w] at p
  have l : lsum (Drop C o) (remW C) ≤ 15 := by
    have a := lsum_le (L:=Drop C o) (fun x hx => (rem_small (u x hx)).2)
    rw [lsum_sub,lsum_zero] at a
    zlin zadd_le_add a (zle_of_eq p.symm)
  have s : S 11 (fun j => 6*(1-cind C j)) ≤
      S 11 (fun j => (1-cind C j)*lsum (cell (Drop C o) j (coord j o)) (remW C)) := by
    apply S_le; intro j hj
    cases cj : isC C j with
    | true =>
      rw [show cind C j = 1 by unfold cind; rw [cj]; rfl]
      exact zle_of_eq (by ring)
    | false =>
      obtain ⟨b,a⟩ := all_clean hc hm hn top hj cj
      have e := must_contain hc hm hn top co w ho t u l a
      have z := a.five hc hm hn co w
      rw [cell_split hc ho,e,nbeq_refl,ind_true] at z
      rw [show cind C j = 0 by unfold cind; rw [cj]; rfl,e]
      have r := rem_le C o; rw [t] at r
      zlin zadd_le_add z r
  rw [S_mul,S_sub,S_const,show S 11 (cind C) = 5 from co] at s
  have q := pay_le hc ho (t.trans co.symm) (remW C) (fun _ _ => rem_nonneg _ _) (fun _ _ => rem_le _ _)
  exact absurd (zle_trans s (zle_trans q (zmul_le_mul_left (by decide) l))) (by decide)

theorem no_five_108 {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    (g : count C = 108) (co : cc C = 5) : False := by
  have cap := count_le hc hm hn
  rw [g,co] at cap
  have w : W2 C = 0 := zle_antisymm (by zlin cap) (W2_nonneg hc hm hn)
  have top : count C = 88+4*cc C := by rw [g,co]; rfl
  have sizes : ∀ x, x ∈ C → tx C x ≤ 2 ∨ tx C x = 5 := by
    intro x hx
    have a := tx_le_cc C x; rw [co] at a
    have v := zle_trans (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (lam_lb hc hm hn hx))
      (lam_W hc hm hn x)
    rw [co,w] at v
    rcases zle_or_lt (tx C x) 2 with b|b
    · exact .inl b
    rcases zle_or_lt 5 (tx C x) with d|d
    · exact .inr (zle_antisymm a d)
    · have r := zmul_pos (show 0 < 5-tx C x by apply zlt_of_add_one_le; zlin zadd_one_le_of_lt d)
        (show 0 < tx C x-2 by apply zlt_of_add_one_le; zlin zadd_one_le_of_lt b)
      exact absurd (zmul_pos (by decide : (0:Int)<2) r) (znot_lt_of_le v)
  obtain ⟨o,ho,ma⟩ := exists_max' (tx C) (show C ≠ [] by
    intro e; rw [e] at hm; exact absurd hm (by decide))
  rcases sizes o ho with h|h
  · obtain ⟨k,hk,nk⟩ := notC_exists (show cc C < 11 by rw [co]; decide)
    obtain ⟨b,a⟩ := all_clean hc hm hn top hk nk
    have r := zle_trans (a.five hc hm hn co w) (in_sub C (remW C) (fun _ _ => rem_nonneg _ _) k b)
    have s := lsum_le (L:=C) (fun x hx => (rem_small (zle_trans (ma x hx) h)).2)
    have p := BB_eq C; unfold BB at p; rw [co,w] at p
    rw [lsum_sub,lsum_zero,p] at s
    exact absurd (zle_trans r s) (by decide)
  · apply no_five_center hc hm hn top co w ho h
    intro x hx
    rcases sizes x (subDrop hx) with a|a
    · exact a
    have v := tx_pair C o x (low (farDrop hc ho hx))
    rw [co,h,a] at v; exact absurd v (by decide)

end
end Peeling
#print axioms Peeling.must_contain
#print axioms Peeling.no_five_center
#print axioms Peeling.no_five_108

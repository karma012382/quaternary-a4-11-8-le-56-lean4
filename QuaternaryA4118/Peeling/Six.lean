import QuaternaryA4118.Peeling.Degree
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Peeling
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells
noncomputable section

theorem nearly_full {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    {k : Nat} (hk : k < 11) (nc : isC C k = false) (a : 14 < cost C k) :
    ∃ b, Clean C k b := by
  have z : cind C k = 0 := by unfold cind; rw [nc]; rfl
  have lo : 15 ≤ 2*budget C k - S 4 (fun b => dd (cell C k b) k) := by rw [cost_column hc hk] at a; exact zadd_one_le_of_lt a
  have up := budget_le hm (fun b hb => hn k b hk hb)
  rw [z] at up
  have good : 6 < budget C k := by
    rcases zle_or_lt (budget C k) 6 with d|d
    · have v := zadd_le_add (zadd_le_add lo (S_nonneg (n:=4) (fun b _ => dd_nonneg (cell C k b) k)))
        (zmul_le_mul_left (by decide : (0:Int) ≤ 2) d)
      exact absurd (show (15:Int) ≤ 12 by zlin v) (by decide)
    · exact d
  obtain ⟨b,hb,y⟩ := group13 hm hn hk nc good
  have m := ssingle hb _ (fun b _ => dd_nonneg (cell C k b) k)
  refine ⟨b,hk,hb,nc,y,dd_gap ?_⟩
  zlin zadd_le_add (zadd_le_add lo (zmul_le_mul_left (by decide : (0:Int) ≤ 2) up))
    (show dd (cell C k b) k ≤ S 4 (fun b => dd (cell C k b) k) from m)

theorem no_six_lowW {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    (co : cc C = 6) (w : W2 C ≤ 2) (g : count C = 108) {o : W} (ho : o ∈ C)
    (to' : tx C o = cc C) : False := by
  have u : ∀ x, x ∈ C → diag o x = 0 → tx C x ≤ 2 := by
    intro x hx d
    have m := tx_pair C o x (low (far_other hc ho hx d))
    rw [to'] at m
    rcases zle_or_lt (tx C x) 2 with e|e
    · exact e
    have r : tx C x = 3 := zle_antisymm (by zlin m) (zadd_one_le_of_lt e)
    have s := zle_trans (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (lam_lb hc hm hn hx))
      (zle_trans (lam_W hc hm hn x) w)
    rw [co,r] at s; exact absurd s (by decide)
  have h : S 11 (fun i => 14+10*cind C i) < S 11 (cost C) := by
    rw [S_add,S_const,S_mul,show S 11 (cind C) = 6 from co,total_cost hc,g]; decide
  obtain ⟨k,hk,z⟩ := some_lt h
  have nk : isC C k = false := by
    cases y : isC C k with
    | false => rfl
    | true =>
      have q := zlt_of_lt_of_le z (cost_le hc hm hn hk)
      unfold cind at q; rw [y] at q; exact absurd q (by decide)
  have ck : cind C k = 0 := by unfold cind; rw [nk]; rfl
  rw [ck] at z
  obtain ⟨b,a⟩ := nearly_full hc hm hn hk nk z
  let f := fun i => 14+10*cind C i + ind (Nat.beq i k)*2
  have t : ∀ i, i < 11 → 0 ≤ f i-cost C i := by
    intro i hi
    apply zsub_nonneg; unfold f
    cases q : Nat.beq i k with
    | true => rw [nbeq_eq q,ind_true]; have v := cost_le hc hm hn hk; rw [ck] at v ⊢; zlin v
    | false =>
      rw [ind_false]
      cases ci : isC C i with
      | true =>
        have v := cost_le hc hm hn hi; unfold cind at v ⊢; rw [ci,ind_true] at v ⊢; zlin v
      | false =>
        have r : cind C i = 0 := by unfold cind; rw [ci]; rfl
        rw [r]
        rcases zle_or_lt (cost C i) 14 with e|e
        · zlin e
        obtain ⟨v,l⟩ := nearly_full hc hm hn hi ci e
        exact False.elim (no_shared_six hc hm hn co w ho u a l.light (nbeq_ne q))
  have s : S 11 (fun i => f i-cost C i) = 0 := by
    have r : S 11 (fun i => ind (Nat.beq i k)*2) = 2 := S_beq hk (fun _ => 2)
    unfold f; rw [S_sub,S_add,S_add,S_const,S_mul,r,show S 11 (cind C) = 6 from co,total_cost hc,g]
    rfl
  have fullC : ∀ i, i < 11 → isC C i = true → dd (SS C i) i = 0 := by
    intro i hi ci
    have eq := S_zero_each t s hi
    have ne : i ≠ k := by intro e; rw [e,nk] at ci; cases ci
    have v := budget_le hm (fun b hb => hn i b hi hb)
    unfold f at eq; rw [cost_column hc hi,nbeq_false ne,ind_false] at eq
    unfold cind at v eq; rw [ci,ind_true] at v eq
    have q := ssingle (n:=4) (sg_lt C i) (fun b => dd (cell C i b) i) (fun _ _ => dd_nonneg _ _)
    unfold SS
    apply zle_antisymm _ (dd_nonneg _ _)
    zlin zadd_le_add (zadd_le_add q (zle_of_eq eq)) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) v)
  have p : S 11 (fun i => cind C i + ind (Nat.beq i k)*1) < S 11 (fun _ => 1) := by
    have r : S 11 (fun i => ind (Nat.beq i k)*1) = 1 := S_beq hk (fun _ => 1)
    rw [S_add,r,show S 11 (cind C) = 6 from co]; decide
  obtain ⟨j,hj,r⟩ := some_lt p
  have ne : j ≠ k := by intro v; rw [v,ck,nbeq_refl] at r; exact absurd r (by decide)
  rw [nbeq_false ne,ind_false] at r
  have nc : isC C j = false := by
    cases ci : isC C j with
    | false => rfl
    | true => unfold cind at r; rw [ci] at r; exact absurd r (by decide)
  have y := S_zero_each t s hj
  unfold f cind at y; rw [nc,nbeq_false ne,ind_false] at y
  have l : 6 < budget C j := by
    have q : 2*7 ≤ 2*budget C j := by zlin zadd_le_add (zle_of_eq y) (raw_cost hc hj)
    exact zlt_of_lt_of_le (by decide) (zle_of_mul_le_mul_left (by decide) q)
  obtain ⟨e,he,sz⟩ := group13 hm hn hj nc l
  refine no_shared_six hc hm hn co w ho u a (e:=e) ⟨hj,he,nc,sz,?_⟩ ne
  intro i hi ci d hd
  have m : j ≠ i := by intro eq; rw [eq,ci] at nc; cases nc
  cases q : Nat.beq d (sg C i) with
  | true =>
    rw [nbeq_eq q,size_symm]
    exact (cell3 hi (fullC i hi ci) hj m he).1
  | false =>
    have v := isC_other hm (fun y hy => hn i y hi hy) ci hd (nbeq_ne q)
    rw [size_symm]; exact (fifteen_cells hc hi v hj m he).1

end
end Peeling
#print axioms Peeling.nearly_full
#print axioms Peeling.no_six_lowW

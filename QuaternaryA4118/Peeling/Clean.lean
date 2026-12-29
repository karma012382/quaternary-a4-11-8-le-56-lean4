import QuaternaryA4118.Peeling.Mass
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Peeling
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells
noncomputable section

theorem some_lt {n : Nat} {f g : Nat → Int} (u : S n f < S n g) :
    ∃ i, i < n ∧ f i < g i := by
  induction n with
  | zero => exact absurd u (zlt_irrefl _)
  | succ n ih =>
    rcases zle_or_lt (g n) (f n) with a|a
    · rw [S_succ,S_succ] at u
      obtain ⟨i,h,b⟩ := ih (by apply zlt_of_add_one_le; zlin zadd_le_add (zadd_one_le_of_lt u) a)
      exact ⟨i,Nat.lt_succ_of_lt h,b⟩
    · exact ⟨n,Nat.lt_succ_self n,a⟩

theorem notC_exists {C : Code} (u : cc C < 11) : ∃ k, k < 11 ∧ isC C k = false := by
  obtain ⟨k,hk,a⟩ := some_lt (f:=cind C) (g:=fun _ => 1) (n:=11) u
  refine ⟨k,hk,?_⟩
  unfold cind at a
  cases t : isC C k with
  | false => rfl
  | true => rw [t,ind_true] at a; exact absurd a (zlt_irrefl _)

theorem cost_column {C : Code} (hc : IsCode 4 11 8 C) {i : Nat} (hi : i < 11) :
    cost C i = 2*budget C i - S 4 (fun b => dd (cell C i b) i) := by
  unfold cost budget; rw [← S_mul,← S_sub]
  exact S_congr (fun b _ => loss_exact (isCell hc i b) hi (fixed_cell C i b))

theorem cost_le {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    {i : Nat} (hi : i < 11) : cost C i ≤ 16+8*cind C i := by
  rw [cost_column hc hi]
  zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2)
    (budget_le hm (fun b hb => hn i b hi hb))) (S_nonneg (n:=4) (fun b _ => dd_nonneg (cell C i b) i))

theorem pp_gap {t : Int} (h : pp t ≤ 1) : pp t = 0 := by
  unfold pp at h ⊢
  rcases zle_or_lt t 2 with a|a
  · have q : 2 ≤ (t-3)*(t-4) := by
      zlin zmul_nonneg (zsub_nonneg a) (show 0 ≤ 5-t by zlin zadd_le_add a (by decide : (0:Int) ≤ 3))
    exact absurd (zle_trans q h) (by decide)
  rcases zle_or_lt t 4 with b|b
  · rcases zle_or_lt t 3 with c|c
    · rw [zle_antisymm c (show 3 ≤ t from zadd_one_le_of_lt a)]; decide
    · rw [zle_antisymm b (show 4 ≤ t from zadd_one_le_of_lt c)]; decide
  · have q : 2 ≤ (t-3)*(t-4) := by
      zlin zmul_nonneg (zsub_nonneg (zadd_one_le_of_lt b)) (zsub_nonneg (zle_of_lt a))
    exact absurd (zle_trans q h) (by decide)

theorem dd_gap {L : Code} {i : Nat} (u : dd L i ≤ 1) : dd L i = 0 := by
  apply S_eq_zero; intro j hj
  have v := zle_trans (ssingle hj _ (fun j _ => zmul_nonneg (off_nonneg i j) (colPP_nonneg L j))) u
  cases t : Nat.beq j i with
  | true => rw [nbeq_eq t,off_self]; ring
  | false =>
    rw [off_ne (nbeq_ne t),zone_mul] at v ⊢
    apply S_eq_zero; intro e he
    exact pp_gap (zle_trans (ssingle he _ (fun _ _ => pp_nonneg _)) v)

theorem group13 {C : Code} (hm : mass C = 57) (hn : No16 C) {i : Nat} (hi : i < 11)
    (nc : isC C i = false) (u : 6 < budget C i) :
    ∃ b, b < 4 ∧ size C i b = 13 := by
  have a : S 4 (fun b => 2*(15-size C i b)) < budget C i := by
    rw [S_mul,S_sub,S_const,size_sum,hm]; exact u
  obtain ⟨b,hb,h⟩ := some_lt a
  have low : 12 ≤ size C i b := by
    have k := ssingle hb (fun e => 15-size C i e) (fun e he => zsub_nonneg (hn i e hi he))
    rw [S_sub,S_const,size_sum,hm] at k
    change 15-size C i b ≤ 4*15-57 at k; zlin k
  have v : 13 ≤ size C i b := by
    rcases zle_or_lt (size C i b) 12 with z|z
    · exact absurd (zle_antisymm z low) (notC_no12 hm (fun e he => hn i e hi he) nc hb)
    · exact zadd_one_le_of_lt z
  refine ⟨b,hb,zle_antisymm ?_ v⟩
  rcases zle_or_lt (size C i b) 13 with z|z
  · exact z
  · apply False.elim; apply znot_lt_of_le _ h
    unfold capPoly
    zlin zmul_nonneg (zsub_nonneg (hn i b hi hb)) (zsub_nonneg (zadd_one_le_of_lt z))

theorem two_clean {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    (co : cc C = 6) (g : 110 ≤ count C) :
    ∃ k b j e, Clean C k b ∧ Clean C j e ∧ j ≠ k := by
  have pick : ∀ j, j < 11 → ∃ k b, Clean C k b ∧ k ≠ j := by
    intro j hj
    have h : S 11 (fun i => 14+10*cind C i + ind (Nat.beq i j)*2) < S 11 (cost C) := by
      have e : S 11 (fun i => ind (Nat.beq i j)*2) = 2 := S_beq hj (fun _ => 2)
      rw [S_add,S_add,e,S_const,S_mul,show S 11 (cind C) = 6 from co,total_cost hc]
      exact zlt_of_lt_of_le (by decide) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) g)
    obtain ⟨k,hk,a⟩ := some_lt h
    have u := zle_trans (zadd_one_le_of_lt a) (cost_le hc hm hn hk)
    have nc : isC C k = false := by
      cases r : isC C k with
      | false => rfl
      | true =>
        unfold cind at u
        rw [r,ind_true] at u
        cases t : Nat.beq k j <;> rw [t] at u <;> exact absurd u (by decide)
    have z : cind C k = 0 := by unfold cind; rw [nc]; rfl
    rw [z] at a u
    have ne : k ≠ j := by intro v; rw [v,nbeq_refl] at u; exact absurd u (by decide)
    rw [nbeq_false ne,ind_false,cost_column hc hk] at a
    have lo : 15 ≤ 2*budget C k - S 4 (fun b => dd (cell C k b) k) := zadd_one_le_of_lt a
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
    refine ⟨k,b,⟨hk,hb,nc,y,dd_gap ?_⟩,ne⟩
    zlin zadd_le_add (zadd_le_add lo (zmul_le_mul_left (by decide : (0:Int) ≤ 2) up))
      (show dd (cell C k b) k ≤ S 4 (fun b => dd (cell C k b) k) from m)
  obtain ⟨k,b,h,_⟩ := pick 0 (by decide)
  obtain ⟨j,e,a,w⟩ := pick k h.hk
  exact ⟨k,b,j,e,h,a,w⟩

end
end Peeling
#print axioms Peeling.some_lt
#print axioms Peeling.notC_exists
#print axioms Peeling.cost_column
#print axioms Peeling.cost_le
#print axioms Peeling.pp_gap
#print axioms Peeling.dd_gap
#print axioms Peeling.group13
#print axioms Peeling.two_clean

import QuaternaryA4118.Peeling.Center
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Peeling
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells
noncomputable section

def debt (C : Code) (i : Nat) := S 11 (fun j => cco C i j * dl C i j)

 
theorem debt_le (C : Code) (i : Nat) :
    2*debt C i ≤ S 4 (fun b => dd (cell C i b) i) := by
  have s1 := ssingle (sg_lt C i) (fun b => dd (cell C i b) i) (fun b _ => dd_nonneg _ _)
  have s2 : cind C i * dd (SS C i) i ≤ dd (SS C i) i := by
    have := zmul_le_mul_right (dd_nonneg (SS C i) i) (cind_le_one C i)
    zlin this
  have s3 : S 11 (fun j => off i j * (cind C j * pp (X C i j))) ≤ dd (SS C i) i := by
    unfold dd
    apply S_le
    intro j _
    apply zmul_le_mul_left (off_nonneg i j)
    have u : pp (X C i j) ≤ colPP (SS C i) j :=
      ssingle (sg_lt C j) (fun e => pp (size (SS C i) j e)) (fun _ _ => pp_nonneg _)
    have v := zmul_le_mul_right (pp_nonneg (X C i j)) (cind_le_one C j)
    exact zle_trans (by zlin v) u
  have s4 : 2 * S 11 (fun j => cco C i j * dl C i j) ≤
      cind C i * S 11 (fun j => off i j * (cind C j * pp (X C i j))) := by
    rw [← S_mul, ← S_mul]
    apply S_le
    intro j _
    have p := pp_ge (X C i j)
    have q := zmul_le_mul_left (cco_nonneg C i j) p
    unfold cco dl
    unfold cco at q
    zlin q
  have s5 := zmul_le_mul_left (cind_nonneg C i) s3
  exact zle_trans s4 (zle_trans s5 (zle_trans s2 s1))

theorem tight_col {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    (eq : count C = 88+4*cc C-W2 C) {k : Nat} (hk : k < 11) (nk : isC C k = false) :
    (∃ b, Clean C k b) ∧ ∀ e, e < 4 → dd (cell C k e) k = 0 := by
  have s : S 11 (fun i => 16+8*cind C i-2*debt C i-cost C i) = 0 := by
    rw [S_sub,S_sub,S_add,S_mul,S_mul,S11_const16,total_cost hc,eq]
    unfold cc debt W2; ring
  have t : ∀ i, i < 11 → 0 ≤ 16+8*cind C i-2*debt C i-cost C i := by
    intro i hi
    rw [cost_column hc hi]
    zlin zadd_le_add (debt_le C i) (zmul_le_mul_left (by decide : (0:Int) ≤ 2)
      (budget_le hm (fun b hb => hn i b hi hb)))
  have z := S_zero_each t s hk
  have d : debt C k = 0 := by
    apply S_eq_zero; intro j _
    unfold cco cind; rw [nk,ind_false]; ring
  have e : cind C k = 0 := by unfold cind; rw [nk]; rfl
  rw [d,e,cost_column hc hk] at z
  have u := budget_le hm (fun b hb => hn k b hk hb)
  rw [e] at u
  have v : S 4 (fun b => dd (cell C k b) k) = 0 := by
    refine zle_antisymm ?_ (S_nonneg (fun _ _ => dd_nonneg _ _))
    zlin zadd_le_add (zle_of_eq z) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) u)
  rw [v] at z
  have a : 2*8 = 2*budget C k := by lin_eq z
  have f : 6 < budget C k := zlt_of_lt_of_le (by decide)
    (zle_of_mul_le_mul_left (by decide) (zle_of_eq a))
  obtain ⟨b,hb,y⟩ := group13 hm hn hk nk f
  have r : ∀ j, j < 4 → dd (cell C k j) k = 0 :=
    fun _ hj => S_zero_each (fun _ _ => dd_nonneg _ _) v hj
  exact ⟨⟨b,hk,hb,nk,y,r b hb⟩,r⟩

theorem tight_small {C : Code} {k : Nat} (hk : k < 11) (nk : isC C k = false)
    (clean : ∀ e, e < 4 → dd (cell C k e) k = 0) {i : Nat} (hi : i < 11)
    (ci : isC C i = true) {e : Nat} (he : e < 4) : size (SS C i) k e = 3 := by
  have ne : i ≠ k := by intro h; rw [h,nk] at ci; cases ci
  have a : ∀ b, b < 4 → 0 ≤ size (SS C i) k b-3 := by
    intro b hb; unfold SS; rw [size_symm]
    exact zsub_nonneg (cell3 hk (clean b hb) hi ne (sg_lt C i)).1
  have s : S 4 (fun b => size (SS C i) k b-3) = 0 := by
    rw [S_sub,size_sum,SS_mass ci,S4_const3]; rfl
  exact zle_antisymm (by zlin zle_of_eq (S_zero_each a s he)) (by zlin a e he)

theorem force_small {C : Code} (hc : IsCode 4 11 8 C) (hn : No16 C)
    {k : Nat} (hk : k < 11) (nk : isC C k = false)
    (clean : ∀ e, e < 4 → dd (cell C k e) k = 0)
    {x : W} (hx : x ∈ C) (tx3 : 3 ≤ tx C x) : size C k (coord k x) ≤ 14 := by
  rcases zle_or_lt (size C k (coord k x)) 14 with a|a
  · exact a
  have b := zle_antisymm (hn k _ hk (c_lt x)) (show 15 ≤ size C k (coord k x) from zadd_one_le_of_lt a)
  have h := row_two hc hk b (show x ∈ cell C k (coord k x) from mem_lfilter_of _ _ _ hx (nbeq_refl _))
  have t : tx C x ≤ 2 := by
    rw [← h]; apply S_le; intro i hi
    rcases lab_cases C x i with z|⟨l,_,ci,e⟩
    · rw [z]; cases q : Nat.beq i k with
      | true => rw [nbeq_eq q,off_self]; exact zle_of_eq (by ring)
      | false =>
        rw [off_ne (nbeq_ne q),zone_mul]
        exact zsub_nonneg (fifteen_cells hc hk b hi (nbeq_ne q) (c_lt x)).2
    · have ne : i ≠ k := by intro r; rw [r,nk] at ci; cases ci
      have q := tight_small hk nk clean hi ci (c_lt (i:=k) x)
      unfold SS at q
      rw [l,e,off_ne ne,size_symm,q]
      decide
  exact absurd (zle_trans tx3 t) (by decide)

end
end Peeling
#print axioms Peeling.debt_le
#print axioms Peeling.tight_col
#print axioms Peeling.tight_small
#print axioms Peeling.force_small

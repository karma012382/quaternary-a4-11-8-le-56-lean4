import QuaternaryA4118.ExtremalBand.Leaves
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace ExtremalBand
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace
noncomputable section

variable {C A B : Code} {i j k : Nat} {x y : W} {d b p t m e r : Int}

theorem priceTip {C : Code} {i : Nat} (l : 1 ≤ debt C i) : 2 ≤ tip C i + debt C i := by
  unfold tip
  rcases zle_or_lt (debt C i) 1 with u|u
  · rw [zle_antisymm u l]; decide
  zlin zadd_le_add (ind_nonneg (decide (debt C i = 1))) (zadd_one_le_of_lt u)

theorem Top.tips7 (a : Top C) (c : cc C = 7) (w : W2 C = 8)
    (hx : x ∈ C) (tx7 : tx C x = cc C) : 4 ≤ S 11 (tip C) := by
  have z : S 11 (debt C) = 8 := w
  have q : (∀ y, y ∈ Drop C x → tx C y ≤ 2) ∨ ∃ y, y ∈ C ∧ tx C y = 3 := by
    cases e : Drop C x with
    | nil => exact .inl (fun _ h => nomatch h)
    | cons b B =>
      obtain ⟨y,hy,t⟩ := exists_max (tx C) b B
      rw [← e] at t hy
      rcases zle_or_lt (tx C y) 2 with u|u
      · exact .inl (fun _ h => zle_trans (t _ (e.symm ▸ h)) u)
      have g := tx_pair C x y (low (farDrop a.hc hx hy)); rw [tx7] at g
      exact .inr ⟨_,subDrop hy,zle_antisymm (by zlin g) (zadd_one_le_of_lt u)⟩
  rcases q with u|⟨y,hy,t⟩
  · have l : S 11 (fun i => 2*cind C i) ≤ S 11 (fun i => tip C i+debt C i) := by
      apply S_le; intro i hi
      cases ci : isC C i with
      | true => rw [show cind C i = 1 by unfold cind; rw [ci]; rfl]; exact priceTip (a.pairs c hx tx7 u hi ci)
      | false =>
        rw [show cind C i = 0 by unfold cind; rw [ci]; rfl]; unfold tip
        zlin zadd_le_add (ind_nonneg (decide (debt C i = 1))) (a.nonneg hi)
    rw [S_mul,S_add,z,show S 11 (cind C) = 7 from c] at l
    zlin zadd_le_add l (by decide : (4:Int) ≤ 6)
  have l := zle_trans (lam_lb a.hc a.hm a.hn hy) (zle_trans (lam_le_gam a.hc a.hm a.hn y) (a.gam y))
  rw [c,t] at l
  have v : S 11 (fun i => 2*(cind C i-lab C y i)+lab C y i*debt C i) ≤
      S 11 (fun i => tip C i+debt C i) := by
    apply S_le; intro i hi
    rcases clab_cases C y i with u|⟨ci,nu,h,n⟩
    · rw [u]
      have r := zmul_le_mul_right (a.nonneg hi) (lab_le_one C y i)
      zlin zadd_le_add r (show 0 ≤ tip C i from ind_nonneg _)
    rw [ci,nu]; zlin priceTip (a.outDegree c hy t hi h n)
  rw [S_add,S_mul,S_sub,S_add,z,show S 11 (cind C) = 7 from c,show S 11 (lab C y) = 3 from t] at v
  zlin zadd_le_add l v

theorem Top.avoid (a : Top C) (q : 4 ≤ S 11 (tip C)) (t : tx C x ≤ 3) :
    ∃ i j, Leaf C i j ∧ inside C i x = 0 := by
  obtain ⟨i,hi,g⟩ := some_lt (zlt_of_le_of_lt t (zlt_of_add_one_le q))
  change lab C x i < tip C i at g
  have l : debt C i = 1 := by
    unfold tip at g
    cases u : decide (debt C i = 1) with
    | true => exact of_decide_eq_true u
    | false => rw [u,ind_false] at g; exact absurd g (znot_lt_of_le (lab_nonneg _ _ _))
  obtain ⟨j,z⟩ := a.leaf hi l
  refine ⟨i,j,z,?_⟩
  rcases in01 C i x with h|h
  · exact h
  rw [lab_eq,show cind C i = 1 by unfold cind; rw [z.ci]; rfl,zone_mul] at g
  change inside C i x < tip C i at g
  rw [h] at g; exact absurd g (znot_lt_of_le (ind_le_one _))

end
end ExtremalBand
#print axioms ExtremalBand.priceTip
#print axioms ExtremalBand.Top.tips7
#print axioms ExtremalBand.Top.avoid

import QuaternaryA4118.GramSpace.Main
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace ExtremalBand
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace
noncomputable section

variable {C A B : Code} {i j k : Nat} {x y : W} {d b p t m e r : Int}

def edge (C : Code) (i j : Nat) := cco C i j * dl C i j

structure Top (C : Code) : Prop where
  hc : Valid C
  hm : mass C = 57
  hn : No16 C
  sat : count C = 88+4*cc C-W2 C

theorem edgeSym (C : Code) (i j : Nat) : edge C i j = edge C j i := by
  unfold edge cco off
  rw [nbeq_comm,dl_symm]; ring

theorem edgeSelf (C : Code) (i : Nat) : edge C i i = 0 := by
  unfold edge cco; rw [off_self]; ring

theorem Top.nn (a : Top C) (hi : i < 11) (hj : j < 11) : 0 ≤ edge C i j :=
  cco_dl_nonneg a.hc a.hm a.hn hi hj

theorem Top.nonneg (a : Top C) (hi : i < 11) : 0 ≤ debt C i :=
  S_nonneg (fun _ h => a.nn hi h)

theorem Top.tight (a : Top C) (hi : i < 11) : dd (SS C i) i ≤ 2*debt C i := by
  have s : S 11 (fun i => 16+8*cind C i-2*debt C i-cost C i) = 0 := by
    rw [S_sub,S_sub,S_add,S_mul,S_mul,S11_const16,total_cost a.hc,a.sat]
    unfold cc debt W2; ring
  have t : ∀ i, i < 11 → 0 ≤ 16+8*cind C i-2*debt C i-cost C i := by
    intro i hi
    rw [cost_column a.hc hi]
    zlin zadd_le_add (debt_le C i) (zmul_le_mul_left (by decide : (0:Int) ≤ 2)
      (budget_le a.hm (fun b hb => a.hn i b hi hb)))
  have z := S_zero_each t s hi
  rw [cost_column a.hc hi] at z
  have q := ssingle (sg_lt C i) (fun b => dd (cell C i b) i) (fun b _ => dd_nonneg _ _)
  unfold SS
  zlin zadd_le_add (zadd_le_add q (zle_of_eq z)) (zmul_le_mul_left (by decide : (0:Int) ≤ 2)
    (budget_le a.hm (fun b hb => a.hn i b hi hb)))

theorem Top.pp (a : Top C) (hi : i < 11) (hj : j < 11) :
    off i j * colPP (SS C i) j = 2*edge C i j := by
  have q : ∀ k, k < 11 → 0 ≤ off i k * colPP (SS C i) k - 2*edge C i k := by
    intro k _
    have h : ColumnLoss.pp (X C i k) ≤ colPP (SS C i) k :=
      ssingle (sg_lt C k) (fun e => ColumnLoss.pp (size (SS C i) k e)) (fun _ _ => pp_nonneg _)
    apply zsub_nonneg
    unfold edge cco cind
    cases isC C i <;> cases isC C k <;> simp only [ind_true,ind_false]
    all_goals first | zlin zmul_nonneg (off_nonneg i k) (colPP_nonneg (SS C i) k) |
      (unfold dl; zlin zmul_le_mul_left (off_nonneg i k) (zle_trans (pp_ge _) h))
  have z : S 11 (fun k => off i k * colPP (SS C i) k - 2*edge C i k) = 0 := by
    refine zle_antisymm ?_ (S_nonneg q)
    rw [S_sub,S_mul]
    change dd (SS C i) i-2*debt C i ≤ 0
    zlin a.tight hi
  have h := S_zero_each q z hj
  lin_eq h

theorem Top.ident (a : Top C) (hi : i < 11) (hj : j < 11) (p : 1 ≤ edge C i j) :
    i ≠ j ∧ isC C i = true ∧ isC C j = true ∧ edge C i j = 1 ∧ X C i j = 2 := by
  have n : i ≠ j := fun e => by rw [e,edgeSelf] at p; exact absurd p (by decide)
  have e : isC C i = true ∧ isC C j = true := by
    unfold edge cco cind at p
    cases a : isC C i <;> cases b : isC C j <;> try exact ⟨rfl,rfl⟩
    all_goals rw [a,b] at p; exact False.elim (absurd (show (1:Int) ≤ 0 by simp only [ind_false,ind_true] at p; zlin p) (by decide))
  have u := a.pp hi hj
  have f : edge C i j = 3-X C i j := by
    unfold edge cco dl cind; rw [e.1,e.2,off_ne n.symm,ind_true]; ring
  rw [off_ne n.symm,zone_mul,f] at u
  rw [f] at p
  have q : ColumnLoss.pp (X C i j) ≤ colPP (SS C i) j :=
    ssingle (sg_lt C j) (fun b => ColumnLoss.pp (size (SS C i) j b)) (fun _ _ => pp_nonneg _)
  rw [u] at q
  have x : X C i j = 2 := by
    refine zle_antisymm (by zlin p) ?_
    rcases zle_or_lt (X C i j) 1 with l|l
    · have z : 0 ≤ (1-X C i j)*(4-X C i j) := zmul_nonneg (zsub_nonneg l)
        (by zlin zadd_le_add l (by decide : (1:Int) ≤ 4))
      unfold ColumnLoss.pp at q
      exact False.elim (absurd (show (2:Int) ≤ 0 by zlin zadd_le_add z q) (by decide))
    exact zadd_one_le_of_lt l
  exact ⟨n,e.1,e.2,by rw [f,x]; rfl,x⟩

theorem pickEdge (h : 1 ≤ debt C i) : ∃ j, j < 11 ∧ 1 ≤ edge C i j := by
  have r : S 11 (fun _ => (0:Int)) < S 11 (edge C i) := by
    rw [S_const]; exact zlt_of_add_one_le h
  obtain ⟨j,hj,e⟩ := some_lt r
  exact ⟨_,hj,zadd_one_le_of_lt e⟩

end
end ExtremalBand
#print axioms ExtremalBand.edgeSym
#print axioms ExtremalBand.edgeSelf
#print axioms ExtremalBand.Top.nn
#print axioms ExtremalBand.Top.nonneg
#print axioms ExtremalBand.Top.tight
#print axioms ExtremalBand.Top.pp
#print axioms ExtremalBand.Top.ident
#print axioms ExtremalBand.pickEdge

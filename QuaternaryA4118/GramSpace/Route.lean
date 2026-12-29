import QuaternaryA4118.GramSpace.Seven
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace GramSpace
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling
noncomputable section

variable {C B : Code} {d b p t m e j k s : Int} {D U : List PV} {R T : List V}

theorem Border.large (h : Border C d b p t m e j k s) (a : 5 ≤ s) :
    d+b+m ≤ 12 ∧ 28 ≤ p+3*t ∧ k ≤ 24 := by
  have v : k ≤ 24 := by
    zlin zadd_le_add h.bound (zmul_le_mul_left (by decide : (0:Int) ≤ 2) a)
  have g : d+b+m ≤ 12 := by
    zlin zadd_le_add h.ineq.1 (zmul_le_mul_left (by decide : (0:Int) ≤ 3) v)
  have l : d ≤ 7 := by zlin zadd_le_add (zadd_le_add g h.b5) h.nonneg.2.2.2.2.1
  refine ⟨g,?_,v⟩
  rw [h.budget.2]
  zlin zadd_le_add (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) l)
    (zmul_le_mul_left (by decide : (0:Int) ≤ 3) (zle_trans h.lower v))) h.points

theorem Border.twentytwo (h : Border C d b p t m e j k s) (a : p+t+m-j ≤ 22) :
    d = 1 ∧ b = 5 ∧ m = 0 ∧ e = 0 ∧ p+3*t = 46 := by
  have k := zmul_le_mul_left (by decide : (0:Int) ≤ 3) a
  rw [h.budget.1] at k
  have v : d+b+m ≤ 6 := by zlin zadd_le_add k h.edges
  have mn := h.nonneg.2.2.2.2.1
  have d' := zle_antisymm (show d ≤ 1 by zlin zadd_le_add (zadd_le_add v h.b5) mn) h.d1
  have b' := zle_antisymm (show b ≤ 5 by zlin zadd_le_add (zadd_le_add v h.d1) mn) h.b5
  have m' := zle_antisymm (show m ≤ 0 by zlin zadd_le_add (zadd_le_add v h.d1) h.b5) mn
  have e' := zle_antisymm (show e ≤ 0 by rw [← m']; exact h.cost) h.nonneg.2.2.2.2.2.1
  have z := h.total; rw [d',b',e'] at z
  exact ⟨d',b',m',e',by lin_eq z.symm⟩

theorem Border.withEdges (h : Border C d b p t m e j k s) (a : 5 ≤ s) (z : 2 ≤ e)
    (short : e ≤ 3 → p+t+m ≤ k) : k = 24 ∧ 2 ≤ m ∧ d+b ≤ 8 := by
  have l := (h.large a).2.2
  have g : 60+d+b+4 ≤ 3*k := by
    rcases zle_or_lt m 3 with v|v
    · have f := zmul_le_mul_left (by decide : (0:Int) ≤ 3) (short (zle_trans h.cost v))
      rw [show 3*(p+t+m) = 60+d+b+m+e by lin_eq h.budget.1] at f
      zlin zadd_le_add (zadd_le_add (zle_trans z h.cost) z) f
    have f := zmul_le_mul_left (by decide : (0:Int) ≤ 3) h.lower
    rw [h.budget.1] at f
    zlin zadd_le_add (zadd_le_add (zadd_one_le_of_lt v) h.edges) f
  have f : 24 ≤ k := by
    rcases zle_or_lt k 23 with u|u
    · have i := zle_trans g (zmul_le_mul_left (by decide : (0:Int) ≤ 3) u)
      exact False.elim (absurd (show (1:Int) ≤ 0 by zlin zadd_le_add (zadd_le_add h.d1 h.b5) i) (by decide))
    exact zadd_one_le_of_lt u
  exact ⟨zle_antisymm l f,zle_trans z h.cost,
    by zlin zle_trans g (zmul_le_mul_left (by decide : (0:Int) ≤ 3) l)⟩

theorem RankData.shortUpper (a : RankData C p t m e j D U R T) (z : e ≤ 3) :
    p+t+m ≤ (D.length:Int) := by
  obtain ⟨L,l,g⟩ := a.parts.small z
  rw [← g]; exact gramMaximal a.gramFrame a.full l

end
end GramSpace
#print axioms GramSpace.Border.large
#print axioms GramSpace.Border.twentytwo
#print axioms GramSpace.Border.withEdges
#print axioms GramSpace.RankData.shortUpper

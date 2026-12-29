import QuaternaryA4118.GramSpace.Cases
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace GramSpace
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling
noncomputable section

variable {C B : Code} {d b p t m e j k s : Int} {D U : List PV} {R T : List V}

theorem window (h : Census C d b p t m e j k s) (c : count C ≤ 108) :
    4 ≤ s ∧ s ≤ 7 ∧ 20 ≤ k ∧ k ≤ 26 ∧ 20 ≤ p+3*t := by
  obtain ⟨v,w,_,tn,mn,_,_,sn⟩ := h.nonneg
  have z : 20 ≤ k := by
    apply zle_of_mul_le_mul_left (by decide : (0:Int) < 6)
    zlin zadd_le_add (zle_trans h.first c) (zmul_le_mul_left (by decide : (0:Int) ≤ 2)
      (zadd_le_add (zadd_le_add v w) mn))
  have f : 2*(3*57) ≤ 108+6*k+4*(p+3*t) := by
    zlin zadd_le_add (zle_trans h.second c)
      (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) w)
        (zmul_le_mul_left (by decide : (0:Int) ≤ 6) tn))
  have g : ∀ K L : Int, k ≤ K → p+3*t ≤ L → 108+6*K+4*L < 2*(3*57) → False := by
    intro K L a o r
    exact znot_lt_of_le (show 2*(3*57) ≤ 108+6*K+4*L by
      zlin zadd_le_add f (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 6) a)
        (zmul_le_mul_left (by decide : (0:Int) ≤ 4) o))) r
  have cap : ∀ (n : Nat) (L : Int), s ≤ (n:Int) → pow3 n = 2*L+1 → p+3*t ≤ L := by
    intro n L a o
    have l := h.cap n a
    rw [o] at l
    exact zle_of_mul_le_mul_left (by decide : (0:Int) < 2) (by zlin l)
  have g4 : 4 ≤ s := by
    rcases zle_or_lt s 2 with y|y
    · exact False.elim (g 34 4 (by zlin zadd_le_add h.bound (zmul_le_mul_left (by decide : (0:Int) ≤ 2) sn)) (cap 2 4 y rfl) (by decide))
    rcases zle_or_lt s 3 with r|r
    · exact False.elim (g 28 13 (by zlin zadd_le_add h.bound (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt y))) (cap 3 13 r rfl) (by decide))
    exact zadd_one_le_of_lt r
  have v26 : k ≤ 26 := by
    zlin zadd_le_add h.bound (zmul_le_mul_left (by decide : (0:Int) ≤ 2) g4)
  refine ⟨g4,zle_of_mul_le_mul_left (by decide : (0:Int) < 2) (by zlin zadd_le_add h.bound z),z,v26,?_⟩
  rcases zle_or_lt (p+3*t) 19 with a|a
  · exact False.elim (g 26 19 v26 a (by decide))
  exact zadd_one_le_of_lt a

theorem maxSix (hc : Valid C) (hm : mass C = 57) (hn : No16 C)
    (pe : Peel 3 C B d b) (a : RankData B p t m e j D U R T)
    (h : Census C d b p t m e j D.length U.length) : (U.length:Int) ≤ 6 := by
  rcases zle_or_lt (U.length:Int) 6 with u|u
  · exact u
  have k : (D.length:Int) ≤ 20 := by
    zlin zadd_le_add h.bound (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt u))
  have g : count C = 108 := by
    refine zle_antisymm (upper108 hc hm) ?_
    have n := zadd_le_add (zadd_le_add h.nonneg.1 h.nonneg.2.1) h.nonneg.2.2.2.2.1
    zlin zadd_le_add h.first (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) n)
      (zmul_le_mul_left (by decide : (0:Int) ≤ 6) k))
  have r := makeBorder hc pe g (center108 hc hm hn g) h a
  exact False.elim (absurd (zle_trans (zle_trans r.k22 h.lower) k) (by decide))

theorem countWindow (hc : Valid C) (hm : mass C = 57) :
    84 ≤ count C ∧ count C ≤ 108 ∧ ∃ z, count C = 2*z :=
  ⟨lower84 hc hm,upper108 hc hm,count_even hc⟩

end
end GramSpace
#print axioms GramSpace.window
#print axioms GramSpace.maxSix
#print axioms GramSpace.countWindow

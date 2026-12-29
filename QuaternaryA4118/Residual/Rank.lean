import QuaternaryA4118.Residual.Tail
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 200000
namespace Residual
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles SliceBounds SupportBounds RankCuts
noncomputable section
variable {C A B : Code} {i b : Nat} {o x y : W} {m p n d t w q r z : Int}
variable {T X Y R : List V} {D U : List PV} {P v : V} {f : Mask} {g : TestV}
variable {e j b : Int}



theorem rank21 (v : Model C B d b p t m e j D U R T) : (D.length:Int) = 21 := by
  obtain ⟨dn,bn,_,_,mn,_⟩ := v.ledger.nonneg
  have g : count C ≤ 2*52 := Residual.upper104 v.valid v.mass57
  have z := tailZero v
  have x := zle_antisymm (v.rank.shortUpper (by rw [z]; decide)) v.rank.upper
  have k : (D.length:Int) ≤ 22 := by
    rcases zle_or_lt (D.length:Int) 22 with h|h
    · exact h
    exact False.elim (noFlat v z (zadd_one_le_of_lt h))
  have h : d+b+m ≤ 4 := by zlin ledgerCeil v k g
  have l : 48+m ≤ p+3*t+2*d := by
    zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zle_of_eq v.ledger.massEq))
      (zmul_le_mul_left (by decide : (0:Int) ≤ 3) (zle_trans (zle_of_eq x) k))
  have b : 40+2*b ≤ p+3*t := by
    zlin zadd_le_add l (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) h)
      (zmul_le_mul_left (by decide : (0:Int) ≤ 3) mn))
  apply zle_antisymm
  · rcases zle_or_lt (D.length:Int) 21 with a|a
    · exact a
    have n := (longGate v (by zlin zadd_le_add b (by decide : (34:Int) ≤ 40))
      (.inr ⟨zle_antisymm k (zadd_one_le_of_lt a),z⟩)
      (by zlin zadd_le_add b (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) bn)
        (by decide : (39:Int) ≤ 40)))).1
    exact absurd (show (5:Int) ≤ 4 by zlin zadd_le_add n (zadd_le_add h bn)) (by decide)
  rcases zle_or_lt (D.length:Int) 20 with a|a
  · exact absurd (show (2*57-52:Int) ≤ 3*20 by
      zlin zadd_le_add (ledgerCeil v a g) (zadd_le_add (zadd_le_add dn bn) mn)) (by decide)
  exact zadd_one_le_of_lt a

theorem peelOne (hc : Valid C) (h : Peel 3 C B d b) (w : d+b ≤ 1) :
    b = 0 ∧ (d = 0 ∨ d = 1) := by
  cases h with
  | stop => exact ⟨rfl,.inl rfl⟩
  | @step C B x d b hx lo _ a =>
    obtain ⟨_,_,_,dn,bn,_⟩ := a.stats (isDrop hc x)
    have y : 0 ≤ deg C x-3+b := by zlin zadd_le_add lo bn
    exact ⟨zle_antisymm (by zlin zadd_le_add w dn) y,
      .inr (zle_antisymm (by zlin zadd_le_add w y) (by zlin dn))⟩

theorem profile (v : Model C B d b p t m e j D U R T) :
    b = 0 ∧ e = 0 ∧ j = 0 ∧ d+m ≤ 1 ∧ p = 6+d-2*m ∧ t = 15-d+m ∧
    count C = 2*(6+3*15)+2*(d+m) := by
  have k := rank21 v
  have u := tailZero v
  obtain ⟨dn,bn,_,_,mn,_,jn,_⟩ := v.ledger.nonneg
  have a : d+b+m ≤ 1 := by
    zlin ledgerCeil v (w:=52) (zle_of_eq k) (Residual.upper104 v.valid v.mass57)
  have z := (peelOne v.valid v.trace (by zlin zadd_le_add a mn)).1
  have x := (zle_antisymm (v.rank.shortUpper (by rw [u]; decide)) v.rank.upper).trans k
  have y := v.ledger.edges
  rw [u] at y
  have l : p = 6+d-2*m := by
    apply zle_antisymm
    · zlin zadd_le_add (zle_of_eq v.ledger.massEq)
        (zmul_le_mul_left (by decide : (0:Int) ≤ 3) (zle_of_eq x))
    zlin zadd_le_add (zle_of_eq v.ledger.massEq.symm)
      (zmul_le_mul_left (by decide : (0:Int) ≤ 3) (zle_of_eq x.symm))
  have r : t = 15-d+m := by rw [l] at x; lin_eq x
  exact ⟨z,u,zle_antisymm (zle_of_mul_le_mul_left (by decide : (0:Int)<3) y) jn,
    by zlin zadd_le_add a bn,l,r,by rw [v.ledger.countEq,z,u,l,r]; ring⟩

end
end Residual
#print axioms Residual.rank21
#print axioms Residual.peelOne
#print axioms Residual.profile

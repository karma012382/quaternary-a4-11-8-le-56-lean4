import QuaternaryA4118.Residual.Lower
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



theorem noTail24 (v : Model C B d b p t m e j D U R T) (ne : e ≠ 0)
    (k : (D.length:Int) = 24) : False := by
  obtain ⟨dn,bn,_⟩ := v.ledger.nonneg
  have g := upperFee v
  have a : fee p t m e D.length+d+b ≤ 10 := by
    zlin zadd_le_add g (zmul_le_mul_left (by decide : (0:Int) ≤ 3) (zle_of_eq k))
  have b : fee p t m e D.length ≤ 10 := by zlin zadd_le_add a (zadd_le_add dn bn)
  have r : 42+fee p t m e D.length ≤ p+3*t+2*d+e := by
    zlin zadd_le_add (zle_of_eq (rayEq v).symm)
      (zmul_le_mul_left (by decide : (0:Int) ≤ 3) (zle_of_eq k))
  have h : 23 ≤ (D.length:Int) := by rw [k]; decide
  rcases zle_or_lt (fee p t m e D.length) 9 with t9|t9
  case inr =>
    have j := zadd_one_le_of_lt t9
    have d0 : d ≤ 0 := by zlin zadd_le_add a (zadd_le_add j bn)
    have w := (tightToll v ne).1 b
    have l : 44 ≤ p+3*t := by
      zlin zadd_le_add (zadd_le_add r j)
        (zadd_le_add w (zmul_le_mul_left (by decide : (0:Int) ≤ 2) d0))
    have q := (gap v h (zle_trans (by decide) l)).2 l
    have y : d+m ≤ 10 := by
      zlin zadd_le_add (ledgerCeil v (w:=52) (zle_of_eq k) (Residual.upper104 v.valid v.mass57)) bn
    exact absurd (zle_trans q y) (by decide)
  have w := (tightToll v ne).2 t9 k
  have l := shortGap v h (by zlin zadd_le_add w (zadd_le_add a bn))
  rcases zle_or_lt (fee p t m e D.length) 8 with t8|t8
  · obtain ⟨e4,_,f⟩ := (toll v ne).2 t8 k
    have hd2 : d ≤ 2 := by zlin zadd_le_add a (zadd_le_add (zle_of_eq f.symm) bn)
    exact absurd (show (42+8:Int) ≤ 41+2*2+4 by
      zlin zadd_le_add (zadd_le_add r (zle_of_eq f.symm))
        (zadd_le_add (zadd_le_add l (zle_of_eq e4)) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) hd2))) (by decide)
  have d1 : d ≤ 1 := by zlin zadd_le_add a (zadd_le_add (zadd_one_le_of_lt t8) bn)
  exact absurd (show (42+3:Int) ≤ 41+2*1 by
    zlin zadd_le_add (zadd_le_add r (zadd_le_add w v.rank.parts.tailEdges.1))
      (zadd_le_add l (zmul_le_mul_left (by decide : (0:Int) ≤ 2) d1))) (by decide)

theorem tailZero (v : Model C B d b p t m e j D U R T) : e = 0 := by
  rcases v.rank.parts.tailEdges.2 with z|z
  · exact z
  have ne : e ≠ 0 := fun w => absurd (zle_trans z (zle_of_eq w)) (by decide)
  rcases zle_or_lt (D.length:Int) 23 with k|k
  · exact False.elim (noTail23 v ne k)
  exact False.elim (noTail24 v ne (zle_antisymm (rankBound v) (zadd_one_le_of_lt k)))

end
end Residual
#print axioms Residual.noTail24
#print axioms Residual.tailZero

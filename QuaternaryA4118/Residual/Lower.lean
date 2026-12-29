import QuaternaryA4118.Residual.Long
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



theorem smallToll (v : Model C B d b p t m e j D U R T) (ne : e ≠ 0)
    (h : fee p t m e D.length ≤ 5) : e ≤ 4 := by
  obtain ⟨L,f,⟨z,_⟩|⟨_,r,_⟩⟩ := forestBill v.rank.parts
  · exact False.elim (ne z)
  have a := gramMaximal v.rank.gramFrame v.rank.full f
  have q : fee p t m e L.length ≤ fee p t m e D.length := by
    unfold fee; zlin zmul_le_mul_left (by decide : (0:Int) ≤ 3) a
  rcases r (zle_trans q h) with u|u
  · exact zle_trans u (by decide)
  exact zle_of_eq u.1

theorem shortGap (v : Model C B d b p t m e j D U R T) (k : 23 ≤ (D.length:Int))
    (w : d+m ≤ 7) : p+3*t ≤ 41 := by
  rcases zle_or_lt (p+3*t) 41 with l|l
  · exact l
  exact absurd (zle_trans (gap v k (zadd_one_le_of_lt l)).1 w) (by decide)

theorem upperFee (v : Model C B d b p t m e j D U R T) :
    fee p t m e D.length+d+b+2*57 ≤ 3*(D.length:Int)+52 := by
  apply zle_of_mul_le_mul_left (by decide : (0:Int)<2)
  zlin zadd_le_add (zle_of_eq (feeEq v)) (Residual.upper104 v.valid v.mass57)

theorem rayEq (v : Model C B d b p t m e j D U R T) :
    p+3*t+2*d+e+3*(D.length:Int) = 2*57+fee p t m e D.length := by
  unfold fee; rw [v.ledger.massEq]; ring

theorem noTail23 (v : Model C B d b p t m e j D U R T) (ne : e ≠ 0)
    (k : (D.length:Int) ≤ 23) : False := by
  have a := (toll v ne).1
  have y := upperFee v
  obtain ⟨dn,bn,_⟩ := v.ledger.nonneg
  have q : fee p t m e D.length+d+b ≤ 7 := by
    zlin zadd_le_add y (zmul_le_mul_left (by decide : (0:Int) ≤ 3) k)
  have u : 23 ≤ (D.length:Int) := by
    rcases zle_or_lt (D.length:Int) 22 with f|f
    · exact False.elim (absurd (show (5+2*57:Int) ≤ 3*22+52 by
        zlin zadd_le_add (zadd_le_add a (zadd_le_add dn bn))
          (zadd_le_add y (zmul_le_mul_left (by decide : (0:Int) ≤ 3) f))) (by decide))
    exact zadd_one_le_of_lt f
  have z : d+m ≤ 7 := by zlin zadd_le_add bn (ledgerCeil v (w:=52) k (Residual.upper104 v.valid v.mass57))
  have b := shortGap v u z
  have r : 45+fee p t m e D.length ≤ p+3*t+2*d+e := by
    zlin zadd_le_add (zle_of_eq (rayEq v).symm) (zmul_le_mul_left (by decide : (0:Int) ≤ 3) k)
  rcases zle_or_lt d 1 with i|i
  · have l : e ≤ fee p t m e D.length := by
      unfold fee
      zlin zadd_le_add v.loss.2.2 v.rank.parts.tailEdges.1
    exact absurd (show (45:Int) ≤ 41+2*1 by
      zlin zadd_le_add (zadd_le_add r l) (zadd_le_add b (zmul_le_mul_left (by decide : (0:Int) ≤ 2) i))) (by decide)
  have f := smallToll v ne (by zlin zadd_le_add q (zadd_le_add (zadd_one_le_of_lt i) bn))
  have hd2 : d ≤ 2 := by zlin zadd_le_add q (zadd_le_add a bn)
  exact absurd (show (45+5:Int) ≤ 41+2*2+4 by
    zlin zadd_le_add (zadd_le_add r a) (zadd_le_add (zadd_le_add b f)
      (zmul_le_mul_left (by decide : (0:Int) ≤ 2) hd2))) (by decide)

end
end Residual
#print axioms Residual.smallToll
#print axioms Residual.shortGap
#print axioms Residual.upperFee
#print axioms Residual.rayEq
#print axioms Residual.noTail23

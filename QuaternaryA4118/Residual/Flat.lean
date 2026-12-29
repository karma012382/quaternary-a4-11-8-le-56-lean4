import QuaternaryA4118.Residual.Budget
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


theorem rankBound (v : Model C B d b p t m e j D U R T) : (D.length:Int) ≤ 24 := by
  zlin zadd_le_add v.rank.bound (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (fiveUp v))

theorem noFlat (v : Model C B d b p t m e j D U R T)
    (z : e = 0) (a : 23 ≤ (D.length:Int)) : False := by
  have g := RankCuts.upper106 v.valid v.mass57
  have h := zle_antisymm (v.rank.shortUpper (by rw [z]; decide)) v.rank.upper
  obtain ⟨_,bn,_,tn,mn,_⟩ := v.ledger.nonneg
  have k : (D.length:Int) = 24 := by
    rcases zle_or_lt (D.length:Int) 23 with u|u
    case inr => exact zle_antisymm (rankBound v) (zadd_one_le_of_lt u)
    have r := ledgerCeil v (w:=53) u g
    have x := zle_trans (zle_of_eq h) u
    exact absurd (show (2*57:Int) ≤ 27+3*23+2*8 by
      zlin zadd_le_add (zadd_le_add (SupportBounds.central v z a) (zmul_le_mul_left (by decide : (0:Int) ≤ 3) x))
        (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2)
          (zadd_le_add r (zle_of_eq v.ledger.massEq))) (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 3) mn)
          (zmul_le_mul_left (by decide : (0:Int) ≤ 2) bn)))) (by decide)
  have n := ledgerFloor v (w:=53) (zle_of_eq k) g
  have r := cubic v z k (by zlin zadd_le_add n bn)
  have w := zle_trans (returnLimit v.valid v.trace r) (zadd_le_add (zle_refl _) (restMass v.rank.parts))
  have l : p+3*t ≤ 26 := by
    rcases flatGate v z a with b|b
    · exact zle_trans b (by decide)
    exact zle_of_eq b.1
  have u : 3*t+b ≤ 6 := by zlin zle_trans n (zmul_le_mul_left (by decide) l)
  have i : 9 ≤ 4*t+b := by
    zlin zadd_le_add w (zadd_le_add (zle_of_eq v.ledger.massEq)
      (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zle_of_eq (h.trans k))))
  exact absurd (show (3*9:Int) ≤ 4*6 by
    zlin zadd_le_add bn (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 3) i)
      (zmul_le_mul_left (by decide : (0:Int) ≤ 4) u))) (by decide)

theorem highShape (v : Model C B d b p t m e j D U R T) (g : count C = 106) :
    (D.length:Int) = 24 ∧ (U.length:Int) = 5 ∧ 2 ≤ e ∧ 3 ≤ m := by
  have k := rank24 v g
  have r := noFlat v (a:=zle_trans (by decide) k)
  exact ⟨zle_antisymm (rankBound v) k,zle_antisymm (five106 v g) (fiveUp v),
    v.rank.parts.tailEdges.2.resolve_left r,(forest3 v.rank.parts).resolve_left r⟩
end
end Residual
#print axioms Residual.rankBound
#print axioms Residual.noFlat
#print axioms Residual.highShape

import QuaternaryA4118.SupportBounds.Forest
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace SupportBounds
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles SliceBounds
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}

variable {T X Y : List V} {D U : List PV} {P v : V} {y a : W} {B : Code}

instance num47k (ρ : List Int) : Reify ρ (47 : Int) (.num 47) ρ := reifyNum ρ 47
variable {e j b : Int} {R : List V}

theorem highBarrier (v : Model C B d b p t m e j D U R T)
    (g : count C ≤ 2*47) (k : 25 ≤ (D.length:Int)) : False := by
  obtain ⟨_,c,_,tn,_,en,_⟩ := v.ledger.nonneg
  have h := rankHigh v k
  have n := v.dimensions.2.2.2.1
  have a := ledgerFloor v (w:=47) (zle_refl _) g
  have r := zle_trans a (zmul_le_mul_left (by decide) h)
  have u := zadd_le_add r (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 3) tn) c)
  have k26 : 26 ≤ (D.length:Int) := zle_of_mul_le_mul_left (by decide : (0:Int)<3) (by zlin u)
  have t0 : t = 0 := zle_antisymm (zle_of_mul_le_mul_left (by decide : (0:Int)<3)
    (by zlin zadd_le_add (zadd_le_add r c) (zmul_le_mul_left (by decide : (0:Int) ≤ 3) n))) tn
  have p23 : 23 ≤ p := by
    rw [t0] at a
    exact zle_of_mul_le_mul_left (by decide : (0:Int)<2) (by
      zlin zadd_le_add (zadd_le_add a c) (zmul_le_mul_left (by decide : (0:Int) ≤ 3) n))
  have x := v.loss.2.2
  rw [t0] at x
  have i : 3*m ≤ 9+e := by
    zlin zadd_le_add x (zmul_le_mul_left (by decide : (0:Int) ≤ 3) (zadd_le_add n p23))
  have y := v.rank.parts.tailEdges.1
  have l : m ≤ 4 := by
    rcases zle_or_lt m 4 with z|z
    · exact z
    exact False.elim (absurd (show (2*5:Int) ≤ 9 by
      zlin zadd_le_add (zadd_le_add i y) (zmul_le_mul_left (by decide : (0:Int) ≤ 2)
        (zadd_one_le_of_lt z))) (by decide))
  have d11 : 11 ≤ d+m := by
    zlin zadd_le_add (zle_of_eq v.ledger.massEq) (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) h) (zmul_le_mul_left (by decide : (0:Int) ≤ 3) tn))
  have c' := g
  rw [v.ledger.countEq,t0] at c'
  have w : e+9 ≤ 3*m := by
    apply zle_of_mul_le_mul_left (by decide : (0:Int)<2)
    zlin zadd_le_add c' (zmul_le_mul_left (by decide : (0:Int) ≤ 2)
      (zadd_le_add (zadd_le_add c p23) (zmul_le_mul_left (by decide : (0:Int) ≤ 3) d11)))
  have m3 : m ≤ 3 := by
    have q := v.rank.shortUpper (by zlin zadd_le_add w (zmul_le_mul_left (by decide : (0:Int) ≤ 3) l))
    zlin zadd_le_add (zle_trans q n) (zadd_le_add p23 tn)
  have e0 := zle_antisymm (show e ≤ 0 by zlin zadd_le_add w (zmul_le_mul_left (by decide : (0:Int) ≤ 3) m3)) en
  have f := v.flatFull e0 (zle_antisymm v.rank.bound (by
    zlin zadd_le_add k26 (zmul_le_mul_left (by decide : (0:Int) ≤ 2) v.dimensions.1)))
  rw [f.2] at k26; exact absurd k26 (by decide)

end
end SupportBounds
#print axioms SupportBounds.highBarrier

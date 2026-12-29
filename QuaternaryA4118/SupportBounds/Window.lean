import QuaternaryA4118.SupportBounds.Center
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

variable {e j b : Int} {R : List V}

theorem ledgerFloor (v : Model C B d b p t m e j D U R T) (a : (D.length:Int) ≤ n)
    (g : count C ≤ 2*w) : 3*57-w-3*n+3*t+b ≤ 2*(p+3*t) := by
  apply zle_of_mul_le_mul_left (by decide : (0:Int) < 2)
  zlin zadd_le_add (zle_trans v.ledger.second g) (zmul_le_mul_left (by decide : (0:Int) ≤ 6) a)

theorem ledgerCeil (v : Model C B d b p t m e j D U R T) (a : (D.length:Int) ≤ n)
    (g : count C ≤ 2*w) : 2*57-w+d+b+m ≤ 3*n := by
  apply zle_of_mul_le_mul_left (by decide : (0:Int) < 2)
  zlin zadd_le_add (zle_trans v.ledger.first g) (zmul_le_mul_left (by decide : (0:Int) ≤ 6) a)

theorem rankHigh (v : Model C B d b p t m e j D U R T)
    (a : 25 ≤ (D.length:Int)) : p+3*t ≤ 23 := by
  have k := ledgerFloor v (w:=53) v.dimensions.2.2.2.1 (upper106 v.valid v.mass57)
  rcases zle_or_lt (p+3*t) 23 with h|h
  · exact h
  have l := ((gates v).1 a).1 (zmul_le_mul_left (by decide) (zadd_one_le_of_lt h))
  exact absurd (show (40:Int) ≤ 37 by zlin zadd_le_add (zle_trans k l) v.ledger.nonneg.2.1) (by decide)

theorem central (v : Model C B d b p t m e j D U R T)
    (z : e = 0) (a : 23 ≤ (D.length:Int)) : p+3*t ≤ 27 := by
  rcases zle_or_lt (D.length:Int) 24 with k|k
  case inr => exact zle_trans (rankHigh v (zadd_one_le_of_lt k)) (by decide)
  have u := ledgerFloor v (w:=53) k (upper106 v.valid v.mass57)
  rcases zle_or_lt (p+3*t) 27 with h|h
  · exact h
  have l := ((gates v).2 z a k).2.1 (zadd_one_le_of_lt h)
  exact absurd (show (46:Int) ≤ 37+8 by zlin zadd_le_add (zadd_le_add u l) v.ledger.nonneg.2.1) (by decide)

theorem tailFloor (v : Model C B d b p t m e j D U R T) (g : count C ≤ 2*w)
    (u : e ≤ 3) : 2*57-w+d+b+m+e ≤ 3*(D.length:Int) := by
  rw [v.ledger.countEq] at g
  have k := v.ledger.massEq
  have l := zmul_le_mul_left (by decide : (0:Int) ≤ 3) (v.rank.shortUpper u)
  apply zle_of_mul_le_mul_left (by decide : (0:Int) < 2)
  zlin zadd_le_add g (zmul_le_mul_left (by decide : (0:Int) ≤ 2)
    (zadd_le_add l (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zle_of_eq k))))

theorem lowStop (v : Model C B d b p t m e j D U R T) (g : count C ≤ 2*45) : False := by
  obtain ⟨a,c,_,tn,mn,_⟩ := v.ledger.nonneg
  rcases zle_or_lt (D.length:Int) 24 with k|k
  case inr =>
    have q := ledgerFloor v v.dimensions.2.2.2.1 g
    have z := zmul_le_mul_left (by decide : (0:Int) ≤ 2) (rankHigh v (zadd_one_le_of_lt k))
    exact absurd (show (48:Int) ≤ 2*23 by zlin zadd_le_add (zle_trans q z) (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 3) tn) c)) (by decide)
  have y := ledgerCeil v k g
  have r : 23 ≤ (D.length:Int) := by
    rcases zle_or_lt (D.length:Int) 22 with i|i
    · have b := ledgerCeil v i g
      exact absurd (show (3*23:Int) ≤ 3*22 by zlin zadd_le_add b (zadd_le_add (zadd_le_add a c) mn)) (by decide)
    exact zadd_one_le_of_lt i
  have m3 : d+m ≤ 3 := by zlin zadd_le_add y c
  have h := v.rank.parts.tailEdges
  have z : e = 0 := by
    rcases h.2 with b|b
    · exact b
    have i := tailFloor v g (zle_trans h.1 (by zlin zadd_le_add m3 a))
    have u := zle_trans i (zmul_le_mul_left (by decide) k)
    exact absurd (show (3*23+4:Int) ≤ 3*24 by zlin zadd_le_add u (zadd_le_add (zadd_le_add a c) (zadd_le_add b (zle_trans b h.1)))) (by decide)
  have l := central v z r
  have f := zle_trans (v.rank.shortUpper (by rw [z]; decide)) k
  have j := zadd_le_add l (zmul_le_mul_left (by decide : (0:Int) ≤ 3) f)
  have y := zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) m3) j
  exact absurd (show (2*57:Int) ≤ 2*3+27+3*24 by
    zlin zadd_le_add (zadd_le_add y (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zle_of_eq v.ledger.massEq)))
      (zmul_le_mul_left (by decide : (0:Int) ≤ 3) mn)) (by decide)

theorem lower92 (hc : Valid C) (hm : mass C = 57) : 2*46 ≤ count C := by
  obtain ⟨B,d,b,p,t,m,e,j,D,U,R,T,v⟩ := model57 hc hm
  obtain ⟨q,y⟩ := count_even hc
  rw [y]
  rcases zle_or_lt q 45 with u|u
  · exact False.elim (lowStop v (by rw [y]; exact zmul_le_mul_left (by decide) u))
  exact zmul_le_mul_left (by decide) (zadd_one_le_of_lt u)

end
end SupportBounds
#print axioms SupportBounds.ledgerFloor
#print axioms SupportBounds.ledgerCeil
#print axioms SupportBounds.rankHigh
#print axioms SupportBounds.central
#print axioms SupportBounds.tailFloor
#print axioms SupportBounds.lowStop
#print axioms SupportBounds.lower92

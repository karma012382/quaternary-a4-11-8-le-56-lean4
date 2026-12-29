import QuaternaryA4118.RankCuts.LowRank
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 200000
namespace RankCuts
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles SliceBounds SupportBounds
noncomputable section
variable {C A B : Code} {i b : Nat} {o x y : W} {m p n d t w q r z : Int}
variable {T X Y R : List V} {D U : List PV} {P v : V} {f : Mask} {g : TestV}
variable {e j b : Int}


theorem rank24 (v : Model C B d b p t m e j D U R T) (g : count C = 106) :
    24 ≤ (D.length:Int) := by
  rcases zle_or_lt (D.length:Int) 23 with a|a
  case inr => exact zadd_one_le_of_lt a
  have k := rank23 v g
  obtain ⟨x,y⟩ := tail23 v g (zle_antisymm a k)
  obtain ⟨dn,bn,_⟩ := v.ledger.nonneg
  have q := v.ledger.countEq
  rw [g] at q
  have l : 40+2*b ≤ p+3*t := by
    apply zle_of_mul_le_mul_left (by decide : (0:Int)<2)
    zlin zadd_le_add (zle_of_eq q) (zmul_le_mul_left (by decide : (0:Int) ≤ 2)
      (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 3) x) (zle_trans v.rank.parts.tailEdges.1 y)))
  have lo : 40 ≤ p+3*t := by zlin zadd_le_add l (zmul_le_mul_left (by decide : (0:Int) ≤ 2) bn)
  have w : Large p t d b m e D.length := ⟨by zlin zadd_le_add l (by decide : (34:Int) ≤ 40),
    .inl k,zle_trans (by decide) lo,zle_trans (show d+m ≤ 7 by zlin zadd_le_add (zadd_le_add x y) bn) (by decide)⟩
  rcases centerGate v g w with r|⟨r,c⟩
  · exact absurd (show (38:Int) ≤ 10*3+4 by
      zlin zadd_le_add r.1.2.2.1 (zadd_le_add y (zadd_le_add
        (zmul_le_mul_left (by decide : (0:Int) ≤ 10) x) (zmul_le_mul_left (by decide : (0:Int) ≤ 8) bn)))) (by decide)
  have b := c (zle_trans (show b ≤ 3 by zlin zadd_le_add x dn) (by decide))
  have h := (longGate v w.1 w.2.1 (zle_trans (by decide) lo)).2 b
  exact absurd (show (6+2:Int) ≤ 3+4 by zlin zadd_le_add (zadd_le_add h r) (zadd_le_add x y)) (by decide)

theorem rankSplit (v : Model C B d b p t m e j D U R T) (g : count C = 106) :
    ((D.length:Int) = 24 ∧ (U.length:Int) = 5) ∨
    ((D.length:Int) = 26 ∧ (U.length:Int) = 4 ∧ p+3*t ≤ 21 ∧ t = 0) := by
  rcases zle_or_lt (U.length:Int) 4 with l|l
  · obtain ⟨a,h,t,_⟩ := forceRank v l
    exact .inr ⟨a,zle_antisymm l v.dimensions.1,h,t⟩
  have u := zadd_one_le_of_lt l
  exact .inl ⟨zle_antisymm (by
    zlin zadd_le_add v.rank.bound (zmul_le_mul_left (by decide : (0:Int) ≤ 2) u)) (rank24 v g),
    zle_antisymm (five106 v g) u⟩
end
end RankCuts
#print axioms RankCuts.rank24
#print axioms RankCuts.rankSplit

import QuaternaryA4118.Residual.Toll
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



theorem close106 (v : Model C B d b p t m e j D U R T) (g : count C = 106) : False := by
  obtain ⟨k,_,ee,_⟩ := highShape v g
  have db := dbThree v g
  obtain ⟨dn,bn,_⟩ := v.ledger.nonneg
  have f := feeEq v
  rw [k,g] at f
  have q : fee p t m e 24+d+b = 11 :=
    zle_antisymm (zle_of_mul_le_mul_left (by decide : (0:Int)<2) (by change 2*(fee p t m e 24+d+b) ≤ 2*11; zlin zle_of_eq f))
      (zle_of_mul_le_mul_left (by decide : (0:Int)<2) (by change 2*11 ≤ 2*(fee p t m e 24+d+b); zlin zle_of_eq f.symm))
  obtain ⟨e4,m4,h⟩ := (toll v (fun z => absurd (zle_trans ee (zle_of_eq z)) (by decide))).2
    (by rw [k]; zlin zadd_le_add (zle_of_eq q) db) k
  rw [k] at h
  have w : d+b ≤ 3 := by zlin zadd_le_add (zle_of_eq q) (zle_of_eq h.symm)
  have a := v.ledger.countEq
  rw [g,e4] at a
  have z : 40+2*b ≤ p+3*t := by
    apply zle_of_mul_le_mul_left (by decide : (0:Int)<2)
    zlin zadd_le_add (zle_of_eq a) (zmul_le_mul_left (by decide : (0:Int) ≤ 6) w)
  have u : 40 ≤ p+3*t := by zlin zadd_le_add z (zmul_le_mul_left (by decide : (0:Int) ≤ 2) bn)
  have dm : d+b+m ≤ 7 := by rw [m4]; zlin w
  have y : Large p t d b m e D.length := ⟨by zlin zadd_le_add z (by decide : (34:Int) ≤ 40),
    .inl (by rw [k]; decide),zle_trans (by decide) u,zle_trans (show d+m ≤ 7 by zlin zadd_le_add dm bn) (by decide)⟩
  rcases centerGate v g y with r|⟨r,c⟩
  · exact absurd (show (38:Int) ≤ 10*3+4 by
      zlin zadd_le_add r.1.2.2.1 (zadd_le_add (zle_of_eq m4) (zadd_le_add
        (zmul_le_mul_left (by decide : (0:Int) ≤ 10) w) (zmul_le_mul_left (by decide : (0:Int) ≤ 8) bn)))) (by decide)
  have h := (longGate v y.1 y.2.1 (zle_trans (by decide) u)).2
    (c (zle_trans (show b ≤ 3 by zlin zadd_le_add w dn) (by decide)))
  exact absurd (show (6+2:Int) ≤ 7 by zlin zadd_le_add (zadd_le_add h r) dm) (by decide)

theorem closed : RankCuts.Left106 := by
  intro C B d b p t m e j D U R T v g
  exact False.elim (close106 v g)

theorem upper104 (hc : Valid C) (hm : mass C = 57) : count C ≤ 104 :=
  RankCuts.upper104_of_left106 closed hc hm

end
end Residual
#print axioms Residual.close106
#print axioms Residual.closed
#print axioms Residual.upper104

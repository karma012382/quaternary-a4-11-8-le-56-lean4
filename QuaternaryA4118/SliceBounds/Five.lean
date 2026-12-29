import QuaternaryA4118.SliceBounds.Filter
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace SliceBounds
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}


variable {B : Code} {e j b : Int} {D U : List PV} {R T : List V}

theorem peelThree (pe : Peel 3 C B d b) (hc : Valid C) (g : 2 ≤ b) : 1 ≤ d := by
  obtain ⟨_,_,_,n,_,_,_,_⟩ := pe.stats hc
  have u := pe.cap hc (M:=3+b) (pe.stats hc).2.2.2.2.2.2.2
  rcases zle_or_lt d 0 with a|a
  · rw [zle_antisymm a n] at u
    exact absurd (show (2:Int) ≤ 0 by zlin zle_trans g u) (by decide)
  exact zadd_one_le_of_lt a

theorem dbThree (v : Model C B d b p t m e j D U R T) (g : count C = 106) : 3 ≤ d+b := by
  obtain ⟨o,h,y,u⟩ := profile106 v.valid v.mass57 v.no g
  rcases screen106 v g h y u with a|a
  · rcases zle_or_lt (d+b) 2 with l|l
    · exact absurd (show (11:Int) ≤ 8 by
        zlin zadd_le_add a.1 (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 4) l)
          (zmul_le_mul_left (by decide : (0:Int) ≤ 2) v.ledger.nonneg.2.1))) (by decide)
    exact zadd_one_le_of_lt l
  exact zadd_le_add (peelThree v.trace v.valid a.2.1) a.2.1

theorem five106 (v : Model C B d b p t m e j D U R T) (g : count C = 106) : (U.length:Int) ≤ 5 := by
  have a := dbThree v g
  rcases zle_or_lt (U.length:Int) 5 with u|u
  · exact u
  have s : (U.length:Int) = 6 := zle_antisymm v.dimensions.2.1 (zadd_one_le_of_lt u)
  have r := v.rank.bound
  rw [s] at r
  have k : (D.length:Int) ≤ 22 := by zlin r
  have h : d+b+m ≤ 5 := by
    apply zle_of_mul_le_mul_left (by decide : (0:Int)<2)
    have w := v.ledger.first
    rw [g] at w
    zlin zadd_le_add w (zmul_le_mul_left (by decide : (0:Int) ≤ 6) k)
  have m2 : m ≤ 2 := by zlin zadd_le_add h a
  have e2 := zle_trans v.rank.parts.tailEdges.1 m2
  have f := v.rank.shortUpper (zle_trans e2 (by decide))
  have q : d+b+m+e+ (60+1) ≤ 3*(D.length:Int) := by
    have w := v.ledger.countEq
    rw [g] at w
    have p' : 3*d+b+p+3*t+e = 53 := by
      apply zle_antisymm <;> apply zle_of_mul_le_mul_left (by decide : (0:Int) < 2)
      · zlin zle_of_eq w.symm
      zlin zle_of_eq w
    have x : d+b+m+e+ (60+1) = 3*(p+t+m) := by
      have y := v.ledger.massEq
      apply zle_antisymm
      · zlin zadd_le_add (zle_of_eq p') (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zle_of_eq y))
      zlin zadd_le_add (zle_of_eq p'.symm) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zle_of_eq y.symm))
    rw [x]; exact zmul_le_mul_left (by decide) f
  have bnd := zle_trans q (zmul_le_mul_left (by decide) k)
  rcases v.rank.parts.tailEdges.2 with z|z
  · have p' : (D.length:Int) = 22 := by
      apply zle_antisymm k
      rcases zle_or_lt (D.length:Int) 21 with j|j
      · rw [z] at q
        exact absurd (show (64:Int) ≤ 3*21 by
          zlin zadd_le_add (zle_trans q (zmul_le_mul_left (by decide) j))
            (zadd_le_add a v.ledger.nonneg.2.2.2.2.1)) (by decide)
      exact zadd_one_le_of_lt j
    exact (v.flatFull z (by rw [s,p']; rfl)).1 ▸ zle_refl _
  have m' := zle_trans z v.rank.parts.tailEdges.1
  exact absurd (show (68:Int) ≤ 66 by zlin zadd_le_add bnd (zadd_le_add a (zadd_le_add m' z))) (by decide)
end
end SliceBounds
#print axioms SliceBounds.peelThree
#print axioms SliceBounds.dbThree
#print axioms SliceBounds.five106

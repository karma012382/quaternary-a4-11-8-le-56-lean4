import QuaternaryA4118.Residual.Bill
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



theorem toll (v : Model C B d b p t m e j D U R T) (ne : e ≠ 0) :
    5 ≤ fee p t m e D.length ∧
      (fee p t m e D.length ≤ 8 → (D.length:Int) = 24 → e = 4 ∧ m = 4 ∧ fee p t m e D.length = 8) := by
  obtain ⟨L,f,⟨z,_⟩|⟨g,r,ml,el,i⟩⟩ := forestBill v.rank.parts
  · exact False.elim (ne z)
  have a := gramMaximal v.rank.gramFrame v.rank.full f
  have q : fee p t m e L.length ≤ fee p t m e D.length := by
    unfold fee; zlin zmul_le_mul_left (by decide : (0:Int) ≤ 3) a
  refine ⟨zle_trans g q,?_⟩
  intro h k
  have s : U.length = 5 := Int.ofNat.inj (zle_antisymm (show (U.length:Int) ≤ 5 by
    have b := v.rank.bound; rw [k] at b
    exact zle_of_mul_le_mul_left (by decide : (0:Int)<2) (by change 2*(U.length:Int) ≤ 2*5; zlin b)) (fiveUp v))
  have lt : (L.length:Int)+1 ≤ (D.length:Int) := by
    rcases zle_or_lt (D.length:Int) (L.length:Int) with y|y
    case inr => exact zadd_one_le_of_lt y
    have b := i (zle_trans q (zle_trans h (by decide)))
    rw [(zle_antisymm a y).trans k] at b
    have t : Flip (Left U) 23 := grow b (fun _ v' _ i => symO (v' _ (v.rank.orth _ i)))
    have u := v.diag
    have c := v.ceilingQuot
    rw [s] at c u
    exact False.elim (flipBad t (leftClosed U) c u ⟨11,.inr ⟨rfl,rfl⟩⟩)
  have l : fee p t m e L.length+3 ≤ fee p t m e D.length := by
    unfold fee; zlin zmul_le_mul_left (by decide : (0:Int) ≤ 3) lt
  have w := zle_antisymm h (show 8 ≤ fee p t m e D.length by zlin zadd_le_add g l)
  rcases r (by zlin zle_trans l h) with a|⟨a,b⟩
  · have nn := v.rank.parts.tailEdges.2.resolve_left ne
    have u := v.rank.shortUpper (zle_trans a (by decide))
    exact False.elim (tailDisc v s (w:=1) (.inl ⟨zle_antisymm a nn,rfl⟩)
      (by rw [zle_antisymm u v.rank.upper,k]; rfl))
  exact ⟨a,b,w⟩

theorem tightToll (v : Model C B d b p t m e j D U R T) (ne : e ≠ 0) :
    (fee p t m e D.length ≤ 10 → e ≤ 8) ∧
      (fee p t m e D.length ≤ 9 → (D.length:Int) = 24 → m+3 ≤ fee p t m e D.length) := by
  obtain ⟨L,f,⟨z,_⟩|⟨g,r,ml,el,i⟩⟩ := forestBill v.rank.parts
  · exact False.elim (ne z)
  have a := gramMaximal v.rank.gramFrame v.rank.full f
  have q : fee p t m e L.length ≤ fee p t m e D.length := by
    unfold fee; zlin zmul_le_mul_left (by decide : (0:Int) ≤ 3) a
  refine ⟨fun h => el (zle_trans q h),?_⟩
  intro h k
  have s : U.length = 5 := Int.ofNat.inj (zle_antisymm (show (U.length:Int) ≤ 5 by
    have b := v.rank.bound; rw [k] at b
    exact zle_of_mul_le_mul_left (by decide : (0:Int)<2) (by change 2*(U.length:Int) ≤ 2*5; zlin b)) (fiveUp v))
  have lt : (L.length:Int)+1 ≤ (D.length:Int) := by
    rcases zle_or_lt (D.length:Int) (L.length:Int) with y|y
    case inr => exact zadd_one_le_of_lt y
    have b := i (zle_trans q h)
    rw [(zle_antisymm a y).trans k] at b
    have t : Flip (Left U) 23 := grow b (fun _ v' _ i => symO (v' _ (v.rank.orth _ i)))
    have u := v.diag
    have c := v.ceilingQuot
    rw [s] at c u
    exact False.elim (flipBad t (leftClosed U) c u ⟨11,.inr ⟨rfl,rfl⟩⟩)
  have l : fee p t m e L.length+3 ≤ fee p t m e D.length := by
    unfold fee; zlin zmul_le_mul_left (by decide : (0:Int) ≤ 3) lt
  zlin zadd_le_add ml l

theorem feeEq (v : Model C B d b p t m e j D U R T) :
    2*(fee p t m e D.length+d+b+2*57) = 2*3*(D.length:Int)+count C := by
  unfold fee
  rw [v.ledger.massEq,v.ledger.countEq]; ring

end
end Residual
#print axioms Residual.toll
#print axioms Residual.tightToll
#print axioms Residual.feeEq

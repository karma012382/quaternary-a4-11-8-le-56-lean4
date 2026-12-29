import QuaternaryA4118.Residual.Fewer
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



theorem insertCenter (r : Nat) {P : V → Prop} (c : Closed P) (h : P v) (a : Norm v q)
    (l : Negative (Marked P v) n) (e : n+q = 20) (j : n ≤ (r:Int)) : Negative P (1+n) := by
  induction r generalizing n P v q with
  | zero =>
    have z := zle_antisymm (show n ≤ 0 from j) l.nn
    rw [z] at e ⊢
    have k : q = 20 := by lin_eq e
    rw [k] at a
    obtain ⟨r,b⟩ := a
    exact .cons h ⟨r+7,by lin_eq b⟩ .nil
  | succ r ih =>
    cases l with
    | nil => exact ih c h a .nil e (znn_ofNat _)
    | @cons _ x m p b t =>
      obtain ⟨y,o,i⟩ := project c h a p b t
      rw [Int.natCast_succ] at j
      exact .cons p.1 b (ih (cutClosed c x) y o i (by lin_eq e) (by zlin j))

end
end Residual
#print axioms Residual.insertCenter

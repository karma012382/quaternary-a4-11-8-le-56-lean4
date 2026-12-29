import QuaternaryA4118.RankCuts.Shift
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

theorem monoSum (hc : Valid C) (ha : Valid A) (s : Sub A C)
    {u : W → Int} (nn : ∀ x, 0 ≤ u x) : lsum A u ≤ lsum C u := by
  have z : ∀ y, y ∈ C → lsum A (fun x => diag x y) ≤ 1 := by
    intro y hy
    induction A with
    | nil => exact zzero_le_one
    | cons x A ih =>
      cases h : Nat.beq (AqIV.hd x y) 0 with
      | false =>
        rw [lsum_cons,show diag x y = 0 by unfold diag; rw [h]; rfl,zzero_add]
        exact ih ha.2 (fun _ t => s _ (.tail _ t))
      | true =>
        rcases splitDrop hc (s x (.head _)) hy with a|a
        · rw [a]
          unfold diag
          rw [lsum_congr' (fun w => congrArg (fun n => ind (Nat.beq n 0)) (hd_comm w x))]
          exact zle_of_eq (lsum_diag_one ha (.head _))
        exact absurd (nbeq_eq h) (Nat.ne_of_gt (farDrop hc (s x (.head _)) a).2)
  have q := lsum_le (L:=C) (fun y hy => zmul_le_mul_right (nn y) (z y hy))
  rw [lsum_congr' (f:=fun y => lsum A (fun x => diag x y)*u y)
    (g:=fun y => lsum A (fun x => diag x y*u y)) (fun y => (lsum_mul_right _ _ _).symm),
    lsum_swap] at q
  unfold diag at q
  rw [lsum_congr (fun x hx => lsum_diag hc x (s _ hx) u),lsum_mul,zone_mul] at q
  exact q
end
end RankCuts
#print axioms RankCuts.monoSum

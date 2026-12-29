import QuaternaryA4118.ColumnLoss.Labels



set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

namespace ColumnLoss
open CodeLab AqIV CodeFoundation
noncomputable section

 

 
theorem row_loss_comp {L : Code} (hc : IsCode 4 11 8 L) {x : W} (hx : x ∈ L)
    (h2 : ∀ y, y ∈ L → diag x y = 0 → ag2 x y = 2) : lsum L (loss x) = mass L - 1 := by
  have e : ∀ y, y ∈ L → loss x y = 1 - diag x y := by
    intro y hy
    cases q : Nat.beq (AqIV.hd x y) 0 with
    | true =>
      have h0 : AqIV.hd x y = 0 := nbeq_eq q
      have e11 := AqIV.ag2_add_hd x y
      rw [h0] at e11
      have a11 : ag2 x y = 11 := e11
      unfold loss ag diag
      rw [a11, q]
      decide
    | false =>
      have hd0 : diag x y = 0 := by unfold diag; rw [q]; rfl
      have a2 := h2 y hy hd0
      unfold loss ag
      rw [a2, hd0]
      decide
  have d1 : lsum L (diag x) = 1 := lsum_diag_one hc hx
  rw [lsum_congr e, lsum_sub, lsum_one, d1]
  rfl

 
theorem row_loss_in_group {C : Code} (hc : IsCode 4 11 8 C) (i b : Nat) (k : W → Bool) {x : W}
    (hx : x ∈ lfilter k (cell C i b))
    (h2 : ∀ y, y ∈ lfilter k (cell C i b) → diag x y = 0 → ag2 x y = 2) :
    lsum (lfilter k (cell C i b)) (loss x) = mass (lfilter k (cell C i b)) - 1 :=
  row_loss_comp (isCode_lfilter k (isCell hc i b)) hx h2

 

 
theorem p_values : pp 2 = 2 * 1 ∧ pp 1 = 2 * 3 ∧ pp 0 = 2 * 6 := by decide

theorem c1_two (C : Code) : (∀ u : Int, 2 * (3 - u) ≤ pp u) ∧ 2 * W2 C ≤ quadExcess C :=
  ⟨pp_ge, quadExcess_ge C⟩

 

 
def cellCost (C : Code) (i b j e : Nat) : Int := off i j * pp (size (cell C i b) j e)

theorem cellCost_symm (C : Code) (i b j e : Nat) : cellCost C i b j e = cellCost C j e i b := by
  unfold cellCost
  rw [size_symm, show off i j = off j i by unfold off; rw [nbeq_comm]]

 
theorem quadExcess_cells (C : Code) :
    quadExcess C = S 11 (fun i => S 4 (fun b => S 11 (fun j => S 4 (fun e => cellCost C i b j e)))) := by
  unfold quadExcess dd colPP cellCost
  apply S_congr; intro i _
  apply S_congr; intro b _
  apply S_congr; intro j _
  exact (S_mul 4 _ _).symm

 
theorem quadExcess_mirror (C : Code) :
    quadExcess C = S 11 (fun j => S 4 (fun e => S 11 (fun i => S 4 (fun b => cellCost C i b j e)))) := by
  rw [quadExcess_cells]
  have s1 : S 11 (fun i => S 4 (fun b => S 11 (fun j => S 4 (fun e => cellCost C i b j e)))) =
      S 11 (fun i => S 4 (fun b => S 11 (fun j => S 4 (fun e => cellCost C j e i b)))) :=
    S_congr (fun i _ => S_congr (fun b _ => S_congr (fun j _ => S_congr (fun e _ =>
      cellCost_symm C i b j e))))
  rw [s1]

 
theorem fifteen_mirror {C : Code} (hc : IsCode 4 11 8 C) {j e : Nat} (hj : j < 11)
    (h15 : size C j e = 15) {i : Nat} (hi : i < 11) (hne : i ≠ j) {b : Nat} (hb : b < 4) :
    cellCost C i b j e = 0 := by
  rw [cellCost_symm]
  unfold cellCost
  have c := fifteen_cells hc hj h15 hi hne hb
  rw [off_ne hne]
  unfold pp
  rcases zle_or_lt (size (cell C j e) i b) 3 with h|h
  · have z : size (cell C j e) i b = 3 := zle_antisymm h c.1
    rw [z]; decide
  · have z : size (cell C j e) i b = 4 := zle_antisymm c.2 (zadd_one_le_of_lt h)
    rw [z]; decide

end
end ColumnLoss

#print axioms ColumnLoss.row_loss_comp
#print axioms ColumnLoss.row_loss_in_group
#print axioms ColumnLoss.p_values
#print axioms ColumnLoss.c1_two
#print axioms ColumnLoss.cellCost_symm
#print axioms ColumnLoss.quadExcess_cells
#print axioms ColumnLoss.quadExcess_mirror
#print axioms ColumnLoss.fifteen_mirror

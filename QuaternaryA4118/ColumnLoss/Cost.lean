import QuaternaryA4118.ColumnLoss.Spec



set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

namespace ColumnLoss
open CodeLab AqIV CodeFoundation
noncomputable section

 

 
def pp (u : Int) : Int := (u - 3) * (u - 4)

theorem pp_nonneg (u : Int) : 0 ≤ pp u := by
  have h := consec_nonneg (u - 3)
  unfold pp
  zlin h

 
theorem pp_zero {u : Int} (h : pp u = 0) : 3 ≤ u ∧ u ≤ 4 := by
  unfold pp at h
  constructor
  · apply zle_of_not_lt
    intro hu
    have a : 0 < 3 - u := by zlin zadd_one_le_of_lt hu
    have b : 0 < 4 - u := by zlin zadd_le_add (zadd_one_le_of_lt hu) (show (0:Int) ≤ 1 by decide)
    have p := zmul_pos a b
    have e : (3 - u) * (4 - u) = (u - 3) * (u - 4) := by ring
    rw [e, h] at p
    exact zlt_irrefl 0 p
  · apply zle_of_not_lt
    intro hu
    have a : 0 < u - 3 := by zlin zadd_le_add (zadd_one_le_of_lt hu) (show (0:Int) ≤ 1 by decide)
    have b : 0 < u - 4 := by zlin zadd_one_le_of_lt hu
    have p := zmul_pos a b
    rw [h] at p
    exact zlt_irrefl 0 p

 
def colPP (L : Code) (j : Nat) : Int := S 4 (fun e => pp (size L j e))

theorem colPP_nonneg (L : Code) (j : Nat) : 0 ≤ colPP L j :=
  S_nonneg (fun _ _ => pp_nonneg _)

theorem colPP_eq (L : Code) (j : Nat) : colPP L j = collision L j - 7 * mass L + 48 := by
  unfold colPP pp
  rw [S_congr (g := fun e => (size L j e * size L j e - 7 * size L j e) + 12) (fun _ _ => by ring),
    S_add, S_sub, S_mul, S_const, size_sum, size_sq]
  change collision L j - 7 * mass L + 4 * 12 = _
  ring

theorem off_nonneg (i j : Nat) : 0 ≤ off i j := by
  unfold off
  cases Nat.beq j i
  · rw [ind_false]; decide
  · rw [ind_true]; decide

 
def dd (L : Code) (i : Nat) : Int := S 11 (fun j => off i j * colPP L j)

theorem dd_nonneg (L : Code) (i : Nat) : 0 ≤ dd L i :=
  S_nonneg (fun j _ => zmul_nonneg (off_nonneg i j) (colPP_nonneg L j))

 

 
theorem loss_exact {L : Code} (hc : IsCode 4 11 8 L) {i b : Nat} (hi : i < 11) (hf : fixed L i b) :
    localLoss L = 2 * capPoly (mass L) - dd L i := by
  have h : S 11 (collision L) = S 11 (fun j => ind (Nat.beq j i) * (mass L * mass L) +
      (off i j * colPP L j + off i j * (7 * mass L - 48))) := by
    apply S_congr
    intro j _
    unfold off
    cases e : Nat.beq j i with
    | false => rw [ind_false, colPP_eq]; ring
    | true => rw [ind_true, nbeq_eq e, fixed_coll hf]; ring
  rw [loss_eq hc, h, S_add, S_add, S_beq hi (fun _ => mass L * mass L), S_mul_right, offsum hi]
  unfold dd capPoly
  ring

 
theorem cell_loss_nn {C : Code} (hc : IsCode 4 11 8 C) (i b : Nat) : 0 ≤ localLoss (cell C i b) :=
  loss_nn (isCell hc i b)

 
theorem dd_le {C : Code} (hc : IsCode 4 11 8 C) {i : Nat} (hi : i < 11) (b : Nat) :
    dd (cell C i b) i ≤ 2 * capPoly (size C i b) := by
  have h := cell_loss_nn hc i b
  rw [loss_exact (isCell hc i b) hi (fixed_cell C i b)] at h
  change 0 ≤ 2 * capPoly (size C i b) - dd (cell C i b) i at h
  zlin h

 

 
theorem loss_total {C : Code} (hc : IsCode 4 11 8 C) :
    S 11 (fun i => S 4 (fun b => localLoss (cell C i b))) = 2 * count C := by
  rw [S_congr (fun i _ => sumLoss C i), ← lsum_S]
  have e : ∀ x, x ∈ C →
      S 11 (fun i => lsum C (fun y => posEq i x y * loss x y)) = 2 * lsum C (irr x) := by
    intro x hx
    rw [← lsum_S, ← lsum_mul]
    refine lsum_congr (fun y hy => ?_)
    rw [S_mul_right, show S 11 (fun i => posEq i x y) = ag x y from agS x y]
    exact (pair_facts hc hx hy).2.1
  rw [lsum_congr e, lsum_mul]
  rfl

 
theorem count_exact {C : Code} (hc : IsCode 4 11 8 C) :
    2 * count C = S 11 (fun i => S 4 (fun b => 2 * capPoly (size C i b) - dd (cell C i b) i)) := by
  rw [← loss_total hc]
  apply S_congr
  intro i hi
  apply S_congr
  intro b _
  exact loss_exact (isCell hc i b) hi (fixed_cell C i b)

 

theorem size2 (C : Code) (i b j e : Nat) :
    size (cell C i b) j e =
      lsum C (fun x => ind (Nat.beq (coord i x) b) * ind (Nat.beq (coord j x) e)) := by
  unfold size cell
  rw [lfilter_length, filterSum]

theorem size_symm (C : Code) (i b j e : Nat) : size (cell C i b) j e = size (cell C j e) i b := by
  rw [size2, size2]
  exact lsum_congr' (fun x => zmul_comm _ _)

 

theorem S_zero_each {n : Nat} {f : Nat → Int} (h0 : ∀ j, j < n → 0 ≤ f j) (h : S n f = 0)
    {j : Nat} (hj : j < n) : f j = 0 :=
  zle_antisymm (by have u := ssingle hj f h0; rw [h] at u; exact u) (h0 j hj)

theorem lsum_zero_each {α : Type} {L : List α} {f : α → Int} (h0 : ∀ a, a ∈ L → 0 ≤ f a)
    (h : lsum L f = 0) : ∀ a, a ∈ L → f a = 0 := by
  induction L with
  | nil => intro a ha; nomatch ha
  | cons x L ih =>
    have hx := h0 x (List.Mem.head L)
    have hr : 0 ≤ lsum L f := lsum_nonneg (fun a ha => h0 a (List.Mem.tail x ha))
    have hs : f x + lsum L f = 0 := h
    have fx : f x = 0 := zle_antisymm (by zlin zadd_le_add (zle_of_eq hs) hr) hx
    have fr : lsum L f = 0 := zle_antisymm (by zlin zadd_le_add (zle_of_eq hs) hx) hr
    intro a ha
    cases ha with
    | head => exact fx
    | tail _ ha => exact ih (fun b hb => h0 b (List.Mem.tail x hb)) fr a ha

 

 
theorem fifteen {C : Code} (hc : IsCode 4 11 8 C) {i b : Nat} (hi : i < 11) (h15 : size C i b = 15) :
    dd (cell C i b) i = 0 ∧ localLoss (cell C i b) = 0 := by
  have h := cell_loss_nn hc i b
  have hd := dd_nonneg (cell C i b) i
  rw [loss_exact (isCell hc i b) hi (fixed_cell C i b)] at h ⊢
  change 0 ≤ 2 * capPoly (size C i b) - dd (cell C i b) i at h
  change dd (cell C i b) i = 0 ∧ 2 * capPoly (size C i b) - dd (cell C i b) i = 0
  rw [h15] at h ⊢
  have z : dd (cell C i b) i = 0 := zle_antisymm (by unfold capPoly at h; zlin h) hd
  rw [z]
  exact ⟨rfl, rfl⟩

 
theorem fifteen_cells {C : Code} (hc : IsCode 4 11 8 C) {i b : Nat} (hi : i < 11)
    (h15 : size C i b = 15) {j : Nat} (hj : j < 11) (hne : j ≠ i) {e : Nat} (he : e < 4) :
    3 ≤ size (cell C i b) j e ∧ size (cell C i b) j e ≤ 4 := by
  have z := (fifteen hc hi h15).1
  have t := S_zero_each (fun k _ => zmul_nonneg (off_nonneg i k) (colPP_nonneg _ k)) z hj
  unfold off at t
  rw [nbeq_false hne, ind_false] at t
  have t' : colPP (cell C i b) j = 0 := by
    have e1 : (1 - 0) * colPP (cell C i b) j = colPP (cell C i b) j := by ring
    rw [← e1]; exact t
  exact pp_zero (S_zero_each (fun k _ => pp_nonneg _) t' he)

end
end ColumnLoss

#print axioms ColumnLoss.pp_zero
#print axioms ColumnLoss.colPP_eq
#print axioms ColumnLoss.loss_exact
#print axioms ColumnLoss.dd_le
#print axioms ColumnLoss.loss_total
#print axioms ColumnLoss.count_exact
#print axioms ColumnLoss.size_symm
#print axioms ColumnLoss.lsum_zero_each
#print axioms ColumnLoss.fifteen
#print axioms ColumnLoss.fifteen_cells

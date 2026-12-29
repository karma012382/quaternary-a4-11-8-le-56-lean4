import QuaternaryA4118.Peeling.Boundary
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Peeling
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells
noncomputable section

def joint (C : Code) (i j : Nat) :=
  S 4 (fun b => S 4 (fun e => cellCost C i b j e))

theorem joint_symm (C : Code) (i j : Nat) : joint C i j = joint C j i := by
  unfold joint; rw [S_swap]
  exact S_congr (fun e _ => S_congr (fun b _ => cellCost_symm C i b j e))

theorem joint_sum (C : Code) : S 11 (fun i => S 11 (joint C i)) = quadExcess C := by
  rw [quadExcess_cells]
  exact S_congr (fun i _ => S_swap 11 4 (fun j b => S 4 (fun e => cellCost C i b j e)))

theorem joint_nn (C : Code) (i j : Nat) : 0 ≤ joint C i j :=
  S_nonneg (fun _ _ => S_nonneg (fun _ _ => zmul_nonneg (off_nonneg _ _) (pp_nonneg _)))

theorem joint_small (C : Code) {i j : Nat} (ne : j ≠ i) : colPP (SS C i) j ≤ joint C i j := by
  have h := ssingle (sg_lt C i) (fun b => S 4 (fun e => cellCost C i b j e))
    (fun b _ => S_nonneg (fun _ _ => zmul_nonneg (off_nonneg _ _) (pp_nonneg _)))
  apply zle_trans _ h; apply S_le; intro a _
  unfold SS cellCost; rw [off_ne ne,zone_mul]; exact zle_refl _

theorem tangent12 {L : Code} (h : mass L = 12) (j : Nat) {e : Nat} (he : e < 4) :
    2*(size L j e-3) ≤ colPP L j := by
  have u := ssingle he (fun a => pp (size L j a)-2*(3-size L j a))
    (fun a _ => zsub_nonneg (pp_ge _))
  rw [S_sub,S_mul,S_sub,S4_const3,size_sum,h] at u
  unfold colPP
  zlin zadd_le_add u (pp_nonneg (size L j e))

def shift (C : Code) (o : W) (i j : Nat) :=
  cind C i * (off i j * (3-size (SS C i) j (coord j o)))

theorem center_coord {C : Code} {o : W} (to' : tx C o = cc C)
    {i : Nat} (hi : i < 11) (ci : isC C i = true) : coord i o = sg C i := by
  have u : S 11 (fun j => cind C j-lab C o j) = 0 := by
    rw [S_sub]; unfold cc tx at to'; rw [to']; ring
  have v := S_zero_each (fun j _ => zsub_nonneg (lab_le_cind C o j)) u hi
  rcases lab_cases C o i with z|z
  · rw [z,show cind C i = 1 by unfold cind; rw [ci]; rfl] at v; exact absurd v (by decide)
  · exact z.2.2.2

theorem bilateral {C : Code} {o : W} (to' : tx C o = cc C) {i j : Nat} (hi : i < 11) (hj : j < 11) :
    6*(cco C i j*dl C i j) ≤ joint C i j+2*shift C o i j+2*shift C o j i := by
  cases q : Nat.beq j i with
  | true =>
    rw [nbeq_eq q]; unfold cco shift; rw [off_self]; zlin joint_nn C i i
  | false =>
    have ne := nbeq_ne q
    unfold cco shift cind
    rw [off_ne ne,off_ne ne.symm]
    cases ci : isC C i <;> cases cj : isC C j
    · rw [ind_false]; zlin joint_nn C i j
    · rw [ind_false,ind_true,joint_symm C i j]
      zlin zle_trans (tangent12 (SS_mass cj) i (c_lt (i:=i) o)) (joint_small C ne.symm)
    · rw [ind_false,ind_true]
      zlin zle_trans (tangent12 (SS_mass ci) j (c_lt (i:=j) o)) (joint_small C ne)
    · rw [ind_true,center_coord to' hi ci,center_coord to' hj cj]
      have h : 2*(3-X C i j) ≤ joint C i j :=
        zle_trans (pp_ge _) (zle_trans (ssingle (sg_lt C j)
          (fun a => pp (size (SS C i) j a)) (fun _ _ => pp_nonneg _)) (joint_small C ne))
      change 6*(1*1*1*dl C i j) ≤ joint C i j+2*(1*(1*dl C i j))+2*(1*(1*dl C j i))
      rw [dl_symm C j i]; unfold dl; zlin h

theorem row_degree {C : Code} (hc : IsCode 4 11 8 C) {x : W} (hx : x ∈ C) :
    S 11 (fun i => row (cell C i (coord i x)) x) = 2*deg C x := by
  unfold row cell deg
  rw [S_congr (fun i _ => filterSum (fun y => Nat.beq (coord i y) (coord i x)) (loss x) C),
    ← lsum_S,← lsum_mul]
  apply lsum_congr
  intro y hy
  rw [S_mul_right,agS,show (ag2 y x : Int) = ag x y by unfold ag; rw [ag_comm]]
  exact (pair_facts hc hx hy).2.1

theorem center_rows {C : Code} (hc : IsCode 4 11 8 C) {o : W} (ho : o ∈ C)
    (to' : tx C o = cc C) :
    2*cc C + S 11 (fun i => S 11 (shift C o i)) ≤ 2*deg C o := by
  rw [← row_degree hc ho]; unfold cc; rw [← S_mul,← S_add]
  apply S_le; intro i hi
  have hx : o ∈ cell C i (coord i o) := mem_lfilter_of _ _ _ ho (nbeq_refl _)
  unfold shift; rw [S_mul]
  cases ci : isC C i with
  | false =>
    rw [show cind C i = 0 by unfold cind; rw [ci]; rfl]
    zlin rowNN (isCell hc i (coord i o)) hx
  | true =>
    rw [rowEq hc hi hx,show cind C i = 1 by unfold cind; rw [ci]; rfl]
    have a := center_coord to' hi ci
    rw [a,isC_sg ci]; unfold SS; exact zle_of_eq (by ring)

theorem center_degree {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    {o : W} (ho : o ∈ C) (to' : tx C o = cc C) :
    count C-88+3*W2 C ≤ 4*deg C o := by
  have r : S 11 (fun i => S 11 (fun j => shift C o j i)) = S 11 (fun i => S 11 (shift C o i)) :=
    S_swap 11 11 (fun i j => shift C o j i)
  have s : 6*W2 C ≤ quadExcess C+2*S 11 (fun i => S 11 (shift C o i))+2*S 11 (fun i => S 11 (shift C o i)) := by
    unfold W2; rw [← joint_sum]
    have a := S_le (n:=11) (fun i hi => show 6*S 11 (fun j => cco C i j*dl C i j) ≤
        S 11 (joint C i) + 2*S 11 (shift C o i) + 2*S 11 (fun j => shift C o j i) by
      rw [← S_mul,← S_mul,← S_mul,← S_add,← S_add]
      exact S_le (fun _ hj => bilateral to' hi hj))
    rw [S_mul,S_add,S_add,S_mul,S_mul,r] at a
    exact a
  have q := S_le (n:=11) (fun i hi => show cost C i + S 4 (fun b => dd (cell C i b) i) ≤
      16+8*cind C i by
    rw [cost_column hc hi]
    zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) (budget_le hm (fun b hb => hn i b hi hb)))
  rw [S_add,total_cost hc,S_add,S11_const16,S_mul] at q
  apply zle_of_mul_le_mul_left (by decide : (0:Int) < 2)
  unfold quadExcess at s
  have p := center_rows hc ho to'
  unfold cc at p
  zlin zadd_le_add (zadd_le_add s q) (zmul_le_mul_left (by decide : (0:Int) ≤ 4) p)

end
end Peeling
#print axioms Peeling.joint_symm
#print axioms Peeling.joint_sum
#print axioms Peeling.joint_nn
#print axioms Peeling.joint_small
#print axioms Peeling.tangent12
#print axioms Peeling.center_coord
#print axioms Peeling.bilateral
#print axioms Peeling.row_degree
#print axioms Peeling.center_rows
#print axioms Peeling.center_degree

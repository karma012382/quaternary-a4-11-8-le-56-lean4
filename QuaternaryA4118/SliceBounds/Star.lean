import QuaternaryA4118.SliceBounds.Leaf
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace SliceBounds
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}


def Bill (C : Code) (i : Nat) := dd (SS C i) i
def Share (C : Code) (j i : Nat) := off j i * colPP (SS C j) i
def Bare (C : Code) := ∀ i j, Twig C i j → False

theorem totalBill (hc : Valid C) (hm : mass C = 57) (hn : No16 C) :
    S 11 (Bill C) + 2*count C ≤ 176+8*cc C := by
  have u : S 11 (fun i => Bill C i + cost C i) ≤ S 11 (fun i => 16+8*cind C i) := by
    apply S_le; intro i hi
    rw [cost_column hc hi]
    have q := ssingle (sg_lt C i) (fun b => dd (cell C i b) i) (fun _ _ => dd_nonneg _ _)
    change Bill C i ≤ _ at q
    zlin zadd_le_add q (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (budget_le hm (fun b hb => hn i b hi hb)))
  rw [S_add,total_cost hc,S_add,S11_const16,S_mul] at u
  exact u

theorem bigPP (h : n ≤ 1) : 3*(3-n) ≤ ColumnLoss.pp n := by
  unfold ColumnLoss.pp
  zlin zmul_nonneg (zsub_nonneg (show n ≤ 3 from zle_trans h (by decide))) (zsub_nonneg h)

theorem partsBill (_hi : i < 11) (hj : j < 11) (ne : i ≠ j) :
    ColumnLoss.pp (X C i j) ≤ Bill C i ∧ ColumnLoss.pp (X C i j) ≤ Share C j i := by
  have l : ∀ i j, ColumnLoss.pp (X C i j) ≤ colPP (SS C i) j := fun i j =>
    ssingle (sg_lt C j) (fun b => ColumnLoss.pp (size (SS C i) j b)) (fun _ _ => pp_nonneg _)
  have q := ssingle hj _ (fun b _ => zmul_nonneg (off_nonneg i b) (colPP_nonneg (SS C i) b))
  rw [off_ne ne.symm,zone_mul] at q
  refine ⟨zle_trans (l _ _) q,?_⟩
  rw [X_symm,Share,off_ne ne,zone_mul]
  exact l _ _

theorem branchBill (hc : Valid C) (hm : mass C = 57) (hn : No16 C) (a : Bare C)
    (hi : i < 11) (hj : j < 11) :
    6*ExtremalBand.edge C i j + ind (Nat.beq i j)*Bill C j ≤ Bill C i + Share C j i := by
  cases q : Nat.beq i j with
  | true =>
    rw [nbeq_eq q,edgeSelf,ind_true,Share,off_self]; exact zle_of_eq (by ring)
  | false =>
    rw [ind_false]
    rcases zle_or_lt (ExtremalBand.edge C i j) 0 with u|u
    · unfold Share Bill
      zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 6) u)
        (zadd_le_add (dd_nonneg (SS C i) i) (zmul_nonneg (off_nonneg j i) (colPP_nonneg (SS C j) i)))
    have p := zadd_one_le_of_lt u
    have n := nbeq_ne q
    have e : isC C i = true ∧ isC C j = true := by
      unfold ExtremalBand.edge cco cind at p
      cases b : isC C i <;> cases c : isC C j <;> try exact ⟨rfl,rfl⟩
      all_goals rw [b,c] at p; exact False.elim (absurd (show (1:Int) ≤ 0 by simp only [ind_false,ind_true] at p; zlin p) (by decide))
    have f : ExtremalBand.edge C i j = 3-X C i j := by
      unfold ExtremalBand.edge cco dl cind; rw [e.1,e.2,off_ne n.symm,ind_true]; ring
    obtain ⟨l,r⟩ := partsBill (C:=C) hi hj n
    rw [f] at p ⊢
    rcases zle_or_lt (X C i j) 1 with b|b
    · zlin zadd_le_add (zle_trans (bigPP b) l) (zle_trans (bigPP b) r)
    have t : X C i j = 2 := zle_antisymm (by zlin p) (zadd_one_le_of_lt b)
    have v := zadd_one_le_of_lt (zlt_of_not_le (show ¬ Bill C i ≤ 3 from fun h =>
      a i j ⟨hc,hm,hn,hi,hj,e.1,e.2,n,t,h⟩))
    rw [t] at r ⊢
    change 2 ≤ Share C j i at r
    zlin zadd_le_add v r

theorem branchCap (hc : Valid C) (hm : mass C = 57) (hn : No16 C) (a : Bare C) (hj : j < 11) :
    6*debt C j + 2*count C ≤ 176+8*cc C := by
  have v := S_le (n:=11) (fun _ hi => branchBill hc hm hn a hi hj)
  rw [S_add,S_beq hj (fun _ => Bill C j),S_mul,S_congr (fun i _ => edgeSym C i j),S_add] at v
  change 6*debt C j + Bill C j ≤ S 11 (Bill C) + Bill C j at v
  zlin zadd_le_add v (totalBill hc hm hn)
end
end SliceBounds
#print axioms SliceBounds.totalBill
#print axioms SliceBounds.bigPP
#print axioms SliceBounds.partsBill
#print axioms SliceBounds.branchBill
#print axioms SliceBounds.branchCap

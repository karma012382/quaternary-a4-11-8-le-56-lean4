import QuaternaryA4118.LargeCells.Rows
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

 
namespace LargeCells
open CodeLab AqIV CodeFoundation ColumnLoss
noncomputable section


theorem selected {C : Code} (hc : IsCode 4 11 8 C) {i b k : Nat} (hi : i < 11)
    (hb : b < 4) (hk : k < 11) (ne : k ≠ i) (one : howmany C k = 1) :
    lsum (cell C i b) (flag C k) = 4 := by
  let L := cell C i b
  have e : lsum L (flag C k) = S 4 (fun a => 4*full C k a) := by
    unfold flag
    rw [← sumCell L k (fun a _ => full C k a)]
    apply S_congr
    intro a _
    rw [lsum_const]
    unfold full
    cases q : Nat.beq (cell C k a).length 16 with
    | false => rw [ind_false]; ring
    | true =>
      have v : size L k a = 4 := by
        unfold L; rw [size_symm]
        exact full_uniform (isCell hc k a) hk (fixed_cell C k a) (full_card _ _ _ q) hi ne.symm hb
      change size L k a * _ = _
      rw [v]
  rw [S_mul,show S 4 (full C k) = 1 from one] at e
  exact e

theorem cutAway {C : Code} (hc : IsCode 4 11 8 C) {i b k : Nat} (hi : i < 11)
    (hb : b < 4) (hk : k < 11) (ne : k ≠ i) :
    lsum (cell C i b) (fun x => flag C k x * err (cell C i b) i x)
      ≤ dd (cell C i b) i - colPP (cell C i b) k := by
  let L := cell C i b
  have u : S 11 (fun j => off i j * lsum L (fun x => flag C k x * er L j x)) ≤
      S 11 (fun j => off k j * (off i j * colPP L j)) := by
    apply S_le
    intro j _
    cases e : Nat.beq j k with
    | true =>
      rw [nbeq_eq e]
      have z : lsum L (fun x => flag C k x * er L k x) = 0 := by
        rw [← lsum_zero L]
        apply lsum_congr'
        intro x
        unfold flag full er L
        cases q : Nat.beq (cell C k (coord k x)).length 16 with
        | false => rw [ind_false]; ring
        | true => rw [cross4 hc hi hb hk ne x q,ind_true]; decide
      rw [z]; unfold off; rw [nbeq_refl,ind_true]; zlin zle_refl (0:Int)
    | false =>
      rw [show off k j = 1 by unfold off; rw [e]; rfl,zone_mul]
      apply zmul_le_mul_left (off_nonneg i j)
      apply zle_trans _ (erSum L j)
      apply lsum_le
      intro x _
      unfold er
      zlin zmul_le_mul_right (missNN (size L j (coord j x))) (show flag C k x ≤ 1 from ind_le_one _)
  rw [off_sum hk,show off i k = 1 by unfold off; rw [nbeq_false ne]; rfl,zone_mul] at u
  unfold err
  rw [lsum_congr' (fun x => (S_mul 11 (flag C k x) (fun j => off i j * er (cell C i b) j x)).symm),lsum_S]
  apply zle_trans _ u
  apply zle_of_eq
  apply S_congr
  intro j _
  rw [← lsum_mul]
  exact lsum_congr' (fun _ => by ring)

theorem twelve {C : Code} (hc : IsCode 4 11 8 C) {i b k : Nat} (hi : i < 11)
    (hb : b < 4) (hk : k < 11) (ne : k ≠ i) (one : howmany C k = 1) (t : size C i b = 12) :
    heat (cell C i b) (flag C k) + localLoss (cell C i b) ≤ 26 := by
  let L := cell C i b
  have u : heat L (flag C k) ≤ lsum L (fun x => flag C k x + flag C k x * err L i x) := by
    apply lsum_le
    intro x hx
    have v := rowBound hc hi hb hx
    rw [t] at v
    have r : flag C k x ≤ freq C x - flag C i x := by
      unfold freq
      rw [← off_sum hi (fun j => flag C j x)]
      have w := ssingle hk (fun j => off i j * flag C j x) (fun j _ => zmul_nonneg (off_nonneg i j) (ind_nonneg _))
      rw [show off i k = 1 by unfold off; rw [nbeq_false ne]; rfl,zone_mul] at w
      exact w
    have a := zadd_le_add v r
    change row L x + _ + flag C k x ≤ 2*12 - 22 + err L i x + _ at a
    unfold flag full at a ⊢
    cases q : Nat.beq (cell C k (coord k x)).length 16 with
    | false => rw [ind_false]; zlin zle_refl (0:Int)
    | true => rw [q,ind_true] at a; rw [ind_true]; zlin a
  unfold L at u
  rw [lsum_add,selected hc hi hb hk ne one] at u
  have w := cut hc hi hk ne hb
  rw [t,one] at w
  rw [loss_exact (isCell hc i b) hi (fixed_cell C i b)]
  change heat (cell C i b) (flag C k) + (2*capPoly (size C i b) - _) ≤ 26
  rw [t]; unfold capPoly
  zlin zadd_le_add (zadd_le_add u (cutAway hc hi hb hk ne)) w

def fewA (t : Int) := if t = 12 then (8:Int) else capPoly t
def fewB (h t : Int) := if t = 12 then (52:Int) else 3*ceilLoss 2 h t

theorem few1 {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) {k : Nat}
    (hk : k < 11) (one : howmany C k = 1) (w : H C = 1) : False := by
  have a : S 11 (heatCol C (flag C k)) ≤ S 11 (fun i => 8*off k i) := by
    apply S_le
    intro i hi
    cases e : Nat.beq i k with
    | true =>
      rw [nbeq_eq e,show heatCol C (flag C k) k = 0 from S_eq_zero (fun b _ => heat_self hc hk b)]
      unfold off; rw [nbeq_refl]; decide
    | false =>
      have z : howmany C i ≤ 0 := by
        have v := ssingle hi (fun j => off k j * howmany C j)
          (fun j _ => zmul_nonneg (off_nonneg k j) (hnn C j))
        rw [off_sum hk, show off k i = 1 by unfold off; rw [e]; rfl, zone_mul,
          show S 11 (howmany C) = 1 from w,one] at v
        exact v
      have u : heatCol C (flag C k) i ≤ S 4 (fun b => fewA (size C i b)) := by
        apply S_le
        intro b hb
        have v := half hc hm hk (subcell C i b)
        rw [one,zone_mul] at v
        unfold fewA
        split
        · rename_i t
          have y := twelve hc hi hb hk (nbeq_ne e).symm one t
          apply zle_of_not_lt; intro r
          have q : (27:Int) ≤ 26 := by
            zlin zadd_le_add (zadd_le_add v y) (zmul_le_mul_left (by decide : (0:Int) ≤ 3) (zadd_one_le_of_lt r))
          exact absurd q (by decide)
        · apply zle_of_mul_le_mul_left (by decide : (0:Int) < 2)
          apply zle_trans v
          rw [loss_exact (isCell hc i b) hi (fixed_cell C i b)]
          change 2*capPoly (size C i b) - _ ≤ _
          zlin dd_nonneg (cell C i b) i
      apply zle_trans u
      unfold off
      unfold howmany at z
      rw [e,ind_false,S4_eq]
      rw [S4_eq] at z
      have g := grid_use hc hm hi (p:=fun a b c d => decide (nfull a b c d ≤ 0 →
        fourS fewA a b c d ≤ 8)) (by decide +kernel)
      exact (of_decide_eq_true g) z
  rw [S_mul,offsum hk] at a
  have l := cover hc hm hk
  rw [one] at l
  exact absurd (zle_trans l a) (by decide)

theorem few2 {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) {k : Nat}
    (hk : k < 11) (one : howmany C k = 1) (w : H C = 2) (g : 110 ≤ count C) : False := by
  have u : S 11 (fun i => 2*(heatCol C (flag C k) i + cost C i)) ≤
      S 11 (fun i => 52 + 24*(off k i * howmany C i)) := by
    apply S_le
    intro i hi
    cases e : Nat.beq i k with
    | true =>
      rw [nbeq_eq e,show heatCol C (flag C k) k = 0 from S_eq_zero (fun b _ => heat_self hc hk b)]
      have v : cost C k ≤ 26 := by
        apply zle_trans (cost_bound hc hk (zle_of_eq w.symm))
        rw [one,S4_eq]
        have h := one
        unfold howmany at h
        rw [S4_eq] at h
        have r := grid_use hc hm hk (p:=fun a b c d => decide (nfull a b c d = 1 →
          fourS (ceilLoss 2 1) a b c d ≤ 26)) (by decide +kernel)
        exact (of_decide_eq_true r) h
      unfold off; rw [nbeq_refl,ind_true]; zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) v
    | false =>
      apply zle_trans (b:=S 4 (fun b => fewB (howmany C i) (size C i b)))
      · unfold heatCol cost
        rw [← S_add,← S_mul]
        apply S_le; intro b hb
        unfold fewB
        split
        · rename_i t; zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) (twelve hc hi hb hk (nbeq_ne e).symm one t)
        have v := half hc hm hk (subcell C i b)
        rw [one,zone_mul] at v
        have q : localLoss (cell C i b) ≤ ceilLoss 2 (howmany C i) (size C i b) := by
          rw [loss_exact (isCell hc i b) hi (fixed_cell C i b)]
          change 2*capPoly (size C i b) - _ ≤ _
          unfold ceilLoss
          split
          · have c := dd_cut hc hi hb
            rw [w] at c
            zlin c
          · zlin dd_nonneg (cell C i b) i
        zlin zadd_le_add v (zmul_le_mul_left (by decide : (0:Int) ≤ 3) q)
      · have r := grid_use hc hm hi (p:=fun a b c d => decide (nfull a b c d ≤ 1 →
          fourS (fewB (nfull a b c d)) a b c d ≤ 52+24*nfull a b c d)) (by decide +kernel)
        have h := atMostOne hc hm hi
        unfold howmany at h ⊢
        rw [S4_eq] at h
        unfold off
        rw [e,show 1-ind false = (1:Int) from rfl,zone_mul,S4_eq,S4_eq]
        exact (of_decide_eq_true r) h
  rw [S_mul,S_add,total_cost hc,S_add,S_const,S_mul,off_sum hk,one,show S 11 (howmany C) = 2 from w] at u
  have l := cover hc hm hk
  rw [one] at l
  exact absurd (zle_trans (zmul_le_mul_left (by decide : (0:Int) ≤ 2)
    (zadd_le_add l (zmul_le_mul_left (by decide : (0:Int) ≤ 2) g))) u) (by decide)

end
end LargeCells
#print axioms LargeCells.selected
#print axioms LargeCells.cutAway
#print axioms LargeCells.twelve
#print axioms LargeCells.few1
#print axioms LargeCells.few2

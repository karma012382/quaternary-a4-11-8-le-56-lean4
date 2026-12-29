import QuaternaryA4118.LargeCells.Rank
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

 
namespace LargeCells
open CodeLab AqIV CodeFoundation ColumnLoss
noncomputable section


theorem atMostOne {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57)
    {i : Nat} (hi : i < 11) : howmany C i ≤ 1 :=
  zle_of_not_lt (fun h => gap16_ge2 hc hm hi (zadd_one_le_of_lt h))

def tag (k : Nat) (t : Int) : Int := if t = (k:Int) then 1 else 0
def ntag (C : Code) (i k : Nat) := S 4 (fun b => tag k (size C i b))
def D (C : Code) (i : Nat) : Int := if ntag C i 13 = 2 then 1 else 0

theorem dFacts {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57)
    {i : Nat} (hi : i < 11) (hd : ntag C i 13 = 2) :
    howmany C i = 1 ∧ ntag C i 15 = 1 ∧ 2*budget C i = 24 := by
  unfold ntag at hd ⊢
  unfold budget howmany
  rw [S4_eq] at hd
  rw [S4_eq,S4_eq,S4_eq]
  have g := grid_use hc hm hi (p:=fun a b c d => decide (fourS (tag 13) a b c d = 2 →
    nfull a b c d = 1 ∧ fourS (tag 15) a b c d = 1 ∧ 2*fourS capPoly a b c d = 24))
    (by decide +kernel)
  exact (of_decide_eq_true g) hd

theorem find15 {C : Code} {i : Nat} (h : ntag C i 15 = 1) :
    ∃ e, e < 4 ∧ size C i e = 15 := by
  have aux : ∀ n, 1 ≤ S n (fun a => tag 15 (size C i a)) → ∃ a, a < n ∧ size C i a = 15 := by
    intro n
    induction n with
    | zero => intro e; change (1:Int) ≤ 0 at e; exact absurd e (by decide)
    | succ n ih =>
      intro e
      rw [S_succ] at e
      unfold tag at e
      split at e
      · rename_i y; exact ⟨n,Nat.lt_succ_self n,y⟩
      · obtain ⟨a,ha,v⟩ := ih (by unfold tag; zlin e)
        exact ⟨a,Nat.lt_succ_of_lt ha,v⟩
  exact aux 4 (zle_of_eq h.symm)

def joint (C : Code) (i j : Nat) := S 4 (fun b => colPP (cell C i b) j)
theorem joint_lb {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57)
    {i j : Nat} (hi : i < 11) (hj : j < 11) (ne : j ≠ i) (di : ntag C i 13 = 2)
    (dj : ntag C j 13 = 2) : 2 ≤ joint C i j := by
  obtain ⟨hj1,h15,_⟩ := dFacts hc hm hj dj
  obtain ⟨e,he,qe⟩ := find15 h15
  have u : S 4 (fun b => 2*(size (cell C j e) i b + tag 13 (size C i b) - 4)) ≤ joint C i j := by
    apply S_le
    intro b hb
    have z := (fifteen_cells hc hj qe hi ne.symm hb).2
    unfold tag
    split
    case isFalse => zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) z) (colPP_nonneg (cell C i b) j)
    rename_i t
    let L := cell C i b
    have r : S 4 (fun a => 2*(3-size L j a+full C j a)+ind (Nat.beq a e)*(2*(size L j a-3)))
        ≤ colPP L j := by
      apply S_le
      intro a ha
      cases u : Nat.beq a e with
      | true =>
        rw [ind_true,nbeq_eq u]
        have ef : full C j e = 0 := by
          have q : (cell C j e).length = 15 := Int.ofNat.inj qe
          unfold full; rw [q]; rfl
        rw [ef]; zlin pp_nonneg (size L j e)
      | false =>
        rw [ind_false]
        unfold full
        cases w : Nat.beq (cell C j a).length 16 with
        | false => rw [ind_false]; zlin pp_ge (size L j a)
        | true =>
          have v : size L j a = 4 := by
            unfold L; rw [size_symm]
            exact full_uniform (isCell hc j a) hj (fixed_cell C j a) (full_card C j a w) hi ne.symm hb
          rw [ind_true,v]; decide
    rw [S_add,S_mul,S_add,S_sub,S_const,size_sum,S_beq he] at r
    change 2*(4*3-size C i b+howmany C j)+2*(size (cell C i b) j e-3) ≤ colPP (cell C i b) j at r
    change size C i b = 13 at t
    rw [t,hj1,size_symm] at r
    zlin r
  rw [S_mul,S_sub,S_add,size_sum,S_const] at u
  change 2*(size C j e + ntag C i 13 - 4*4) ≤ joint C i j at u
  rw [qe,di] at u
  exact u

theorem dCost {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57)
    {i : Nat} (hi : i < 11) (lo : 5 ≤ H C) :
    cost C i ≤ 16 + 4*howmany C i + (6-2*S 11 (D C))*D C i := by
  unfold D
  split
  case isFalse =>
    rename_i a
    have z : S 4 (fun b => ceilLoss 5 (howmany C i) (size C i b)) ≤ 16+4*howmany C i := by
      have h := atMostOne hc hm hi
      unfold howmany at h ⊢
      unfold ntag at a
      rw [S4_eq] at a h
      rw [S4_eq,S4_eq]
      have g := grid_use hc hm hi (p:=fun w x y z => decide (nfull w x y z ≤ 1 →
        fourS (tag 13) w x y z ≠ 2 → fourS (ceilLoss 5 (nfull w x y z)) w x y z ≤ 16+4*nfull w x y z))
        (by decide +kernel)
      exact (of_decide_eq_true g) h a
    zlin zle_trans (cost_bound hc hi lo) z
  rename_i di
  have v : S 11 (fun j => off i j * (2*D C j)) ≤ S 11 (fun j => off i j * joint C i j) := by
    apply S_le
    intro j hj
    cases e : Nat.beq j i with
    | true => unfold off; rw [e,ind_true]; zlin zle_refl (0:Int)
    | false =>
      apply zmul_le_mul_left (off_nonneg i j)
      unfold D
      split
      · rename_i dj; exact joint_lb hc hm hi hj (nbeq_ne e) di dj
      · exact S_nonneg (fun b _ => colPP_nonneg (cell C i b) j)
  have eq : S 11 (fun j => off i j * joint C i j) = S 4 (fun b => dd (cell C i b) i) := by
    unfold dd
    rw [S_swap]
    exact S_congr (fun j _ => (S_mul 4 (off i j) (fun b => colPP (cell C i b) j)).symm)
  rw [off_sum hi,S_mul,show D C i = 1 from ite_eq_left di,eq] at v
  have u : cost C i = 2*budget C i - S 4 (fun b => dd (cell C i b) i) := by
    unfold cost budget
    rw [← S_mul,← S_sub]
    exact S_congr (fun b _ => loss_exact (isCell hc i b) hi (fixed_cell C i b))
  obtain ⟨h1,_,h2⟩ := dFacts hc hm hi di
  rw [u,h1,h2]
  unfold D at v
  zlin v

theorem middle {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57)
    (lo : 3 ≤ H C) (hi : H C ≤ 9) (g : 110 ≤ count C) : False := by
  have z : 2*count C ≤ 216 := by
    rcases zle_or_lt (H C) 3 with u|u
    · have a : S 11 (cost C) ≤ S 11 (fun i => 18+6*howmany C i) := by
        apply S_le
        intro i hi
        apply zle_trans (cost_bound hc hi lo)
        have h := atMostOne hc hm hi
        unfold howmany at h ⊢
        rw [S4_eq] at h
        rw [S4_eq,S4_eq]
        have t := grid_use hc hm hi (p:=fun w x y z => decide (nfull w x y z ≤ 1 →
          fourS (ceilLoss 3 (nfull w x y z)) w x y z ≤ 18+6*nfull w x y z)) (by decide +kernel)
        exact (of_decide_eq_true t) h
      rw [total_cost hc,S_add,S_const,S_mul] at a
      change 2*count C ≤ 11*18+6*H C at a
      zlin zadd_le_add a (zmul_le_mul_left (by decide : (0:Int) ≤ 6) u)
    rcases zle_or_lt (H C) 4 with v|v
    · have a := grid_all hc hm (m:=4) (zadd_one_le_of_lt u) 16 8 (by decide +kernel)
      zlin zadd_le_add (zadd_le_add a (zmul_le_mul_left (by decide : (0:Int) ≤ 8) v)) (by decide : (0:Int) ≤ 8)
    have a := S_le (n:=11) (fun i hi => dCost hc hm hi (zadd_one_le_of_lt v))
    rw [total_cost hc,S_add,S_add,S_const,S_mul,S_mul] at a
    change 2*count C ≤ 11*16+4*H C+(6-2*S 11 (D C))*S 11 (D C) at a
    zlin zadd_le_add (zadd_le_add a (zmul_le_mul_left (by decide : (0:Int) ≤ 4) hi))
      (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (consec_nonneg (S 11 (D C)-1)))
  exact absurd (zle_trans (zmul_le_mul_left (by decide : (0:Int) ≤ 2) g) z) (by decide)

end
end LargeCells
#print axioms LargeCells.atMostOne
#print axioms LargeCells.dFacts
#print axioms LargeCells.find15
#print axioms LargeCells.joint_lb
#print axioms LargeCells.dCost
#print axioms LargeCells.middle

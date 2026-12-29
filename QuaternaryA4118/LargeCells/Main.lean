import QuaternaryA4118.LargeCells.Few
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

 
namespace LargeCells
open CodeLab AqIV CodeFoundation ColumnLoss
noncomputable section


 
theorem scalar {l f e a : Int} (nl : 0 ≤ l) (ne : 0 ≤ e) (u : e ≤ 6) (v : 3 ≤ a)
    (p : l+f ≤ a+1+e) : f*l ≤ a*(l+e) := by
  have z : (1+e-l)*l ≤ 3*e := by
    rcases zle_or_lt l 3 with h|h
    · zlin zadd_le_add (consec_nonneg l) (zmul_le_mul_left ne h)
    · zlin zadd_le_add (zadd_le_add (zmul_nonneg (zsub_nonneg (zle_of_lt h)) (zsub_nonneg u))
        (consec_nonneg (l-3))) (show (0:Int) ≤ 6 by decide)
  zlin zadd_le_add (zadd_le_add (zmul_le_mul_right nl p) z) (zmul_le_mul_right ne v)

theorem centralHeat {C : Code} (hc : IsCode 4 11 8 C) {i b : Nat}
    (hi : i < 11) (hb : b < 4) (lo : 13 ≤ size C i b) (up : size C i b ≤ 14) :
    heat (cell C i b) (freq C) ≤ (2*size C i b - 23)*(2*capPoly (size C i b)) := by
  let L := cell C i b
  let a := 2*size C i b - 23
  have v : 3 ≤ a := by unfold a; zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) lo
  have cap6 : capPoly (size C i b) ≤ 6 := by
    unfold capPoly
    zlin zadd_le_add (zmul_nonneg (zsub_nonneg lo) (zsub_nonneg up))
      (zmul_le_mul_left (by decide : (0:Int) ≤ 4) lo)
  have u : heat L (freq C) ≤ lsum L (fun x => a*(row L x+err L i x)) := by
    apply lsum_le; intro x hx
    apply scalar (rowNN (isCell hc i b) hx)
      (show 0 ≤ err L i x from S_nonneg (fun j _ => zmul_nonneg (off_nonneg i j) (missNN _))) _ v
    · have h := rowBound hc hi hb hx
      have q : flag C i x = 0 := by
        unfold flag
        rw [fixed_cell C i b x hx]
        unfold full
        cases e : Nat.beq (cell C i b).length 16 with
        | false => rfl
        | true => rw [show size C i b = 16 from full_card C i b e] at up; exact absurd up (by decide)
      rw [q] at h
      unfold a
      zlin h
    · apply zle_of_mul_le_mul_left (by decide : (0:Int) < 2)
      exact zle_trans (errBound L i x) (zle_trans (dd_le hc hi b)
        (zmul_le_mul_left (by decide : (0:Int) ≤ 2) cap6))
  rw [lsum_mul,lsum_add] at u
  apply zle_trans u
  apply zmul_le_mul_left (zle_trans (by decide : (0:Int) ≤ 3) v)
  change localLoss L+lsum L (err L i) ≤ 2*capPoly (mass L)
  rw [loss_exact (isCell hc i b) hi (fixed_cell C i b)]
  zlin errSum L i

def denseCap (h t : Int) : Int :=
  if 13 ≤ t then (2*t-23)*(2*capPoly t) else 11*(capPoly t - (10*(12-t)+10-h))

theorem dense {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (lo : 10 ≤ H C) (g : 110 ≤ count C) : False := by
  have max : H C ≤ 11 := by
    have t := S_le (n:=11) (g:=fun _ => 1) (fun _ hi => atMostOne hc hm hi)
    rw [S_const] at t
    exact t
  have u : S 11 (fun i => heatCol C (freq C) i + cost C i) ≤ S 11 (fun i => 72+24*howmany C i) := by
    apply S_le; intro i hi
    apply zle_trans (b:=S 4 (fun b => denseCap (howmany C i) (size C i b)) + S 4 (fun b => ceilLoss 10 (howmany C i) (size C i b)))
    apply zadd_le_add _ (cost_bound hc hi lo)
    · apply S_le; intro b hb
      have a := halfAll hc hm hi b
      have y := zle_trans a (zmul_le_mul_right (cell_loss_nn hc i b) max)
      rw [loss_exact (isCell hc i b) hi (fixed_cell C i b)] at y
      change 2*heat (cell C i b) (freq C) ≤ 11*(2*capPoly (size C i b)-dd (cell C i b) i) at y
      unfold denseCap
      split
      · rename_i lb
        rcases zle_or_lt (size C i b) 14 with s|s
        · exact centralHeat hc hi hb lb s
        have c : size C i b ≤ 16 := cap (isCell hc i b) hi (fixed_cell C i b)
        have cp : capPoly (size C i b) = 0 := by
          apply zle_antisymm
          · unfold capPoly; zlin zmul_nonneg (zsub_nonneg c) (zsub_nonneg (zadd_one_le_of_lt s))
          · unfold capPoly; zlin consec_nonneg (size C i b-15)
        rw [cp] at y ⊢
        apply zle_of_mul_le_mul_left (by decide : (0:Int) < 2)
        zlin zadd_le_add y (zmul_le_mul_left (by decide : (0:Int) ≤ 11) (dd_nonneg (cell C i b) i))
      · apply zle_of_mul_le_mul_left (by decide : (0:Int) < 2)
        zlin zadd_le_add y (zmul_le_mul_left (by decide : (0:Int) ≤ 11)
          (zadd_le_add (dd_cut hc hi hb) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) lo)))
    · have t := atMostOne hc hm hi
      unfold howmany at t ⊢
      rw [S4_eq] at t
      rw [S4_eq,S4_eq,S4_eq]
      have r := grid_use hc hm hi (p:=fun a b c d => decide (nfull a b c d ≤ 1 →
        fourS (denseCap (nfull a b c d)) a b c d + fourS (ceilLoss 10 (nfull a b c d)) a b c d ≤ 72+24*nfull a b c d)) (by decide +kernel)
      exact (of_decide_eq_true r) t
  rw [S_add,total_cost hc,S_add,S_const,S_mul] at u
  have z : 82*H C + 2*110 ≤ 11*72+24*H C := zle_trans
    (zadd_le_add (coverAll hc hm) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) g)) u
  exact absurd (show (8:Int) ≤ 0 by zlin zadd_le_add z (zmul_le_mul_left (by decide : (0:Int) ≤ 58) lo)) (by decide)

theorem gap16_eq1 {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) {i b : Nat}
    (hi : i < 11) (hb : b < 4) (t : size C i b = 16) (one : howmany C i = 1) : False := by
  have g := lower110 hc hm hi hb t one
  have lo := hsub C hi
  rw [one] at lo
  rcases zle_or_lt (H C) 1 with a|a
  · exact few1 hc hm hi one (zle_antisymm a lo)
  rcases zle_or_lt (H C) 2 with b'|b'
  · exact few2 hc hm hi one (zle_antisymm b' (zadd_one_le_of_lt a)) g
  rcases zle_or_lt (H C) 9 with d|d
  · exact middle hc hm (zadd_one_le_of_lt b') d g
  exact dense hc hm (zadd_one_le_of_lt d) g

theorem gap16_closed : ColumnLoss.Gap16 := by
  intro C hc hm i b hi hb t
  have h := ssingle hb (full C i) (fun _ _ => ind_nonneg _)
  have e : (cell C i b).length = 16 := Int.ofNat.inj t
  have f : full C i b = 1 := by unfold full; rw [e]; rfl
  rw [f] at h
  exact gap16_eq1 hc hm hi hb t (zle_antisymm (atMostOne hc hm hi) h)

theorem a4_11_8_le_56_of_gapRank (h : GapRank) : Target :=
  a4_11_8_le_56_of h gap16_closed

end
end LargeCells

#print axioms LargeCells.scalar
#print axioms LargeCells.centralHeat
#print axioms LargeCells.dense
#print axioms LargeCells.gap16_eq1
#print axioms LargeCells.gap16_closed
#print axioms LargeCells.a4_11_8_le_56_of_gapRank
#check LargeCells.gap16_closed
#check LargeCells.a4_11_8_le_56_of_gapRank

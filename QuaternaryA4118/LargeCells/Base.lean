import QuaternaryA4118.ColumnLoss.Main
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

 
namespace LargeCells
open CodeLab AqIV CodeFoundation ColumnLoss
noncomputable section

instance reg41 (ρ : List Int) : Reify ρ (41 : Int) (.num 41) ρ := reifyNum ρ 41
instance reg69 (ρ : List Int) : Reify ρ (69 : Int) (.num 69) ρ := reifyNum ρ 69
instance reg82 (ρ : List Int) : Reify ρ (82 : Int) (.num 82) ρ := reifyNum ρ 82
instance reg110 (ρ : List Int) : Reify ρ (110 : Int) (.num 110) ρ := reifyNum ρ 110
instance reg124 (ρ : List Int) : Reify ρ (124 : Int) (.num 124) ρ := reifyNum ρ 124
instance reg216 (ρ : List Int) : Reify ρ (216 : Int) (.num 216) ρ := reifyNum ρ 216
instance reg260 (ρ : List Int) : Reify ρ (260 : Int) (.num 260) ρ := reifyNum ρ 260
instance reg374 (ρ : List Int) : Reify ρ (374 : Int) (.num 374) ρ := reifyNum ρ 374
def H (C : Code) := S 11 (howmany C)
theorem hnn (C : Code) (i : Nat) : 0 ≤ howmany C i := S_nonneg (fun _ _ => ind_nonneg _)
theorem hsub (C : Code) {i : Nat} (hi : i < 11) : howmany C i ≤ H C :=
  ssingle hi (howmany C) (fun j _ => hnn C j)

theorem off_sum {i : Nat} (hi : i < 11) (f : Nat → Int) :
    S 11 (fun j => off i j * f j) = S 11 f - f i := by
  unfold off
  rw [S_congr (g:=fun j => f j - ind (Nat.beq j i)*f j) (fun _ _ => by ring), S_sub,S_beq hi]



theorem cut {C : Code} (hc : IsCode 4 11 8 C) {i j b : Nat} (hi : i < 11) (hj : j < 11)
    (ne : j ≠ i) (hb : b < 4) :
    2*(12 - size C i b + howmany C j) ≤ colPP (cell C i b) j := by
  let L := cell C i b
  have u : S 4 (fun a => 2*(3-size L j a+full C j a)) ≤ colPP L j := by
    apply S_le
    intro a _
    unfold full
    cases e : Nat.beq (cell C j a).length 16 with
    | false => rw [ind_false]; zlin pp_ge (size L j a)
    | true =>
      have v : size L j a = 4 := by
        unfold L; rw [size_symm]
        exact full_uniform (isCell hc j a) hj (fixed_cell C j a) (full_card C j a e) hi ne.symm hb
      rw [ind_true,v]; decide
  rw [S_mul,S_add,S_sub,S_const,size_sum] at u
  exact u

theorem dd_cut {C : Code} (hc : IsCode 4 11 8 C) {i b : Nat} (hi : i < 11) (hb : b < 4) :
    2*(10*(12-size C i b)+H C-howmany C i) ≤ dd (cell C i b) i := by
  have u : S 11 (fun j => off i j * (2*(12-size C i b)) + 2*(off i j * howmany C j))
      ≤ dd (cell C i b) i := by
    apply S_le
    intro j hj
    unfold off
    cases e : Nat.beq j i with
    | true => rw [ind_true]; zlin zle_refl (0:Int)
    | false => rw [ind_false]; zlin cut hc hi hj (nbeq_ne e) hb
  rw [S_add,S_mul_right,offsum hi,S_mul,off_sum hi] at u
  unfold H; zlin u

def ceilLoss (m h t : Int) : Int :=
  2*capPoly t - (if 0 ≤ 10*(12-t)+m-h then 2*(10*(12-t)+m-h) else 0)

theorem cost_bound {C : Code} (hc : IsCode 4 11 8 C) {i : Nat} (hi : i < 11)
    {m : Int} (hm : m ≤ H C) :
    cost C i ≤ S 4 (fun b => ceilLoss m (howmany C i) (size C i b)) := by
  apply S_le
  intro b hb
  rw [loss_exact (isCell hc i b) hi (fixed_cell C i b)]
  change 2*capPoly (size C i b) - dd (cell C i b) i ≤ _
  unfold ceilLoss
  split
  · zlin zle_trans (show 2*(10*(12-size C i b)+m-howmany C i) ≤
        2*(10*(12-size C i b)+H C-howmany C i) by zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) hm)
      (dd_cut hc hi hb)
  · zlin dd_nonneg (cell C i b) i

def grid (p : Nat → Nat → Nat → Nat → Bool) : Bool :=
  allN 17 (fun a => allN 17 (fun b => allN 17 (fun c => allN 17 (fun d =>
    !(Nat.beq (a+b+c+d) 57) || p a b c d))))
theorem grid_use {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57)
    {i : Nat} (hi : i < 11) {p : Nat → Nat → Nat → Nat → Bool} (e : grid p = true) :
    p (len C i 0) (len C i 1) (len C i 2) (len C i 3) = true := by
  have l : ∀ b, len C i b < 17 := fun b => Nat.lt_succ_of_le (nat_le_of_zcast
    (show size C i b ≤ 16 from cap (isCell hc i b) hi (fixed_cell C i b)))
  exact or_r (allN_sound 17 _ (allN_sound 17 _ (allN_sound 17 _ (allN_sound 17 _ e _ (l 0))
    _ (l 1)) _ (l 2)) _ (l 3)) (by rw [len_sum hm]; rfl)

def nfull (a b c d : Nat) : Int :=
  ind (Nat.beq a 16)+ind (Nat.beq b 16)+ind (Nat.beq c 16)+ind (Nat.beq d 16)
def fourS (f : Int → Int) (a b c d : Nat) := f a + f b + f c + f d

theorem grid_cost {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57)
    {i : Nat} (hi : i < 11) {m : Int} (lo : m ≤ H C) {f : Int → Int}
    (e : grid (fun a b c d => decide (fourS (ceilLoss m (nfull a b c d)) a b c d ≤ f (nfull a b c d))) = true) :
    cost C i ≤ f (howmany C i) := by
  apply zle_trans (cost_bound hc hi lo)
  unfold howmany
  rw [S4_eq,S4_eq]
  exact of_decide_eq_true (grid_use hc hm hi e)

theorem grid_all {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57)
    {m : Int} (lo : m ≤ H C) (a b : Int)
    (e : grid (fun w x y z => decide (fourS (ceilLoss m (nfull w x y z)) w x y z ≤ a+b*nfull w x y z)) = true) :
    2*count C ≤ 11*a+b*H C := by
  have u := S_le (n:=11) (fun i hi => grid_cost hc hm hi lo (f:=fun h => a+b*h) e)
  rw [total_cost hc,S_add,S_mul,S_const] at u
  exact u

theorem h3 {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57)
    {i : Nat} (hi : i < 11) : howmany C i ≤ 3 := by
  unfold howmany
  rw [S4_eq]
  exact of_decide_eq_true (grid_use hc hm hi (p:=fun a b c d => decide (nfull a b c d ≤ 3))
    (by decide +kernel))

theorem gap16_ge2 {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57)
    {i : Nat} (hi : i < 11) (hi2 : 2 ≤ howmany C i) : False := by
  have lb := lower hc hi
  rw [hm] at lb
  have u := h3 hc hm hi
  have g : 132 ≤ count C := by
    apply zle_trans _ lb
    zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 18) hi2)
      (zmul_nonneg (show 0 ≤ 16*(howmany C i-2) from zmul_nonneg (by decide) (zsub_nonneg hi2)) (zsub_nonneg u))
  have top : 2*count C ≤ 260 := by
    rcases zle_or_lt (H C) 3 with w|w
    · have a := grid_all hc hm (zle_trans hi2 (hsub C hi)) 20 8 (by decide +kernel)
      zlin zadd_le_add (zadd_le_add a (zmul_le_mul_left (by decide : (0:Int) ≤ 8) w)) (by decide : (0:Int) ≤ 16)
    rcases zle_or_lt (H C) 10 with v|v
    · have a := grid_all hc hm (m:=4) (zadd_one_le_of_lt w) 16 8 (by decide +kernel)
      zlin zadd_le_add (zadd_le_add a (zmul_le_mul_left (by decide : (0:Int) ≤ 8) v)) (by decide : (0:Int) ≤ 4)
    let pen := fun j => if 2 ≤ howmany C j then (4:Int) else 0
    have a : S 11 (cost C) ≤ S 11 (fun j => 24 - pen j) :=
      S_le (fun j hj => grid_cost hc hm hj (m:=11) (zadd_one_le_of_lt v)
        (f:=fun h => 24 - (if 2 ≤ h then 4 else 0)) (by decide +kernel))
    have p := ssingle hi pen (fun _ _ => by unfold pen; split <;> decide)
    rw [show pen i = 4 from ite_eq_left hi2] at p
    rw [total_cost hc, S_sub,S_const] at a
    change 2*count C ≤ 11*24-S 11 pen at a
    zlin zadd_le_add a p
  exact absurd (zle_trans (zmul_le_mul_left (by decide : (0:Int) ≤ 2) g) top) (by decide)

end
end LargeCells
#print axioms LargeCells.hnn
#print axioms LargeCells.hsub
#print axioms LargeCells.off_sum
#print axioms LargeCells.cut
#print axioms LargeCells.dd_cut
#print axioms LargeCells.cost_bound
#print axioms LargeCells.grid_use
#print axioms LargeCells.grid_cost
#print axioms LargeCells.grid_all
#print axioms LargeCells.h3
#print axioms LargeCells.gap16_ge2

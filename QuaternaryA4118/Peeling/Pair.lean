import QuaternaryA4118.Peeling.Cut
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Peeling
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells
noncomputable section

def Mode (C : Code) (x y : W) (k : Nat) (p : Int) : Prop :=
  p = 1 ∨ (p = 0 ∧ ∃ b, Light C k b ∧ coord k x = b ∧ coord k y = b)



theorem mismatch {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    {x y : W} (hx : x ∈ C) (hy : y ∈ C) {k : Nat} (hk : k < 11) (nk : isC C k = false)
    {p : Int} (m : Mode C x y k p) (txe : tx C x = 2+p) (tye : tx C y = 2+p)
    {j : Nat} (hj : j < 11) (cj : isC C j = true) (mx : coord j x ≠ sg C j)
    (my : coord j y ≠ sg C j) (ne : coord j x ≠ coord j y) :
    p+1 ≤ paid C x y j := by
  have u := fee_paid hc hm hn x y hj cj mx true (fun _ => ⟨my,ne⟩)
  rw [ind_true] at u
  apply zle_trans _ u
  rcases m with h|⟨h,b,g,a,d⟩
  · have v := zadd_le_add (basic_bill hc hm hn hx hj cj mx hk nk)
      (basic_bill hc hm hn hy hj cj my hk nk)
    rw [txe,tye,h] at v; rw [h]; zlin v
  · have v := zadd_le_add (row_bill hc hm hn hx hj cj mx hk nk)
      (row_bill hc hm hn hy hj cj my hk nk)
    rw [txe,tye,h,a,d] at v; rw [h]
    zlin zadd_le_add v (g.pair hj cj (c_lt x) (c_lt y) ne)

theorem rate {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    {x y : W} (hx : x ∈ C) (hy : y ∈ C) {k : Nat} (hk : k < 11) (nk : isC C k = false)
    {p : Int} (m : Mode C x y k p) (txe : tx C x = 2+p) (tye : tx C y = 2+p)
    {j : Nat} (hj : j < 11) :
    p*(cind C j-lab C x j) + cind C j - lab C x j - lab C y j +
      2*(lab C x j*lab C y j) + ind (Nat.beq j k)*(1-p) ≤ paid C x y j + posEq j x y := by
  have u : 0 ≤ paid C x y j := S_nonneg (fun _ hi => toll_nn hc hm hn _ _ hi hj)
  have v : 0 ≤ posEq j x y := ind_nonneg _
  cases cj : isC C j with
  | false =>
    unfold cind lab labB; rw [cj]; change p*(0-0)+0-0-0+2*(0*0)+_ ≤ _
    cases t : Nat.beq j k with
    | false => rw [ind_false]; zlin zadd_le_add u v
    | true =>
      rcases m with h|⟨h,b,_,a,d⟩
      · rw [h]; zlin zadd_le_add u v
      · have r : posEq j x y = 1 := by
          unfold posEq; rw [nbeq_eq t,a,d,nbeq_refl]; rfl
        rw [r,h,ind_true]; zlin u
  | true =>
    have ne : j ≠ k := by intro e; rw [e,nk] at cj; cases cj
    have c : cind C j = 1 := by unfold cind; rw [cj]; rfl
    rw [nbeq_false ne,ind_false,c]
    have lx : ∀ w : W, lab C w j = ind (Nat.beq (coord j w) (sg C j)) := by
      intro w; rw [lab_eq,c,zone_mul]
    rw [lx,lx]
    cases a : Nat.beq (coord j x) (sg C j) with
    | true =>
      rw [ind_true]
      cases b : Nat.beq (coord j y) (sg C j) with
      | false => rw [ind_false]; zlin zadd_le_add u v
      | true =>
        unfold posEq; rw [ind_true,nbeq_eq a,nbeq_eq b,nbeq_refl,ind_true]; zlin u
    | false =>
      rw [ind_false]
      have h := basic_bill hc hm hn hx hj cj (nbeq_ne a) hk nk
      rw [txe] at h
      have w := fee_paid hc hm hn x y hj cj (nbeq_ne a) false (fun h => nomatch h)
      rw [ind_false] at w
      have r : p ≤ paid C x y j := by zlin zadd_le_add h w
      cases b : Nat.beq (coord j y) (sg C j) with
      | true => rw [ind_true]; zlin zadd_le_add r v
      | false =>
        unfold posEq; rw [ind_false]
        cases d : Nat.beq (coord j x) (coord j y) with
        | true => rw [ind_true]; zlin r
        | false =>
          rw [ind_false]
          zlin mismatch hc hm hn hx hy hk nk m txe tye hj cj (nbeq_ne a) (nbeq_ne b) (nbeq_ne d)

theorem pair_bound {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    {x y : W} (hx : x ∈ C) (hy : y ∈ C) (far : Far 8 x y)
    {k : Nat} (hk : k < 11) (nk : isC C k = false)
    {p : Int} (m : Mode C x y k p) (txe : tx C x = 2+p) (tye : tx C y = 2+p)
    {i : Nat} (hi : i < 11) (lx : lab C x i = 1) (ly : lab C y i = 1) :
    2*(p*(cc C-(2+p)) + cc C - (2+p) - (2+p) + 2 + 1-p-3) ≤ W2 C := by
  have e := S_le (n:=11) (fun _ hj => rate hc hm hn hx hy hk nk m txe tye hj)
  have key : S 11 (fun j => ind (Nat.beq j k)*(1-p)) = 1-p :=
    S_beq hk (fun _ => 1-p)
  have a : S 11 (fun j => posEq j x y) = (ag2 x y:Int) := agS x y
  rw [S_add,S_add,S_sub,S_sub,S_add,S_mul,S_sub,S_mul,key,S_add,a] at e
  have t := ssingle hi (fun j => lab C x j * lab C y j)
    (fun j _ => zmul_nonneg (lab_nonneg C x j) (lab_nonneg C y j))
  rw [lx,ly] at t
  unfold tx at txe tye
  rw [txe,tye] at e
  have v : (ag2 x y:Int) ≤ 3 := zcast_le (low far)
  apply zle_trans _ (cut_bound hc hm hn x y)
  apply zmul_le_mul_left (by decide)
  unfold cc
  zlin zadd_le_add (zadd_le_add e v) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) t)

end
end Peeling
#print axioms Peeling.mismatch
#print axioms Peeling.rate
#print axioms Peeling.pair_bound

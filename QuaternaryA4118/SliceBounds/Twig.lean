import QuaternaryA4118.SliceBounds.Sign
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace SliceBounds
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}



structure Twig (C : Code) (i j : Nat) : Prop where
  hc : Valid C
  hm : mass C = 57
  hn : No16 C
  hi : i < 11
  hj : j < 11
  ci : isC C i = true
  cj : isC C j = true
  ne : i ≠ j
  low : X C i j = 2
  tight : dd (SS C i) i ≤ 3

variable {y : W}
theorem Twig.uniform (a : Twig C i j) (hk : k < 11) (nk : k ≠ i) (nj : k ≠ j)
    {u : Nat} (hu : u < 4) : size (SS C i) k u = 3 := by
  have l := a.tight
  have z := twoTerms a.hj hk nj.symm (fun b _ => zmul_nonneg (off_nonneg i b) (colPP_nonneg (SS C i) b))
  rw [off_ne a.ne.symm,off_ne nk,zone_mul,zone_mul] at z
  have q : ColumnLoss.pp (X C i j) ≤ colPP (SS C i) j :=
    ssingle (sg_lt C j) (fun b => ColumnLoss.pp (size (SS C i) j b)) (fun _ _ => pp_nonneg _)
  rw [a.low,show ColumnLoss.pp 2 = 2 by rfl] at q
  have r : colPP (SS C i) k ≤ 1 := by zlin zadd_le_add q (zle_trans z l)
  have s := tangent12 (SS_mass a.ci) k hu
  have t : 2*(3-size (SS C i) k u) ≤ 1 := zle_trans (pp_ge _) (zle_trans
    (ssingle hu (fun b => ColumnLoss.pp (size (SS C i) k b)) (fun _ _ => pp_nonneg _)) r)
  apply zle_antisymm
  · rcases zle_or_lt (size (SS C i) k u) 3 with b|b
    · exact b
    exact absurd (show (2:Int) ≤ 1 by zlin zadd_le_add (zle_trans s r) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt b))) (by decide)
  rcases zle_or_lt 3 (size (SS C i) k u) with b|b
  · exact b
  exact absurd (show (2:Int) ≤ 1 by zlin zadd_le_add t (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt b))) (by decide)

theorem Twig.high (a : Twig C i j) : ∃ u, u < 4 ∧ u ≠ sg C j ∧ size (SS C i) j u = 4 := by
  have h : S 4 (fun _ => (0:Int)) < S 4 (fun u => (1-ind (Nat.beq u (sg C j)))*(Y C i j u-3)) := by
    rw [← dl_split j a.ci,dl,a.low]; decide
  obtain ⟨u,hu,z⟩ := some_lt h
  cases q : Nat.beq u (sg C j) with
  | true => rw [q,ind_true] at z; exact False.elim (absurd (show (1:Int) ≤ 0 by zlin zadd_one_le_of_lt z) (by decide))
  | false =>
    rw [q,ind_false] at z
    exact ⟨u,hu,nbeq_ne q,zle_antisymm (Y_bounds a.hc a.hm a.hn a.hi a.hj a.ne a.cj hu (nbeq_ne q)).2
      (show 4 ≤ Y C i j u by zlin zadd_one_le_of_lt z)⟩

theorem Twig.row (a : Twig C i j) (h : x ∈ SS C i) :
    LargeCells.row (SS C i) x = 5-size (SS C i) j (coord j x) := by
  have s : S 11 (fun k => off i k*(3-size (SS C i) k (coord k x))) =
      3-size (SS C i) j (coord j x) := by
    rw [S_single a.hj _ (fun k hk ne => by
      cases q : Nat.beq k i with
      | true => rw [nbeq_eq q,off_self]; ring
      | false => rw [a.uniform hk (nbeq_ne q) ne (c_lt x)]; ring),off_ne a.ne.symm,zone_mul]
  have z := rowEq a.hc a.hi h
  rw [isC_sg a.ci] at z
  unfold SS at s ⊢
  rw [z,s]; ring

theorem Twig.cap (a : Twig C i j) (hx : x ∈ SS C i) :
    1 ≤ deg (SS C i) x ∧ deg (SS C i) x ≤ 2+inside C j x := by
  have v := fun y hy => sameLoss (isCell a.hc _ _) a.hi (fixed_cell C i (sg C i)) hx (y:=y) hy
  have z : deg (SS C i) x ≤ LargeCells.row (SS C i) x := lsum_le (fun y hy => (v _ hy).1)
  have q := lsum_le (L:=SS C i) (fun y hy => (v y hy).2)
  rw [lsum_mul] at q
  change LargeCells.row (SS C i) x ≤ 2*deg (SS C i) x at q
  rw [a.row hx] at q
  rw [a.row hx] at z
  have l : 1 ≤ 5-size (SS C i) j (coord j x) ∧
      5-size (SS C i) j (coord j x) ≤ 2+inside C j x := by
    unfold inside
    cases u : Nat.beq (coord j x) (sg C j) with
    | true => rw [nbeq_eq u,show size (SS C i) j (sg C j) = 2 from a.low]; decide
    | false =>
      obtain ⟨v,w⟩ := Y_bounds a.hc a.hm a.hn a.hi a.hj a.ne a.cj (c_lt x) (nbeq_ne u)
      unfold Y at v w
      rw [ind_false]; exact ⟨by zlin w,by zlin v⟩
  refine ⟨?_,zle_trans z l.2⟩
  rcases zle_or_lt (deg (SS C i) x) 0 with e|e
  · exact absurd (zle_trans l.1 (zle_trans q (zmul_le_mul_left (by decide) e))) (by decide)
  exact zadd_one_le_of_lt e

theorem Twig.outer (a : Twig C i j) (h : inside C i x = 0) :
    lsum (SS C i) (ag x) = 27+size (SS C i) j (coord j x) := by
  have f : ∀ k, k < 11 → lsum (SS C i) (fun y => posEq k x y) =
      off i k*3+ind (Nat.beq k j)*(size (SS C i) k (coord k x)-3) := by
    intro k hk
    cases n : Nat.beq k i with
    | true =>
      rw [nbeq_eq n,off_self,nbeq_false a.ne,ind_false,show (0:Int)*3+0*_ = 0 by ring,
        ← lsum_zero (SS C i)]
      apply lsum_congr; intro y hy
      unfold posEq; rw [fixed_cell _ _ _ _ hy,nbeq_false (outSS h)]; rfl
    | false =>
      have q : lsum (SS C i) (fun y => posEq k x y) = size (SS C i) k (coord k x) := by
        rw [size_occ]; exact lsum_congr' (fun _ => by unfold posEq; rw [nbeq_comm])
      rw [q,off_ne (nbeq_ne n)]
      cases e : Nat.beq k j with
      | true => rw [ind_true]; ring
      | false => rw [a.uniform hk (nbeq_ne n) (nbeq_ne e) (c_lt x)]; rfl
  rw [lsum_congr' (f:=ag x) (g:=fun y => S 11 (fun k => posEq k x y)) (fun y => (agS x y).symm),
    lsum_S,S_congr f,S_add,S_beq a.hj,S_mul_right,offsum a.hi]
  ring

theorem Twig.demand (a : Twig C i j) {u : Nat} (hu : u < 4) (n : u ≠ sg C j)
    (z : size (SS C i) j u = 4) : lsum C (needed C i j u) = 21 := by
  have l : size C j u = 15 := isC_other a.hm (fun b hb => a.hn j b a.hj hb) a.cj hu n
  have h : size C j (sg C j) = 12 := isC_sg a.cj
  have g : size (cell C i (sg C i)) j (sg C j) = 2 := a.low
  unfold SS at z
  rw [size2] at z g
  rw [size_occ] at h l
  unfold occB at h l
  unfold needed inside
  rw [lsum_congr' (g:=fun x => ind (Nat.beq (coord j x) (sg C j)) + ind (Nat.beq (coord j x) u)
        -ind (Nat.beq (coord i x) (sg C i))*ind (Nat.beq (coord j x) (sg C j))
        -ind (Nat.beq (coord i x) (sg C i))*ind (Nat.beq (coord j x) u)) (fun _ => by ring),
      lsum_sub,lsum_sub,lsum_add,z,g,h,l]; rfl

theorem Twig.need (a : Twig C i j) {u : Nat} (n : u ≠ sg C j)
    (z : size (SS C i) j u = 4) (x : W) :
    needed C i j u x = 0 ∨ (needed C i j u x = 1 ∧ inside C i x = 0 ∧ ¬ Tri (lsum (SS C i) (ag x))) := by
  unfold needed
  rcases in01 C i x with h|h
  case inr => exact .inl (by rw [h]; ring)
  rw [h,a.outer h]
  unfold inside
  cases m : Nat.beq (coord j x) (sg C j) with
  | true =>
    rw [nbeq_eq m,nbeq_false n.symm,show size (SS C i) j (sg C j) = 2 from a.low]
    exact .inr ⟨rfl,rfl,notTriGap 9 29 (by decide) (by decide)⟩
  | false =>
    cases q : Nat.beq (coord j x) u with
    | false => exact .inl rfl
    | true => rw [nbeq_eq q,z]; exact .inr ⟨rfl,rfl,notTriGap 10 31 (by decide) (by decide)⟩

end
end SliceBounds
#print axioms SliceBounds.Twig.uniform
#print axioms SliceBounds.Twig.high
#print axioms SliceBounds.Twig.row
#print axioms SliceBounds.Twig.cap
#print axioms SliceBounds.Twig.outer
#print axioms SliceBounds.Twig.demand
#print axioms SliceBounds.Twig.need

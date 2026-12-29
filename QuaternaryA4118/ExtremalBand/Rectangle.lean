import QuaternaryA4118.ExtremalBand.Center
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace ExtremalBand
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace
noncomputable section

variable {C A B : Code} {i j k : Nat} {x y : W} {d b p t m e r : Int}

variable {u v : Nat}

theorem Top.oneCell (a : Top C) (hi : i < 11) (hj : j < 11) (n : i ≠ j)
    (ci : isC C i = true) (cj : isC C j = true) : dl C i j ≤ 1 := by
  have e : edge C i j = dl C i j := by unfold edge cco cind; rw [ci,cj,ind_true,off_ne n.symm]; ring
  rcases zle_or_lt (edge C i j) 0 with z|z
  · rw [← e]; zlin zadd_le_add z zzero_le_one
  rw [← e,(a.ident hi hj (zadd_one_le_of_lt z)).2.2.2.1]; exact zle_refl _

theorem Top.largeGap (a : Top C) (hi : i < 11) (hj : j < 11) (n : i ≠ j)
    (ci : isC C i = true) (hu : u < 4) (nu : u ≠ sg C i) (hv : v < 4) (nv : v ≠ sg C j) :
    4-size (cell C i u) j v ≤ Y C j i u-3 := by
  have sz := isC_other a.hm (fun b hb => a.hn i b hi hb) ci hu nu
  have l := twoTerms (f:=fun b => 4-size (cell C i u) j b) hv (sg_lt C j) nv
    (fun b hb => zsub_nonneg (fifteen_cells a.hc hi sz hj n.symm hb).2)
  rw [S_sub,S_const,size_sum,show mass (cell C i u) = 15 from sz,size_symm C i u j (sg C j)] at l
  change _ ≤ 4*4-15 at l
  unfold Y SS; zlin l

theorem Top.rectangle (a : Top C) (hi : i < 11) (hj : j < 11) (n : i ≠ j)
    (ci : isC C i = true) (cj : isC C j = true)
    (hu : u < 4) (nu : u ≠ sg C i) (hv : v < 4) (nv : v ≠ sg C j) :
    4-size (cell C i u) j v = (Y C j i u-3)*(Y C i j v-3) := by
  have sz := isC_other a.hm (fun b hb => a.hn i b hi hb) ci hu nu
  obtain ⟨k,l⟩ := Y_bounds a.hc a.hm a.hn hj hi n.symm ci hu nu
  rcases zle_or_lt (Y C j i u) 3 with f|f
  · have z := a.largeGap hi hj n ci hu nu hv nv
    rw [zle_antisymm f k] at z ⊢
    exact zle_antisymm (by zlin z) (by zlin (fifteen_cells a.hc hi sz hj n.symm hv).2)
  have h := zle_antisymm l (zadd_one_le_of_lt f)
  let F := fun b => (1-ind (Nat.beq b (sg C j)))*(Y C i j b-3) - (4-size (cell C i u) j b)
  have kn : ∀ b, b < 4 → 0 ≤ F b := by
    intro b hb; unfold F
    cases y : Nat.beq b (sg C j) with
    | true =>
      rw [ind_true,nbeq_eq y,size_symm]; unfold Y SS at h
      rw [h]; exact zle_of_eq (by ring)
    | false =>
      rw [ind_false,size_symm C i u j b]; zlin a.largeGap hj hi n.symm cj hb (nbeq_ne y) hu nu
  have y : S 4 F ≤ 0 := by
    unfold F; rw [S_sub,← dl_split j ci,S_sub,S_const,size_sum,show mass (cell C i u) = 15 from sz]
    change dl C i j-(4*4-15) ≤ 0
    zlin a.oneCell hi hj n ci cj
  have z := S_zero_each kn (zle_antisymm y (S_nonneg kn)) hv
  unfold F at z; rw [nbeq_false nv,ind_false] at z
  rw [h]; lin_eq z.symm

theorem Top.uniqueLarge (a : Top C) (hi : i < 11) (hj : j < 11) (n : i ≠ j)
    (ci : isC C i = true) (cj : isC C j = true) (k : edge C i j = 1) :
    ∃ b, b < 4 ∧ b ≠ sg C j ∧ Y C i j b = 4 ∧ ∀ d, d < 4 → d ≠ sg C j → d ≠ b → Y C i j d = 3 := by
  have w : S 4 (fun b => (1-ind (Nat.beq b (sg C j)))*(Y C i j b-3)) = 1 := by
    rw [← dl_split j ci]
    unfold edge cco cind at k; rw [ci,cj,ind_true,off_ne n.symm] at k; lin_eq k
  obtain ⟨b,hb,u⟩ := some_lt (f:=fun _ => 0) (g:=fun b => (1-ind (Nat.beq b (sg C j)))*(Y C i j b-3))
    (n:=4) (by rw [w]; decide)
  have ne : b ≠ sg C j := fun z => by
    rw [z,nbeq_refl,ind_true] at u; exact absurd (show (1:Int) ≤ 0 by zlin zadd_one_le_of_lt u) (by decide)
  rw [nbeq_false ne,ind_false] at u
  have m := zle_antisymm (Y_bounds a.hc a.hm a.hn hi hj n cj hb ne).2
    (show 4 ≤ Y C i j b by zlin zadd_one_le_of_lt u)
  refine ⟨_,hb,ne,m,?_⟩
  intro d hd nd dn
  have z := twoTerms (f:=fun b => (1-ind (Nat.beq b (sg C j)))*(Y C i j b-3))
    hd hb dn (fun t ht => by
      cases r : Nat.beq t (sg C j) with
      | true => rw [ind_true]; exact zle_of_eq (by ring)
      | false => rw [ind_false]; zlin (Y_bounds a.hc a.hm a.hn hi hj n cj ht (nbeq_ne r)).1)
  rw [w,nbeq_false nd,nbeq_false ne,ind_false,m] at z
  exact zle_antisymm (by zlin z) (Y_bounds a.hc a.hm a.hn hi hj n cj hd nd).1

end
end ExtremalBand
#print axioms ExtremalBand.Top.oneCell
#print axioms ExtremalBand.Top.largeGap
#print axioms ExtremalBand.Top.rectangle
#print axioms ExtremalBand.Top.uniqueLarge

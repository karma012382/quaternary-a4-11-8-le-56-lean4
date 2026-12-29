import QuaternaryA4118.ExtremalBand.Dual
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace ExtremalBand
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace
noncomputable section

variable {C A B : Code} {i j k : Nat} {x y : W} {d b p t m e r : Int}

variable {o : W}

def changeRow (C : Code) (i : Nat) (x : W) :=
  S 11 (fun j => off i j*(3-size (SS C i) j (coord j x)))

theorem portFull (ci : isC C i = true) (x : W) :
    ports C C amount i x = lsum (SS C i) (amount x) := by
  unfold SS cell ports; rw [filterSum]
  exact lsum_congr' (fun _ => by unfold lab labB; rw [ci,Bool.true_and])

theorem portDrop (hc : Valid C) (ho : o ∈ C) (to' : tx C o = cc C)
    (hi : i < 11) (ci : isC C i = true) (x : W) :
    ports C C amount i x = amount x o+ports C (Drop C o) amount i x := by
  have h : lab C o i = 1 := by unfold lab labB; rw [ci,center_coord to' hi ci,nbeq_refl]; rfl
  unfold ports; rw [sumDrop hc ho,h,zone_mul]

theorem signs (C A : Code) (i : Nat) (x : W) :
    ports C A amount i x = 2*ports C A alone1 i x+ports C A alone2 i x := by
  unfold ports amount
  rw [← lsum_mul,← lsum_add]
  exact lsum_congr' (fun _ => by ring)

theorem portInside (hc : Valid C) (hi : i < 11) (ci : isC C i = true)
    (hx : x ∈ C) (f : inside C i x = 1) :
    ports C C amount i x = 2+changeRow C i x := by
  have xp := inSS hx f
  have z := rowEq hc hi xp
  rw [isC_sg ci] at z
  rw [portFull ci]
  have e : lsum (SS C i) (amount x) = row (SS C i) x := by
    apply lsum_congr; intro y hy
    have q := (sameLoss (isCell hc _ _) hi (fixed_cell C i (sg C i)) xp hy).2
    unfold amount alone1 alone2 loss ag diag
    rcases code_two hc x hx y (subcell _ _ _ _ hy) with u|u
    · have t := ag2_add_hd x y
      rw [u] at t
      rw [u,show ag2 x y = 11 from t]; rfl
    unfold irr loss ag diag at q
    rw [nbeq_false (Nat.ne_of_gt u.2)] at q ⊢
    rcases tiny (low u) with t|t|t|t
    · rw [t] at q; exact absurd q (by decide)
    all_goals rw [t]; rfl
  unfold changeRow
  rw [e]; exact z

theorem outSum (hi : i < 11) (f : inside C i x = 0) :
    lsum (SS C i) (ag x)+changeRow C i x = 30 := by
  have w : ∀ j, j < 11 → lsum (SS C i) (fun y => posEq j x y) +
      off i j*(3-size (SS C i) j (coord j x)) = off i j*3 := by
    intro j _
    cases z : Nat.beq j i with
    | true =>
      rw [nbeq_eq z,off_self,show lsum (SS C i) (fun y => posEq i x y) = 0 from
        (lsum_congr (g:=fun _ => 0) (fun y hy => by
          unfold posEq; rw [fixed_cell _ _ _ _ hy,nbeq_false (outSS f)]; rfl)).trans (lsum_zero _)]
      ring
    | false =>
      have u : lsum (SS C i) (fun y => posEq j x y) = size (SS C i) j (coord j x) := by
        rw [size_occ]; exact lsum_congr' (fun _ => by unfold posEq; rw [nbeq_comm])
      rw [off_ne (nbeq_ne z),u]
      ring
  unfold changeRow
  rw [lsum_congr' (fun y => show ag x y = S 11 (fun j => posEq j x y) from (agS x y).symm),
    lsum_S,← S_add,S_congr w,S_mul_right,offsum hi]; rfl

theorem portOutside (hc : Valid C) (hi : i < 11) (ci : isC C i = true)
    (hx : x ∈ C) (f : inside C i x = 0) : Tri (ports C C amount i x-changeRow C i x) := by
  have z : Tri (lsum (SS C i) (fun y => amount x y+ag x y)) := by
    refine sumTri _ _ (fun _ => 0) ?_ (zle_of_eq (lsum_zero _))
    intro y hy
    have u := far_pair hc _ hx _ (subcell _ _ _ _ hy) (fun r =>
      outSS f (by rw [r,fixed_cell _ _ _ _ hy]))
    refine ⟨zle_refl _,fun _ => ?_⟩
    unfold amount alone1 alone2 ag
    rcases tiny (low u) with t|t|t|t <;> rw [t]
    · exact ⟨0,rfl⟩
    all_goals exact ⟨1,rfl⟩
  rw [lsum_add] at z
  rw [portFull ci]
  have u := outSum hi f
  rw [show lsum (SS C i) (amount x)-changeRow C i x =
    lsum (SS C i) (amount x)+lsum (SS C i) (ag x)-30 by lin_eq u.symm]
  exact tsub z ⟨10,rfl⟩

theorem centeredPorts (hc : Valid C) (ho : o ∈ C) (to' : tx C o = cc C)
    (hi : i < 11) (ci : isC C i = true) (hx : x ∈ C) :
    (inside C i x = 1 → 2*ports C (Drop C o) alone1 i x+ports C (Drop C o) alone2 i x =
      2+changeRow C i x-amount x o) ∧
    (inside C i x = 0 → Tri (2*ports C (Drop C o) alone1 i x+ports C (Drop C o) alone2 i x -
      (changeRow C i x-amount x o))) := by
  rw [← signs]
  have z := portDrop hc ho to' hi ci x
  constructor
  · intro f; rw [portInside hc hi ci hx f] at z; lin_eq z.symm
  intro f
  rw [show ports C (Drop C o) amount i x-(changeRow C i x-amount x o) =
    ports C C amount i x-changeRow C i x by lin_eq z.symm]
  exact portOutside hc hi ci hx f

end
end ExtremalBand
#print axioms ExtremalBand.portFull
#print axioms ExtremalBand.portDrop
#print axioms ExtremalBand.signs
#print axioms ExtremalBand.portInside
#print axioms ExtremalBand.outSum
#print axioms ExtremalBand.portOutside
#print axioms ExtremalBand.centeredPorts

import QuaternaryA4118.RankCuts.Box
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 200000
namespace RankCuts
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles SliceBounds SupportBounds
noncomputable section
variable {C A B : Code} {i b : Nat} {o x y : W} {m p n d t w q r z : Int}
variable {T X Y R : List V} {D U : List PV} {P v : V} {f : Mask} {g : TestV}
variable {e j b : Int}

variable {a c h : Nat}

def mark (i c : Nat) (x : W) := ind (Nat.beq (coord i x) c)

theorem probePay (hi : i < 11) (hc : c < 4) (ha : a < 11) (hh : h < 4)
    (k : ag x y = 2) (u : Orth (radical x y) (diff (probe i c) (probe a h))) :
    nz (probe i c) (radical x y)+nz (probe i c) (invV (radical x y)) ≤
      2*(mark i c x*mark a h x)+2*(mark i c y*mark a h y) := by
  have e : nz (probe i c) (invV (radical x y)) = nz (probe i c) (radical x y) := by
    rcases orthoOr (radical x y) (probe i c) with t|t
    · rw [nzO t,nzO ((sameInv _ _).mpr t)]
    rw [nzN t,nzN (fun o => t ((sameInv _ _).mp o))]
  rw [e]
  have d := symO u
  unfold Orth at d
  rw [diff_eq,symmetric (probe i c),symmetric (probe a h)] at d
  have w := divYes d
  unfold radical at w ⊢
  unfold nz mark
  rw [linear,linear,k,probe_eq _ hi hc,probe_eq _ hi hc,probe_eq _ ha hh,probe_eq _ ha hh] at w
  rw [linear,k,probe_eq _ hi hc,probe_eq _ hi hc]
  cases l : Nat.beq (coord i x) c <;> cases m : Nat.beq (coord i y) c <;>
    cases n : Nat.beq (coord a x) h <;> cases o : Nat.beq (coord a y) h <;>
    rw [l,m,n,o] at w <;> first | decide | exact absurd w (by decide)

theorem twinCap (s : SupportBounds.Pool B T t) (sm : Small B)
    (o : ∀ v, v ∈ T → Orth v centerV)
    (hi : i < 11) (hc : c < 4) (ha : a < 11) (hh : h < 4) (ne : i ≠ a)
    (u : ∀ v, v ∈ T → Orth v (diff (probe i c) (probe a h))) :
    lsum T (nz (probe i c)) ≤ 20 := by
  let f := fun x => 2*(mark i c x*mark a h x)
  have nn : ∀ x, x ∈ B → 0 ≤ f x := fun _ _ =>
    zmul_nonneg (by decide) (zmul_nonneg (ind_nonneg _) (ind_nonneg _))
  have r : Tariff B B f (nz (probe i c)) T := by
    intro x y hx hy a b z
    rw [tokenAt s.valid hx,tokenAt s.valid hy]
    exact probePay hi hc ha hh (negAg a b (o _ z)) (u _ z)
  have l := flow s.valid (fun _ h => h) (fun _ h => h) (original s.valid s.real) nn r (nzO (zero _))
  have p := lsum_le (L:=B) (fun x hx => zmul_le_mul_left (nn _ hx) (sm _ hx))
  rw [lsum_mul_right] at p
  have w : size (cell B i c) a h ≤ 5 := boxFive (isCell (isCell s.valid i c) a h) hi ha ne
    (fun x hx => fixed_cell B i c x (mem_lfilter _ _ _ hx).1) (fixed_cell _ _ _)
  rw [size2] at w
  unfold transfer f mark at l
  unfold f mark at p
  rw [lsum_mul] at p
  zlin zadd_le_add (zle_trans l p) (zmul_le_mul_left (by decide : (0:Int) ≤ 4) w)
end
end RankCuts
#print axioms RankCuts.probePay
#print axioms RankCuts.twinCap

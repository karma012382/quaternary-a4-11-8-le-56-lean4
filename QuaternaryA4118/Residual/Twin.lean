import QuaternaryA4118.RankCuts.Main
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 200000
namespace Residual
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles SliceBounds SupportBounds RankCuts
noncomputable section
variable {C A B : Code} {i b : Nat} {o x y : W} {m p n d t w q r z : Int}
variable {T X Y R : List V} {D U : List PV} {P v : V} {f : Mask} {g : TestV}
variable {e j b : Int}


variable {a c h : Nat}

theorem filteredTwin (ev : EvenV g) (s : SupportBounds.Pool B T t) (sm : Small B)
    (o : ∀ v, v ∈ lfilter g T → Orth v centerV)
    (hi : i < 11) (hc : c < 4) (ha : a < 11) (hh : h < 4) (ne : i ≠ a)
    (u : ∀ v, v ∈ lfilter g T → Orth v (diff (probe i c) (probe a h))) :
    lsum (lfilter g T) (nz (probe i c)) ≤ 20 := by
  let f := fun x => 2*(RankCuts.mark i c x*RankCuts.mark a h x)
  have nn : ∀ x, x ∈ B → 0 ≤ f x := fun _ _ =>
    zmul_nonneg (by decide) (zmul_nonneg (ind_nonneg _) (ind_nonneg _))
  have r : Tariff B B f (fun v => ind (g v)*nz (probe i c) v) T := by
    intro x y hx hy a b z
    rw [tokenAt s.valid hx,tokenAt s.valid hy]
    dsimp only; rw [ev]
    cases w : g (radical x y) with
    | false =>
      rw [ind_false,rzero_mul,rzero_mul]
      exact zadd_le_add (nn _ hx) (nn _ hy)
    | true =>
      have v := mem_lfilter_of _ _ _ z w
      rw [ind_true,zone_mul,zone_mul]
      exact probePay hi hc ha hh (negAg a b (o _ v)) (u _ v)
  have l := flow s.valid (fun _ h => h) (fun _ h => h) (original s.valid s.real) nn r (by rw [nzO (zero _),rmul_zero])
  rw [filterSum]
  have p := lsum_le (L:=B) (fun x hx => zmul_le_mul_left (nn _ hx) (sm _ hx))
  rw [lsum_mul_right] at p
  have w : size (cell B i c) a h ≤ 5 := boxFive (isCell (isCell s.valid i c) a h) hi ha ne
    (fun x hx => fixed_cell B i c x (mem_lfilter _ _ _ hx).1) (fixed_cell _ _ _)
  rw [size2] at w
  unfold transfer f RankCuts.mark at l
  unfold f RankCuts.mark at p
  rw [lsum_mul] at p
  zlin zadd_le_add (zle_trans l p) (zmul_le_mul_left (by decide : (0:Int) ≤ 4) w)
end
end Residual
#print axioms Residual.filteredTwin

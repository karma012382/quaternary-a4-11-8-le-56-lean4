import QuaternaryA4118.ExtremalBand.Rectangle
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace ExtremalBand
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace
noncomputable section

variable {C A B : Code} {i j k : Nat} {x y : W} {d b p t m e r : Int}

variable {o : W} {u v : Nat}

theorem Top.flatCell (a : Top C) (hi : i < 11) (hj : j < 11) (n : j ≠ i)
    (ci : isC C i = true) (z : edge C i j = 0) (hv : v < 4) : Y C i j v = 3 := by
  have w := a.pp hi hj
  rw [off_ne n,zone_mul,z] at w
  have u := tangent12 (SS_mass ci) j hv
  have l := zle_trans (pp_ge _) (ssingle hv (fun b => ColumnLoss.pp (size (SS C i) j b)) (fun _ _ => pp_nonneg _))
  change _ ≤ colPP (SS C i) j at l
  rw [w] at l u; unfold Y
  exact zle_antisymm (zle_of_mul_le_mul_left (by decide : (0:Int) < 2) (by zlin u))
    (zle_of_mul_le_mul_left (by decide : (0:Int) < 2) (by zlin l))

def letter (i u : Nat) (x : W) := ind (Nat.beq (coord i x) u)

theorem firstMoment (hc : Valid C) (ho : o ∈ C) (i u : Nat) :
    lsum (Drop C o) (letter i u) = size C i u-letter i u o := by
  have h : size C i u = lsum C (letter i u) := size_occ C i u
  rw [h,sumDrop hc ho]; ring

theorem secondMoment (hc : Valid C) (ho : o ∈ C) (i j u v : Nat) :
    lsum (Drop C o) (fun x => letter i u x*letter j v x) =
      size (cell C i u) j v-letter i u o*letter j v o := by
  have h : size (cell C i u) j v = lsum C (fun x => letter i u x*letter j v x) := size2 C i u j v
  rw [h,sumDrop hc ho]; ring

theorem dual108 (hc : Valid C) (ho : o ∈ C) (g : count C = 108)
    (n : Nat → Int) (v : W → Int) (w : Int)
    (perWord : ∀ x, x ∈ Drop C o → v x ≤ w*((2-S 11 (fun i => n i*lab C x i))*deg (Drop C o) x+
        S 11 (fun i => n i*(ports C (Drop C o) alone1 i x+ports C (Drop C o) alone2 i x))+4*irr o x))
    (total : w*(2*108) < lsum (Drop C o) v) : False := by
  let f := fun y => S 11 (fun i => n i*lab C y i)
  have z : lsum (Drop C o) v ≤ lsum (Drop C o) (fun x => w*value (Drop C o) o f x) := by
    apply lsum_le; intro x hx
    unfold value f
    rw [valueBlock]
    exact perWord x hx
  rw [lsum_mul,twoCount hc ho,g] at z
  exact znot_lt_of_le z total

end
end ExtremalBand
#print axioms ExtremalBand.Top.flatCell
#print axioms ExtremalBand.firstMoment
#print axioms ExtremalBand.secondMoment
#print axioms ExtremalBand.dual108

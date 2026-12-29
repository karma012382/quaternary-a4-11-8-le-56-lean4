import QuaternaryA4118.SliceBounds.Cost
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace SliceBounds
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}


variable {B : Code} {e j b : Int} {D U : List PV} {R T : List V}

theorem maskMin (v : Model C B d b p t m e j D U R T) (l : 26 ≤ p+3*t) (u : p+3*t ≤ 27) :
    28 ≤ 2*(p+3*t)-3*t-e := by
  have eq := v.ledger.massEq
  have rank := v.dimensions.2.2.2.1
  have a : 3*(p+t+m-26) ≤ e := by
    zlin zadd_le_add v.loss.2.2 (zmul_le_mul_left (by decide : (0:Int) ≤ 3) rank)
  have h : 36 ≤ 2*d+(p+3*t) := by
    zlin zadd_le_add (zle_trans a v.rank.parts.tailEdges.1)
      (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zle_of_eq eq))
  have d5 : 5 ≤ d := by
    rcases zle_or_lt d 4 with y|y
    · exact absurd (zle_trans h (zadd_le_add (zmul_le_mul_left (by decide) y) u)) (by decide)
    exact zadd_one_le_of_lt y
  have g : 3*d+p+3*t+e ≤ 53 := by
    have r := upper106 v.valid v.mass57
    rw [v.ledger.countEq] at r
    apply zle_of_mul_le_mul_left (by decide : (0:Int)<2)
    zlin zadd_le_add r (zmul_le_mul_left (by decide : (0:Int) ≤ 2) v.ledger.nonneg.2.1)
  have y : e ≤ 12 := by zlin zadd_le_add g (zadd_le_add l (zmul_le_mul_left (by decide : (0:Int) ≤ 3) d5))
  zlin zadd_le_add (zadd_le_add a g) (zadd_le_add y (zmul_le_mul_left (by decide : (0:Int) ≤ 3) (zle_of_eq eq)))

theorem dimFour (v : Model C B d b p t m e j D U R T) (k : (U.length:Int) ≤ 4) :
    p+3*t ≤ 25 ∧ (∀ v, v ∈ T → Orth v centerV) ∧
    (∃ a, (∀ i, i < 11 → a i < 4) ∧ Missing T a) ∧
    (2*(p+3*t)-18)*units (EdgeProfiles.active T) ≤ 36*(p+3*t) ∧
    9*(2*(p+3*t)-3*t-e) ≤ 15*units (EdgeProfiles.active T) := by
  have a := v.rank
  obtain ⟨hc,_,l,_⟩ := v.trace.stats v.valid
  have sm : Small B := fun x hx => by zlin zadd_one_le_of_lt (l x hx)
  obtain ⟨r,o⟩ := raySelection a.origins
  have q := a.fan.signed.sep
  have g := a.isoBasis
  have n : 39 ≤ (T.length:Int) := by
    rw [a.signedEq]
    zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) v.dimensions.2.2.2.2)
      (by decide : (39:Int) ≤ 41)
  have z := negativeFour hc sm a.origins q g k n
  have u := level4 hc r q g k
  have x := zle_trans (pricedEffort hc r q g k) (cost18 r z o)
  rw [a.signedEq] at u x
  have bnd : (2*(p+3*t)-18)*units (EdgeProfiles.active T) ≤ 36*(p+3*t) := by zlin x
  have b := focusLimit hc (allActive T) a.origins a.parts sm
  rw [a.signedEq] at b
  have lim : 2*(p+3*t)-3*t-e ≤ mass (focus B (EdgeProfiles.active T)) := by zlin b
  refine ⟨?_,z,omitAll r q g k (level3 hc) (zlt_of_add_one_le n),bnd,
    zle_trans (zmul_le_mul_left (by decide) lim) (focusSize v.valid v.no v.trace _)⟩
  rcases zle_or_lt (p+3*t) 25 with f|f
  · exact f
  have d := zadd_one_le_of_lt f
  have y : p+3*t ≤ 27 := zle_of_mul_le_mul_left (by decide : (0:Int)<2) (by zlin u)
  have w := focusLoss hc (allActive T) a.origins sm
  rw [a.signedEq] at w
  have t := smallFocus (A:=focus B (EdgeProfiles.active T)) (isCode_lfilter _ hc) (focusWage B (EdgeProfiles.active T)) (capMask d bnd)
    (zle_trans d (zle_of_mul_le_mul_left (by decide : (0:Int)<2) (by zlin w)))
  exact absurd (zle_trans (maskMin v d y) (zle_trans lim t)) (by decide)
end
end SliceBounds
#print axioms SliceBounds.maskMin
#print axioms SliceBounds.dimFour

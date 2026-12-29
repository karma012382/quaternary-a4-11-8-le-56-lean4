import QuaternaryA4118.SupportBounds.Lower
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace SupportBounds
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles SliceBounds
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}

variable {T X Y : List V} {D U : List PV} {P v : V} {y a : W} {B : Code}
instance num29k (ρ : List Int) : Reify ρ (29 : Int) (.num 29) ρ := reifyNum ρ 29
instance num58k (ρ : List Int) : Reify ρ (58 : Int) (.num 58) ρ := reifyNum ρ 58

def night (T : List V) := lfilter (fun v => divisible (prodV v centerV)) T
theorem nightMem : v ∈ night T ↔ v ∈ T ∧ Orth v centerV := by
  constructor
  · intro h; obtain ⟨a,b⟩ := mem_lfilter _ _ _ h; exact ⟨a,divOf b⟩
  intro h; exact mem_lfilter_of _ _ _ h.1 (divYes h.2)

theorem nightLen (T : List V) : ((night T).length:Int) = lsum T dark := by
  rw [night,lfilter_length]; apply lsum_congr'; intro v
  unfold dark nz; ring

theorem mask28 (g : 48 ≤ n) (w : (n-18)*m ≤ 18*n) : m ≤ 28 := by
  rcases zle_or_lt m 28 with y|y
  · exact y
  have p : 0 ≤ n-18 := by zlin zle_trans (by decide : (18:Int) ≤ 48) g
  have z := zle_trans (zmul_le_mul_left p (zadd_one_le_of_lt y)) w
  exact absurd (show (11*48:Int) ≤ 18*29 by zlin zadd_le_add z (zmul_le_mul_left (by decide : (0:Int) ≤ 11) g)) (by decide)

theorem mask27 (g : 52 ≤ n) (w : (n-18)*m ≤ 18*n) : m ≤ 27 := by
  rcases zle_or_lt m 27 with y|y
  · exact y
  have p : 0 ≤ n-18 := by zlin zle_trans (by decide : (18:Int) ≤ 52) g
  have z := zle_trans (zmul_le_mul_left p (zadd_one_le_of_lt y)) w
  exact absurd (show (10*52:Int) ≤ 18*28 by zlin zadd_le_add z (zmul_le_mul_left (by decide : (0:Int) ≤ 10) g)) (by decide)

def StripLimit (n t : Int) : Prop := (48 ≤ n → n ≤ 37+3*t) ∧ (52 ≤ n → n ≤ 21+3*t)

theorem priceNight (s : Pool C T t) (u : Basis (night T) U) (k : (U.length:Int) ≤ 4) :
    StripLimit (lsum T dark - 1) t := by
  have a : Rays C (night T) := fun _ h => s.rays _ (nightMem.mp h).1
  have w := zle_trans (pricedEffort s.valid a (sepFilter _ s.sep) u k)
    (cost18 a (fun _ h => (nightMem.mp h).2) (nightMem.mpr ⟨s.zeroIn,zero _⟩))
  rw [nightLen] at w
  have l : (lsum T dark-1-18)*units (active (night T)) ≤ 18*(lsum T dark-1) := by zlin w
  have g : DarkMask T (active (night T)) := fun _ h e => allActive _ _ (nightMem.mpr ⟨h,e⟩)
  obtain ⟨A,_,x,y,z⟩ := strip s.valid s.real g
  constructor
  · intro p; have b := beyond x (mask28 p l) (by zlin zadd_le_add z p)
    zlin zle_trans y b
  intro p; have b := tighter x (mask27 p l) (by zlin zadd_le_add z p)
  zlin zle_trans y b

end
end SupportBounds
#print axioms SupportBounds.nightMem
#print axioms SupportBounds.nightLen
#print axioms SupportBounds.mask28
#print axioms SupportBounds.mask27
#print axioms SupportBounds.priceNight

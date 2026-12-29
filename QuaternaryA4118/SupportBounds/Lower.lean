import QuaternaryA4118.SupportBounds.Limit
set_option synthInstance.maxHeartbeats 60000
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

variable {f : Mask}
theorem slope27 (h : 9*mass A ≤ lsum A (wage f)) (a : units f ≤ 27) :
    (13*19+8*9+4*4*4)*(mass A*mass A) ≤ (76*19)*en A := by
  have n : 0 ≤ 4*2*19*(4*mass A) := by
    zlin zmul_le_mul_left (by decide : (0:Int) ≤ 4*2*19*4) (show 0 ≤ mass A from znn_ofNat _)
  have w := slopeAll h 19 (4*mass A) (8*9*(mass A*mass A)) 0 n (by
    intro g r e
    have k := square4 g
    rw [e] at k
    zlin zadd_le_add k (zmul_le_mul_left (by decide : (0:Int) ≤ 16)
      (zmul_nonneg (consec_nonneg (r-2)) (zsq_nonneg (mass A)))))
  have l := zle_trans w (zadd_le_add (zle_refl _) (zmul_le_mul_left (by
    zlin zmul_le_mul_left (by decide : (0:Int) ≤ 8*9+4*4*4) (zsq_nonneg (mass A)) :
    0 ≤ 8*9*(mass A*mass A)+4*(4*mass A)*(4*mass A)) a))
  zlin l

theorem tighter (h : 9*mass A ≤ lsum A (wage f)) (a : units f ≤ 27)
    (e : en A+52 ≤ 8*mass A) : mass A ≤ 21 := by
  rcases zle_or_lt (mass A) 21 with m|m
  · exact m
  have l : 22 ≤ mass A := zadd_one_le_of_lt m
  let c := (13*19+8*9+4*4*4:Int)
  have t := zmul_nonneg (zsub_nonneg l) (show 0 ≤ c*mass A-(76*19*8-22*c) by
    zlin zadd_le_add (zmul_le_mul_left (by decide : 0 ≤ c) l) (by decide : 76*19*8-22*c ≤ c*22))
  unfold c at t
  have k := zadd_le_add t (zadd_le_add (slope27 h a) (zmul_le_mul_left (by decide : (0:Int) ≤ 76*19) e))
  exact absurd (show (76*19*52:Int) ≤ 22*(76*19*8-22*(13*19+8*9+4*4*4)) by zlin k) (by decide)
end
end SupportBounds
#print axioms SupportBounds.slope27
#print axioms SupportBounds.tighter

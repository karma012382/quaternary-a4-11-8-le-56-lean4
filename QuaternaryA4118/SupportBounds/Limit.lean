import QuaternaryA4118.SupportBounds.Slope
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

theorem residue38 (g : Nat → Int) (q : S 4 g = 38-8*r) :
    S 4 g*S 4 g + 4 ≤ 4*S 4 (fun b => g b*g b) := by
  have u := S_nonneg (n:=4) (fun b _ => consec_nonneg (g b-(9-2*r)))
  rw [S_congr (f:=fun b => (g b-(9-2*r))*(g b-(9-2*r)-1))
    (g:=fun b => g b*g b-(19-4*r)*g b+(9-2*r)*(10-2*r)) (fun _ _ => by ring),
    S_add,S_sub,S_const,S_mul,q,show (↑(4:Nat):Int)=4 by rfl] at u
  rw [q]; zlin zmul_le_mul_left (by decide : (0:Int) ≤ 4) u

theorem at39 (h : 9*mass A ≤ lsum A (wage f)) (a : units f ≤ 28) (m : mass A = 39)
    (e : en A+48 ≤ 8*mass A) : False := by
  have u := slopeAll h 1 8 (16*19) 3 (by decide) (by
    intro g r q
    rw [m,zone_mul] at q ⊢
    have w := residue4 g q
    rw [q] at w
    zlin zadd_le_add w (zmul_le_mul_left (by decide : (0:Int) ≤ 8*8) (consec_nonneg (r-2))))
  rw [m] at u e
  have y : en A ≤ 8*39-48 := by zlin e
  have b := zle_trans u (zadd_le_add
    (zmul_le_mul_left (by decide) (zadd_le_add y (zle_refl _))) (zmul_le_mul_left (by decide) a))
  exact absurd b (by decide)

theorem at38 (h : 9*mass A ≤ lsum A (wage f)) (a : units f ≤ 28) (m : mass A = 38)
    (e : en A+48 ≤ 8*mass A) : False := by
  have u := slopeAll h 1 8 (16*18) 4 (by decide) (by
    intro g r q
    rw [m,zone_mul] at q ⊢
    have w := residue38 g q
    rw [q] at w
    zlin zadd_le_add w (zmul_le_mul_left (by decide : (0:Int) ≤ 8*8) (consec_nonneg (r-2))))
  rw [m] at u e
  have y : en A ≤ 8*38-48 := by zlin e
  have b := zle_trans u (zadd_le_add
    (zmul_le_mul_left (by decide) (zadd_le_add y (zle_refl _))) (zmul_le_mul_left (by decide) a))
  exact absurd b (by decide)

theorem beyond (h : 9*mass A ≤ lsum A (wage f)) (a : units f ≤ 28)
    (e : en A+48 ≤ 8*mass A) : mass A ≤ 37 := by
  rcases zle_or_lt (mass A) 38 with a0|m
  · rcases zle_or_lt (mass A) 37 with y|y
    · exact y
    exact False.elim (at38 h a (zle_antisymm a0 (zadd_one_le_of_lt y)) e)
  rcases zle_or_lt (mass A) 39 with y|y
  · exact False.elim (at39 h a (zle_antisymm y (zadd_one_le_of_lt m)) e)
  have l : 40 ≤ mass A := zadd_one_le_of_lt y
  have t := zmul_nonneg (zsub_nonneg l) (show 0 ≤ 13*mass A-8*11 by
    zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 13) l) (by decide : (8*11:Int) ≤ 13*40))
  exact absurd (show (76*48:Int) ≤ 40*(8*11) by zlin zadd_le_add t (zadd_le_add (slope28 h a) (zmul_le_mul_left (by decide : (0:Int) ≤ 76) e))) (by decide)

end
end SupportBounds
#print axioms SupportBounds.residue38
#print axioms SupportBounds.at39
#print axioms SupportBounds.at38
#print axioms SupportBounds.beyond

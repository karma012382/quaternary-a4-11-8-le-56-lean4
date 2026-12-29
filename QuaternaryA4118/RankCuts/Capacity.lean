import QuaternaryA4118.RankCuts.Drop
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

theorem outside12 (hc : Valid C) (hm : mass C = 57) (hn : No16 C)
    (k : units f ≤ 31) : 12 ≤ mass (cold C f) := by
  let m := mass (cold C f)
  have a := shiftCost hc hm hn f _ rfl
  rcases zle_or_lt m 11 with b|b
  case inr => exact zadd_one_le_of_lt b
  have u : 0 ≤ 8*5*15-5*5-2*5*m := by
    zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2*5) b) (by decide : (0:Int) ≤ 8*5*15-5*5-2*5*11)
  have w : 8*5*9*57-11*6*5*5-(8*5*15-5*5)*31 ≤ m*m+(4*8+8*5*9-2*5*31)*m := by
    unfold m at *
    zlin zadd_le_add a (zmul_le_mul_left u k)
  exact absurd (show (8*5*9*57-11*6*5*5-(8*5*15-5*5)*31:Int) ≤ 11*11+(4*8+8*5*9-2*5*31)*11 by
    zlin zadd_le_add w (zmul_le_mul_right (show 0 ≤ m+11+(4*8+8*5*9-2*5*31) by
      zlin zadd_le_add (show 0 ≤ m from znn_ofNat _) (by decide : (0:Int) ≤ 11+(4*8+8*5*9-2*5*31))) b)) (by decide)


theorem slideCell (A : Code) (f : Mask) (i : Nat) :
    mass A*mass A-6*2*2+(2*2*mass A+2*2)*S 4 (fun b => ind (f i b)) ≤
    4*collision A i+8*2*lsum A (fun x => ind (f i (coord i x))) := by
  have h := slopeCell A f i 1 (-2) (-(2*2*mass A+5*2*2)) 0 (by
    intro g r u
    have k := square4 g
    rw [u] at k
    zlin zadd_le_add k (zmul_le_mul_left (by decide : (0:Int) ≤ 2*2) (consec_nonneg (r-2))))
  zlin h

theorem slideCost (hc : Valid C) (hm : mass C = 57) (hn : No16 C) (f : Mask)
    (A : Code) (ha : A = cold C f) :
    8*2*9*57-11*6*2*2 ≤ mass A*mass A+(4*8+8*2*9)*mass A+
      (8*2*15-2*2-2*2*mass A)*units f := by
  have w := S_le (n:=11) (fun i _ => slideCell A f i)
  rw [S_add,S_const,S_mul,S_add,S_mul,S_mul,← lsum_S,show (↑(11:Nat):Int)=11 by rfl] at w
  have l := loss_nn (show Valid A from ha.symm ▸ isCode_lfilter (fun x => !(litWord f x)) hc)
  rw [loss_eq (show Valid A from ha.symm ▸ isCode_lfilter (fun x => !(litWord f x)) hc)] at l
  have h := splitPay hn hm f
  rw [← ha] at h
  unfold wage units at h; unfold units
  zlin zadd_le_add w (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 4) l)
    (zmul_le_mul_left (by decide : (0:Int) ≤ 8*2) h))

theorem outside4 (hc : Valid C) (hm : mass C = 57) (hn : No16 C)
    (k : units f ≤ 33) : 4 ≤ mass (cold C f) := by
  let m := mass (cold C f)
  have a := slideCost hc hm hn f _ rfl
  rcases zle_or_lt m 3 with b|b
  case inr => exact zadd_one_le_of_lt b
  have u : 0 ≤ 8*2*15-2*2-2*2*m := by
    zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2*2) b) (by decide : (0:Int) ≤ 8*2*15-2*2-2*2*3)
  have w : 8*2*9*57-11*6*2*2-(8*2*15-2*2)*33 ≤ m*m+(4*8+8*2*9-2*2*33)*m := by
    unfold m at *
    zlin zadd_le_add a (zmul_le_mul_left u k)
  exact absurd (show (8*2*9*57-11*6*2*2-(8*2*15-2*2)*33:Int) ≤ 3*3+(4*8+8*2*9-2*2*33)*3 by
    zlin zadd_le_add w (zmul_le_mul_right (show 0 ≤ m+3+(4*8+8*2*9-2*2*33) by
      zlin zadd_le_add (show 0 ≤ m from znn_ofNat _) (by decide : (0:Int) ≤ 3+(4*8+8*2*9-2*2*33))) b)) (by decide)

end
end RankCuts
#print axioms RankCuts.outside12
#print axioms RankCuts.slideCell
#print axioms RankCuts.slideCost
#print axioms RankCuts.outside4

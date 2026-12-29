import QuaternaryA4118.SupportBounds.Main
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

def cold (C : Code) (f : Mask) := lfilter (fun x => !(litWord f x)) C

theorem splitMass (C : Code) (f : Mask) :
    mass (cold C f)+mass (focus C f) = mass C := by
  unfold mass cold focus
  rw [lfilter_length,lfilter_length,← lsum_add,← lsum_one C]
  exact lsum_congr' (fun x => by cases litWord f x <;> rfl)

theorem splitPay (hn : No16 C) (hm : mass C = 57) (f : Mask) :
    lsum (cold C f) (wage f)+9*(57-mass (cold C f)) ≤ 15*units f := by
  have l : lsum (cold C f) (wage f)+lsum (focus C f) (wage f) = lsum C (wage f) := by
    unfold cold focus; rw [filterSum,filterSum,← lsum_add]
    exact lsum_congr' (fun x => by cases litWord f x <;> simp only [Bool.not_false,Bool.not_true,ind_true,ind_false] <;> ring)
  have h := splitMass C f
  rw [hm] at h
  rw [show 57-mass (cold C f) = mass (focus C f) by lin_eq h.symm]
  exact zle_trans (zadd_le_add (zle_refl _) (focusWage C f)) (l.symm ▸ boundWage hn f)

theorem shiftCell (A : Code) (f : Mask) (i : Nat) :
    mass A*mass A-6*5*5+(2*5*mass A+5*5)*S 4 (fun b => ind (f i b)) ≤
    4*collision A i+8*5*lsum A (fun x => ind (f i (coord i x))) := by
  have h := slopeCell A f i 1 (-5) (-(2*5*mass A+5*5*5)) 0 (by
    intro g r u
    have k := square4 g
    rw [u] at k
    zlin zadd_le_add k (zmul_le_mul_left (by decide : (0:Int) ≤ 5*5) (consec_nonneg (r-2))))
  zlin h

theorem shiftCost (hc : Valid C) (hm : mass C = 57) (hn : No16 C) (f : Mask)
    (A : Code) (ha : A = cold C f) :
    8*5*9*57-11*6*5*5 ≤ mass A*mass A+(4*8+8*5*9)*mass A+
      (8*5*15-5*5-2*5*mass A)*units f := by
  have w := S_le (n:=11) (fun i _ => shiftCell A f i)
  rw [S_add,S_const,S_mul,S_add,S_mul,S_mul,← lsum_S,show (↑(11:Nat):Int)=11 by rfl] at w
  have l := loss_nn (show Valid A from ha.symm ▸ isCode_lfilter (fun x => !(litWord f x)) hc)
  rw [loss_eq (show Valid A from ha.symm ▸ isCode_lfilter (fun x => !(litWord f x)) hc)] at l
  have h := splitPay hn hm f
  rw [← ha] at h
  unfold wage units at h; unfold units
  zlin zadd_le_add w (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 4) l)
    (zmul_le_mul_left (by decide : (0:Int) ≤ 8*5) h))
end
end RankCuts
#print axioms RankCuts.splitMass
#print axioms RankCuts.splitPay
#print axioms RankCuts.shiftCell
#print axioms RankCuts.shiftCost

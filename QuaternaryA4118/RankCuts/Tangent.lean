import QuaternaryA4118.RankCuts.Bill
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


theorem tangent (hc : Valid C) (hm : mass C = 57) (f : Mask)
    (pay : lsum C (wage f)+w ≤ 15*units f) (A : Code) (ha : A = cold C f) :
    11*mass A+4*9*57-11*24+4*w ≤ 3*mass A*mass A+54*units f := by
  have l : lsum (cold C f) (wage f)+lsum (focus C f) (wage f) = lsum C (wage f) := by
    unfold cold focus; rw [filterSum,filterSum,← lsum_add]
    exact lsum_congr' (fun x => by cases litWord f x <;> simp only [Bool.not_false,Bool.not_true,ind_true,ind_false] <;> ring)
  have y := splitMass C f
  rw [hm,← ha] at y
  rw [← ha] at l
  have j : lsum A (wage f)+9*(57-mass A)+w ≤ 15*units f := by
    rw [show 57-mass A = mass (focus C f) by lin_eq y.symm]
    rw [← l] at pay
    exact zle_trans (zadd_le_add (zadd_le_add (zle_refl _) (focusWage C f)) (zle_refl _)) pay
  have a := S_le (n:=11) (fun i _ => tangentCell A f i)
  rw [S_add,S_const,S_mul,S_add,S_mul,← lsum_S,show (↑(11:Nat):Int)=11 by rfl] at a
  have h : Valid A := ha.symm ▸ isCode_lfilter (fun x => !(litWord f x)) hc
  have q := loss_nn h
  rw [loss_eq h] at q
  unfold wage units at j; unfold units
  zlin zadd_le_add a (zadd_le_add q (zmul_le_mul_left (by decide : (0:Int) ≤ 4) j))

theorem firstFive (hc : Valid C) (hm : mass C = 57) (hn : No16 C)
    (u : units f ≤ 33) : 5 ≤ mass (cold C f) := by
  let a := mass (cold C f)
  rcases zle_or_lt a 4 with b|b
  case inr => exact zadd_one_le_of_lt b
  have z := tangent hc hm f (w:=0) (by zlin boundWage hn f) _ rfl
  have g := zmul_le_mul_left (show 0 ≤ a from znn_ofNat _) b
  exact absurd (show (6:Int) ≤ 4 by
    zlin zadd_le_add z (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 54) u)
      (zadd_le_add b (zmul_le_mul_left (by decide : (0:Int) ≤ 3) g)))) (by decide)

theorem firstSix (hc : Valid C) (hm : mass C = 57) (hn : No16 C)
    (u : units f ≤ 33) (c : cc C ≤ 7) : 6 ≤ mass (cold C f) := by
  have h := fee hm hn f
  have z := tangent hc hm f (w:=11-cc C+2*(units f-33)) (by zlin h) _ rfl
  rcases zle_or_lt (mass (cold C f)) 5 with b|b
  case inr => exact zadd_one_le_of_lt b
  rw [zle_antisymm b (firstFive hc hm hn u)] at z
  exact absurd (show (2:Int) ≤ 0 by
    zlin zadd_le_add z (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 46) u)
      (zmul_le_mul_left (by decide : (0:Int) ≤ 4) c))) (by decide)
end
end RankCuts
#print axioms RankCuts.tangent
#print axioms RankCuts.firstFive
#print axioms RankCuts.firstSix

import QuaternaryA4118.RankCuts.Capacity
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


theorem feeCell (hm : mass C = 57) (hn : No16 C) (hi : i < 11) (f : Mask) :
    lsum C (fun x => ind (f i (coord i x))) + (1-cind C i) + 2*(S 4 (fun b => ind (f i b))-3)
      ≤ 15*S 4 (fun b => ind (f i b)) := by
  have r : ∀ b, b < 4 → 13-cind C i ≤ size C i b := by
    intro b hb
    have q := threeGroups hn hi hb
    rw [lsum_sub,lsum_one,show (C.length:Int)=57 from hm,← show size C i b =
      lsum C (fun x => ind (Nat.beq (coord i x) b)) from size_occ C i b] at q
    unfold cind
    cases e : isC C i with
    | true => rw [ind_true]; zlin q
    | false =>
      rw [ind_false]
      rcases zle_or_lt (size C i b) 12 with d|d
      · exact absurd (zle_antisymm d (by zlin q)) (notC_no12 hm (fun j h => hn i j hi h) e hb)
      exact zadd_one_le_of_lt d
  let n := S 4 (fun b => ind (f i b))
  have x := S_le (n:=4) (fun b hb => show size C i b*ind (f i b)+(13-cind C i)*(1-ind (f i b)) ≤ size C i b by
    zlin zmul_le_mul_right (zsub_nonneg (ind_le_one (f i b))) (r b hb))
  rw [S_add,S_mul,S_sub,S_const,size_sum,hm,show (↑(4:Nat):Int)=4 by rfl] at x
  rw [← sumCell C i (fun b _ => ind (f i b)),S_congr (f:=fun b => lsum (cell C i b) (fun _ => ind (f i b)))
    (g:=fun b => size C i b*ind (f i b)) (fun _ _ => lsum_const _ _)]
  unfold cind at *
  cases d : isC C i with
  | false => rw [d,ind_false] at x; rw [ind_false]; zlin x
  | true =>
    rw [d,ind_true] at x; rw [ind_true]
    rcases zle_or_lt n 3 with l|l
    · have t := S_le (n:=4) (fun b hb => zmul_le_mul_right (ind_nonneg (f i b)) (hn i b hi hb))
      rw [S_mul] at t
      zlin zadd_le_add t (zmul_le_mul_left (by decide : (0:Int) ≤ 2) l)
    zlin zadd_le_add x (zle_of_lt l)

theorem fee (hm : mass C = 57) (hn : No16 C) (f : Mask) :
    lsum C (wage f)+(11-cc C)+2*(units f-33) ≤ 15*units f := by
  have l := S_le (n:=11) (fun _ hi => feeCell hm hn hi f)
  rw [S_add,S_add,S_sub,S_const,S_mul,S_sub,S_const,S_mul,← lsum_S,show (↑(11:Nat):Int)=11 by rfl] at l
  unfold units wage cc
  zlin l

theorem tangentCell (A : Code) (f : Mask) (i : Nat) :
    5*mass A-24+6*S 4 (fun b => ind (f i b)) ≤
    collision A i+4*lsum A (fun x => ind (f i (coord i x))) := by
  have u := S_le (n:=4) (fun b _ => show 5*size A i b-6+6*ind (f i b) ≤
      size A i b*size A i b+4*lsum (cell A i b) (fun _ => ind (f i b)) by
    rw [lsum_const]
    change _ ≤ _ + 4*(size A i b*ind (f i b))
    cases h : f i b
    · rw [ind_false]; zlin consec_nonneg (size A i b-2)
    rw [ind_true]; zlin consec_nonneg (size A i b))
  rw [S_add,S_sub,S_mul,S_const,S_mul,S_add,S_mul,size_sum,size_sq,
    sumCell A i (fun b _ => ind (f i b)),show (↑(4:Nat):Int)=4 by rfl] at u
  zlin u
end
end RankCuts
#print axioms RankCuts.feeCell
#print axioms RankCuts.fee
#print axioms RankCuts.tangentCell

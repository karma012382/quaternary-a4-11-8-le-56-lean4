import QuaternaryA4118.RankCuts.Four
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

variable {a c h : Nat}

theorem boxFive (hc : Valid A) (hi : i < 11) (ha : a < 11) (ne : i ≠ a)
    (x : fixed A i c) (y : fixed A a h) : mass A ≤ 5 := by
  have l := loss_nn hc
  rw [loss_eq hc] at l
  have r := twoTerms hi ha ne (f:=fun j => 4*collision A j-mass A*mass A)
    (fun j _ => zsub_nonneg (moment_nn A j))
  rw [S_sub,S_mul,S_const,show (↑(11:Nat):Int)=11 by rfl,fixed_coll x,fixed_coll y] at r
  have q : 5*mass A*mass A ≤ 4*8*mass A := by
    zlin zadd_le_add r (zmul_le_mul_left (by decide : (0:Int) ≤ 4) l)
  rcases zle_or_lt (mass A) 5 with f|f
  · exact f
  have g := zadd_one_le_of_lt f
  have m : mass A = 6 := by
    rcases zle_or_lt (mass A) 6 with k|k
    · exact zle_antisymm k g
    have w := zmul_le_mul_right (show 0 ≤ mass A from znn_ofNat _) (zadd_one_le_of_lt k)
    exact absurd (show (3*6:Int) ≤ 0 by
      zlin zadd_le_add q (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 5) w)
        (zmul_le_mul_left (by decide : (0:Int) ≤ 3) g))) (by decide)
  have t := twoTerms hi ha ne (f:=fun j => collision A j-3*mass A+8) (by
    intro j _
    have z := S_nonneg (n:=4) (f:=fun b => size A j b*size A j b-3*size A j b+2)
      (fun b _ => by zlin consec_nonneg (size A j b-1))
    rw [S_add,S_sub,S_mul,S_const,size_sq,size_sum,show (↑(4:Nat):Int)=4 by rfl] at z
    zlin z)
  rw [S_add,S_sub,S_const,S_const,show (↑(11:Nat):Int)=11 by rfl,fixed_coll x,fixed_coll y,m] at t
  rw [m] at l
  exact absurd (show (6:Int) ≤ 0 by zlin zadd_le_add t l) (by decide)

theorem original (hc : Valid B) (r : Realized B T t) : Selection B T := by
  induction r with
  | nil => exact .nil
  | skip s u _ ih => exact .skip s (fun v => monoSum hc u s (fun _ => iNN v _)) (ih u)
  | pair f e x y s a u _ ih => exact .pair f e x y s a (ih u)
  | tri f g h e i j x y z s a u _ ih => exact .tri f g h e i j x y z s a (ih u)

theorem negAg (h : Far 8 x y) (a : irr x y = 1) (o : Orth (radical x y) centerV) :
    ag x y = 2 := by
  rcases values h a with l|l
  · unfold Orth radical at o; rw [symmetric,centerDot,l] at o
    exact absurd o (notTriGap 7 22 (by decide) (by decide))
  exact l
end
end RankCuts
#print axioms RankCuts.boxFive
#print axioms RankCuts.original
#print axioms RankCuts.negAg

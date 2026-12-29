import QuaternaryA4118.SliceBounds.Main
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

def en (A : Code) := lsum A (fun x => lsum A (fun y => ag x y - 3))
theorem enSum (A : Code) : en A = S 11 (collision A) - 3*mass A*mass A := by
  have e : lsum A (fun x => lsum A (ag x)) = S 11 (collision A) := by
    unfold collision pairsSame
    rw [← lsum_S]; apply lsum_congr'; intro x; rw [← lsum_S]
    exact lsum_congr' (fun y => (agS x y).symm)
  unfold en mass
  rw [lsum_congr' (fun x => lsum_sub A (ag x) (fun _ => 3)),lsum_sub,e,lsum_const,lsum_const]
  ring

theorem enAdd (x : W) (A : Code) :
    en (x::A) = 8+2*lsum A (fun y => ag x y-3)+en A := by
  unfold en
  rw [lsum_cons,lsum_cons,show ag x x = 11 from congrArg Int.ofNat (ag_self x),
    lsum_congr' (L:=A) (f:=fun u => lsum (x::A) (fun w => ag u w-3))
      (g:=fun u => (ag x u-3)+lsum A (fun w => ag u w-3))
      (fun u => by rw [lsum_cons,show ag u x = ag x u from congrArg Int.ofNat (ag_comm _ _)]),lsum_add]
  ring

def Away (x : W) (A : Code) := ∀ y, y ∈ A → Far 8 x y
theorem awayCost (h : Away x A) : lsum A (fun y => ag x y-3) ≤ 0 := by
  rw [← lsum_zero A]
  exact lsum_le (fun y hy => by zlin (show ag x y ≤ 3 from zcast_le (low (h y hy))))

theorem third (A : Code) (i : Nat) (h : b < 4)
    (q : size A i b = 0 ∨ mass A ≤ 2*size A i b) :
    mass A * mass A ≤ 3*collision A i := by
  let u := fun c => 3*size A i c - mass A
  have s := ssingle h (fun c => u c * u c) (fun _ _ => zsq_nonneg _)
  rw [S_congr (f:=fun c => u c*u c)
    (g:=fun c => 9*(size A i c*size A i c)-6*mass A*size A i c+mass A*mass A)
    (fun _ _ => by unfold u; ring),S_add,S_sub,S_mul,S_mul,size_sq,size_sum,S_const,
    show (↑(4:Nat):Int)=4 by rfl] at s
  rcases q with q|q
  · unfold u at s; rw [q] at s; apply zle_of_mul_le_mul_left (by decide : (0:Int)<3); zlin s
  have t := ssingle h (fun c => (6*size A i c-mass A)*(6*size A i c-mass A))
    (fun _ _ => zsq_nonneg _)
  rw [S_congr (f:=fun c => (6*size A i c-mass A)*(6*size A i c-mass A))
    (g:=fun c => 36*(size A i c*size A i c)-12*mass A*size A i c+mass A*mass A)
    (fun _ _ => by ring),S_add,S_sub,S_mul,S_mul,size_sq,size_sum,S_const,
    show (↑(4:Nat):Int)=4 by rfl] at t
  have n := zsub_nonneg q
  have p : 0 ≤ 6*size A i b+mass A := by
    zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 6) (show 0 ≤ size A i b from znn_ofNat _))
      (show 0 ≤ mass A from znn_ofNat _)
  apply zle_of_mul_le_mul_left (by decide : (0:Int)<12)
  zlin zadd_le_add t (zmul_le_mul_left (by decide : (0:Int) ≤ 3) (zmul_nonneg n p))

def Smooth (A : Code) := ∃ j : Int, en A ≤ 6*j ∧ 12*j ≤ 15*mass A

theorem smoothBound (h : Smooth A) : 2*en A ≤ 15*mass A := by
  obtain ⟨j,a,b⟩ := h
  zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) a) b

theorem smoothTwo (r : Smooth A) (u : Away x A) (v : Away y A)
    (e : ag x y = 1) : Smooth (x::y::A) := by
  obtain ⟨j,a,b⟩ := r
  refine ⟨j+2,?_,?_⟩
  · rw [enAdd,enAdd,lsum_cons,e]
    zlin zadd_le_add a (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_le_add (awayCost u) (awayCost v)))
  change _ ≤ 15*(mass A+1+1)
  zlin zadd_le_add b (by decide : (24:Int) ≤ 30)

theorem smoothFour (r : Smooth A) (u : Away x A) (v : Away y A)
    (w : Away a A) (e : ag x y = 1) (l : ag y a = 1) (h : ag a x ≤ 2) :
    Smooth (x::y::y::a::A) := by
  obtain ⟨j,d,b⟩ := r
  refine ⟨j+5,?_,?_⟩
  · rw [enAdd,enAdd,enAdd,enAdd]
    simp only [lsum_cons,e,l,show ag y y = 11 from congrArg Int.ofNat (ag_self y),
      show ag x a = ag a x from congrArg Int.ofNat (ag_comm _ _)]
    zlin zadd_le_add d (zmul_le_mul_left (by decide : (0:Int) ≤ 2)
      (zadd_le_add (zadd_le_add (awayCost u) h) (zadd_le_add (awayCost w)
        (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (awayCost v)))))
  change _ ≤ 15*(mass A+1+1+1+1)
  zlin b
end
end SupportBounds
#print axioms SupportBounds.enSum
#print axioms SupportBounds.enAdd
#print axioms SupportBounds.awayCost
#print axioms SupportBounds.third
#print axioms SupportBounds.smoothBound
#print axioms SupportBounds.smoothTwo
#print axioms SupportBounds.smoothFour

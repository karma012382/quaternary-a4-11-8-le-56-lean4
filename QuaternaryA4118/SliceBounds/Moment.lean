import QuaternaryA4118.SliceBounds.Internal
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace SliceBounds
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}


variable {f : Mask}


theorem oddSquare (g : Nat → Int) (a : S 4 g = (5-2*r)*m) :
    m*m ≤ 4*S 4 (fun b => g b*g b) := by
  have u := S_nonneg (n:=4) (fun b _ => zsq_nonneg (4*g b-S 4 g))
  rw [S_congr (f:=fun b => (4*g b-S 4 g)*(4*g b-S 4 g))
    (g:=fun b => 16*(g b*g b)-8*S 4 g*g b+S 4 g*S 4 g) (fun _ _ => by ring),
    S_add,S_sub,S_const,S_mul,S_mul,show (↑(4:Nat):Int)=4 by rfl] at u
  have l : S 4 g*S 4 g ≤ 4*S 4 (fun b => g b*g b) := by
    apply zle_of_mul_le_mul_left (by decide : (0:Int)<4); zlin u
  apply zle_trans _ l; rw [a]
  zlin zmul_le_mul_left (by decide : (0:Int) ≤ 4) (zmul_nonneg (consec_nonneg (r-2)) (zsq_nonneg m))

theorem maskCell (A : Code) (f : Mask) (i : Nat) :
    (4*18+1)*(mass A*mass A)+4*36*mass A*lsum A (fun x => ind (f i (coord i x))) ≤
      4*9*9*collision A i+16*(mass A*mass A)+32*(mass A*mass A)*S 4 (fun b => ind (f i b)) := by
  let g := fun b => 9*size A i b - (mass A+2*mass A*ind (f i b))
  have a : S 4 g = (5-2*S 4 (fun b => ind (f i b)))*mass A := by
    unfold g
    rw [S_sub,S_add,S_const,S_mul,S_mul,size_sum,show (↑(4:Nat):Int)=4 by rfl]; ring
  have h := oddSquare g a
  have eq : ∀ b, b < 4 → g b*g b =
      9*9*(size A i b*size A i b) + mass A*mass A + 8*(mass A*mass A)*ind (f i b) -
        (18*mass A*size A i b + 36*mass A*lsum (cell A i b) (fun _ => ind (f i b))) := by
    intro b _; unfold g; rw [lsum_const]
    change _ = _ - (18*mass A*size A i b + 36*mass A*(size A i b*ind (f i b)))
    cases f i b <;> simp only [ind_false,ind_true] <;> ring
  rw [S_congr eq,S_sub,S_add,S_add,S_const,S_mul,S_mul,size_sq,S_add,S_mul,S_mul,size_sum,
    sumCell A i (fun b _ => ind (f i b)),show (↑(4:Nat):Int)=4 by rfl] at h
  zlin h

theorem maskMoment (h : Valid A) (cost : 9*mass A ≤ lsum A (wage f)) :
    (4*5*(46+1)+11-32*units f)*(mass A*mass A)+4*9*9*localLoss A ≤ 4*9*9*8*mass A := by
  have q := S_le (n:=11) (fun i _ => maskCell A f i)
  rw [S_add,S_const,S_mul,← lsum_S,S_add,S_add,S_const,S_mul,S_mul,show (↑(11:Nat):Int)=11 by rfl] at q
  unfold wage at cost
  have n : 0 ≤ 4*36*mass A := zmul_nonneg (by decide) (znn_ofNat _)
  rw [loss_eq h]; unfold units
  zlin zadd_le_add q (zmul_le_mul_left n cost)

theorem smallFocus (h : Valid A) (cost : 9*mass A ≤ lsum A (wage f))
    (a : units f ≤ 27) (l : 26 ≤ localLoss A) : mass A ≤ 26 := by
  have b := zle_trans (zadd_le_add (zmul_le_mul_right (zsq_nonneg (mass A))
    (show 3*(28+1) ≤ 4*5*(46+1)+11-32*units f by zlin zmul_le_mul_left (by decide : (0:Int) ≤ 32) a))
    (zmul_le_mul_left (by decide : (0:Int) ≤ 4*9*9) l)) (maskMoment h cost)
  rcases zle_or_lt (mass A) 26 with u|u
  · exact u
  have s : 0 ≤ mass A-27 := zsub_nonneg (zadd_one_le_of_lt u)
  have r := zmul_nonneg s (show 0 ≤ 3*(28+1)*mass A-9*27 by
    zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 3*(28+1)) (zadd_one_le_of_lt u)) (by decide : (9*27:Int) ≤ 3*(28+1)*27))
  exact absurd (show (4*9*9*26:Int) ≤ 27*(9*27) by zlin zadd_le_add b r) (by decide)
end
end SliceBounds
#print axioms SliceBounds.oddSquare
#print axioms SliceBounds.maskCell
#print axioms SliceBounds.maskMoment
#print axioms SliceBounds.smallFocus

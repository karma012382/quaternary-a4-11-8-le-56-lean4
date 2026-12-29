import QuaternaryA4118.SupportBounds.Strip
set_option synthInstance.maxHeartbeats 60000
instance supportNum39 (ρ : List Int) : CodeLab.Reify ρ (39 : Int) (.num 39) ρ := CodeLab.reifyNum ρ 39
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
theorem residue4 (g : Nat → Int) (q : S 4 g = 39-8*r) :
    S 4 g*S 4 g + 3 ≤ 4*S 4 (fun b => g b*g b) := by
  have u := S_nonneg (n:=4) (fun b _ => consec_nonneg (g b-(9-2*r)))
  rw [S_congr (f:=fun b => (g b-(9-2*r))*(g b-(9-2*r)-1))
    (g:=fun b => g b*g b-(19-4*r)*g b+(9-2*r)*(10-2*r)) (fun _ _ => by ring),
    S_add,S_sub,S_const,S_mul,q,show (↑(4:Nat):Int)=4 by rfl] at u
  rw [q]; zlin zmul_le_mul_left (by decide : (0:Int) ≤ 4) u

theorem slopeCell (A : Code) (f : Mask) (i : Nat) (a c l d : Int)
    (u : ∀ (g : Nat → Int) (r : Int), S 4 g = a*mass A-c*r →
      d+l*(1-r+2)+ (a*mass A-3*c)*(a*mass A-3*c) ≤ 4*S 4 (fun b => g b*g b)) :
    4*2*a*c*lsum A (fun x => ind (f i (coord i x)))+
      (d+3*l+(a*mass A-3*c)*(a*mass A-3*c)) ≤
    4*a*a*collision A i+(l+4*c*c)*S 4 (fun b => ind (f i b)) := by
  let g := fun b => a*size A i b - c*ind (f i b)
  have h := u g (S 4 (fun b => ind (f i b))) (by
    unfold g; rw [S_sub,S_mul,S_mul,size_sum])
  have eq : ∀ b, b < 4 → g b*g b =
      a*a*(size A i b*size A i b)+c*c*ind (f i b) -
        2*a*c*lsum (cell A i b) (fun _ => ind (f i b)) := by
    intro b _; unfold g; rw [lsum_const]
    change _ = _ - 2*a*c*(size A i b*ind (f i b))
    cases f i b <;> simp only [ind_false,ind_true] <;> ring
  rw [S_congr eq,S_sub,S_add,S_mul,S_mul,size_sq,S_mul,
    sumCell A i (fun b _ => ind (f i b))] at h
  zlin h

theorem slopeAll (h : 9*mass A ≤ lsum A (wage f)) (a c l d : Int) (b : 0 ≤ 4*2*a*c)
    (u : ∀ (g : Nat → Int) (r : Int), S 4 g = a*mass A-c*r →
      d+l*(1-r+2)+ (a*mass A-3*c)*(a*mass A-3*c) ≤ 4*S 4 (fun b => g b*g b)) :
    4*2*a*c*(9*mass A)+11*(d+3*l+(a*mass A-3*c)*(a*mass A-3*c)) ≤
    4*a*a*(en A+3*mass A*mass A)+(l+4*c*c)*units f := by
  have w := S_le (n:=11) (fun i _ => slopeCell A f i a c l d u)
  rw [S_add,S_mul,← lsum_S,S_const,S_add,S_mul,S_mul,show (↑(11:Nat):Int)=11 by rfl] at w
  unfold wage at h; unfold units; rw [enSum]
  rw [show S 11 (collision A)-3*mass A*mass A+3*mass A*mass A = S 11 (collision A) by ring]
  exact zle_trans (zadd_le_add (zmul_le_mul_left b h) (zle_refl _)) w

theorem square4 (g : Nat → Int) : S 4 g*S 4 g ≤ 4*S 4 (fun b => g b*g b) := by
  have u := S_nonneg (n:=4) (fun b _ => zsq_nonneg (4*g b-S 4 g))
  rw [S_congr (f:=fun b => (4*g b-S 4 g)*(4*g b-S 4 g))
    (g:=fun b => 16*(g b*g b)-8*S 4 g*g b+S 4 g*S 4 g) (fun _ _ => by ring),
    S_add,S_sub,S_const,S_mul,S_mul,show (↑(4:Nat):Int)=4 by rfl] at u
  apply zle_of_mul_le_mul_left (by decide : (0:Int)<4); zlin u

theorem slope28 (h : 9*mass A ≤ lsum A (wage f)) (a : units f ≤ 28) :
    13*(mass A*mass A) ≤ 76*en A := by
  have n : 0 ≤ 4*2*19*(4*mass A) := by
    zlin zmul_le_mul_left (by decide : (0:Int) ≤ 4*2*19*4) (show 0 ≤ mass A from znn_ofNat _)
  have w := slopeAll h 19 (4*mass A) (8*9*(mass A*mass A)) 0 n (by
    intro g r e
    have k := square4 g
    rw [e] at k
    zlin zadd_le_add k (zmul_le_mul_left (by decide : (0:Int) ≤ 16)
      (zmul_nonneg (consec_nonneg (r-2)) (zsq_nonneg (mass A)))))
  apply zle_of_mul_le_mul_left (by decide : (0:Int)<19)
  have l := zle_trans w (zadd_le_add (zle_refl _) (zmul_le_mul_left (by
    zlin zmul_le_mul_left (by decide : (0:Int) ≤ 8*9+4*4*4) (zsq_nonneg (mass A)) :
    0 ≤ 8*9*(mass A*mass A)+4*(4*mass A)*(4*mass A)) a))
  zlin l

end
end SupportBounds
#print axioms SupportBounds.residue4
#print axioms SupportBounds.slopeCell
#print axioms SupportBounds.slopeAll
#print axioms SupportBounds.square4
#print axioms SupportBounds.slope28

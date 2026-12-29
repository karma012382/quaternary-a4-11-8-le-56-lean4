import QuaternaryA4118.EdgeProfiles.Funding
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace EdgeProfiles
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}

variable {B : Code} {e j b : Int} {D U : List PV} {R T : List V}

theorem peelW (h : Peel 3 C B d b) (hc : Valid C) (g : Mask) :
    lsum B (wage g) ≤ lsum C (wage g) := by
  induction h with
  | stop => exact zle_refl _
  | @step _ _ x _ _ hx _ _ _ ih =>
    rw [sumDrop hc hx]; zlin zadd_le_add (wageNN g x) (ih (isDrop hc x))

def Projection (p t k : Int) := 25 ≤ k → ∃ A : Int, 0 ≤ A ∧ A ≤ 44 ∧
  (2*(p+3*t)-26)*A+18*p ≤ 3*(15*A)+27*t ∧
  (2*(p+3*t)-26)*A+18*p ≤ 3*(11*57)+27*t

theorem projection (v : Model C B d b p t m e j D U R T) : Projection p t D.length := by
  intro k
  obtain ⟨X,Y,f,len,z⟩ := forestFund v.rank.parts
  obtain ⟨Z,h⟩ := basis Y
  have u := f.rank v.rank.gramFrame h.good h.rows
  have l : (Z.length:Int) ≤ 4 := by
    rcases zle_or_lt (Z.length:Int) 4 with a|a
    · exact a
    have c : (35:Int) ≤ 34 := zle_trans (zadd_le_add k
      (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt a))) u
    exact absurd c (by decide)
  have s := sumProbe h f.signed.sep l
  rw [len] at s
  let g := active Y
  have r : (2*(p+3*t)-26)*units g+18*p ≤ 3*lsum C (wage g)+27*t := by
    zlin zadd_le_add (zadd_le_add s (z g (allActive Y)))
      (zmul_le_mul_left (by decide : (0:Int) ≤ 3) (peelW v.trace v.valid g))
  refine ⟨units g,(boundUnits g).1,(boundUnits g).2,?_,?_⟩
  · exact zle_trans r (zadd_le_add (zmul_le_mul_left (by decide) (boundWage v.no g)) (zle_refl _))
  have c : lsum C (wage g) ≤ 11*57 := by
    have l : ∀ x, x ∈ C → wage g x ≤ 11 := fun x _ => S_le (n:=11) (fun i _ => ind_le_one (g i (coord i x)))
    have q := lsum_le l
    rw [lsum_const,show (C.length:Int) = 57 from v.mass57] at q
    exact q
  exact zle_trans r (zadd_le_add (zmul_le_mul_left (by decide) c) (zle_refl _))

theorem full106 (v : Model C B d b p t m e j D U R T) (g : count C = 106)
    (ho : o ∈ C) (eq : tx C o = cc C) : W2 C ≤ 12 := by
  have a := center_degree v.valid v.mass57 v.no ho eq
  have l := v.pressure
  rw [g] at a l
  rcases zle_or_lt (W2 C) 12 with u|u
  · exact u
  have z : (0:Int) ≤ -1 := by
    zlin zadd_le_add (zadd_le_add a
      (zmul_le_mul_left (by decide : (0:Int) ≤ 4) (v.ledger.max _ ho)))
      (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) l)
      (zmul_le_mul_left (by decide : (0:Int) ≤ 3) (zadd_one_le_of_lt u)))
  exact absurd z (by decide)

theorem atMostEight (v : Model C B d b p t m e j D U R T) (g : count C = 106)
    (ho : o ∈ C) (a : Profile106 (cc C) (W2 C) (tx C o)) : cc C ≤ 8 := by
  rcases a with ⟨a,_⟩|⟨a,_⟩|⟨a,_⟩|⟨a,_⟩|⟨a,b,c⟩
  all_goals first | (rw [a]; decide) | exact absurd (zle_trans b (full106 v g ho (c.trans a.symm))) (by decide)
end
end EdgeProfiles
#print axioms EdgeProfiles.peelW
#print axioms EdgeProfiles.projection
#print axioms EdgeProfiles.full106
#print axioms EdgeProfiles.atMostEight

import QuaternaryA4118.SupportBounds.Window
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

inductive Flip : (V → Prop) → Int → Prop where
  | base {P : V → Prop} {x : V} (p : P x) (h : Norm x 1) : Flip P 0
  | step {P : V → Prop} {x : V} {n : Int} (p : P x) (h : Norm x (-1)) (l : Flip (Cut P x) n) : Flip P (1+n)

variable {H Q : V → Prop}
theorem grow (l : Flip H n) (h : ∀ v, H v → Q v) : Flip Q n := by
  induction l generalizing Q with
  | base a b => exact .base (h _ a) b
  | step a b _ ih => exact .step (h _ a) b (ih (fun _ g => ⟨h _ g.1,g.2⟩))

theorem bolt (l : Negative H n) (pv : Q v) (q : Norm v 1)
    (inc : ∀ w, H w → Q w ∧ Orth w v) : Flip Q n := by
  induction l generalizing Q with
  | nil => exact .base pv q
  | cons a b _ ih =>
    exact .step (inc _ a).1 b (ih ⟨pv,(inc _ a).2⟩ (fun _ g => ⟨⟨(inc _ g.1).1,g.2⟩,(inc _ g.1).2⟩))

theorem flipNN (l : Flip H n) : 0 ≤ n := by
  induction l with
  | base => exact zle_refl _
  | step _ _ _ ih => zlin zadd_le_add zzero_le_one ih

theorem flipBad (l : Flip H n) (c : GramSpace.Closed H)
    (b : Bounded H (1+n)) (f : Diag H (1+n) d) (w : Wrong n d) : False := by
  induction l generalizing d with
  | base p q1 =>
    obtain ⟨r,⟨_,k⟩|⟨y,_⟩⟩ := w
    case inr => exact parity0 y
    rw [k] at f
    obtain ⟨x,i,m,t,px,_,u,g,a,o⟩ := f.uncons (by decide)
    have y : m = 0 := by lin_eq a.symm
    rw [y] at g
    rw [g.zero,show i*1=i by ring] at o
    rw [← o] at u
    obtain ⟨w,pw,ow,nw⟩ := oppositeLine c px p u q1
    exact boundedUnit (P:=Cut _ x) ⟨pw,ow⟩ nw (Bounded.cut (n:=0) b px u)
  | @step P x n p h t ih =>
    have k := cancelNegative c f (by zlin flipNN t) p h
    rw [show 1+(1+n)-1=1+n by ring] at k
    apply ih (cutClosed c x) (b.cut p h) k
    obtain ⟨z,⟨i,j⟩|⟨i,j⟩⟩ := w
    · exact ⟨z-1,.inr ⟨by lin_eq i,by rw [j]; rfl⟩⟩
    exact ⟨z,.inl ⟨by lin_eq i,by rw [j]⟩⟩

end
end SupportBounds
#print axioms SupportBounds.grow
#print axioms SupportBounds.bolt
#print axioms SupportBounds.flipNN
#print axioms SupportBounds.flipBad

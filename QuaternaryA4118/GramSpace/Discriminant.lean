import QuaternaryA4118.GramSpace.Cancel
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace GramSpace
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling
noncomputable section

inductive Negative : (V → Prop) → Int → Prop where
  | nil {P} : Negative P 0
  | cons {P x n} (p : P x) (h : Norm x (-1)) (l : Negative (Cut P x) n) : Negative P (1+n)

def Bounded (P : V → Prop) (n : Int) := ∀ D, Ladder prodV D →
    (∀ q, q ∈ D → P q.1 ∧ P q.2) → (D.length:Int) ≤ n

theorem Negative.mono {P Q : V → Prop} {n : Int} (l : Negative P n) (h : ∀ v, P v → Q v) :
    Negative Q n := by
  induction l generalizing Q with
  | nil => exact .nil
  | cons a b _ ih => exact .cons (h _ a) b (ih (fun _ g => ⟨h _ g.1,g.2⟩))

theorem Negative.nn {P : V → Prop} {n : Int} (l : Negative P n) : 0 ≤ n := by
  induction l with
  | nil => exact zle_refl _
  | cons _ _ _ ih => zlin zadd_le_add zzero_le_one ih

theorem Bounded.cut {P : V → Prop} {n : Int} (b : Bounded P (1+n)) {x : V} (p : P x)
    (a : Norm x (-1)) : Bounded (Cut P x) n := by
  intro D l t
  have g := b ((x,x)::D) ⟨a.nonzero (.inr rfl),fun _ h => (t _ h).2.2,l⟩ (by
    intro q hq; cases hq with
    | head => exact ⟨p,p⟩
    | tail _ h => exact ⟨(t _ h).1.1,(t _ h).2.1⟩)
  rw [List.length_cons,Int.natCast_succ] at g; zlin g

theorem Diag.zero {P : V → Prop} {d : Int} (l : Diag P 0 d) : d = 1 := by
  generalize h : (0:Int) = n at l
  cases l with
  | nil => rfl
  | cons _ _ _ k =>
    exact absurd (show (1:Int) ≤ 0 by zlin zadd_le_add (zle_of_eq h.symm) k.nn) (by decide)

theorem Diag.line {P : V → Prop} (l : Diag P 1 1) : ∃ y, P y ∧ Norm y 1 := by
  obtain ⟨x,q,n,d,p,_,t,r,a,b⟩ := l.uncons (zle_refl _)
  have g : n = 0 := by lin_eq a.symm
  rw [g] at r
  rw [r.zero,show q*1=q by ring] at b
  rw [← b] at t; exact ⟨_,p,t⟩

def Wrong (n d : Int) := ∃ z : Int, (n = 2*z ∧ d = -1) ∨ (n = 2*z+1 ∧ d = 1)

theorem parity0 {z : Int} (h : (0:Int) = 2*z+1) : False := by
  rcases zle_or_lt z (-1) with a|a
  · exact absurd (show (1:Int) ≤ 0 by
      zlin zadd_le_add (zle_of_eq h) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) a)) (by decide)
  · exact absurd (show (1:Int) ≤ 0 by
      zlin zadd_le_add (zle_of_eq h.symm) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt a))) (by decide)

theorem determinant {P : V → Prop} (c : Closed P) {n d : Int} (l : Negative P n)
    (b : Bounded P n) (a : Diag P n d) (w : Wrong n d) : False := by
  induction l generalizing d with
  | nil =>
    obtain ⟨_,⟨_,h⟩|⟨h,_⟩⟩ := w
    · exact absurd (a.zero.symm.trans h) (by decide)
    exact parity0 h
  | @cons P x n p h t ih =>
    have k := b.cut p h
    rcases zle_or_lt n 0 with e|e
    · have q := zle_antisymm e t.nn
      rw [q] at a w k
      have one : d = 1 := by
        obtain ⟨z,⟨y,_⟩|⟨_,r⟩⟩ := w
        · exact False.elim (parity0 (z:= -z) (by lin_eq y.symm))
        exact r
      rw [one] at a
      obtain ⟨y,u,v⟩ := Diag.line a
      obtain ⟨r,g,o,m⟩ := oppositeLine c p u h v
      have j := k [(r,r)] ⟨m,(fun _ f => nomatch f),True.intro⟩ (by
        intro q hq
        cases hq with
        | head => exact ⟨⟨g,o⟩,g,o⟩
        | tail _ j => nomatch j)
      exact absurd j (by decide : ¬ (1:Int) ≤ 0)
    have y := cancelNegative c a (by zlin zadd_one_le_of_lt e) p h
    rw [show 1+n-1=n by ring] at y
    apply ih (cutClosed c x) k y
    obtain ⟨z,⟨i,j⟩|⟨i,j⟩⟩ := w
    · exact ⟨z-1,.inr ⟨by lin_eq i,by rw [j]; rfl⟩⟩
    exact ⟨z,.inl ⟨by lin_eq i,by rw [j]⟩⟩

theorem boundQuotient {U : List PV} (l : Ladder prodV U)
    (iso : ∀ x, x ∈ U → ∀ y, y ∈ U → Orth x.1 y.1) :
    Bounded (Left U) (34-2*(U.length:Int)) := by
  intro D d h
  zlin rank34 d l iso (fun _ hx _ hy => ⟨(h _ hy).1 _ hx,(h _ hy).2 _ hx⟩)
end
end GramSpace
#print axioms GramSpace.Negative.mono
#print axioms GramSpace.Negative.nn
#print axioms GramSpace.Bounded.cut
#print axioms GramSpace.Diag.zero
#print axioms GramSpace.Diag.line
#print axioms GramSpace.parity0
#print axioms GramSpace.determinant
#print axioms GramSpace.boundQuotient

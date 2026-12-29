import QuaternaryA4118.GramSpace.Frame
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace GramSpace
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling
noncomputable section

def Missing (T : List V) (b : Nat → Nat) :=
  ∀ i, i < 11 → ∀ u, u ∈ T → Orth u (probe i (b i))

def outside (b : Nat → Nat) (x : W) := S 11 (fun i => 1-ind (Nat.beq (coord i x) (b i)))
def heavy (b : Nat → Nat) (x : W) := decide (outside b x < 9)
def credit (b : Nat → Nat) (x : W) := 9-9*ind (heavy b x)
def Cover (C B : Code) (T T' : List V) (n : Int) := ∀ b : Nat → Nat,
  (∀ i, i < 11 → b i < 4) → Missing T' b →
    Missing T b ∧ 9*n+lsum B (credit b) ≤ lsum C (credit b)

theorem outNN (b : Nat → Nat) (x : W) : 0 ≤ credit b x := by
  unfold credit
  cases heavy b x <;> decide

theorem outEdge {b : Nat → Nat} (hb : ∀ i, i < 11 → b i < 4)
    {x y : W} (f : Far 8 x y) (e : irr x y = 1)
    (o : ∀ i, i < 11 → Orth (radical x y) (probe i (b i))) :
    9 ≤ credit b x ∧ 9 ≤ credit b y := by
  have k : ∀ i, i < 11 → ind (Nat.beq (coord i x) (b i)) ≤ posEq i x y ∧
      ind (Nat.beq (coord i y) (b i)) ≤ posEq i x y := by
    intro i hi
    have h := o i hi
    unfold Orth radical at h
    rw [linear,probe_eq _ hi (hb _ hi),probe_eq _ hi (hb _ hi)] at h
    cases a : Nat.beq (coord i x) (b i) <;> cases g : Nat.beq (coord i y) (b i) <;> rw [a,g] at h
    · exact ⟨ind_nonneg _,ind_nonneg _⟩
    · rcases values f e with t|t <;> rw [t] at h
      · exact absurd h (notTriGap 14 44 (by decide) (by decide))
      · exact absurd h (notTriGap 29 88 (by decide) (by decide))
    · rw [ind_false,ind_true,show 44*1+ag x y*(44*0) = 44 by ring] at h
      exact absurd h (notTriGap 14 44 (by decide) (by decide))
    · unfold posEq; rw [nbeq_eq a,nbeq_eq g,nbeq_refl]; exact ⟨zle_refl _,zle_refl _⟩
  have v : S 11 (fun i => posEq i x y) ≤ 2 := by
    rw [show S 11 (fun i => posEq i x y) = ag x y from agS x y]
    rcases values f e with h|h <;> rw [h] <;> decide
  have a : ∀ z : W, (∀ i, i < 11 → ind (Nat.beq (coord i z) (b i)) ≤ posEq i x y) →
      9 ≤ outside b z := by
    intro z h
    unfold outside
    rw [S_sub,S_const,show (↑(11:Nat):Int) = 11 by rfl]
    zlin zle_trans (S_le h) v
  have c : ∀ z, 9 ≤ outside b z → 9 ≤ credit b z := by
    intro z l
    unfold credit heavy
    rw [decide_eq_false (znot_lt_of_le l)]; decide
  exact ⟨c _ (a x (fun i hi => (k i hi).1)),c _ (a y (fun i hi => (k i hi).2))⟩

theorem Walk.mono {C B : Code} {n : Nat} {x : W} (w : Walk C x B n)
    (hc : Valid C) (b : Nat → Nat) : lsum B (credit b) ≤ lsum C (credit b) := by
  induction w with
  | @stop _ x hx _ => rw [sumDrop hc hx]; zlin outNN b x
  | @step _ x _ _ _ hx _ _ _ _ ih =>
    rw [sumDrop hc hx]; zlin zadd_le_add (outNN b x) (ih (isDrop hc _))

theorem Component.mono {C B : Code} {n : Nat} {r : Int} (c : Component C B n r)
    (hc : Valid C) (b : Nat → Nat) : lsum B (credit b) ≤ lsum C (credit b) := by
  cases c with
  | path w => exact w.mono hc b
  | @cycle x _ _ _ hx _ _ _ w _ =>
    rw [sumDrop hc hx]; zlin zadd_le_add (outNN b x) (w.mono (isDrop hc _) b)

theorem Cover.chain {C B A : Code} {X Y Z : List V} {n m : Int}
    (u : Cover C B Y Z n) (v : Cover B A X Y m) : Cover C A X Z (n+m) := by
  intro b hb hz
  obtain ⟨hy,a⟩ := u b hb hz
  obtain ⟨hx,k⟩ := v b hb hy
  exact ⟨hx,by zlin zadd_le_add a k⟩
end
end GramSpace
#print axioms GramSpace.outNN
#print axioms GramSpace.outEdge
#print axioms GramSpace.Walk.mono
#print axioms GramSpace.Component.mono
#print axioms GramSpace.Cover.chain

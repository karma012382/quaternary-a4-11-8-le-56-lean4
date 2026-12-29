import QuaternaryA4118.GramSpace.Pivot
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace GramSpace
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling
noncomputable section

def axis (i b : Nat) : V := (0,fun j a => ind (Nat.beq j i)*bit b a)
def coeff (u : V) (i a : Nat) := 4*u.2 i a-tot (u.2 i)

theorem axis_eq (u : V) {i b : Nat} (hi : i < 11) (hb : b < 3) :
    prodV u (axis i b) = coeff u i b := by
  unfold prodV axis
  dsimp only
  rw [S_single hi _ (fun j _ hj => by rw [nbeq_false hj,ind_false]; unfold blk cp; ring),nbeq_refl,ind_true]
  unfold blk cp coeff
  rcases tiny (Nat.le_trans (Nat.le_of_lt_succ hb) (by decide : 2 ≤ 3)) with t|t|t|t
  · rw [t]; change 11*u.1*0+((4*u.2 i 0-tot (u.2 i))*(1*1-1*0)+
      ((4*u.2 i 1-tot (u.2 i))*(1*0-1*0)+(4*u.2 i 2-tot (u.2 i))*(1*0-1*0))) = _; ring
  · rw [t]; change 11*u.1*0+((4*u.2 i 0-tot (u.2 i))*(1*0-1*0)+
      ((4*u.2 i 1-tot (u.2 i))*(1*1-1*0)+(4*u.2 i 2-tot (u.2 i))*(1*0-1*0))) = _; ring
  · rw [t]; change 11*u.1*0+((4*u.2 i 0-tot (u.2 i))*(1*0-1*0)+
      ((4*u.2 i 1-tot (u.2 i))*(1*0-1*0)+(4*u.2 i 2-tot (u.2 i))*(1*1-1*0))) = _; ring
  · rw [t] at hb; exact absurd hb (by decide)

theorem testN (n : Nat) (P : Nat → Prop) (d : ∀ i, P i ∨ ¬ P i) :
    (∀ i, i < n → P i) ∨ ∃ i, i < n ∧ ¬ P i := by
  induction n with
  | zero => exact .inl (fun _ h => absurd h (Nat.not_lt_zero _))
  | succ n ih =>
    rcases ih with a|⟨i,h,t⟩
    · rcases d n with b|b
      · left; intro i hi
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
        · rw [e]; exact b
        · exact a _ e
      · exact .inr ⟨n,Nat.lt_succ_self _,b⟩
    · exact .inr ⟨_,Nat.lt_succ_of_lt h,t⟩

theorem sum3 {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → Tri (f i)) : Tri (S n f) := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih => exact tadd (ih (fun _ hi => h _ (Nat.lt_succ_of_lt hi))) (h _ (Nat.lt_succ_self _))

theorem allTest : Test (fun _ => True) := by
  intro u
  let a : V := (1,fun _ _ => 0)
  rcases orthoOr u a with h|h
  case inr => exact .inr ⟨a,True.intro,h⟩
  have k : Tri (11*u.1) := by
    unfold Orth prodV a at h
    dsimp only at h
    rw [S_eq_zero (fun _ _ => by unfold blk cp; ring),show 11*u.1*1+0 = 11*u.1 by ring] at h
    exact h
  let P := fun i => ∀ b, b < 3 → Orth u (axis i b)
  have t := fun i => testN 3 (fun b => Orth u (axis i b)) (fun _ => orthoOr _ _)
  rcases testN 11 P (fun i => (t i).imp_right (fun ⟨b,j,e⟩ q => e (q b j))) with p|⟨i,_,d⟩
  · left; intro v _
    unfold Orth prodV
    apply tadd
    · rw [show 11*u.1*v.1 = v.1*(11*u.1) by ring]; exact tmul _ k
    apply sum3
    intro i hi
    have c : ∀ b, b < 3 → Tri (cp b (u.2 i) (v.2 i)) := by
      intro b hb
      have r := p _ hi _ hb
      unfold Orth at r
      rw [axis_eq u hi hb] at r
      unfold cp
      rw [show (4*u.2 i b-tot (u.2 i))*(v.2 i b-v.2 i 3) = (v.2 i b-v.2 i 3)*coeff u i b by unfold coeff; ring]
      exact tmul _ r
    exact tadd (c 0 (by decide)) (tadd (c 1 (by decide)) (c 2 (by decide)))
  · rcases t i with l|⟨b,_,e⟩
    · exact absurd l d
    · exact .inr ⟨_,True.intro,e⟩

def Span (T : List V) (u : V) := ∀ z, (∀ w, w ∈ T → Orth w z) → Orth u z

structure Basis (T : List V) (U : List PV) : Prop where
  good : Ladder prodV U
  rows : ∀ q, q ∈ U → Span T q.1
  full : ∀ z, Left U z → ∀ w, w ∈ T → Orth w z

theorem basis (T : List V) : ∃ U, Basis T U := by
  have c : Closed (Span T) := fun {_ _} p q a z h => oMix a (p z h) (q z h)
  obtain ⟨L,l,_,t⟩ := saturate (P:=Span T) c allTest (D:=[]) ⟨True.intro,(fun _ h => nomatch h),
    (fun _ h => nomatch h)⟩ T (fun _ h _ k => k _ h)
  exact ⟨L,l.good,l.rows,fun z => t z True.intro⟩

theorem Basis.zero {T : List V} {U : List PV} (h : Basis T U) {x : V}
    (hx : Span T x) (r : Right U x) (z : V) : Orth x z := by
  have k : Minor (Span T) (fun _ => True) U := ⟨h.good,h.rows,fun _ _ => True.intro⟩
  obtain ⟨v,_,l,t⟩ := reduceCol (fun _ _ _ => True.intro) k (x:=z) True.intro
  exact (t x r).1 (hx v (h.full _ l))

theorem capacity {T : List V} (s : T.Pairwise Sep) (U : List PV)
    (inj : ∀ x, x ∈ T → ∀ y, y ∈ T → Right U (diff x y) → Sep x y → False) :
    (T.length:Int) ≤ pow3 U.length := by
  induction U generalizing T with
  | nil =>
    cases T with
    | nil => decide
    | cons x T =>
      cases T with
      | nil => exact zle_refl (1:Int)
      | cons y T =>
        cases s with
        | cons a _ => exact False.elim (inj _ (.head _) _ (.tail _ (.head _))
            (fun _ h => nomatch h) (a _ (.head _)))
  | cons q U ih =>
    rw [List.length_cons,pow3]
    rcases zle_or_lt (T.length:Int) (3*pow3 U.length) with k|k
    · exact k
    obtain ⟨Y,u,b,f,o⟩ := largest q.2 s k
    apply False.elim
    apply znot_lt_of_le (ih u _) b
    intro x hx y hy r
    apply inj _ (f _ hx) _ (f _ hy)
    exact consO (o _ hx _ hy) r

theorem Basis.size {T : List V} {U : List PV} (h : Basis T U) (s : T.Pairwise Sep) :
    (T.length:Int) ≤ pow3 U.length := by
  apply capacity s U
  intro x hx y hy r sep
  obtain ⟨z,t⟩ := sep
  exact t (h.zero (fun _ k => difO (k _ hx) (k _ hy)) r z)
end
end GramSpace
#print axioms GramSpace.axis_eq
#print axioms GramSpace.testN
#print axioms GramSpace.sum3
#print axioms GramSpace.allTest
#print axioms GramSpace.basis
#print axioms GramSpace.Basis.zero
#print axioms GramSpace.capacity
#print axioms GramSpace.Basis.size

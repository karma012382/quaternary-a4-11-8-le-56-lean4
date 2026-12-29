import QuaternaryA4118.GramSpace.Forest
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace GramSpace
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling
noncomputable section

def Closed (P : V → Prop) := ∀ {x y}, P x → P y → ∀ a, P (mix x a y)
def Test (P : V → Prop) := ∀ u, (∀ v, P v → Orth u v) ∨ ∃ v, P v ∧ ¬ Orth u v
def Left (L : List PV) (z : V) := ∀ q, q ∈ L → Orth q.1 z
def Right (L : List PV) (z : V) := ∀ q, q ∈ L → Orth z q.2

structure Minor (P Q : V → Prop) (D : List PV) : Prop where
  good : Ladder prodV D
  rows : ∀ q, q ∈ D → P q.1
  cols : ∀ q, q ∈ D → Q q.2

theorem scalePivot {u v : V} (e : ¬ Orth u v) (x : V) : ∃ a, Orth (mix x a u) v := by
  rcases triOr (prodV u v) with h|⟨d,h⟩
  · exact absurd h e
  refine ⟨-prodV x v*d,?_⟩
  unfold Orth; rw [linear]
  rw [show prodV x v + -prodV x v*d*prodV u v = -prodV x v*(d*prodV u v-1) by ring]
  exact tmul _ h

theorem unmix {x y z : V} {a : Int} (h : Orth (mix x a y) z) (k : Orth y z) :
    Orth x z := by
  unfold Orth at h; rw [linear] at h
  have t := tsub h (tmul a k)
  rw [show prodV x z+a*prodV y z-a*prodV y z = prodV x z by ring] at t
  exact t

theorem reduceRow {P Q : V → Prop} (c : Closed P) {D : List PV} (m : Minor P Q D)
    {x : V} (p : P x) : ∃ v, P v ∧ Right D v ∧
    ∀ z, Left D z → Orth v z → Orth x z := by
  induction D with
  | nil => exact ⟨x,p,(fun _ h => nomatch h),fun _ _ h => h⟩
  | cons a D ih =>
    have l := m.good
    have k : Minor P Q D := ⟨l.2.2,fun _ h => m.rows _ (.tail _ h),fun _ h => m.cols _ (.tail _ h)⟩
    obtain ⟨v,hv,rv,t⟩ := ih k
    obtain ⟨b,h⟩ := scalePivot (u:=a.1) (v:=a.2) l.1 v
    refine ⟨_,c hv (m.rows a (.head _)) b,?_,?_⟩
    · intro q hq; cases hq with
      | head => exact h
      | tail _ u => exact oMix _ (rv _ u) (l.2.1 _ u)
    · exact fun z hz e => t z (fun _ u => hz _ (.tail _ u)) (unmix e (hz _ (.head _)))

theorem reduceCol {P Q : V → Prop} (c : Closed Q) {D : List PV} (m : Minor P Q D)
    {x : V} (p : Q x) : ∃ v, Q v ∧ Left D v ∧
    ∀ z, Right D z → (Orth z v ↔ Orth z x) := by
  induction D generalizing x with
  | nil => exact ⟨x,p,(fun _ h => nomatch h),fun _ _ => Iff.rfl⟩
  | cons a D ih =>
    have l := m.good
    have k : Minor P Q D := ⟨l.2.2,fun _ h => m.rows _ (.tail _ h),fun _ h => m.cols _ (.tail _ h)⟩
    obtain ⟨b,h⟩ := scalePivot (u:=a.2) (v:=a.1) (fun t => l.1 (symO t)) x
    obtain ⟨v,hv,rv,t⟩ := ih k (c p (m.cols a (.head _)) b)
    refine ⟨v,hv,?_,?_⟩
    · intro q hq; cases hq with
      | head => exact (t _ l.2.1).2 (symO h)
      | tail _ u => exact rv _ u
    · intro z hz
      have g := t z (fun _ u => hz _ (.tail _ u))
      have a' := symO (hz _ (.head _))
      exact ⟨fun e => symO (unmix (symO (g.1 e)) a'),fun e => g.2 (symO (oMix _ (symO e) a'))⟩

theorem saturate {P Q : V → Prop} (c : Closed P) (test : Test Q)
    {D : List PV} (m : Minor P Q D) (X : List V) (xP : ∀ x, x ∈ X → P x) :
    ∃ L, Minor P Q L ∧ (D.length:Int) ≤ (L.length:Int) ∧
      ∀ z, Q z → Left L z → ∀ x, x ∈ X → Orth x z := by
  induction X with
  | nil => exact ⟨D,m,zle_refl _,fun _ _ _ _ h => nomatch h⟩
  | cons x X ih =>
    obtain ⟨L,l,u,f⟩ := ih (fun _ h => xP _ (.tail _ h))
    obtain ⟨v,p,r,t⟩ := reduceRow c l (xP x (.head _))
    rcases test v with o|⟨y,g,h⟩
    · refine ⟨L,l,u,?_⟩
      intro z hz a w hw
      cases hw with
      | head => exact t _ a (o _ hz)
      | tail _ b => exact f _ hz a _ b
    · refine ⟨(v,y)::L,⟨⟨h,r,l.good⟩,?_,?_⟩,?_,?_⟩
      · intro q hq; cases hq with
        | head => exact p
        | tail _ b => exact l.rows _ b
      · intro q hq; cases hq with
        | head => exact g
        | tail _ b => exact l.cols _ b
      · change _ ≤ (L.length:Int)+1; zlin zadd_le_add u zzero_le_one
      · intro z hz a w hw
        have b : Left L z := fun _ h => a _ (.tail _ h)
        cases hw with
        | head => exact t _ b (a _ (.head _))
        | tail _ e => exact f _ hz b _ e

theorem orthoOr (u v : V) : Orth u v ∨ ¬ Orth u v := by
  rcases triOr (prodV u v) with a|⟨d,h⟩
  · exact .inl a
  right; intro k
  have e := tsub (tmul d k) h
  rw [show d*prodV u v-(d*prodV u v-1) = 1 by ring] at e
  exact notTriGap 0 1 (by decide) (by decide) e

theorem spaceClosed (C : Code) : Closed (InSpace C) :=
  fun {_ _} p q a v h => oMix a (p v h) (q v h)

theorem spaceTest (C : Code) : Test (InSpace C) := by
  intro u
  have k : Perp u C ∨ ∃ x, x ∈ C ∧ ¬ Orth u (liftW x) := by
    induction C with
    | nil => exact .inl (fun _ h => nomatch h)
    | cons x C ih =>
      rcases orthoOr u (liftW x) with a|a
      · rcases ih with o|⟨y,h,b⟩
        · left; intro y hy; cases hy with
          | head => exact a
          | tail _ b => exact o _ b
        · exact .inr ⟨_,.tail _ h,b⟩
      · exact .inr ⟨_,.head _,a⟩
  rcases k with p|⟨x,h,a⟩
  · exact .inl (fun _ hv => symO (hv _ p))
  · exact .inr ⟨_,fromWord h,a⟩

theorem wordsList (C : Code) : ∃ X : List V,
    (∀ v, v ∈ X → InSpace C v) ∧ (∀ z, (∀ v, v ∈ X → Orth v z) → Perp z C) := by
  induction C with
  | nil => exact ⟨[],(fun _ h => nomatch h),fun _ _ _ h => nomatch h⟩
  | cons x C ih =>
    obtain ⟨X,u,v⟩ := ih
    refine ⟨liftW x::X,?_,?_⟩
    · intro y hy; cases hy with
      | head => exact fromWord (.head _)
      | tail _ h => exact fun a ha => u _ h a (fun _ k => ha _ (.tail _ k))
    · intro z hz y hy; cases hy with
      | head => exact symO (hz _ (.head _))
      | tail _ h => exact v _ (fun _ k => hz _ (.tail _ k)) _ h

theorem gram {C : Code} {D : List PV} (d : Frame C C D) :
    ∃ L, Frame C C L ∧ (D.length:Int) ≤ (L.length:Int) ∧
      ∀ z, InSpace C z → Left L z → Perp z C := by
  obtain ⟨X,u,v⟩ := wordsList C
  obtain ⟨L,l,b,f⟩ := saturate (spaceClosed C) (spaceTest C) ⟨d.ladder,d.rows,d.cols⟩ X u
  exact ⟨L,⟨l.good,l.rows,l.cols⟩,b,fun z hz a => v _ (f z hz a)⟩
end
end GramSpace
#print axioms GramSpace.scalePivot
#print axioms GramSpace.unmix
#print axioms GramSpace.reduceRow
#print axioms GramSpace.reduceCol
#print axioms GramSpace.saturate
#print axioms GramSpace.orthoOr
#print axioms GramSpace.spaceClosed
#print axioms GramSpace.spaceTest
#print axioms GramSpace.wordsList
#print axioms GramSpace.gram

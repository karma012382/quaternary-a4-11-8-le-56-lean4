import QuaternaryA4118.GramSpace.Basis
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace GramSpace
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling
noncomputable section

def Silent (X : List V) (z : V) := ∀ v, v ∈ X → Orth z v

theorem prune (X : List V) (u : V) : Silent X u ∨
    ∃ Y : List V, (X.length:Int) = 1+(Y.length:Int) ∧
      ∀ z, Silent Y z → ∃ a, Silent X (mix z a u) := by
  induction X with
  | nil => exact .inl (fun _ h => nomatch h)
  | cons x X ih =>
    rcases orthoOr u x with b|b
    · rcases ih with t|⟨Y,k,g⟩
      · left; intro v hv; cases hv with
        | head => exact b
        | tail _ h => exact t _ h
      refine .inr ⟨x::Y,?_,?_⟩
      · simp only [List.length_cons,Int.natCast_succ,k]; ring
      intro z hz
      obtain ⟨a,h⟩ := g z (fun _ t => hz _ (.tail _ t))
      refine ⟨a,?_⟩
      intro w hw; cases hw with
      | head => exact oMix _ (hz _ (.head _)) b
      | tail _ t => exact h _ t
    · rcases triOr (prodV u x) with e|⟨d,e⟩
      · exact absurd e b
      let f := fun y => mix y (-prodV u y*d) x
      have convert : ∀ v y, Orth v x → Orth v (f y) → Orth v y := by
        intro v y i j
        exact symO (unmix (symO j) (symO i))
      have a : ∀ y, Orth u (f y) := by
        intro y; apply symO
        unfold Orth f
        rw [linear,symmetric y u,symmetric x u,
          show prodV u y + -prodV u y*d*prodV u x = -prodV u y*(d*prodV u x-1) by ring]
        exact tmul _ e
      have aux : ∀ L : List V, ∃ Y : List V, Y.length = L.length ∧
          ∀ z, Silent Y z → ∀ y, y ∈ L → Orth z (f y) := by
        intro L; induction L with
        | nil => exact ⟨[],rfl,fun _ _ _ h => nomatch h⟩
        | cons y L h =>
          obtain ⟨Y,k,g⟩ := h
          refine ⟨f y::Y,by rw [List.length_cons,List.length_cons,k],?_⟩
          intro z hz v hv; cases hv with
          | head => exact hz _ (.head _)
          | tail _ p => exact g _ (fun _ t => hz _ (.tail _ t)) _ p
      obtain ⟨Y,k,g⟩ := aux X
      refine .inr ⟨Y,by rw [List.length_cons,Int.natCast_succ,k]; ring,?_⟩
      intro z hz
      obtain ⟨r,h⟩ := scalePivot b z
      refine ⟨r,?_⟩
      intro v hv; cases hv with
      | head => exact h
      | tail _ t => exact convert _ _ h (oMix _ (g z hz _ t) (a _))

theorem testBound {P : V → Prop} (cl : Closed P) {D : List PV} (h : Ladder prodV D)
    (r : ∀ q, q ∈ D → P q.1) (X : List V)
    (t : ∀ z, P z → Silent X z → Right D z) : (D.length:Int) ≤ (X.length:Int) := by
  induction D generalizing X with
  | nil => exact znn_ofNat _
  | cons q D ih =>
    have k := r q (.head _)
    rcases prune X q.1 with b|⟨Y,e,g⟩
    · exact False.elim (h.1 (t _ k b q (.head _)))
    have y := ih h.2.2 (fun _ u => r _ (.tail _ u)) Y (by
      intro z p o w hw
      obtain ⟨a,f⟩ := g z o
      exact unmix (t _ (cl p k a) f _ (.tail _ hw)) (h.2.1 _ hw))
    rw [List.length_cons,Int.natCast_succ,e]; zlin y

theorem testsOf (D : List PV) : ∃ X : List V, X.length = D.length ∧
    ∀ z, Silent X z → Right D z := by
  induction D with
  | nil => exact ⟨[],rfl,fun _ _ _ h => nomatch h⟩
  | cons q D ih =>
    obtain ⟨X,e,g⟩ := ih
    refine ⟨q.2::X,by rw [List.length_cons,List.length_cons,e],?_⟩
    exact fun _ h => consO (h _ (.head _)) (g _ (fun _ k => h _ (.tail _ k)))

theorem Basis.maximal {T : List V} {U : List PV} (h : Basis T U)
    {D : List PV} (d : Ladder prodV D) (r : ∀ q, q ∈ D → Span T q.1) :
    (D.length:Int) ≤ (U.length:Int) := by
  obtain ⟨X,e,t⟩ := testsOf U
  rw [← e]
  exact testBound (P:=Span T) (fun {_ _} p q a z g => oMix a (p z g) (q z g)) d r X
    (fun _ p g _ _ => h.zero p (t _ g) _)

theorem gramMaximal {C : Code} {D : List PV} (f : Frame C C D)
    (g : ∀ z, InSpace C z → Left D z → Perp z C)
    {L : List PV} (l : Frame C C L) : (L.length:Int) ≤ (D.length:Int) := by
  obtain ⟨X,e,t⟩ := testsOf D
  rw [← e]
  apply testBound (spaceClosed C) l.ladder l.rows X
  intro z p h q hq
  have k : Minor (InSpace C) (InSpace C) D := ⟨f.ladder,f.rows,f.cols⟩
  obtain ⟨v,u,a,b⟩ := reduceCol (spaceClosed C) k (l.cols _ hq)
  exact (b _ (t _ h)).1 (p _ (g _ u a))
end
end GramSpace
#print axioms GramSpace.prune
#print axioms GramSpace.testBound
#print axioms GramSpace.testsOf
#print axioms GramSpace.Basis.maximal
#print axioms GramSpace.gramMaximal

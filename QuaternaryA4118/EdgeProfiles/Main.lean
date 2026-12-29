import QuaternaryA4118.EdgeProfiles.Cut
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace EdgeProfiles
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}

def LowLeft : Prop := ∀ C B d b p t m e j D U R T, Model C B d b p t m e j D U R T →
  count C ≤ 104 → Projection p t D.length → False

def Left106 : Prop := ∀ C B d b p t m e j D U R T, Model C B d b p t m e j D U R T →
  count C = 106 → Projection p t D.length → cc C ≤ 8 →
  (∃ o, o ∈ C ∧ (∀ x, x ∈ C → tx C x ≤ tx C o) ∧
    Profile106 (cc C) (W2 C) (tx C o) ∧ (tx C o = cc C → W2 C ≤ 12)) → False

def Remaining := LowLeft ∧ Left106

theorem remaining_iff : EdgeProfiles.Remaining ↔ ExtremalBand.Remaining := by
  constructor
  · intro f
    refine ⟨?_,?_,fourLeft,longLeft,sevenLeft⟩
    · intro C B d b p t m e j D U R T v g
      exact f.1 _ _ _ _ _ _ _ _ _ _ _ _ _ v g (projection v)
    intro C B d b p t m e j D U R T v g h
    obtain ⟨o,ho,a,u⟩ := h
    exact f.2 _ _ _ _ _ _ _ _ _ _ _ _ _ v g (projection v) (atMostEight v g ho u)
      ⟨o,ho,a,u,full106 v g ho⟩
  intro h
  constructor
  · intro C B d b p t m e j D U R T v g _
    exact h.1 _ _ _ _ _ _ _ _ _ _ _ _ _ v g
  intro C B d b p t m e j D U R T v g _ _ f
  obtain ⟨o,ho,a,u,_⟩ := f
  exact h.2.1 _ _ _ _ _ _ _ _ _ _ _ _ _ v g ⟨o,ho,a,u⟩

theorem a4_11_8_le_56_of_remaining (h : EdgeProfiles.Remaining) : AqIV.IsUB 4 11 8 56 :=
  ExtremalBand.a4_11_8_le_56_of_remaining (remaining_iff.mp h)
end
end EdgeProfiles
#print axioms EdgeProfiles.remaining_iff
#print axioms EdgeProfiles.a4_11_8_le_56_of_remaining

import QuaternaryA4118.SupportBounds.Return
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

variable {e j b : Int} {R : List V}
def Narrow (C B : Code) (p t m e b k : Int) (U : List PV) (T : List V) :=
  96 ≤ count C ∧ (25 ≤ k → p+3*t ≤ 23) ∧ (e = 0 → 23 ≤ k → p+3*t ≤ 27) ∧
  (e = 0 ∨ 3 ≤ m) ∧ (U.length = 5 → ∀ w, Short m e w → p+t+m-w = 23 → False) ∧
  (((U.length:Int) ≤ 5 ∧ 34+2*b ≤ p+3*t) ∨
    ((U.length:Int) ≤ 4 ∧ 16+2*b ≤ p+3*t) → Restoration C U T) ∧
  (34+2*b ≤ p+3*t → 23 ≤ k ∨ (k = 22 ∧ e = 0) → Bulk C B t (p+3*t))

theorem narrow (v : Model C B d b p t m e j D U R T) : Narrow C B p t m e b D.length U T :=
  ⟨lower96 v.valid v.mass57,rankHigh v,central v,forest3 v.rank.parts,
   fun s _ => tailDisc v s,restored v,bulkReturn v⟩

def LowLeft : Prop := ∀ C B d b p t m e j D U R T, Model C B d b p t m e j D U R T →
  count C ≤ 104 → Projection p t D.length → Cuts p t e U.length T →
  Narrow C B p t m e b D.length U T → False

def Left106 : Prop := ∀ C B d b p t m e j D U R T, Model C B d b p t m e j D U R T →
  count C = 106 → Projection p t D.length → Cuts p t e U.length T →
  (U.length:Int) ≤ 5 → 22 ≤ (D.length:Int) → 3 ≤ d+b → cc C ≤ 8 →
  (∃ o, o ∈ C ∧ (∀ x, x ∈ C → tx C x ≤ tx C o) ∧
    Profile106 (cc C) (W2 C) (tx C o) ∧ (tx C o = cc C → W2 C ≤ 12) ∧
    Alternatives C o d b p t m e) → Narrow C B p t m e b D.length U T →
    ((D.length:Int) ≤ 22 → e = 0) → False

def Remaining := SupportBounds.LowLeft ∧ SupportBounds.Left106

theorem bridge106 (h : SupportBounds.Left106) : SliceBounds.Left106 := by
  intro C B d b p t m e j D U R T v g l q a c i y h'
  exact h _ _ _ _ _ _ _ _ _ _ _ _ _ v g l q a c i y h' (narrow v) (flat22 v g)

theorem remaining_iff : SupportBounds.Remaining ↔ SliceBounds.Remaining := by
  constructor
  · intro h
    refine ⟨?_,bridge106 h.2⟩
    intro C B d b p t m e j D U R T v g proj q
    exact h.1 _ _ _ _ _ _ _ _ _ _ _ _ _ v g proj q (narrow v)
  intro h
  constructor
  · intro C B d b p t m e j D U R T v g proj q _
    exact h.1 _ _ _ _ _ _ _ _ _ _ _ _ _ v g proj q
  intro C B d b p t m e j D U R T v g l q a c i y h' _ _
  exact h.2 _ _ _ _ _ _ _ _ _ _ _ _ _ v g l q a c i y h'

theorem upper106 (hc : Valid C) (hm : mass C = 57) : count C ≤ 106 := EdgeProfiles.upper106 hc hm
theorem band (hc : Valid C) (hm : mass C = 57) : 96 ≤ count C ∧ count C ≤ 106 :=
  ⟨lower96 hc hm,SupportBounds.upper106 hc hm⟩

theorem upper104_of_left106 (h : SupportBounds.Left106) (hc : Valid C) (hm : mass C = 57) : count C ≤ 104 :=
  SliceBounds.upper104_of_left106 (bridge106 h) hc hm

theorem a4_11_8_le_56_of_remaining (h : SupportBounds.Remaining) : AqIV.IsUB 4 11 8 56 :=
  SliceBounds.a4_11_8_le_56_of_remaining (SupportBounds.remaining_iff.mp h)

end
end SupportBounds
#print axioms SupportBounds.narrow
#print axioms SupportBounds.bridge106
#print axioms SupportBounds.remaining_iff
#print axioms SupportBounds.upper106
#print axioms SupportBounds.band
#print axioms SupportBounds.upper104_of_left106
#print axioms SupportBounds.a4_11_8_le_56_of_remaining

import QuaternaryA4118.RankCuts.Rank
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 200000
namespace RankCuts
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles SliceBounds SupportBounds
noncomputable section
variable {C A B : Code} {i b : Nat} {o x y : W} {m p n d t w q r z : Int}
variable {T X Y R : List V} {D U : List PV} {P v : V} {f : Mask} {g : TestV}
variable {e j b : Int}


def Refined (C : Code) (d b p t m e k s : Int) :=
  (25 ≤ k → p+3*t ≤ 21) ∧
  (s ≤ 4 → k = 26 ∧ p+3*t ≤ 21 ∧ t = 0 ∧ 102 ≤ count C) ∧
  (e = 0 → 23 ≤ k → p+3*t ≤ 25 ∨ (p+3*t = 26 ∧ t = 2 ∧ b = 0 ∧ count C = 106)) ∧
  (34+2*b ≤ p+3*t → 23 ≤ k ∨ (k = 22 ∧ e = 0) → 39 ≤ p+3*t →
    5 ≤ d+m ∧ (cc C ≤ 7 → 6 ≤ d+m)) ∧
  (Large p t d b m e k → ∀ i j, Twig C i j → 2*(p+3*t) ≤ 48+2*d+2*b+2*t+m) ∧
  (count C = 106 → ((k = 24 ∧ s = 5) ∨ (k = 26 ∧ s = 4 ∧ p+3*t ≤ 21 ∧ t = 0)) ∧
    (Large p t d b m e k → Budget p t d b m e ∨ (2 ≤ b ∧ (b ≤ 8 → cc C ≤ 7))))

theorem refined (v : Model C B d b p t m e j D U R T) :
    Refined C d b p t m e D.length U.length :=
  ⟨rankGate v (SupportBounds.upper106 v.valid v.mass57),forceRank v,flatGate v,longGate v,
    fun h _ _ => twigGate v h,fun g => ⟨rankSplit v g,centerGate v g⟩⟩

def LowLeft : Prop := ∀ C B d b p t m e j D U R T, Model C B d b p t m e j D U R T →
  count C ≤ 104 → Projection p t D.length → Cuts p t e U.length T →
  Narrow C B p t m e b D.length U T → Refined C d b p t m e D.length U.length → False

def Left106 : Prop := ∀ C B d b p t m e j D U R T, Model C B d b p t m e j D U R T →
  count C = 106 → Projection p t D.length → Cuts p t e U.length T →
  (U.length:Int) ≤ 5 → 22 ≤ (D.length:Int) → 3 ≤ d+b → cc C ≤ 8 →
  (∃ o, o ∈ C ∧ (∀ x, x ∈ C → tx C x ≤ tx C o) ∧
    Profile106 (cc C) (W2 C) (tx C o) ∧ (tx C o = cc C → W2 C ≤ 12) ∧
    Alternatives C o d b p t m e) → Narrow C B p t m e b D.length U T →
    ((D.length:Int) ≤ 22 → e = 0) → Refined C d b p t m e D.length U.length → False

def Remaining := RankCuts.LowLeft ∧ RankCuts.Left106

theorem bridge106 (h : RankCuts.Left106) : SupportBounds.Left106 := by
  intro C B d b p t m e j D U R T v g l q a c i y h' n f
  exact h _ _ _ _ _ _ _ _ _ _ _ _ _ v g l q a c i y h' n f (refined v)

theorem remaining_iff : RankCuts.Remaining ↔ SupportBounds.Remaining := by
  constructor
  · intro h
    refine ⟨?_,bridge106 h.2⟩
    intro C B d b p t m e j D U R T v g proj q n
    exact h.1 _ _ _ _ _ _ _ _ _ _ _ _ _ v g proj q n (refined v)
  intro h
  constructor
  · intro C B d b p t m e j D U R T v g proj q n _
    exact h.1 _ _ _ _ _ _ _ _ _ _ _ _ _ v g proj q n
  intro C B d b p t m e j D U R T v g l q a c i y h' n f _
  exact h.2 _ _ _ _ _ _ _ _ _ _ _ _ _ v g l q a c i y h' n f

theorem upper106 (hc : Valid C) (hm : mass C = 57) : count C ≤ 106 := SupportBounds.upper106 hc hm
theorem band (hc : Valid C) (hm : mass C = 57) : 96 ≤ count C ∧ count C ≤ 106 :=
  ⟨lower96 hc hm,RankCuts.upper106 hc hm⟩

theorem upper104_of_left106 (h : RankCuts.Left106) (hc : Valid C) (hm : mass C = 57) : count C ≤ 104 :=
  SupportBounds.upper104_of_left106 (bridge106 h) hc hm

theorem a4_11_8_le_56_of_remaining (h : RankCuts.Remaining) : AqIV.IsUB 4 11 8 56 :=
  SupportBounds.a4_11_8_le_56_of_remaining (RankCuts.remaining_iff.mp h)

end
end RankCuts
#print axioms RankCuts.refined
#print axioms RankCuts.bridge106
#print axioms RankCuts.remaining_iff
#print axioms RankCuts.upper106
#print axioms RankCuts.band
#print axioms RankCuts.upper104_of_left106
#print axioms RankCuts.a4_11_8_le_56_of_remaining

import QuaternaryA4118.SliceBounds.Joint
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace SliceBounds
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}


variable {B : Code} {e j b : Int} {D U : List PV} {R T : List V}

def Cuts (p t e s : Int) (T : List V) : Prop :=
  (s ≤ 4 → p+3*t ≤ 25 ∧ (∀ v, v ∈ T → Orth v centerV) ∧
    (∃ a, (∀ i, i < 11 → a i < 4) ∧ Missing T a) ∧
    (2*(p+3*t)-18)*units (EdgeProfiles.active T) ≤ 36*(p+3*t) ∧
    9*(2*(p+3*t)-3*t-e) ≤ 15*units (EdgeProfiles.active T)) ∧
  (s ≤ 5 → ∀ P, Lit T P → 2*(p+3*t)-54 ≤ lsum T (nz P)) ∧
  (s ≤ 5 → ∀ P Q, Separate T P Q → 2*(p+3*t)-18 ≤ lsum T (touched P Q)) ∧
  (s ≤ 4 → ∀ P Q, Separate T P Q → 2*(p+3*t)-6 ≤ lsum T (touched P Q))

theorem cuts (v : Model C B d b p t m e j D U R T) : Cuts p t e U.length T := by
  have a := v.rank
  have hc := (v.trace.stats v.valid).1
  have r := (raySelection a.origins).1
  have q := a.fan.signed.sep
  have g := a.isoBasis
  refine ⟨dimFour v,?_,?_,?_⟩
  · intro k P h
    have l := litCost r q g k (level4 hc) h
    rw [a.signedEq] at l; zlin l
  · intro k P Q h
    have l := jointPrice r q g k (level3 hc) h
    rw [a.signedEq] at l; zlin l
  intro k P Q h
  have l := jointPrice r q g k (level2 hc) h
  rw [a.signedEq] at l; zlin l

theorem rank22 (v : Model C B d b p t m e j D U R T) (g : count C = 106) :
    22 ≤ (D.length:Int) := by
  rcases zle_or_lt (D.length:Int) 21 with z|z
  · have f := v.ledger.first
    rw [g] at f
    have p := zadd_le_add (dbThree v g) v.ledger.nonneg.2.2.2.2.1
    exact absurd (show (108:Int) ≤ 106 by
      zlin zadd_le_add f (zmul_le_mul_left (by decide : (0:Int) ≤ 2)
        (zadd_le_add p (zmul_le_mul_left (by decide : (0:Int) ≤ 3) z)))) (by decide)
  exact zadd_one_le_of_lt z

def LowLeft : Prop := ∀ C B d b p t m e j D U R T, Model C B d b p t m e j D U R T →
  count C ≤ 104 → Projection p t D.length → Cuts p t e U.length T → False

def Left106 : Prop := ∀ C B d b p t m e j D U R T, Model C B d b p t m e j D U R T →
  count C = 106 → Projection p t D.length → Cuts p t e U.length T →
  (U.length:Int) ≤ 5 → 22 ≤ (D.length:Int) → 3 ≤ d+b → cc C ≤ 8 →
  (∃ o, o ∈ C ∧ (∀ x, x ∈ C → tx C x ≤ tx C o) ∧
    Profile106 (cc C) (W2 C) (tx C o) ∧ (tx C o = cc C → W2 C ≤ 12) ∧
    Alternatives C o d b p t m e) → False

def Remaining := SliceBounds.LowLeft ∧ SliceBounds.Left106

theorem close106 (h : SliceBounds.Left106) : EdgeProfiles.Left106 := by
  intro C B d b p t m e j D U R T v g proj cap pro
  obtain ⟨o,ho,ma,y,z⟩ := pro
  exact h _ _ _ _ _ _ _ _ _ _ _ _ _ v g proj (cuts v) (five106 v g) (rank22 v g)
    (dbThree v g) cap ⟨o,ho,ma,y,z,screen106 v g ho ma y⟩

theorem remaining_iff : SliceBounds.Remaining ↔ EdgeProfiles.Remaining := by
  constructor
  · intro h
    refine ⟨?_,close106 h.2⟩
    intro C B d b p t m e j D U R T v g proj
    exact h.1 _ _ _ _ _ _ _ _ _ _ _ _ _ v g proj (cuts v)
  intro h
  constructor
  · intro C B d b p t m e j D U R T v g proj _
    exact h.1 _ _ _ _ _ _ _ _ _ _ _ _ _ v g proj
  intro C B d b p t m e j D U R T v g proj _ _ _ _ cap pro
  obtain ⟨o,ho,ma,y,z,_⟩ := pro
  exact h.2 _ _ _ _ _ _ _ _ _ _ _ _ _ v g proj cap ⟨o,ho,ma,y,z⟩

theorem upper104_of_left106 (h : SliceBounds.Left106) (hc : Valid C) (hm : mass C = 57) : count C ≤ 104 := by
  rcases split_count hc hm with f|f|f
  · exact f
  · obtain ⟨B,d,b,p,t,m,e,j,D,U,R,T,v⟩ := model57 hc hm
    obtain ⟨o,ho,y,z⟩ := profile106 hc hm v.no f
    exact False.elim (close106 h _ _ _ _ _ _ _ _ _ _ _ _ _ v f (projection v) (atMostEight v f ho z)
      ⟨o,ho,y,z,full106 v f ho⟩)
  exact absurd (upper106 hc hm) (by rw [f]; decide)

theorem a4_11_8_le_56_of_remaining (h : SliceBounds.Remaining) : AqIV.IsUB 4 11 8 56 :=
  EdgeProfiles.a4_11_8_le_56_of_remaining (SliceBounds.remaining_iff.mp h)
end
end SliceBounds
#print axioms SliceBounds.cuts
#print axioms SliceBounds.rank22
#print axioms SliceBounds.close106
#print axioms SliceBounds.remaining_iff
#print axioms SliceBounds.upper104_of_left106
#print axioms SliceBounds.a4_11_8_le_56_of_remaining

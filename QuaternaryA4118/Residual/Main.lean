import QuaternaryA4118.Residual.Fork
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 200000
namespace Residual
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles SliceBounds SupportBounds RankCuts
noncomputable section
variable {C A B : Code} {i b : Nat} {o x y : W} {m p n d t w q r z : Int}
variable {T X Y R : List V} {D U : List PV} {P v : V} {f : Mask} {g : TestV}
variable {e j b : Int}



def Reduced (C B : Code) (d b p t m e j k s : Int) (U : List PV) (T : List V) :=
  k = 21 ∧ s = 6 ∧ b = 0 ∧ e = 0 ∧ j = 0 ∧ Cases C B d p t m ∧
  (∀ L, Chain B L → (L.length:Int) ≤ 2) ∧ Restoration C U T ∧ Lit T centerV ∧ (∀ o, o ∈ C → Silent B o) ∧
  (∃ X, SupportBounds.Pool B X t ∧ (X.length:Int) = 2*(p+3*t)+1 ∧
    12 ≤ lsum X (nz centerV) ∧ ∀ P, Lit X P → 12 ≤ lsum X (nz P))

theorem reduced (v : Model C B d b p t m e j D U R T) :
    Reduced C B d b p t m e j D.length U.length U T := by
  obtain ⟨b0,e0,j0,_⟩ := profile v
  obtain ⟨s,r⟩ := fullSix v
  exact ⟨rank21 v,s,b0,e0,j0,finalCases v,twoForks v,r,centerLit v,fun _ h => allSilent v h,minSupport v⟩

theorem dichotomy (hc : Valid C) (hm : mass C = 57) : count C = 102 ∨ count C = 104 := by
  obtain ⟨B,d,b,p,t,m,e,j,D,U,R,T,v⟩ := model57 hc hm
  rcases finalCases v with ⟨_,_,_,⟨_,_,_,g⟩|⟨_,_,_,g⟩⟩|⟨_,_,_,_,g,_⟩
  · exact .inl g
  · exact .inr g
  exact .inr g

theorem band (hc : Valid C) (hm : mass C = 57) : 102 ≤ count C ∧ count C ≤ 104 := by
  rcases dichotomy hc hm with g|g <;> rw [g] <;> decide

def Remaining : Prop := ∀ C B d b p t m e j D U R T, Model C B d b p t m e j D U R T →
  count C ≤ 104 → Projection p t D.length → Cuts p t e U.length T →
  Narrow C B p t m e b D.length U T → Refined C d b p t m e D.length U.length →
  Reduced C B d b p t m e j D.length U.length U T → False

theorem remaining_iff : Residual.Remaining ↔ RankCuts.Remaining := by
  constructor
  · intro h
    refine ⟨?_,closed⟩
    intro C B d b p t m e j D U R T v g proj q n r
    exact h _ _ _ _ _ _ _ _ _ _ _ _ _ v g proj q n r (reduced v)
  intro h C B d b p t m e j D U R T v g proj q n r _
  exact h.1 _ _ _ _ _ _ _ _ _ _ _ _ _ v g proj q n r

theorem a4_11_8_le_56_of_remaining (h : Residual.Remaining) : AqIV.IsUB 4 11 8 56 :=
  RankCuts.a4_11_8_le_56_of_remaining (Residual.remaining_iff.mp h)

def ThreeWitness : Prop := ∀ C B d b p t m e j D U R T, Model C B d b p t m e j D U R T →
  Cases C B d p t m → (D.length:Int) = 21 → (U.length:Int) = 6 → e = 0 → b = 0 →
    ∃ i j k, Chain B [i,j,k]

theorem a4_11_8_le_56_of_three (h : ThreeWitness) : AqIV.IsUB 4 11 8 56 := by
  apply Residual.a4_11_8_le_56_of_remaining
  intro C B d b p t m e j D U R T v _ _ _ _ _ w
  obtain ⟨k,s,b0,e0,_,c,r,_⟩ := w
  obtain ⟨i,j,k,x⟩ := h _ _ _ _ _ _ _ _ _ _ _ _ _ v c k s e0 b0
  exact absurd (r _ x) (by change ¬ (3:Int) ≤ 2; decide)
end
end Residual
#print axioms Residual.reduced
#print axioms Residual.dichotomy
#print axioms Residual.band
#print axioms Residual.remaining_iff
#print axioms Residual.a4_11_8_le_56_of_remaining
#print axioms Residual.a4_11_8_le_56_of_three

import QuaternaryA4118.ExtremalBand.Moments
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace ExtremalBand
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace
noncomputable section

variable {C A B : Code} {i j k : Nat} {x y : W} {d b p t m e r : Int}

def Remaining : Prop := LowBand ∧ Band106 ∧ FourLeft ∧ LongLeft ∧ SevenLeft

theorem residual_of_remaining (f : ExtremalBand.Remaining) : GramSpace.Residual :=
  ⟨f.1,f.2.1,four_of_left f.2.2.1,long_of_left f.2.2.2.1,wide108,tail108,seven_of_left f.2.2.2.2⟩

theorem remaining_iff_residual : ExtremalBand.Remaining ↔ GramSpace.Residual := by
  refine ⟨residual_of_remaining,fun f => ?_⟩
  obtain ⟨l,a,q,w,_,_,s⟩ := f
  refine ⟨l,a,?_,?_,?_⟩
  · intro C B d b p t m e j D U R T v g u c h y
    exact q _ _ _ _ _ _ _ _ _ _ _ _ _ v g u c h y.1
  · intro C B d b p t m e j D U R T v g u c h y
    exact w _ _ _ _ _ _ _ _ _ _ _ _ _ v g u c h y.1
  intro C B d b p t m e j D U R T v g u c h y
  exact s _ _ _ _ _ _ _ _ _ _ _ _ _ v g u c h ⟨y.1,y.2.1⟩

theorem a4_11_8_le_56_of_remaining (f : ExtremalBand.Remaining) : AqIV.IsUB 4 11 8 56 :=
  GramSpace.a4_11_8_le_56_of_residual (residual_of_remaining f)

end
end ExtremalBand
#print axioms ExtremalBand.residual_of_remaining
#print axioms ExtremalBand.remaining_iff_residual
#print axioms ExtremalBand.a4_11_8_le_56_of_remaining

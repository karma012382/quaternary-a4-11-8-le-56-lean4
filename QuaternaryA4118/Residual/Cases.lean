import QuaternaryA4118.Residual.Clique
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



theorem noStep (hc : Valid C) (h : Peel 3 C B d b) (z : d = 0) : C = B ∧ Small C := by
  cases h with
  | stop g => exact ⟨rfl,fun _ h => by zlin zadd_one_le_of_lt (g _ h)⟩
  | @step C B x d b hx _ _ a =>
    have i := (a.stats (isDrop hc x)).2.2.2.1
    exact False.elim (absurd (show (1:Int) ≤ 0 by zlin zadd_le_add (zle_of_eq z) i) (by decide))

theorem loneStep (hc : Valid C) (h : Peel 3 C B d b) (l : d = 1) (z : b = 0) :
    ∃ o, o ∈ C ∧ B = Drop C o ∧ Away o B ∧ deg B o = 3 := by
  cases h with
  | stop => exact absurd l (by decide)
  | @step C B x d b hx lo _ a =>
    have u : d = 0 := by lin_eq l
    have h := (noStep (isDrop hc x) a u).1
    have nn := (a.stats (isDrop hc x)).2.2.2.2.1
    refine ⟨x,hx,h.symm,?_,?_⟩
    · rw [← h]; exact fun _ y => farDrop hc hx y
    rw [← h,← rem hc hx]
    exact zle_antisymm (by zlin zadd_le_add (zle_of_eq z) nn) lo

def Cases (C B : Code) (d p t m : Int) :=
  (d = 0 ∧ C = B ∧ Small C ∧
    ((m = 0 ∧ p = 6 ∧ t = 15 ∧ count C = 102) ∨
     (m = 1 ∧ p = 4 ∧ t = 16 ∧ count C = 104))) ∨
  (d = 1 ∧ m = 0 ∧ p = 7 ∧ t = 14 ∧ count C = 104 ∧
   ∃ o, o ∈ C ∧ B = Drop C o ∧ Away o B ∧ deg B o = 3 ∧ FourClique B o)

theorem finalCases (v : Model C B d b p t m e j D U R T) : Cases C B d p t m := by
  obtain ⟨b0,_,_,a,h,l,g⟩ := profile v
  obtain ⟨dn,_,_,_,mn,_⟩ := v.ledger.nonneg
  rcases (peelOne v.valid v.trace (by rw [b0]; zlin zadd_le_add a mn)).2 with d0|d1
  · obtain ⟨c,s⟩ := noStep v.valid v.trace d0
    refine .inl ⟨d0,c,s,?_⟩
    rcases zle_or_lt m 0 with m0|m0
    · have r := zle_antisymm m0 mn
      rw [d0,r] at h l g
      exact .inl ⟨r,h,l,g⟩
    have r := zle_antisymm (show m ≤ 1 by zlin zadd_le_add a dn) (zadd_one_le_of_lt m0)
    rw [d0,r] at h l g
    exact .inr ⟨r,h,l,g⟩
  have r := zle_antisymm (show m ≤ 0 by rw [d1] at a; zlin a) mn
  rw [d1,r] at h l g
  obtain ⟨o,ho,y,w,u⟩ := loneStep v.valid v.trace d1 b0
  have c := triangleOr v.rank.parts r w (allSilent v ho)
  exact .inr ⟨d1,r,h,l,g,o,ho,y,w,u,(c.resolve_left (fun x => absurd (x.symm.trans u) (by decide))).2 u⟩

end
end Residual
#print axioms Residual.noStep
#print axioms Residual.loneStep
#print axioms Residual.finalCases

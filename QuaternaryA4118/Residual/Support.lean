import QuaternaryA4118.Residual.Wide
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


theorem lowSupport (s : SupportBounds.Pool B T t) (sm : Small B) (ev : EvenV g) (z : g nullV = true)
    (u : Basis (lfilter g T) U) (k : (U.length:Int) ≤ 5)
    (o : ∀ v, v ∈ lfilter g T → Orth v centerV)
    (h : (2*42+1) ≤ ((lfilter g T).length:Int)) : units (active (lfilter g T)) ≤ 32 := by
  let X := lfilter g T
  rcases zle_or_lt (units (active X)) 32 with a|a
  · exact a
  have p : ∀ i b, i < 11 → b < 4 → Lit X (probe i b) →
      (X.length:Int)-39 ≤ lsum X (nz (probe i b)) := by
    intro i b _ _ l
    let Y := lfilter (restr g (probe i b)) T
    obtain ⟨D,w⟩ := basis Y
    have r := restrLen g (probe i b) T
    change (Y.length:Int)+lsum X (nz (probe i b)) = (X.length:Int) at r
    rcases zle_or_lt (Y.length:Int) 39 with bnd|bnd
    · zlin zadd_le_add bnd (zle_of_eq r.symm)
    have sub : ∀ v, v ∈ Y → v ∈ X := fun _ v => (restrMem.mp v).1
    have quiet : ∀ v, v ∈ Y → Orth v (probe i b) := fun _ v => (restrMem.mp v).2
    have q : (D.length:Int) ≤ 4 := by zlin zle_trans (restrictRank u w sub quiet l) k
    have f : FiveSlice T g B X Y t U := ⟨s,ev,rfl,fun _ v => s.rays _ (mem_lfilter _ _ _ v).1,
      sepFilter _ s.sep,sm,o,u,k,zle_trans (by decide) h,sub,sepFilter _ s.sep,zadd_one_le_of_lt bnd⟩
    have ev' := restrEven ev (probe i b)
    have z' : restr g (probe i b) nullV = true := by unfold restr; rw [z,divYes (zero _)]; rfl
    obtain ⟨n,eq⟩ := oddLen s.real ev' z'
    change (Y.length:Int)=2*n+1 at eq
    have j : 41 ≤ (Y.length:Int) := by
      rw [eq] at bnd ⊢
      rcases zle_or_lt n 19 with l|l
      · exact absurd (show (40:Int) ≤ 2*19+1 by
          zlin zadd_le_add (zadd_one_le_of_lt bnd) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) l)) (by decide)
      zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt l)
    have y := four29 s sm (restrEven ev (probe i b)) (by unfold restr; rw [z,divYes (zero _)]; rfl)
      w q (fun _ v => o _ (sub _ v)) j
    exact absurd (zle_trans (zadd_one_le_of_lt a) (zle_trans (dropTwo5 f l quiet)
      (zadd_le_add y (zle_refl _)))) (by decide)
  have b := (unitBill s ev z o p).1
  have c := zle_trans (zmul_le_mul_left (zsub_nonneg (zle_trans (by decide : (39:Int) ≤ 2*42+1) h))
    (zadd_one_le_of_lt a)) b
  exact absurd (show (15*(2*42+1):Int) ≤ 33*39-18 by
    zlin zadd_le_add c (zmul_le_mul_left (by decide : (0:Int) ≤ 15) h)) (by decide)

end
end Residual
#print axioms Residual.lowSupport

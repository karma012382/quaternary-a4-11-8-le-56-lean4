import QuaternaryA4118.Residual.Support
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



theorem lost (s : SupportBounds.Pool B T t) (sm : Small B) (h : Away o B) :
    (T.length:Int) ≤ ((lfilter (hush o) T).length:Int)+4*deg B o := by
  let f := fun x => 2*irr o x
  have nn : ∀ x, x ∈ B → 0 ≤ f x := fun _ _ => zmul_nonneg (by decide) (iNN _ _)
  have a : Tariff B B f (nz (liftW o)) T := by
    intro x y hx hy g e r
    rw [tokenAt s.valid hx,tokenAt s.valid hy]
    have y1 := zadd_le_add (nzBounds (liftW o) (radical x y)).2 (nzBounds (liftW o) (invV (radical x y))).2
    unfold f
    rcases ir01 o x with i|i <;> rcases ir01 o y with j|j
    · have p : Orth (radical x y) (liftW o) := oMix _ (symO (zeroO (h _ hx) i)) (symO (zeroO (h _ hy) j))
      rw [nzO p,nzO (orth_side (.inr rfl) p),i,j]; decide
    all_goals rw [i,j]; exact zle_trans y1 (by decide)
  have b := flow s.valid (fun _ q => q) (fun _ q => q) (original s.valid s.real) nn a (nzO (zero _))
  have p := lsum_le (L:=B) (fun x hx => zmul_le_mul_left (nn _ hx) (sm _ hx))
  rw [lsum_mul_right] at p
  have l := restrLen (fun _ => true) (liftW o) T
  rw [trueList] at l
  have q := zle_trans b p
  unfold f at q
  rw [lsum_mul] at q
  unfold hush deg
  zlin zadd_le_add q (zle_of_eq l.symm)

theorem shortSection {F : List PV} (v : Model C B d b p t m e j D U R T)
    (s : SupportBounds.Pool B X t)
    (ev : EvenV g) (z : g nullV = true) (u : Basis (lfilter g X) F)
    (k : (F.length:Int) ≤ 5) (n : 2*42+1 ≤ ((lfilter g X).length:Int)) :
    8 ≤ mass (cold C (active (lfilter g X))) := by
  have sm : Small B := fun _ h => by zlin zadd_one_le_of_lt ((v.trace.stats v.valid).2.2.1 _ h)
  rcases silentOr (lfilter g X) centerV with y|y
  · exact outside8 v.valid v.mass57 v.no (lowSupport s sm ev z u k y n)
  exact absurd (zle_trans n (mixedFive s ev z u k y)) (by decide)

end
end Residual
#print axioms Residual.lost
#print axioms Residual.shortSection

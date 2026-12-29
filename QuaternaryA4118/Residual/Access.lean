import QuaternaryA4118.Residual.Quiet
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


theorem enter (hc : Valid C) (hm : mass C = 57) (hn : No16 C) (sub : Sub B C)
    (s : SupportBounds.Pool B T t) (sm : Small B) (u : Basis T U) (k : (U.length:Int) ≤ 5)
    (l : 47+3*t ≤ (T.length:Int)) (h : ∀ x, x ∈ B → Far 8 o x) (a : deg B o ≤ 3) :
    Left U (liftW o) := by
  rcases silentOr T (liftW o) with w|w
  · exact fun _ m => u.rows _ m _ w
  let X := lfilter (hush o) T
  obtain ⟨D,v⟩ := basis X
  have r : ∀ x, x ∈ X → x ∈ T ∧ Orth x (liftW o) := by
    intro x
    have e := restrMem (v:=x) (T:=T) (P:=liftW o) (g:=fun _ => true)
    rw [trueList] at e
    exact e.mp
  have q : (D.length:Int) ≤ 4 := by
    zlin zle_trans (restrictRank u v (fun _ m => (r _ m).1) (fun _ m => (r _ m).2) w) k
  have p := held s.valid s.real h (active X) (allActive _)
  have len : 41 ≤ (X.length:Int) := by
    zlin zadd_le_add (zle_trans l p.1) (zadd_le_add (realNN s.real)
      (zmul_le_mul_left (by decide : (0:Int) ≤ 2) a))
  rcases silentOr X centerV with n|n
  case inr => exact absurd (zle_trans len (sharpenFour s (hushEven _) (hushZero _) v q n)) (by decide)
  have b := outside19 hc hm hn (four29 s sm (hushEven _) (hushZero _) v q n len)
  have m := splitMass C (active X)
  rw [hm] at m
  have f := monoSum hc s.valid sub (u:=picked (active X)) (fun _ => ind_nonneg _)
  have d : lsum C (picked (active X)) = mass (focus C (active X)) := by rw [focus,mass,lfilter_length]; rfl
  rw [d] at f
  exact absurd (show (47+19:Int) ≤ 57+2*3+1 by
    zlin zadd_le_add (zle_trans l p.2) (zadd_le_add (zadd_le_add b f)
      (zadd_le_add (zle_of_eq m) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) a)))) (by decide)

def rest (B : Code) (x : W) := 1-single B x
theorem restNN (B : Code) (x : W) : 0 ≤ rest B x := zsub_nonneg (ind_le_one _)

theorem restMass (w : Forest B p t m e j) : lsum B (rest B) ≤ 3*t+m := by
  unfold rest; rw [lsum_sub,lsum_one,show (B.length:Int) = _ from w.totals.massEq]
  zlin singles w

theorem projectWord {P : V → Prop} (c : Closed P) (hv : P v) (hx : P (liftW x))
    (a : Norm v q) (f : Far 8 o x)
    (l : Tri (prodV v (liftW x)-prodV (liftW o) (liftW x))) :
    ∃ y, Cut P (liftW x) y ∧ Norm y (q+irr o x) ∧
      ∀ z, Orth (liftW x) z → Tri (prodV y z-prodV v z) := by
  let u := liftW x
  let w := prodV v u
  have b : Orth (mix v w u) u := by
    unfold Orth; rw [linear]
    obtain ⟨j,k⟩ := tmul w (unitWord x)
    exact ⟨j,by unfold w u at *; lin_eq k⟩
  have sq : Tri (w*w-irr o x) := by
    have t := tmul (w+prodV (liftW o) u) l
    have j : Tri (prodV (liftW o) u*prodV (liftW o) u-irr o x) := by
      rcases ir01 o x with h|h
      · rw [h]; obtain ⟨n,r⟩ := tmul (prodV (liftW o) u) (zeroO f h)
        exact ⟨n,by unfold u at *; lin_eq r⟩
      unfold u; rw [wdot,h]; rcases values f h with r|r <;> rw [r]
      · exact ⟨5,rfl⟩
      exact ⟨21,rfl⟩
    obtain ⟨n,r⟩ := tadd t j
    exact ⟨n,by unfold w u at *; lin_eq r⟩
  refine ⟨_,⟨c hv hx w,symO b⟩,?_,?_⟩
  · unfold Norm; rw [linear]
    obtain ⟨n,r⟩ := tadd (tadd a sq) (tmul w (symO b))
    rw [symmetric v (mix v w u),linear,symmetric u v]
    exact ⟨n,by unfold w u at *; lin_eq r⟩
  intro z h
  rw [linear]
  obtain ⟨n,r⟩ := tmul w h
  exact ⟨n,by lin_eq r⟩
end
end Residual
#print axioms Residual.enter
#print axioms Residual.restNN
#print axioms Residual.restMass
#print axioms Residual.projectWord

import QuaternaryA4118.TriangleWitness.Weights
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 200000
namespace TriangleWitness
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles SliceBounds SupportBounds RankCuts Residual
noncomputable section
variable {C A B : Code} {i b : Nat} {o x y : W} {m p n d t w q r z : Int}
variable {T X Y R : List V} {D U : List PV} {P v : V} {f : Mask} {g : TestV}
variable {e j b : Int}



theorem focusCap (hc : Valid B) (sm : Small B) (r : Rays B X) (s : X.Pairwise Sep)
    (h : units (active X) ≤ 27) : (X.length:Int) ≤ 52 := by
  let f := active X
  let A := focus B f
  have ha : Valid A := isCode_lfilter _ hc
  have sub : Sub A B := fun _ m => (mem_lfilter _ _ _ m).1
  have a : (X.length:Int) ≤ count A+1 := by
    apply rayCapacity ha s
    intro v hv
    rcases r _ hv with u|⟨x,y,hx,hy,g,e,t⟩
    · exact .inl u
    have w : hitsAll [radical x y] f := by
      intro u hu i b hi hb z; cases hu with
      | head => exact (t _).mp (allActive _ _ hv i b hi hb z)
      | tail _ h => nomatch h
    obtain ⟨l,k⟩ := endpoints w g e (.head _)
    exact .inr ⟨_,_,mem_lfilter_of _ _ _ hx l,mem_lfilter_of _ _ _ hy k,g,e,t⟩
  have m : count A ≤ 2*mass A := by
    have y := lsum_le (L:=A) (f:=deg A) (g:=fun _ => 2) (fun x hx =>
      zle_trans (monoSum hc ha sub (iNN x)) (sm _ (sub _ hx)))
    rw [lsum_const] at y; unfold count deg mass at *; zlin y
  have l : count A ≤ localLoss A := by
    apply lsum_le; intro x hx
    apply lsum_le; intro y hy
    rcases ir01 x y with z|z
    · rw [z]; exact (pair_facts ha hx hy).1
    rw [z]; exact oneLoss (far_pair ha _ hx _ hy (fun e => by rw [e,zeroSelf] at z; exact absurd z (by decide))) z
  rcases zle_or_lt (X.length:Int) 52 with k|k
  · exact k
  have p := tighter (focusWage B f) h (by change en A+52 ≤ 8*mass A; rw [enSum]; rw [loss_eq ha] at l; zlin zadd_le_add l (zadd_le_add a (zadd_one_le_of_lt k)))
  exact absurd (zle_trans (zadd_one_le_of_lt k) (zle_trans a
    (zadd_le_add (zle_trans m (zmul_le_mul_left (by decide) p)) (zle_refl _)))) (by decide)

theorem maxFour (hc : Valid B) (sm : Small B) (r : Rays B X) (s : X.Pairwise Sep)
    (z : nullV ∈ X) (u : Basis X U) (k : (U.length:Int) ≤ 4)
    (o : ∀ v, v ∈ X → Orth v centerV) : (X.length:Int) ≤ 52 := by
  rcases zle_or_lt (X.length:Int) 52 with a|a
  · exact a
  apply focusCap hc sm r s
  have l := zle_trans (pricedEffort hc r s u k) (cost18 r o z)
  rcases zle_or_lt (units (active X)) 27 with b|b
  · exact b
  have q := zle_trans (zmul_le_mul_left (show 0 ≤ (X.length:Int)-19 by
    zlin zadd_le_add (zadd_one_le_of_lt a) (by decide : (19:Int) ≤ 52+1)) (zadd_one_le_of_lt b)) l
  exact absurd (show (10*(52+1):Int) ≤ 28*19-18 by zlin zadd_le_add q     (zmul_le_mul_left (by decide : (0:Int) ≤ 10) (zadd_one_le_of_lt a))) (by decide)

theorem mixed60 (s : SupportBounds.Pool B T t) (sm : Small B) : Mixed T 5 60 := by
  intro g U e z u k lit
  let X := lfilter g T
  rcases zle_or_lt (X.length:Int) 60 with a|a
  · exact a
  have h := fourPositive s.valid s.real s.perp e (fun _ hi =>
    uniformStep s (sharpenFour s) e z u k (zlt_of_add_one_le (by
      change 2*27+1 ≤ (X.length:Int)+1
      zlin zadd_le_add (zadd_one_le_of_lt a) (by decide : (2*27:Int) ≤ 60+1))) hi)
  let Y := lfilter (restr g centerV) T
  obtain ⟨D,b⟩ := basis Y
  have m : ∀ v, v ∈ Y → v ∈ X ∧ Orth v centerV := fun _ h => restrMem.mp h
  have y : (D.length:Int) ≤ 4 := by zlin zle_trans (restrictRank u b
    (fun _ h => (m _ h).1) (fun _ h => (m _ h).2) lit) k
  have l := maxFour s.valid sm (X:=Y) (fun _ h => s.rays _ (mem_lfilter _ _ _ h).1)
    (sepFilter _ s.sep) (mem_lfilter_of _ _ _ s.zeroIn (by unfold restr; rw [z,divYes (zero _)]; rfl))
    b y (fun _ h => (m _ h).2)
  unfold Y at l
  zlin zadd_le_add (zadd_le_add l h) (zle_of_eq (restrLen g centerV T).symm)

end
end TriangleWitness
#print axioms TriangleWitness.focusCap
#print axioms TriangleWitness.maxFour
#print axioms TriangleWitness.mixed60

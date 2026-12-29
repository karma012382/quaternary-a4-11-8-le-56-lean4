import QuaternaryA4118.Residual.Light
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



theorem fivePrice (s : SupportBounds.Pool B T t) (sm : Small B)
    (o : ∀ v, v ∈ T → Orth v centerV) (u : Basis T U) (k : (U.length:Int) ≤ 5)
    (n : 77 ≤ (T.length:Int)) (h : 32 ≤ units (active T)) :
    ((T.length:Int)-39)*units (active T) ≤ 18*((T.length:Int)-1) := by
  have a := unitBill (n:=(T.length:Int)-39) s (g:=fun _ => true) (fun _ => rfl) rfl
  rw [trueList] at a
  exact (a o (fun _ _ _ _ l => by zlin lit39 s sm o u k n h l)).1

theorem gap (v : Model C B d b p t m e j D U R T) (k : 23 ≤ (D.length:Int))
    (l : 42 ≤ p+3*t) : 8 ≤ d+m ∧ (44 ≤ p+3*t → 12 ≤ d+m) := by
  obtain ⟨hc,F,X,f,len,r,w⟩ := makeFan v.rank.parts
  obtain ⟨a,z⟩ := raySelection w
  have s : SupportBounds.Pool B X t := ⟨hc,r,f.properties.1,f.signed.sep,a,z⟩
  obtain ⟨V,u⟩ := basis X
  have b : (V.length:Int) ≤ 5 := by
    rcases zle_or_lt (V.length:Int) 5 with j|j
    · exact j
    exact absurd (zle_trans (zadd_le_add k (zmul_le_mul_left (by decide)
      (zadd_one_le_of_lt j))) (f.rank v.rank.gramFrame u.good u.rows)) (by decide)
  have n : 2*42+1 ≤ (X.length:Int) := by rw [len]; zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) l
  obtain ⟨_,sub,deg,_⟩ := v.trace.stats v.valid
  have y := coldSize v.valid v.mass57 sub s (g:=fun _ => true) (fun _ => rfl) (allActive _)
  rw [trueList,len] at y
  have c : mass (cold C (active X)) ≤ d+m := by zlin zadd_le_add y (zle_of_eq v.ledger.massEq)
  rcases zle_or_lt (units (active X)) 31 with i|i
  · have q := zle_trans (outside12 v.valid v.mass57 v.no i) c
    exact ⟨zle_trans (by decide) q,fun _ => q⟩
  have j := zadd_one_le_of_lt i
  have q := fivePrice s (fun _ h => by zlin zadd_one_le_of_lt (deg _ h))
    (negFive s u b (zle_trans (by decide) n)) u b (zle_trans (by decide) n) j
  have nn := zsub_nonneg (zle_trans (by decide : (39:Int) ≤ 2*42+1) n)
  constructor
  · apply zle_trans _ c
    apply outside8 v.valid v.mass57 v.no
    rcases zle_or_lt (units (active X)) 32 with i|i
    · exact i
    have t := zle_trans (zmul_le_mul_left nn (zadd_one_le_of_lt i)) q
    exact absurd (show (15*(2*42+1):Int) ≤ 39*33-18 by
      zlin zadd_le_add t (zmul_le_mul_left (by decide : (0:Int) ≤ 15) n)) (by decide)
  intro r
  have t := zle_trans (zmul_le_mul_left nn j) q
  rw [len] at t
  exact False.elim (absurd (show (14*(2*44+1):Int) ≤ 39*32-18 by
    zlin zadd_le_add t (zmul_le_mul_left (by decide : (0:Int) ≤ 28) r)) (by decide))

end
end Residual
#print axioms Residual.fivePrice
#print axioms Residual.gap

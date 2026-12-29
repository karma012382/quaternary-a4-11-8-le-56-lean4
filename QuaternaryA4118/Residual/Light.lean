import QuaternaryA4118.Residual.Upper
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


theorem lit39 {b : Nat} (s : SupportBounds.Pool B T t) (sm : Small B)
    (o : ∀ v, v ∈ T → Orth v centerV) (u : Basis T U) (k : (U.length:Int) ≤ 5)
    (n : 77 ≤ (T.length:Int)) (h : 32 ≤ units (active T)) (t : Lit T (probe i b)) :
    (T.length:Int) ≤ 39 + lsum T (nz (probe i b)) := by
  let Y := lfilter (clip i b) T
  obtain ⟨D,w⟩ := basis Y
  have f : ∀ x, x ∈ Y ↔ x ∈ T ∧ Orth x (probe i b) := by
    intro x; have h := restrMem (v:=x) (P:=probe i b) (T:=T) (g:=fun _ => true); rw [trueList] at h; exact h
  have m : (D.length:Int) ≤ 4 := by
    zlin zle_trans (restrictRank u w (fun _ r => ((f _).mp r).1) (fun _ r => ((f _).mp r).2) t) k
  have r := restrLen (fun _ => true) (probe i b) T
  rw [trueList] at r
  change (Y.length:Int) + _ = _ at r
  rcases zle_or_lt (Y.length:Int) (39) with bnd|bnd
  · zlin zadd_le_add bnd (zle_of_eq r.symm)
  obtain ⟨q,eq⟩ := oddLen s.real (clipEven i b) (clipZero i b)
  change (Y.length:Int) = 2*q+1 at eq
  have j : 41 ≤ (Y.length:Int) := by
    rw [eq] at bnd ⊢
    have z : 20 ≤ q := by
      rcases zle_or_lt q 19 with a|a
      · exact absurd (show (40:Int) ≤ 2*19+1 by
          zlin zadd_le_add (zadd_one_le_of_lt bnd) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) a)) (by decide)
      exact zadd_one_le_of_lt a
    zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) z
  have d : Fiber B T Y _ U := ⟨s,sm,o,u,k,n,
    fun _ r => ((f _).mp r).1,sepFilter _ s.sep,zle_trans (by decide) j⟩
  have c := dropLimit d t (fun _ r => ((f _).mp r).2)
  have a := four29 s sm (clipEven i b) (clipZero i b) w m (fun _ r => o _ (d.sub _ r)) j
  exact absurd (show (32:Int) ≤ 29+2 by zlin zadd_le_add (zle_trans h c) a) (by decide)

theorem outside8 (hc : Valid C) (hm : mass C = 57) (hn : No16 C)
    (k : units f ≤ 32) : 8 ≤ mass (cold C f) := by
  let m := mass (cold C f)
  have a := slideCost hc hm hn f _ rfl
  rcases zle_or_lt m 7 with b|b
  case inr => exact zadd_one_le_of_lt b
  have u : 0 ≤ 8*2*15-2*2-2*2*m := by
    zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2*2) b) (by decide : (0:Int) ≤ 8*2*15-2*2-2*2*7)
  have w : 8*2*9*57-11*6*2*2-(8*2*15-2*2)*32 ≤ m*m+(4*8+8*2*9-2*2*32)*m := by
    unfold m at *
    zlin zadd_le_add a (zmul_le_mul_left u k)
  exact absurd (show (8*2*9*57-11*6*2*2-(8*2*15-2*2)*32:Int) ≤ 7*7+(4*8+8*2*9-2*2*32)*7 by
    zlin zadd_le_add w (zmul_le_mul_right (show 0 ≤ m+7+(4*8+8*2*9-2*2*32) by
      zlin zadd_le_add (show 0 ≤ m from znn_ofNat _) (by decide : (0:Int) ≤ 7+(4*8+8*2*9-2*2*32))) b)) (by decide)
end
end Residual
#print axioms Residual.lit39
#print axioms Residual.outside8

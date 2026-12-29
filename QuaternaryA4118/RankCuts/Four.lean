import QuaternaryA4118.RankCuts.Center
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 200000
namespace RankCuts
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles SliceBounds SupportBounds
noncomputable section
variable {C A B : Code} {i b : Nat} {o x y : W} {m p n d t w q r z : Int}
variable {T X Y R : List V} {D U : List PV} {P v : V} {f : Mask} {g : TestV}
variable {e j b : Int}


theorem forceRank (v : Model C B d b p t m e j D U R T) (s : (U.length:Int) ≤ 4) :
    (D.length:Int) = 26 ∧ p+3*t ≤ 21 ∧ t = 0 ∧ 102 ≤ count C := by
  have g := SupportBounds.upper106 v.valid v.mass57
  have l : 25 ≤ (D.length:Int) := by
    rcases zle_or_lt (D.length:Int) 24 with k|k
    case inr => exact zadd_one_le_of_lt k
    obtain ⟨u,_,_,a,_⟩ := dimFour v s
    have z : 46+3*t ≤ 2*(p+3*t) := by
      zlin zadd_le_add (ledgerFloor v (w:=53) k g) v.ledger.nonneg.2.1
    have tn : 0 ≤ t := by
      obtain ⟨_,_,_,_,_,a,_⟩ := makeFan v.rank.parts; exact realNN a
    have w : 46 ≤ 2*(p+3*t) := by
      zlin zadd_le_add z (zmul_le_mul_left (by decide : (0:Int) ≤ 3) tn)
    have r : units (active T) ≤ 29 := by
      rcases zle_or_lt (units (active T)) 29 with c|c
      · exact c
      have f := zle_trans (zmul_le_mul_left (show 0 ≤ 2*(p+3*t)-18 from
        zsub_nonneg (zle_trans (by decide) w)) (zadd_one_le_of_lt c)) a
      exact absurd (show (24*46:Int) ≤ 2*18*30 by
        zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) f)
          (zmul_le_mul_left (by decide : (0:Int) ≤ 24) w)) (by decide)
    obtain ⟨hc,sub,deg,_⟩ := v.trace.stats v.valid
    have q := focusLimit hc (allActive T) v.rank.origins v.rank.parts
      (fun x h => by zlin zadd_one_le_of_lt (deg x h))
    rw [v.rank.signedEq] at q
    have h := splitMass C (active T)
    rw [v.mass57] at h
    have mon : mass (focus B (active T)) ≤ mass (focus C (active T)) := by
      unfold mass focus; rw [lfilter_length,lfilter_length]
      exact monoSum v.valid hc sub (fun _ => ind_nonneg _)
    have me : 8 ≤ m := by
      zlin zadd_le_add (zadd_le_add z q) (zadd_le_add mon (zadd_le_add
        (zadd_le_add (outside19 v.valid v.mass57 v.no r) (zle_of_eq h)) v.rank.parts.tailEdges.1))
    have y : 3*(p+t)+2*m ≤ 3*24 := by
      zlin zadd_le_add v.loss.2.1 (zmul_le_mul_left (by decide : (0:Int) ≤ 3) k)
    exact absurd (show (2*46+2*8:Int) ≤ 3*24+25 by
      zlin zadd_le_add (zadd_le_add y u)
        (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_le_add me z))) (by decide)
  have h := rankGate v g l
  have a : 0 ≤ t := by
    obtain ⟨_,_,_,_,_,r,_⟩ := makeFan v.rank.parts; exact realNN r
  have w := v.ledger.nonneg.2.1
  have r := v.dimensions.2.2.2.1
  have k : (D.length:Int) = 26 := by
    rcases zle_or_lt (D.length:Int) 25 with u|u
    · exact absurd (show (40+3:Int) ≤ 2*21 by
        zlin zadd_le_add (zle_trans (ledgerFloor v (w:=53) u g) (zmul_le_mul_left (by decide) h))
          (zadd_le_add w (zmul_le_mul_left (by decide : (0:Int) ≤ 3) a))) (by decide)
    exact zle_antisymm r (zadd_one_le_of_lt u)
  refine ⟨k,h,zle_antisymm ?_ a,?_⟩
  · rcases zle_or_lt t 0 with u|u
    · exact u
    exact absurd (show (40+3*1:Int) ≤ 2*21 by
      zlin zadd_le_add (zle_trans (ledgerFloor v (w:=53) r g) (zmul_le_mul_left (by decide) h))
        (zadd_le_add w (zmul_le_mul_left (by decide : (0:Int) ≤ 3) (zadd_one_le_of_lt u)))) (by decide)
  change 2*(50+1) ≤ count C
  zlin zadd_le_add v.ledger.second (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 4) h)
    (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 6) r)
      (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 6) a)
        (zmul_le_mul_left (by decide : (0:Int) ≤ 2) w))))
end
end RankCuts
#print axioms RankCuts.forceRank

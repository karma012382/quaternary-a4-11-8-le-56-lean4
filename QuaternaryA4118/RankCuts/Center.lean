import QuaternaryA4118.RankCuts.Uniform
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

theorem flatGate (v : Model C B d b p t m e j D U R T)
    (z : e = 0) (lo : 23 ≤ (D.length:Int)) :
    p+3*t ≤ 25 ∨ (p+3*t = 26 ∧ t = 2 ∧ b = 0 ∧ count C = 106) := by
  rcases zle_or_lt (p+3*t) 25 with a|a
  · exact .inl a
  have h := zadd_one_le_of_lt a
  have hi : (D.length:Int) ≤ 24 := by
    rcases zle_or_lt (D.length:Int) 24 with b|b
    · exact b
    exact absurd (zle_trans h (rankHigh v (zadd_one_le_of_lt b))) (by decide)
  have cap := SupportBounds.upper106 v.valid v.mass57
  have l := ledgerFloor v (w:=53) hi cap
  have y := v.ledger.nonneg.2.1
  have x := central v z lo
  have r : 55 ≤ 2*(p+3*t)+1 ∨ (53 ≤ 2*(p+3*t)+1 ∧ t ≤ 1) ∨
      (p+3*t = 26 ∧ t = 2 ∧ b = 0 ∧ count C = 106) := by
    rcases zle_or_lt (p+3*t) 26 with q|q
    case inr => exact .inl (by zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt q))
    right
    rcases zle_or_lt t 1 with d|d
    · exact .inl ⟨by zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) h,d⟩
    have n := zle_trans l (zmul_le_mul_left (by decide) q)
    have b2 := zadd_one_le_of_lt d
    have t2 : t = 2 := zle_antisymm (zle_of_mul_le_mul_left (by decide : (0:Int)<3) (by zlin zadd_le_add n y)) b2
    have b0 : b = 0 := zle_antisymm (by zlin zadd_le_add n (zmul_le_mul_left (by decide : (0:Int) ≤ 3) b2)) y
    refine .inr ⟨zle_antisymm q h,t2,b0,zle_antisymm cap ?_⟩
    have s := v.ledger.second
    rw [t2,b0] at s; rw [t2] at q
    zlin zadd_le_add s (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 6) hi)
      (zmul_le_mul_left (by decide : (0:Int) ≤ 4) q))
  have g : 55 ≤ 2*(p+3*t)+1 ∨ (53 ≤ 2*(p+3*t)+1 ∧ t ≤ 1) ∨
      (p+3*t = 26 ∧ t = 2 ∧ b = 0 ∧ count C = 106) := r
  rcases (show (55 ≤ 2*(p+3*t)+1 ∨ (53 ≤ 2*(p+3*t)+1 ∧ t ≤ 1)) ∨
    (p+3*t = 26 ∧ t = 2 ∧ b = 0 ∧ count C = 106) by
      rcases g with a|a|a
      · exact .inl (.inl a)
      · exact .inl (.inr a)
      exact .inr a) with q|q
  case inr => exact .inr q
  obtain ⟨hc,F,X,f,len,r,w⟩ := makeFan v.rank.parts
  obtain ⟨u,o⟩ := raySelection w
  have s : SupportBounds.Pool B X t := ⟨hc,r,f.properties.1,f.signed.sep,u,o⟩
  obtain ⟨V,j⟩ := basis X
  have k : (V.length:Int) ≤ 5 := by
    rcases zle_or_lt (V.length:Int) 5 with c|c
    · exact c
    exact absurd (zle_trans (zadd_le_add lo (zmul_le_mul_left (by decide)
      (zadd_one_le_of_lt c))) (f.rank v.rank.gramFrame j.good j.rows)) (by decide)
  have b : (X.length:Int) ≤ 39+3*t+8 := by
    rcases silentOr X centerV with d|d
    · have n : (V.length:Int) ≤ 4 := by
        rcases zle_or_lt (V.length:Int) 4 with b|b
        · exact b
        have eq : p+t+m = 24 ∨ p+t+m = 23 := by
          rw [zle_antisymm (v.rank.shortUpper (by rw [z]; decide)) v.rank.upper]
          rcases zle_or_lt (D.length:Int) 23 with e|e
          · exact .inr (zle_antisymm e lo)
          exact .inl (zle_antisymm hi (zadd_one_le_of_lt e))
        obtain ⟨w,i,p⟩ := extendedCenter v.rank.parts f j z (Int.ofNat.inj
          (zle_antisymm k (zadd_one_le_of_lt b))) eq
        exact absurd (d w i) p
      have a := sectionBound v.valid v.mass57 v.no (v.trace.stats v.valid).2.1 s (g:=fun _ => true)
        (U:=V) (fun _ => rfl) rfl
      rw [trueList] at a
      have m : 45 ≤ (X.length:Int) := by
        rw [len]; zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) h) (by decide : (45:Int) ≤ 2*26+1)
      zlin zadd_le_add (a j n d m) (by decide : (0:Int) ≤ 8)
    exact silentBound v.valid v.mass57 v.no (v.trace.stats v.valid).2.1 s j k d (by rw [len]; exact q)
  rw [len] at b
  rcases q with u|⟨u,d⟩
  · have t2 : t ≤ 2 := by
      rcases zle_or_lt t 2 with f|f
      · exact f
      exact absurd (show (46+3*3:Int) ≤ 2*27 by
        zlin zadd_le_add (zle_trans l (zmul_le_mul_left (by decide) x)) (zadd_le_add y (zmul_le_mul_left (by decide : (0:Int) ≤ 3) (zadd_one_le_of_lt f)))) (by decide)
    exact absurd (show (55:Int) ≤ 39+3*2+8 by zlin zadd_le_add (zle_trans u b) (zmul_le_mul_left (by decide : (0:Int) ≤ 3) t2)) (by decide)
  exact absurd (show (53:Int) ≤ 39+3*1+8 by zlin zadd_le_add (zle_trans u b) (zmul_le_mul_left (by decide : (0:Int) ≤ 3) d)) (by decide)
end
end RankCuts
#print axioms RankCuts.flatGate

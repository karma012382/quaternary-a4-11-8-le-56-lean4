import QuaternaryA4118.Residual.Sign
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



theorem centerLit (v : Model C B d b p t m e j D U R T) : Lit T centerV := by
  rcases silentOr T centerV with g|g
  case inr => exact g
  have s := Int.ofNat.inj (show (U.length:Int) = (↑(6:Nat):Int) from (fullSix v).1)
  have b := v.ceilingQuot
  have y := v.diag
  rw [s] at b y
  have z : Left U centerV := fun _ h => v.rank.isoBasis.rows _ h _ g
  have o : Norm centerV (-1) := by unfold Norm; rw [centerDot]; exact ⟨4,rfl⟩
  have w : Negative (Marked (Left U) centerV) (p+t+m) :=
    (marked_reps v.rank.parts (tailZero v)).mono
      (fun _ d => ⟨fun _ i => symO (d.1 _ (v.rank.orth _ i)),d.2⟩)
  have x := (zle_antisymm (v.rank.shortUpper (by rw [tailZero v]; decide)) v.rank.upper).trans (rank21 v)
  rw [x] at w
  have q := insertCenter 21 (leftClosed U) z o w rfl (zle_refl _)
  exact False.elim (determinant (leftClosed U) q b y ⟨11,.inl ⟨rfl,rfl⟩⟩)

theorem minSupport (v : Model C B d b p t m e j D U R T) :
    ∃ X, SupportBounds.Pool B X t ∧ (X.length:Int) = 2*(p+3*t)+1 ∧
    12 ≤ lsum X (nz centerV) ∧ ∀ P, Lit X P → 12 ≤ lsum X (nz P) := by
  obtain ⟨hc,sub,deg,_⟩ := v.trace.stats v.valid
  obtain ⟨_,_,X,f,l,r,w⟩ := makeFan v.rank.parts
  obtain ⟨j,y⟩ := raySelection w
  have s : SupportBounds.Pool B X t := ⟨hc,r,f.properties.1,f.signed.sep,j,y⟩
  have sm : Small B := fun _ h => by zlin zadd_one_le_of_lt (deg _ h)
  obtain ⟨W,u⟩ := basis X
  have a : (W.length:Int) ≤ 6 := zle_trans (v.rank.isoBasis.maximal u.good (fun _ h _ o =>
      u.rows _ h _ (exhaustive hc (raySelection v.rank.origins).1 v.rank.fan.signed.sep (complete v) o j))) (zle_of_eq (fullSix v).1)
  have o : Lit X centerV := by
    rcases silentOr X centerV with q|q
    case inr => exact q
    obtain ⟨z,h,n⟩ := centerLit v
    exact False.elim (n (exhaustive hc j s.sep (l.trans (v.rank.signedEq.symm.trans (complete v)))
      q (raySelection v.rank.origins).1 _ h))
  suffices ∀ P, Lit X P → 12 ≤ lsum X (nz P) from ⟨X,s,l,this _ o,this⟩
  intro P lit
  rcases zle_or_lt (lsum X (nz P)) 11 with b|b
  case inr => exact zadd_one_le_of_lt b
  let g := restr (fun _ => true) P
  have ev : EvenV g := restrEven (fun _ => rfl) P
  have z : g nullV = true := by unfold g restr; rw [divYes (zero _)]; rfl
  have q := restrLen (fun _ => true) P X
  rw [trueList] at q
  change ((lfilter g X).length:Int)+lsum X (nz P) = (X.length:Int) at q
  obtain ⟨n,h⟩ := oddLen r ev z
  have k : 2*44+1 ≤ ((lfilter g X).length:Int) := by
    rw [h] at q ⊢
    rcases zle_or_lt n (40+3) with i|i
    · rw [l] at q
      exact False.elim (absurd (show (2*(7+3*14)+1:Int) ≤ 2*(40+3)+1+11 by
        zlin zadd_le_add (zadd_le_add (zle_of_eq q.symm) b)
          (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_le_add i (fanLength v)))) (by decide))
    zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt i)
  obtain ⟨L,m⟩ := basis (lfilter g X)
  have j : ∀ v, v ∈ lfilter g X → v ∈ X ∧ Orth v P := by
    intro v
    have e := restrMem (v:=v) (T:=X) (P:=P) (g:=fun _ => true)
    rw [trueList] at e
    exact e.mp
  have h5 : (L.length:Int) ≤ 5 := by
    zlin zle_trans (restrictRank u m (fun _ h => (j _ h).1) (fun _ h => (j _ h).2) lit) a
  rcases silentOr (lfilter g X) centerV with o|o
  case inr => exact absurd (zle_trans k (mixedFive s ev z m h5 o)) (by decide)
  have lower := outside12 v.valid v.mass57 v.no (fewer s sm ev z m h5 o k)
  have upper := coldSize v.valid v.mass57 sub s ev (allActive _)
  have h10 : lsum X (nz P) ≤ 10 := by
    rw [h,l] at q
    rcases zle_or_lt (p+3*t-n) 5 with i|i
    · zlin zadd_le_add (zle_of_eq q) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) i)
    exact absurd (show (2*6:Int) ≤ 11 by
      zlin zadd_le_add b (zadd_le_add (zle_of_eq q.symm) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt i)))) (by decide)
  rw [l] at q
  have m1 := (profile v).2.2.2.1
  have l1 : 12+2*(p+3*t) ≤ 57+3*t+10 := by
    zlin zadd_le_add (zadd_le_add lower upper) (zadd_le_add (zle_of_eq q.symm) h10)
  exact absurd (show (12:Int) ≤ 1+10 by
    zlin zadd_le_add l1 (zadd_le_add (zle_of_eq v.ledger.massEq) m1)) (by decide)

end
end Residual
#print axioms Residual.centerLit
#print axioms Residual.minSupport

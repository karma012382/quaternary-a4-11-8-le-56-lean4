import QuaternaryA4118.Residual.Hush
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



theorem fanLength (v : Model C B d b p t m e j D U R T) : (7+3*14) ≤ p+3*t := by
  obtain ⟨_,_,_,a,h,l,_⟩ := profile v
  rw [h,l]
  zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zle_trans
    (show d ≤ d+m by zlin v.ledger.nonneg.2.2.2.2.1) a)) v.ledger.nonneg.2.2.2.2.1

theorem complete (v : Model C B d b p t m e j D U R T) :
    (T.length:Int) = count B+1 := by
  rw [v.rank.signedEq,v.rank.parts.totals.edgeEq,tailZero v]; ring

theorem fullSix (v : Model C B d b p t m e j D U R T) :
    (U.length:Int) = 6 ∧ Restoration C U T := by
  obtain ⟨b0,e0,_,a,_⟩ := profile v
  obtain ⟨hc,sub,deg3,_⟩ := v.trace.stats v.valid
  obtain ⟨_,_,X,f,l,r,w⟩ := makeFan v.rank.parts
  obtain ⟨j,y⟩ := raySelection w
  have s : SupportBounds.Pool B X t := ⟨hc,r,f.properties.1,f.signed.sep,j,y⟩
  have n : 2*(7+3*14)+1 ≤ (X.length:Int) := by rw [l]; zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) (fanLength v)
  obtain ⟨W,u⟩ := basis X
  have t0 := (raySelection v.rank.origins).1
  have b : (W.length:Int) ≤ (U.length:Int) := v.rank.isoBasis.maximal u.good (fun _ h _ o =>
      u.rows _ h _ (exhaustive hc t0 v.rank.fan.signed.sep (complete v) o j))
  have six : (U.length:Int) = 6 := by
    apply zle_antisymm v.dimensions.2.1
    rcases zle_or_lt (U.length:Int) 5 with h|h
    case inr => exact zadd_one_le_of_lt h
    have q := shortSection v s (F:=W) (g:=fun _ => true) (fun _ => rfl) rfl
    have c := coldSize v.valid v.mass57 sub s (g:=fun _ => true) (fun _ => rfl) (allActive _)
    rw [trueList] at q c
    rw [l] at c
    exact absurd (show (8:Int) ≤ 1 by
      zlin zadd_le_add (zadd_le_add (q u (zle_trans b h) (zle_trans (by decide) n)) c)
        (zadd_le_add (zle_of_eq v.ledger.massEq) a)) (by decide)
  have y : ∀ z, z ∈ X → Perp z C := by
    intro z hz x hx
    obtain ⟨mon,dst⟩ := afterPeel v.trace v.valid
    rcases dst _ hx with h|h
    · exact f.properties.1 _ hz _ h
    rcases silentOr X (liftW x) with i|i
    · exact i _ hz
    have c : deg B x ≤ 3 := by
      have k := zle_trans (mon x) (v.ledger.max _ hx)
      rw [b0] at k; zlin k
    let Y := lfilter (hush x) X
    obtain ⟨F,m⟩ := basis Y
    have sf : ∀ y, y ∈ Y → y ∈ X ∧ Orth y (liftW x) := by
      intro y
      have e := restrMem (v:=y) (T:=X) (P:=liftW x) (g:=fun _ => true)
      rw [trueList] at e
      exact e.mp
    have k : (F.length:Int) ≤ 5 := by
      zlin zle_trans (restrictRank u m (fun _ r => (sf _ r).1) (fun _ r => (sf _ r).2) i)
        (zle_trans b (zle_of_eq six))
    have ln : 2*42+1 ≤ (Y.length:Int) := by
      have o := lost s (fun _ h => by zlin zadd_one_le_of_lt (deg3 _ h)) h
      zlin zadd_le_add (zle_trans n o) (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 4) c)
        (by decide : (2*42+1+4*3:Int) ≤ 2*(7+3*14)+1))
    have q := shortSection v s (hushEven x) (hushZero x) m k ln
    have y1 := (held hc r h (active Y) (allActive _)).2
    rw [l] at y1
    have g := splitMass C (active Y)
    rw [v.mass57] at g
    have y2 := monoSum v.valid hc sub (u:=picked (active Y)) (fun _ => ind_nonneg _)
    rw [show lsum C (picked (active Y)) = mass (focus C (active Y)) by rw [focus,mass,lfilter_length]; rfl] at y2
    unfold Y at y1 y2 g
    have first : 8+2*p+3*t ≤ 57+2*deg B x := by
      zlin zadd_le_add (zadd_le_add q y1) (zadd_le_add y2 (zle_of_eq g))
    exact False.elim (absurd (show (8:Int) ≤ 1+2*3 by
      zlin zadd_le_add first
        (zadd_le_add (zadd_le_add (zle_of_eq v.ledger.massEq) a)
          (zmul_le_mul_left (by decide : (0:Int) ≤ 2) c))) (by decide))
  have eq : (X.length:Int) = count B+1 := l.trans (v.rank.signedEq.symm.trans (complete v))
  have i : ∀ z, z ∈ T → Perp z C := fun _ h _ hx => exhaustive hc j s.sep eq (fun _ m => y _ m _ hx) t0 _ h
  have o : ∀ q, q ∈ U → Perp q.1 C := fun _ h _ hx => v.rank.isoBasis.rows _ h _ (fun _ m => i _ m _ hx)
  exact ⟨six,i,o,fun _ f => rank34 f.ladder v.rank.isoBasis.good v.rank.iso
    (fun _ h _ l => ⟨symO (f.rows _ l _ (o _ h)),symO (f.cols _ l _ (o _ h))⟩)⟩

end
end Residual
#print axioms Residual.fanLength
#print axioms Residual.complete
#print axioms Residual.fullSix

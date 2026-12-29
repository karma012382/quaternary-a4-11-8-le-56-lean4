import QuaternaryA4118.RankCuts.Price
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


theorem bigUnit (s : SupportBounds.Pool B T t) (sm : Small B)
    (o : ∀ v, v ∈ T → Orth v centerV) (u : Basis T U) (k : (U.length:Int) ≤ 5)
    (n : 2*39+1 ≤ (T.length:Int)) : units (active T) ≤ 33 := by
  rcases zle_or_lt (units (active T)) 33 with y|y
  · exact y
  have h := zadd_one_le_of_lt y
  have a : S 11 (fun _ => (3:Int)) < S 11 (fun i => S 4 (fun b => ind (active T i b))) := by
    rw [S_const]; exact y
  obtain ⟨i,hi,l⟩ := some_lt a
  have p := S_le (n:=4) (fun b _ => show ((T.length:Int)-39)*ind (active T i b) ≤
      lsum T (nz (probe i b)) by
    cases z : active T i b with
    | false =>
      rw [ind_false,rmul_zero]; exact lsum_nonneg (fun _ _ => (nzBounds _ _).1)
    | true =>
      rw [ind_true,rmul_one]
      rcases silentOr T (probe i b) with t|t
      · have v := of_decide_eq_true z
        rw [lsum_congr (g:=fun _ => 0) (fun _ h => nzO (t _ h)),lsum_zero] at v
        exact absurd v (zlt_irrefl _)
      let Y := lfilter (clip i b) T
      obtain ⟨D,w⟩ := basis Y
      have f : ∀ x, x ∈ Y ↔ x ∈ T ∧ Orth x (probe i b) := by
        intro x; have h := restrMem (v:=x) (P:=probe i b) (T:=T) (g:=fun _ => true); rw [trueList] at h; exact h
      have m : (D.length:Int) ≤ 4 := by
        zlin zle_trans (restrictRank u w (fun _ r => ((f _).mp r).1) (fun _ r => ((f _).mp r).2) t) k
      have r := restrLen (fun _ => true) (probe i b) T
      rw [trueList] at r
      change (Y.length:Int) + _ = _ at r
      rcases zle_or_lt (Y.length:Int) 39 with bnd|bnd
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
      have d : Fiber B T Y _ U := ⟨s,sm,o,u,k,zle_trans (by decide) n,
        fun _ r => ((f _).mp r).1,sepFilter _ s.sep,zle_trans (by decide) j⟩
      have c := dropLimit d t (fun _ r => ((f _).mp r).2)
      have a := cap31 s (clipEven i b) (clipZero i b) w m (fun _ r => o _ (d.sub _ r)) j
      exact absurd (show (34:Int) ≤ 31+2 by zlin zadd_le_add (zle_trans h c) a) (by decide))
  rw [S_mul] at p
  have b := zle_trans (zmul_le_mul_left (zsub_nonneg (zle_trans (by decide : (39:Int) ≤ 2*39+1) n))
    (zadd_one_le_of_lt l)) p
  exact absurd (show (2*(2*39+1)+2:Int) ≤ 4*39 by zlin zadd_le_add (zadd_le_add b (allSlots s.rays s.zeroIn hi)) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) n)) (by decide)

theorem longGate (v : Model C B d b p t m e j D U R T)
    (h : 34+2*b ≤ p+3*t) (a : 23 ≤ (D.length:Int) ∨ ((D.length:Int) = 22 ∧ e = 0))
    (l : 39 ≤ p+3*t) : 5 ≤ d+m ∧ (cc C ≤ 7 → 6 ≤ d+m) := by
  obtain ⟨_,X,V,_,s,u,k,n,o,_⟩ := bulkReturn v h a
  have y := bigUnit s (fun _ r => by zlin zadd_one_le_of_lt ((v.trace.stats v.valid).2.2.1 _ r))
    (fun _ r => (o _ r).1) u (by rw [k]; decide) (by rw [n]; zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) l)
  have b := coldSize v.valid v.mass57 (v.trace.stats v.valid).2.1 s (g:=fun _ => true) (fun _ => rfl) (allActive _)
  rw [trueList,n] at b
  have z : mass (cold C (active X)) ≤ d+m := by zlin zadd_le_add b (zle_of_eq v.ledger.massEq)
  exact ⟨zle_trans (firstFive v.valid v.mass57 v.no y) z,
    fun c => zle_trans (firstSix v.valid v.mass57 v.no y c) z⟩
end
end RankCuts
#print axioms RankCuts.bigUnit
#print axioms RankCuts.longGate

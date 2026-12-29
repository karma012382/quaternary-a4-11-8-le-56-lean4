import QuaternaryA4118.RankCuts.Boundary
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


theorem lit43 {b : Nat} (s : SupportBounds.Pool B T t) (sm : Small B)
    (o : ∀ v, v ∈ T → Orth v centerV) (u : Basis T U) (k : (U.length:Int) ≤ 5)
    (n : 77 ≤ (T.length:Int)) (h : 32 ≤ units (active T)) (t : Lit T (probe i b)) :
    (T.length:Int) ≤ 40+3 + lsum T (nz (probe i b)) := by
  let Y := lfilter (clip i b) T
  obtain ⟨D,w⟩ := basis Y
  have f : ∀ x, x ∈ Y ↔ x ∈ T ∧ Orth x (probe i b) := by
    intro x; have h := restrMem (v:=x) (P:=probe i b) (T:=T) (g:=fun _ => true); rw [trueList] at h; exact h
  have m : (D.length:Int) ≤ 4 := by
    zlin zle_trans (restrictRank u w (fun _ r => ((f _).mp r).1) (fun _ r => ((f _).mp r).2) t) k
  have r := restrLen (fun _ => true) (probe i b) T
  rw [trueList] at r
  change (Y.length:Int) + _ = _ at r
  rcases zle_or_lt (Y.length:Int) (40+3) with bnd|bnd
  · zlin zadd_le_add bnd (zle_of_eq r.symm)
  obtain ⟨q,eq⟩ := oddLen s.real (clipEven i b) (clipZero i b)
  change (Y.length:Int) = 2*q+1 at eq
  have j : 45 ≤ (Y.length:Int) := by
    rw [eq] at bnd ⊢
    have z : 22 ≤ q := by
      rcases zle_or_lt q 21 with a|a
      · exact absurd (show (44:Int) ≤ 2*21+1 by
          zlin zadd_le_add (zadd_one_le_of_lt bnd) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) a)) (by decide)
      exact zadd_one_le_of_lt a
    zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) z
  have d : Fiber B T Y _ U := ⟨s,sm,o,u,k,n,
    fun _ r => ((f _).mp r).1,sepFilter _ s.sep,zle_trans (by decide) j⟩
  have c := dropLimit d t (fun _ r => ((f _).mp r).2)
  have a := cap29 s (clipEven i b) (clipZero i b) w m (fun _ r => o _ (d.sub _ r)) j
  exact absurd (show (32:Int) ≤ 29+2 by zlin zadd_le_add (zle_trans h c) a) (by decide)

theorem payLit (s : SupportBounds.Pool B T t) (sm : Small B) (hi : i < 11) (C : Code) :
    lsum T (nz (probe i (sg C i))) ≤ 4*lsum B (inside C i) := by
  let f := fun x => 2*inside C i x
  have nn : ∀ x, x ∈ B → 0 ≤ f x := fun _ _ => zmul_nonneg (by decide) (ind_nonneg _)
  have r : Tariff B B f (nz (probe i (sg C i))) T := by
    intro x y hx hy a b z
    rw [tokenAt s.valid hx,tokenAt s.valid hy]
    have e := zadd_le_add (probeRule a b (.inl rfl) hi (sg_lt C i)) (probeRule a b (.inr rfl) hi (sg_lt C i))
    have m : 0 ≤ ag x y := znn_ofNat _
    unfold f inside
    zlin zadd_le_add e (zmul_le_mul_left (by decide : (0:Int) ≤ 2)
      (zmul_nonneg (ind_nonneg (Nat.beq (coord i x) (sg C i))) (zmul_nonneg m
        (show 0 ≤ posEq i x y from ind_nonneg _))))
  have l := flow s.valid (fun _ h => h) (fun _ h => h) (original s.valid s.real) nn r (nzO (zero _))
  have p := lsum_le (L:=B) (fun x hx => zmul_le_mul_left (nn _ hx) (sm _ hx))
  have z := zle_trans l p
  unfold f at z
  rw [lsum_mul_right,lsum_mul] at z
  zlin z

theorem darkEq (hi : i < 11) (C : Code) (k : ag x y = 2)
    (w : Orth (radical x y) (probe i (sg C i))) : inside C i x = inside C i y := by
  unfold Orth radical at w
  rw [linear,k,probe_eq _ hi (sg_lt C i),probe_eq _ hi (sg_lt C i)] at w
  unfold inside
  cases p : Nat.beq (coord i x) (sg C i) <;> cases q : Nat.beq (coord i y) (sg C i) <;> rw [p,q] at w
  · exact absurd w (notTriGap 29 88 (by decide) (by decide))
  · exact absurd w (notTriGap 14 44 (by decide) (by decide))
end
end RankCuts
#print axioms RankCuts.lit43
#print axioms RankCuts.payLit
#print axioms RankCuts.darkEq

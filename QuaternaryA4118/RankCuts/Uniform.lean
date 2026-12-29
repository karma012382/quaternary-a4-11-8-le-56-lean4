import QuaternaryA4118.RankCuts.Mixed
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

theorem singleUniform (s : SupportBounds.Pool C T t) (l : Basis T U) (k : (U.length:Int) ≤ 5)
    (p : 53 ≤ (T.length:Int)) (a : t ≤ 1) (hi : i < 11) :
    ∃ b, b < 4 ∧ Uniform T (probe i b) := by
  obtain ⟨c,hc,y⟩ := singleClip s.valid s.real hi a
  have q := allSlots s.rays s.zeroIn hi
  have j : S 4 (fun b => (T.length:Int)-27+ind (Nat.beq b c)*2) >
      S 4 (fun b => lsum T (nz (probe i b))) := by
    rw [S_add,S_const,S_beq hc (fun _ => 2),show (↑(4:Nat):Int)=4 by rfl]
    apply zlt_of_add_one_le
    zlin zadd_le_add q (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) p) zzero_le_one)
  obtain ⟨b,hb,d⟩ := some_lt j
  rcases chooseUniform T (probe i b) with u|⟨h,v,hv,j,o⟩
  · exact ⟨_,hb,u⟩
  obtain ⟨D,u⟩ := basis (lfilter (clip i b) T)
  have z : ∀ x, x ∈ lfilter (clip i b) T ↔ x ∈ T ∧ Orth x (probe i b) := by
    intro x; have h := restrMem (v:=x) (P:=probe i b) (T:=T) (g:=fun _ => true); rw [trueList] at h; exact h
  have m : (D.length:Int) ≤ 4 := by
    have m := restrictRank l u (fun _ r => ((z _).mp r).1) (fun _ r => ((z _).mp r).2) h
    zlin zle_trans m k
  have r : Lit (lfilter (clip i b) T) centerV := ⟨v,(z _).mpr ⟨hv,o⟩,j⟩
  have w := restrLen (fun _ => true) (probe i b) T
  rw [trueList] at w
  change ((lfilter (clip i b) T).length:Int) + _ = _ at w
  apply False.elim; apply znot_lt_of_le _ d
  cases f : Nat.beq b c with
  | false =>
    rw [ind_false]; zlin zadd_le_add (sharpenFour s (clipEven i b) (clipZero i b) u m r) (zle_of_eq w.symm)
  | true =>
    have e := single25 s (clipEven i b) (clipZero i b) u m r (y b hb (.inr (nbeq_eq f)))
    rw [ind_true]; zlin zadd_le_add e (zle_of_eq w.symm)

theorem positiveCap (s : SupportBounds.Pool C T t) (l : Basis T U) (k : (U.length:Int) ≤ 5)
    (p : 55 ≤ (T.length:Int) ∨ (53 ≤ (T.length:Int) ∧ t ≤ 1)) :
    lsum T (nz centerV) ≤ 8 := by
  have h := trueList T
  have a : ∀ i, i < 11 → ∃ b, b < 4 ∧ Uniform (lfilter (fun _ => true) T) (probe i b) := by
    intro i hi
    rcases p with b|⟨b,q⟩
    · refine uniformStep s (sharpenFour s) (fun _ => rfl) rfl (U:=U) (by rw [h]; exact l) k ?_ hi
      rw [h]; apply zlt_of_add_one_le; zlin zadd_le_add b (by decide : (2*27+1:Int) ≤ 55+1)
    rw [h]; exact singleUniform s l k b q hi
  have m := fourPositive s.valid s.real s.perp (g:=fun _ => true) (fun _ => rfl) a
  rw [h] at m; exact m

theorem silentBound (hc : Valid C) (hm : mass C = 57) (hn : No16 C) (sub : Sub B C)
    (s : SupportBounds.Pool B T t) (u : Basis T U) (k : (U.length:Int) ≤ 5)
    (lit : Lit T centerV) (p : 55 ≤ (T.length:Int) ∨ (53 ≤ (T.length:Int) ∧ t ≤ 1)) :
    (T.length:Int) ≤ 39+3*t+8 := by
  have a := positiveCap s u k p
  obtain ⟨D,v⟩ := basis (night T)
  have q := restrictRank u v (fun _ h => (nightMem.mp h).1) (fun _ h => (nightMem.mp h).2) lit
  have h : 53 ≤ (T.length:Int) := p.elim (fun y => zle_trans (by decide) y) And.left
  have n : 45 ≤ ((night T).length:Int) := by rw [nightLen,totalDark]; zlin zadd_le_add a h
  have b := sectionBound hc hm hn sub s (g:=fun v => divisible (prodV v centerV))
    (restrEven (g:=fun _ => true) (fun _ => rfl) centerV) (divYes (zero _)) v (by zlin zle_trans q k)
    (fun _ h => (nightMem.mp h).2) n
  change ((night T).length:Int) ≤ _ at b
  rw [nightLen,totalDark] at b
  zlin zadd_le_add a b
end
end RankCuts
#print axioms RankCuts.singleUniform
#print axioms RankCuts.positiveCap
#print axioms RankCuts.silentBound

import QuaternaryA4118.Residual.Slice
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


theorem unitBill (s : SupportBounds.Pool B T t) (_ev : EvenV g) (z : g nullV = true)
    (o : ∀ v, v ∈ lfilter g T → Orth v centerV)
    (h : ∀ i b, i < 11 → b < 4 → Lit (lfilter g T) (probe i b) →
      n ≤ lsum (lfilter g T) (nz (probe i b))) :
    n*units (active (lfilter g T)) ≤ 18*(((lfilter g T).length:Int)-1) ∧
    (∀ i, i < 11 → n*S 4 (fun b => ind (active (lfilter g T) i b)) ≤ lsum (lfilter g T) (col i)) := by
  let X := lfilter g T
  have r : Rays B X := fun _ t => s.rays _ (mem_lfilter _ _ _ t).1
  have f := mem_lfilter_of _ _ _ s.zeroIn z
  have a : ∀ i, i < 11 → n*S 4 (fun b => ind (active X i b)) ≤ lsum X (col i) := by
    intro i hi
    unfold col; rw [lsum_S,← S_mul]; apply S_le; intro b hb
    cases u : active X i b with
    | false =>
      rw [ind_false,rmul_zero]; exact lsum_nonneg (fun _ _ => (nzBounds _ _).1)
    | true =>
      rw [ind_true,rmul_one]
      apply h i b hi hb
      rcases silentOr X (probe i b) with t|t
      · have l := of_decide_eq_true u
        rw [lsum_congr (g:=fun _ => 0) (fun _ v => nzO (t _ v)),lsum_zero] at l
        exact absurd l (zlt_irrefl _)
      exact t
  have b := S_le a
  rw [S_mul,← lsum_S] at b
  exact ⟨zle_trans b (cost18 r o f),a⟩

theorem price3 (h : 10*r ≤ 4*n) (b : r ≤ 3) : 12*r ≤ 4*n+4 := by
  rcases zle_or_lt (3*r) (n+1) with e|e
  · zlin zmul_le_mul_left (by decide : (0:Int) ≤ 4) e
  exact absurd (show (8:Int) ≤ 2*3 by zlin zadd_le_add h (zadd_le_add
    (zmul_le_mul_left (by decide : (0:Int) ≤ 4) (zadd_one_le_of_lt e))
    (zmul_le_mul_left (by decide : (0:Int) ≤ 2) b))) (by decide)

theorem cap27 (s : SupportBounds.Pool B T t) (ev : EvenV g) (z : g nullV = true)
    (u : Basis (lfilter g T) U) (k : (U.length:Int) ≤ 3)
    (o : ∀ v, v ∈ lfilter g T → Orth v centerV)
    (h : 17 ≤ ((lfilter g T).length:Int)) : units (active (lfilter g T)) ≤ 27 := by
  let X := lfilter g T
  have a : Rays B X := fun _ t => s.rays _ (mem_lfilter _ _ _ t).1
  have b := sepFilter g s.sep
  have f := mem_lfilter_of _ _ _ s.zeroIn z
  obtain ⟨l,v⟩ := unitBill (n:=(X.length:Int)-7) s ev z o (fun _ _ _ _ => litCost a b u k (level2 s.valid))
  rcases zle_or_lt (units (active X)) 27 with d|d
  · exact d
  have d28 := zadd_one_le_of_lt d
  have r := zle_trans (zmul_le_mul_left (zsub_nonneg (zle_trans (by decide : (7:Int) ≤ 17) h)) d28) l
  have len : (X.length:Int) = 17 := by
    rcases zle_or_lt (X.length:Int) 17 with c|c
    · exact zle_antisymm c h
    exact absurd (show (10*(17+1):Int) ≤ 28*7-18 by zlin zadd_le_add r (zmul_le_mul_left (by decide : (0:Int) ≤ 10) (zadd_one_le_of_lt c))) (by decide)
  have p : S 11 (fun i => 12*S 4 (fun b => ind (active X i b))) ≤ S 11 (fun i => lsum X (col i)+4) := by
    apply S_le; intro i hi
    have w : ((X.length:Int)-7)*S 4 (fun b => ind (active X i b)) ≤ lsum X (col i) := v _ hi
    rw [len] at w
    have y := allSlots a f hi
    rw [← lsum_S,len] at y
    obtain ⟨n,q⟩ := fourCol s.real ev hi o
    change lsum X (col i) = 4*n at q
    rw [q] at w ⊢
    apply price3 w
    rcases zle_or_lt (S 4 (fun b => ind (active X i b))) 3 with x|x
    · exact x
    change lsum X (col i)+2 ≤ 2*17 at y
    rw [q] at y
    exact absurd (show (10*4+2:Int) ≤ 2*17 by zlin zadd_le_add      (zle_trans (zmul_le_mul_left (by decide) (zadd_one_le_of_lt x)) w) y) (by decide)
  rw [S_mul,S_add,S_const,← lsum_S,show (↑(11:Nat):Int)=11 by rfl] at p
  change 12*units (active X) ≤ lsum X effort+11*4 at p
  have c := cost18 a o f
  rw [len] at c
  exact absurd (zle_trans (zmul_le_mul_left (by decide) d28)
    (zle_trans p (zadd_le_add c (zle_refl _)))) (by decide)
end
end Residual
#print axioms Residual.unitBill
#print axioms Residual.price3
#print axioms Residual.cap27

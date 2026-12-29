import QuaternaryA4118.RankCuts.Parity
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

theorem colPrice (hc : Valid C) (r : Rays C T) (s : T.Pairwise Sep) (g : Basis T U)
    (k : (U.length:Int) ≤ 4) (i : Nat) :
    ((T.length:Int)-19)*S 4 (fun b => ind (active T i b)) ≤ lsum T (col i) := by
  unfold col; rw [lsum_S,← S_mul]; apply S_le; intro b _
  unfold EdgeProfiles.active
  cases e : decide (0 < lsum T (nz (probe i b))) with
  | false =>
    rw [ind_false,rmul_zero]; exact lsum_nonneg (fun _ _ => (nzBounds _ _).1)
  | true =>
    rw [ind_true,rmul_one]
    rcases silentOr T (probe i b) with t|t
    · have l := of_decide_eq_true e
      rw [lsum_congr (g:=fun _ => 0) (fun _ h => nzO (t _ h)),lsum_zero] at l
      exact absurd l (zlt_irrefl _)
    exact litCost r s g k (level3 hc) t

theorem roundUp (h : 26*r ≤ 4*n) (a : r ≤ 3) : 28*r ≤ 4*n+4 := by
  rcases zle_or_lt (7*r) (n+1) with b|b
  · zlin zmul_le_mul_left (by decide : (0:Int) ≤ 4) b
  exact absurd (show (8:Int) ≤ 2*3 by zlin zadd_le_add (zadd_le_add h (zmul_le_mul_left (by decide : (0:Int) ≤ 4) (zadd_one_le_of_lt b))) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) a)) (by decide)

theorem cap29 (s : SupportBounds.Pool B T t) (e : EvenV g) (z : g nullV = true)
    (u : Basis (lfilter g T) U) (k : (U.length:Int) ≤ 4)
    (o : ∀ v, v ∈ lfilter g T → Orth v centerV)
    (h : 45 ≤ ((lfilter g T).length:Int)) : units (active (lfilter g T)) ≤ 29 := by
  let X := lfilter g T
  have a : Rays B X := fun _ t => s.rays _ (mem_lfilter _ _ _ t).1
  have b := sepFilter g s.sep
  have f := mem_lfilter_of _ _ _ s.zeroIn z
  have m := cost18 a o f
  change 45 ≤ (X.length:Int) at h
  change units (active X) ≤ 29
  rcases zle_or_lt (units (active X)) 29 with l|l
  · exact l
  have l30 := zadd_one_le_of_lt l
  have pc := zle_trans (pricedEffort s.valid a b u k) m
  have len : (X.length:Int) ≤ 46 := by
    have pos : 0 ≤ (X.length:Int)-19 := zsub_nonneg (zle_trans (by decide : (19:Int) ≤ 45) h)
    have q := zle_trans (zmul_le_mul_left pos l30) pc
    exact zle_of_mul_le_mul_left (by decide : (0:Int)<12) (by zlin q)
  have p : S 11 (fun i => 28*S 4 (fun b => ind (active X i b))) ≤
      S 11 (fun i => lsum X (col i)+4) := by
    apply S_le; intro i hi
    have r := colPrice s.valid a b u k i
    have rr := zle_trans (zmul_le_mul_right (S_nonneg (n:=4) (fun j _ => ind_nonneg (active X i j))) (show 26 ≤ (X.length:Int)-19 by zlin h)) r
    have y := allSlots a f hi
    rw [← lsum_S] at y
    have lim : S 4 (fun b => ind (active X i b)) ≤ 3 := by
      rcases zle_or_lt (S 4 (fun b => ind (active X i b))) 3 with q|q
      · exact q
      change lsum X (col i)+2 ≤ 2*(X.length:Int) at y
      exact absurd (show (26*4+2:Int) ≤ 2*46 by zlin zadd_le_add (zle_trans (zmul_le_mul_left (by decide) (zadd_one_le_of_lt q)) rr) (zle_trans y (zmul_le_mul_left (by decide) len))) (by decide)
    obtain ⟨n,v⟩ := fourCol s.real e hi o
    change lsum X (col i) = 4*n at v
    rw [v] at rr ⊢; exact roundUp rr lim
  rw [S_mul,S_add,S_const,← lsum_S,show (↑(11:Nat):Int)=11 by rfl] at p
  change 28*units (active X) ≤ lsum X effort+11*4 at p
  have v := zle_trans (zmul_le_mul_left (by decide : (0:Int) ≤ 28) l30) p
  rcases zle_or_lt (X.length:Int) 45 with l|l
  · exact absurd (show (28*30:Int) ≤ 18*(45-1)+11*4 by zlin zadd_le_add v (zadd_le_add m (zmul_le_mul_left (by decide : (0:Int) ≤ 18) l))) (by decide)
  have a46 := zle_antisymm len (zadd_one_le_of_lt l)
  have q := S_le (n:=11) (fun i hi => by
    have y := allSlots a f hi
    have r := colPrice s.valid a b u k i
    rw [← lsum_S,a46] at y
    rw [a46] at r
    obtain ⟨n,v⟩ := fourCol s.real e hi o
    change lsum X (col i) = 4*n at v
    change lsum X (col i)+2 ≤ 2*46 at y
    show 28*S 4 (fun j => ind (active X i j)) ≤ lsum X (col i)
    rw [v] at r y ⊢
    let d := S 4 (fun j => ind (active X i j))
    change (46-19)*d ≤ 4*n at r
    rcases zle_or_lt (7*d) n with u|u
    · zlin zmul_le_mul_left (by decide : (0:Int) ≤ 4) u
    have z : 4 ≤ d := by zlin zadd_le_add r (zmul_le_mul_left (by decide : (0:Int) ≤ 4) (zadd_one_le_of_lt u))
    exact absurd (show (27*4+2:Int) ≤ 2*46 by zlin zadd_le_add (zle_trans (zmul_le_mul_left (by decide) z) r) y) (by decide))
  rw [S_mul,← lsum_S] at q
  change 28*units (active X) ≤ lsum X effort at q
  rw [a46] at m
  exact absurd (zle_trans (zmul_le_mul_left (by decide) l30) (zle_trans q m)) (by decide)
end
end RankCuts
#print axioms RankCuts.colPrice
#print axioms RankCuts.roundUp
#print axioms RankCuts.cap29

import QuaternaryA4118.SliceBounds.Flow
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace SliceBounds
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}


variable {T X : List V} {U : List PV} {a : Nat → Nat} {y : W}

theorem cleanEdge (ha : ∀ i, i < 11 → a i < 4)
    (e : ag x y = 1) (h : ∀ i, i < 11 → Orth (radical x y) (probe i (a i))) :
    cleanWord a x = true := by
  have f : ∀ i, i < 11 → 1-ind (Nat.beq (coord i x) (a i)) = 1 := by
    intro i hi
    have t := h i hi
    unfold Orth radical at t
    rw [linear,e,probe_eq _ hi (ha _ hi),probe_eq _ hi (ha _ hi)] at t
    cases z : Nat.beq (coord i x) (a i) with
    | false => rfl
    | true =>
      rw [z] at t
      cases w : Nat.beq (coord i y) (a i) <;> rw [w] at t
      · exact absurd t (notTriGap 14 44 (by decide) (by decide))
      exact absurd t (notTriGap 29 88 (by decide) (by decide))
  apply decide_eq_true
  unfold GramSpace.outside; rw [S_congr f,S_const]; rfl

theorem tokenAt (hc : Valid A) (hx : x ∈ A) (f : W → Int) : token A f x = f x := by
  unfold token diag
  rw [lsum_congr' (g:=fun z => ind (Nat.beq (AqIV.hd x z) 0)*f z) (fun z => by rw [hd_comm]; ring)]
  exact lsum_diag hc _ hx _

def price (A : Code) (x : W) := 2+LargeCells.row A x
theorem priceNN (hc : Valid A) (hx : x ∈ A) : 0 ≤ price A x := by
  unfold price; zlin zadd_le_add (by decide : (0:Int) ≤ 2) (rowNN hc hx)

theorem priceEdge (hc : Valid A) (hx : x ∈ A) (hy : y ∈ A) (f : Far 8 x y) (k : ag x y = 1) :
    4 ≤ token A (price A) x := by
  rw [tokenAt hc hx,price]
  have t := singleNN hy (fun y h => (pair_facts hc hx h).1)
  rw [loss,diag,k,nbeq_false (Nat.ne_of_gt f.2),ind_false] at t
  unfold LargeCells.row
  zlin t

theorem centerZero (e : ag x y = 2) : Orth (radical x y) centerV := by
  unfold Orth radical
  rw [symmetric,centerDot,e]
  exact ⟨11,rfl⟩

theorem positiveTariff (hc : Valid C) (ha : ∀ i, i < 11 → a i < 4) (h : Missing T a) :
    Tariff (lfilter (cleanWord a) C) C (price (lfilter (cleanWord a) C)) (fun v => 4*nz centerV v) T := by
  let A := lfilter (cleanWord a) C
  have g : Valid A := isCode_lfilter _ hc
  intro x y hx hy f e t
  rcases values f e with k|k
  · have u : x ∈ A := mem_lfilter_of _ _ _ hx (cleanEdge ha k (fun _ hi => h _ hi _ t))
    have v : ag y x = 1 := by unfold ag at k ⊢; rw [ag_comm]; exact k
    have w : y ∈ A := mem_lfilter_of _ _ _ hy (cleanEdge ha v (fun _ hi => (revSame f e _).mp (h _ hi _ t)))
    have z := zadd_le_add (priceEdge g u w f k) (priceEdge g w u (farRev f) v)
    exact zle_trans (zadd_le_add (zmul_le_mul_left (by decide) (nzBounds _ _).2)
      (zmul_le_mul_left (by decide) (nzBounds _ _).2)) z
  have l : ∀ x, 0 ≤ token A (price A) x := fun x =>
    lsum_nonneg (fun _ hz => zmul_nonneg (priceNN g hz) (ind_nonneg _))
  dsimp only
  rw [nzO (centerZero k),nzO (orth_side (.inr rfl) (centerZero k))]
  exact zadd_le_add (l x) (l y)

theorem fewPositive (hc : Valid C) (sm : Small C) (s : Selection C T)
    (ha : ∀ i, i < 11 → a i < 4) (h : Missing T a) : 4*lsum T (nz centerV) ≤ 3*25 := by
  let A := lfilter (cleanWord a) C
  have g : Valid A := isCode_lfilter _ hc
  have sub : Sub A C := fun _ hx => (mem_lfilter _ C _ hx).1
  have m := flow hc sub (fun _ z => z) s (fun _ v => priceNN g v) (positiveTariff hc ha h)
    (by rw [nzO (zero centerV)]; rfl)
  rw [lsum_mul] at m
  apply zle_trans m
  have k : transfer A C (price A) ≤ lsum A (fun x => price A x * 2) :=
    lsum_le (fun _ hx => zmul_le_mul_left (priceNN g hx) (sm _ (sub _ hx)))
  rw [lsum_mul_right] at k; unfold price at k; rw [lsum_add,lsum_const] at k
  have l := cleanPrice g (fun _ hx => (mem_lfilter _ C _ hx).2) ha
  change _ ≤ (mass A*2+localLoss A)*2 at k
  exact zle_trans k (by zlin l)

theorem negativeFour (hc : Valid C) (sm : Small C) (s : Selection C T)
    (q : T.Pairwise Sep) (g : Basis T U) (k : (U.length:Int) ≤ 4) (m : 39 ≤ (T.length:Int)) :
    ∀ v, v ∈ T → Orth v centerV := by
  have r := (raySelection s).1
  obtain ⟨a,ha,h⟩ := omitAll r q g k (level3 hc) (zlt_of_add_one_le m)
  rcases silentOr T centerV with t|t
  · exact t
  have u := litCost r q g k (level3 hc) t
  exact False.elim (absurd (show 4*(39-19:Int) ≤ 3*25 by
    zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 4) (zadd_le_add m u)) (fewPositive hc sm s ha h)) (by decide))
end
end SliceBounds
#print axioms SliceBounds.cleanEdge
#print axioms SliceBounds.tokenAt
#print axioms SliceBounds.priceNN
#print axioms SliceBounds.priceEdge
#print axioms SliceBounds.centerZero
#print axioms SliceBounds.positiveTariff
#print axioms SliceBounds.fewPositive
#print axioms SliceBounds.negativeFour

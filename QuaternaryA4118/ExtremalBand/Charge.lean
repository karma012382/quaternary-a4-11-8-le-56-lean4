import QuaternaryA4118.ExtremalBand.Cells
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace ExtremalBand
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace
noncomputable section

variable {C A B : Code} {i j k : Nat} {x y : W} {d b p t m e r : Int}

theorem across (a : Leaf C i j) (h : inside C i x = 0) (hx : x ∈ C)
    (u : ¬ Tri (lsum (SS C i) (ag x))) : 1 ≤ deg (SS C i) x := by
  rcases zle_or_lt (deg (SS C i) x) 0 with q|q
  · apply False.elim; apply u
    apply sumTri _ _ (irr x) _ q
    intro y hy
    have f := far_pair a.hc _ hx _ (subcell _ _ _ _ hy) (fun r =>
      outSS h (by rw [r,fixed_cell _ _ _ _ hy]))
    exact ⟨iNN _ _,fun t => (pair_facts a.hc hx (subcell _ _ _ _ hy)).2.2 t
      (by unfold diag; rw [nbeq_false (Nat.ne_of_gt f.2)]; rfl)⟩
  exact zadd_one_le_of_lt q

theorem Leaf.alone (a : Leaf C i j) (hx : x ∈ SS C i) (hy : y ∈ SS C i)
    (h : Far 8 x y) (v : ag x y = 2) (q : deg (SS C i) x ≤ 1) :
    size (SS C i) j (coord j x) = 4 := by
  have hc : Valid (SS C i) := isCell a.hc i (sg C i)
  have e : irr x y = 1 := by unfold ag at v; unfold irr; rw [show ag2 x y = 2 from Int.ofNat.inj v]; rfl
  have w : loss x y = 1 := by unfold loss diag; rw [v,nbeq_false (Nat.ne_of_gt h.2)]; rfl
  have u : lsum (Drop (SS C i) y) (loss x) ≤ 2*deg (Drop (SS C i) y) x := by
    unfold deg; rw [← lsum_mul]
    exact lsum_le (fun _ hz => (sameLoss hc a.hi (fixed_cell _ _ _) hx (subDrop hz)).2)
  have t := a.row hx
  unfold LargeCells.row at t
  rw [sumDrop hc hy,w] at t
  rw [deg_drop hc hy,iSym y x,e] at q
  have p : 1 ≤ 5-size (SS C i) j (coord j x) := by
    rw [← t]; zlin lsum_nonneg (L:=Drop (SS C i) y) (fun _ hz => (pair_facts hc hx (subDrop hz)).1)
  have l : 5-size (SS C i) j (coord j x) ≤ 1 := by rw [← t]; zlin zadd_le_add u (zmul_le_mul_left (by decide : (0:Int) ≤ 2) q)
  exact zle_antisymm (by zlin p) (by zlin l)

theorem Leaf.noAlone (a : Leaf C i j) (hx : x ∈ SS C i) (hy : y ∈ SS C i)
    (h : Far 8 x y) (v : ag x y = 2) (q : deg (SS C i) x ≤ 1)
    (r : deg (SS C i) y ≤ 1) : False := by
  have u := a.alone hx hy h v q
  have w := a.alone hy hx (farRev h) (by unfold ag at v ⊢; rw [ag_comm]; exact v) r
  have n : ∀ b, size (SS C i) j b = 4 → b ≠ sg C j := by
    intro b t e; rw [e,show size (SS C i) j (sg C j) = 2 from a.low] at t
    exact absurd t (by decide)
  have eq : coord j x = coord j y := by
    cases o : Nat.beq (coord j x) (coord j y) with
    | true => exact nbeq_eq o
    | false =>
      have z := twoTerms (f:=fun b => (1-ind (Nat.beq b (sg C j)))*(Y C i j b-3))
        (c_lt x) (c_lt y) (nbeq_ne o) (fun b hb => by
          cases bq : Nat.beq b (sg C j) with
          | true => rw [ind_true]; exact zle_of_eq (by ring)
          | false => rw [ind_false]; zlin (Y_bounds a.hc a.hm a.hn a.hi a.hj a.ne a.cj hb (nbeq_ne bq)).1)
      rw [← dl_split j a.ci,dl,a.low,nbeq_false (n _ u),nbeq_false (n _ w)] at z
      unfold Y at z
      rw [u,w] at z
      exact absurd z (by decide)
  have m := isC_other a.hm (fun b hb => a.hn j b a.hj hb) a.cj (c_lt x) (n _ u)
  have f := (fifteen a.hc a.hj m).2
  have g := isCell a.hc j (coord j x)
  have xp : x ∈ cell C j (coord j x) := mem_lfilter_of _ _ _ (subcell _ _ _ _ hx) (nbeq_refl _)
  have yp : y ∈ cell C j (coord j x) := mem_lfilter_of _ _ _ (subcell _ _ _ _ hy) (by rw [eq,nbeq_refl])
  have z := lsum_zero_each (fun s hs => lsum_nonneg (fun _ ht => (pair_facts g hs ht).1)) f _ xp
  have z' := lsum_zero_each (fun _ ht => (pair_facts g xp ht).1) z _ yp
  unfold loss diag at z'; rw [v,nbeq_false (Nat.ne_of_gt h.2)] at z'
  exact absurd z' (by decide)

theorem Leaf.positive {z : W} (a : Leaf C i j) (hx : x ∈ C)
    (h : inside C i x = 0) (u : ¬ Tri (lsum (SS C i) (ag x)))
    (hy : y ∈ SS C i) (hz : z ∈ SS C i) (v : Far 8 y z)
    (e : irr x y = 1) (r : irr x z = 1) (w : ag x y + ag x z = 3)
    (q : deg (SS C i) x ≤ 2) : False := by
  have hc : Valid (SS C i) := isCell a.hc i (sg C i)
  have zv : z ∈ Drop (SS C i) y := mem_lfilter_of _ _ _ hz (by rw [nbeq_false (Nat.ne_of_gt v.2)]; rfl)
  rw [deg_drop hc hy,deg_drop (isDrop hc y) zv,iSym y x,iSym z x,e,r] at q
  apply u
  rw [sumDrop hc hy,sumDrop (isDrop hc y) zv,← zadd_assoc,w]
  apply tadd (show Tri 3 from ⟨1,rfl⟩)
  apply sumTri _ _ (irr x) _ (show deg (Drop (Drop (SS C i) y) z) x ≤ 0 by zlin q)
  intro t ht
  have ht' := subDrop (subDrop ht)
  have f := far_pair a.hc _ hx _ (subcell _ _ _ _ ht') (fun r =>
      outSS h (by rw [r,fixed_cell _ _ _ _ ht']))
  exact ⟨iNN _ _,fun l => (pair_facts a.hc hx (subcell _ _ _ _ ht')).2.2 l
      (by unfold diag; rw [nbeq_false (Nat.ne_of_gt f.2)]; rfl)⟩

structure Demand (C : Code) (f g h : W → Int) : Prop where
  bit : ∀ x, f x = 0 ∨ f x = 1
  fee : ∀ x, 0 ≤ h x
  sum : lsum C g = 21
  room : lsum C h = 2
  lower : ∀ x, x ∈ C → f x = 1 → 1 ≤ hits f C x ∧ hits f C x ≤ 2+h x ∧ g x = 0
  upper : ∀ x, x ∈ C → f x = 0 → g x ≤ 1 ∧ g x ≤ hits f C x
  wedge : ∀ x y z, x ∈ C → y ∈ C → z ∈ C → f x = 0 → f y = 1 → f z = 1 →
    Far 8 x y → Far 8 y z → Far 8 z x → irr x y = 1 → irr y z = 1 → irr z x = 1 →
    Minus x y z → hits f C x ≤ 2 → hits f C y ≤ 1 → hits f C z ≤ 1 → g x ≤ 0

theorem Leaf.buildFull (a : Leaf C i j) : ∃ g, Demand C (inside C i) g (fun x => inside C i x*inside C j x) := by
  obtain ⟨u,hu,n,z⟩ := a.high
  refine ⟨needed C i j u,in01 C i,
    fun _ => zmul_nonneg (ind_nonneg _) (ind_nonneg _),a.demand hu n z,?_,?_,?_,?_⟩
  · have t := a.low; unfold X Y SS at t; rw [size2] at t; exact t
  · intro x hx k
    obtain ⟨b,c⟩ := a.cap (inSS hx k)
    rw [hitsSS,k,zone_mul]
    exact ⟨b,c,by unfold needed; rw [k]; ring⟩
  · intro x hx h
    rw [hitsSS]
    rcases a.need n z x with r|⟨r,_,s⟩
    · rw [r]; exact ⟨zzero_le_one,dn _ _⟩
    rw [r]; exact ⟨zle_refl _,across a h hx s⟩
  intro x y z' hx hy hz k l m xy yz zx p q r s d e t
  rcases a.need n z x with c|⟨_,_,v⟩
  · exact zle_of_eq c
  rw [hitsSS] at d e t
  have h1 := inSS hy l
  have h2 := inSS hz m
  rcases values yz q with b|b
  case inr => exact False.elim (a.noAlone h1 h2 yz b e t)
  refine False.elim (a.positive hx k v h1 h2 yz p ((iSym _ _).trans r) ?_ d)
  unfold Minus at s
  rw [show ag x z' = ag z' x from congrArg Int.ofNat (ag_comm _ _)]
  rcases values xy p with c|c <;> rcases values zx r with w|w <;> rw [b,c,w] at s <;> rw [c,w]
  all_goals first | rfl | exact absurd s (by decide)

theorem Leaf.build (a : Leaf C i j) : ∃ g h, Demand C (inside C i) g h := by
  obtain ⟨g,k⟩ := a.buildFull
  exact ⟨_,_,k⟩

end
end ExtremalBand
#print axioms ExtremalBand.across
#print axioms ExtremalBand.Leaf.alone
#print axioms ExtremalBand.Leaf.noAlone
#print axioms ExtremalBand.Leaf.positive
#print axioms ExtremalBand.Leaf.buildFull
#print axioms ExtremalBand.Leaf.build

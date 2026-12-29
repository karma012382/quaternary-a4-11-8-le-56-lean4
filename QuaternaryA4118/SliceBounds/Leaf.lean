import QuaternaryA4118.SliceBounds.Twig
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace SliceBounds
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}


variable {y : W}
theorem localAcross (a : Twig C i j) (h : inside C i x = 0) (hx : x ∈ C)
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

theorem Twig.alone (a : Twig C i j) (hx : x ∈ SS C i) (hy : y ∈ SS C i)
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

theorem Twig.noAlone (a : Twig C i j) (hx : x ∈ SS C i) (hy : y ∈ SS C i)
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

theorem Twig.positive {z : W} (a : Twig C i j) (hx : x ∈ C)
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

theorem Twig.buildFull (a : Twig C i j) : ∃ g, Demand C (inside C i) g (fun x => inside C i x*inside C j x) := by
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
    rw [r]; exact ⟨zle_refl _,localAcross a h hx s⟩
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

theorem insideTwo (a : Twig C i j) (hx : x ∈ C) (u : inside C i x = 1) :
    1+inside C j x ≤ hits (inside C i) C x := by
  rw [hitsSS]
  have h := inSS hx u
  rcases in01 C j x with v|v
  · rw [v]; exact (a.cap h).1
  have q := lsum_le (L:=SS C i) (fun y hy => (sameLoss (isCell a.hc _ _) a.hi
    (fixed_cell C i (sg C i)) h (y:=y) hy).2)
  rw [lsum_mul] at q
  change LargeCells.row (SS C i) x ≤ 2*deg (SS C i) x at q
  rw [a.row h] at q
  unfold inside at v
  cases e : Nat.beq (coord j x) (sg C j) with
  | false => rw [e] at v; exact absurd v (by decide)
  | true =>
    rw [nbeq_eq e,show size (SS C i) j (sg C j) = 2 from a.low] at q
    rw [show inside C j x = 1 from v]
    rcases zle_or_lt (deg (SS C i) x) 1 with z|z
    · exact absurd (zle_trans q (zmul_le_mul_left (by decide) z)) (by decide)
    exact zadd_one_le_of_lt z

theorem leafBill (a : Twig C i j) : 11 ≤ exc C := by
  obtain ⟨g,h⟩ := a.buildFull
  have r := lsum_le (L:=C) (f:=fun x => g x+inside C i x+inside C i x*inside C j x)
    (g:=hits (inside C i) C) (by
      intro x hx
      rcases h.bit x with v|v
      · rw [v]; zlin (h.upper x hx v).2
      rw [(h.lower _ hx v).2.2,v]; zlin insideTwo a hx v)
  have m : lsum C (inside C i) = 12 := (size_occ C i (sg C i)).symm.trans (isC_sg a.ci)
  rw [lsum_add,lsum_add,h.sum,h.room,m] at r
  have e : lsum C (hits (inside C i) C) = lsum C (fun x => inside C i x*deg C x) := by
    unfold hits; rw [lsum_swap]
    apply lsum_congr'; intro x
    unfold deg; rw [← lsum_mul]; exact lsum_congr' (fun _ => by rw [iSym])
  rw [e] at r
  have s := lsum_le (L:=C) (f:=fun x => inside C i x*deg C x)
    (g:=fun x => 2*inside C i x+excess (deg C x)) (by
      intro x _
      rcases h.bit x with z|z <;> rw [z] <;> unfold excess <;> split <;> rename_i t
      all_goals first | exact zle_of_eq (by ring) | zlin t | zlin zle_of_lt (zlt_of_not_le t))
  rw [lsum_add,lsum_mul,m] at s
  unfold exc
  zlin zle_trans r s
end
end SliceBounds
#print axioms SliceBounds.localAcross
#print axioms SliceBounds.Twig.alone
#print axioms SliceBounds.Twig.noAlone
#print axioms SliceBounds.Twig.positive
#print axioms SliceBounds.Twig.buildFull
#print axioms SliceBounds.insideTwo
#print axioms SliceBounds.leafBill

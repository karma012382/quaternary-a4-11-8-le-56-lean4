import QuaternaryA4118.Residual.Capacity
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


variable {a c h : Nat} {Q : V}

structure FiveSlice (X : List V) (g : TestV) (B : Code) (T Y : List V) (t : Int) (U : List PV) : Prop where
  pool : SupportBounds.Pool B X t
  ev : EvenV g
  eq : T = lfilter g X
  rays : Rays B T
  dist : T.Pairwise Sep
  sm : Small B
  neg : ∀ v, v ∈ T → Orth v centerV
  bas : Basis T U
  dim : (U.length:Int) ≤ 5
  long : 77 ≤ (T.length:Int)
  sub : ∀ v, v ∈ Y → v ∈ T
  sep : Y.Pairwise Sep
  wide : 40 ≤ (Y.length:Int)

theorem stiff5 (s : FiveSlice X g B T Y t U) (z : ∀ v, v ∈ Y → Orth v P) (r : ∀ v, v ∈ Y → Orth v Q)
    (hv : v ∈ T) (d : Orth v P) (l : ¬ Orth v Q) : ∀ w, w ∈ T → Orth w P := by
  rcases silentOr T P with a|a
  · exact a
  obtain ⟨D,b⟩ := basis Y
  have e := twoRanks s.bas b s.sub (fun _ h => ⟨z _ h,r _ h⟩) ⟨a,v,hv,d,l⟩
  have m := level3 s.pool.valid (fun _ h => s.rays _ (s.sub _ h)) s.sep b (by
    zlin zle_trans e s.dim)
  exact absurd (zle_trans s.wide m) (by decide)

theorem side5 (s : FiveSlice X g B T Y t U) (hv : v ∈ T) (p : ¬ Orth v Q)
    (z : ∀ v, v ∈ Y → Orth v Q) (r : Same v (radical x y)) (k : ag x y = 2)
    (hi : i < 11) (ha : a < 11)
    (d : dropBit T Y i (coord i x) = true) (w : dropBit T Y a (coord a x) = true) :
    i = a := by
  obtain ⟨l,o⟩ := fell hi (c_lt x) d
  obtain ⟨u,b⟩ := fell ha (c_lt x) w
  have ne : ∀ j, j < 11 → dropBit T Y j (coord j x) = true →
      coord j y ≠ coord j x := by
    intro j hj q e
    obtain ⟨⟨g,hg,t⟩,m⟩ := fell hj (c_lt x) q
    apply t
    apply stiff5 s m z hv _ p _ hg
    apply (r _).mpr
    unfold Orth radical
    rw [linear,k,probe_eq _ hj (c_lt x),probe_eq _ hj (c_lt x),e,nbeq_refl]
    exact ⟨44,rfl⟩
  have f : Orth v (diff (probe i (coord i x)) (probe a (coord a x))) := by
    apply (r _).mpr
    apply symO
    unfold Orth radical
    rw [diff_eq,symmetric (probe i _),symmetric (probe a _),linear,linear,k,
      probe_eq _ hi (c_lt x),probe_eq _ hi (c_lt x),probe_eq _ ha (c_lt x),probe_eq _ ha (c_lt x),
      nbeq_refl,nbeq_refl,nbeq_false (ne i hi d),nbeq_false (ne a ha w)]
    exact ⟨0,rfl⟩
  have y := stiff5 s (fun _ h => symO (difO (symO (o _ h)) (symO (b _ h)))) z hv f p
  cases h : Nat.beq i a with
  | true => exact nbeq_eq h
  | false =>
    have c : lsum T (nz (probe i (coord i x))) ≤ 20 := by
      rw [s.eq] at y ⊢
      exact filteredTwin s.ev s.pool s.sm (s.eq ▸ s.neg) hi (c_lt x) ha (c_lt x) (nbeq_ne h) y
    have q := litCost s.rays s.dist s.bas s.dim (level4 s.pool.valid) l
    exact absurd (show (77:Int) ≤ 20+55 by
      zlin zadd_le_add (zle_trans q c) (show 77 ≤ (T.length:Int) from s.long)) (by decide)
theorem sideOne5 (s : FiveSlice X g B T Y t U) (hv : v ∈ T) (p : ¬ Orth v Q)
    (z : ∀ v, v ∈ Y → Orth v Q) (r : Same v (radical x y)) (k : ag x y = 2) :
    wage (dropBit T Y) x ≤ 1 := by
  rcases zle_or_lt (wage (dropBit T Y) x) 0 with a|a
  · exact zle_trans a zzero_le_one
  unfold wage at *
  rw [← show S 11 (fun _ => 0) = 0 from S_eq_zero (fun _ _ => rfl)] at a
  obtain ⟨i,hi,b⟩ := some_lt a
  have w : dropBit T Y i (coord i x) = true := by
    cases h : dropBit T Y i (coord i x)
    · rw [h,ind_false] at b; exact absurd b (zlt_irrefl _)
    rfl
  rw [S_single hi _ (by
    intro j hj ne
    cases h : dropBit T Y j (coord j x)
    · rfl
    exact absurd (side5 s hv p z r k hj hi h w) ne)]
  exact ind_le_one _

theorem dropTwo5 (s : FiveSlice X g B T Y t U) (l : Lit T Q) (z : ∀ v, v ∈ Y → Orth v Q) :
    units (active T) ≤ units (active Y)+2 := by
  obtain ⟨v,hv,p⟩ := l
  rcases s.rays _ hv with a|⟨x,y,_,_,f,e,r⟩
  · exact absurd (a _) p
  have k := negAg f e ((r _).mp (s.neg _ hv))
  have q := sideOne5 s hv p z r k
  have u := sideOne5 s hv p z (x:=y) (y:=x)
    (fun w => Iff.trans (r _) (revSame f e w)) (by unfold ag; rw [ag_comm]; exact k)
  have a : units (active T)-units (active Y) ≤ wage (dropBit T Y) x+wage (dropBit T Y) y := by
    unfold units wage
    rw [← S_sub,← S_add]; apply S_le; intro i hi
    rw [← S_sub,← S_beq' (c_lt (i:=i) x) (fun b => ind (dropBit T Y i b)),
      ← S_beq' (c_lt (i:=i) y) (fun b => ind (dropBit T Y i b)),← S_add]
    apply S_le; intro b hb
    cases w : dropBit T Y i b with
    | false =>
      unfold dropBit at w
      cases a : active T i b <;> cases b' : active Y i b <;> rw [a,b'] at w <;>
        first | exact absurd w (by decide) | rw [ind_false,rmul_zero,rmul_zero]; decide
    | true =>
      obtain ⟨⟨d,hd,m⟩,o⟩ := fell hi hb w
      have h : ¬ Orth v (probe i b) := fun a => m (stiff5 s o z hv a p _ hd)
      have c := probeRule f e (.inl rfl) hi hb
      rw [nzN (fun a => h ((r _).mpr a)),k] at c
      have l : 1 ≤ ind (Nat.beq (coord i x) b)*1+ind (Nat.beq (coord i y) b)*1 := by
        zlin zadd_le_add c (zmul_le_mul_left (by decide : (0:Int) ≤ 2)
          (zmul_nonneg (ind_nonneg (Nat.beq (coord i x) b)) (show 0 ≤ posEq i x y from ind_nonneg _)))
      rw [ind_true]
      zlin zadd_le_add l (zadd_le_add (ind_le_one (active T i b)) (ind_nonneg (active Y i b)))
  zlin zle_trans a (zadd_le_add q u)
end
end Residual
#print axioms Residual.stiff5
#print axioms Residual.side5
#print axioms Residual.sideOne5
#print axioms Residual.dropTwo5

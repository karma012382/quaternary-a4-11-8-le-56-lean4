import QuaternaryA4118.RankCuts.Fiber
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

variable {Q : V}

theorem sideLimit (s : Fiber B T Y t U) (hv : v ∈ T) (p : ¬ Orth v Q)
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
    exact absurd (singleSide s hv p z r k hj hi h w) ne)]
  exact ind_le_one _

theorem dropLimit (s : Fiber B T Y t U) (l : Lit T Q) (z : ∀ v, v ∈ Y → Orth v Q) :
    units (active T) ≤ units (active Y)+2 := by
  obtain ⟨v,hv,p⟩ := l
  rcases s.pool.rays _ hv with a|⟨x,y,_,_,f,e,r⟩
  · exact absurd (a _) p
  have k := negAg f e ((r _).mp (s.neg _ hv))
  have q := sideLimit s hv p z r k
  have u := sideLimit s hv p z (x:=y) (y:=x)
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
      have h : ¬ Orth v (probe i b) := fun a => m (rigidity s o z hv a p _ hd)
      have c := probeRule f e (.inl rfl) hi hb
      rw [nzN (fun a => h ((r _).mpr a)),k] at c
      have l : 1 ≤ ind (Nat.beq (coord i x) b)*1+ind (Nat.beq (coord i y) b)*1 := by
        zlin zadd_le_add c (zmul_le_mul_left (by decide : (0:Int) ≤ 2)
          (zmul_nonneg (ind_nonneg (Nat.beq (coord i x) b)) (show 0 ≤ posEq i x y from ind_nonneg _)))
      rw [ind_true]
      zlin zadd_le_add l (zadd_le_add (ind_le_one (active T i b)) (ind_nonneg (active Y i b)))
  zlin zle_trans a (zadd_le_add q u)
end
end RankCuts
#print axioms RankCuts.sideLimit
#print axioms RankCuts.dropLimit

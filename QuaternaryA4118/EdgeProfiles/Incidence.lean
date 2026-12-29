import QuaternaryA4118.EdgeProfiles.Active
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace EdgeProfiles
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}

variable {x y : W} {f : Mask} {v : V} {T : List V}
theorem probeRule (far : Far 8 x y) (e : irr x y = 1) (h : side (radical x y) v)
    (hi : i < 11) (hb : b < 4) :
    nz (probe i b) v ≤ ind (Nat.beq (coord i x) b)*(1-ag x y*posEq i x y)+
        ind (Nat.beq (coord i y) b)*1 := by
  have eq : prodV (radical x y) (probe i b) =
      44*ind (Nat.beq (coord i x) b)+ag x y*(44*ind (Nat.beq (coord i y) b)) := by
    unfold radical; rw [linear,probe_eq _ hi hb,probe_eq _ hi hb]
  have u := (nzBounds (probe i b) v).2
  unfold posEq
  cases l : Nat.beq (coord i x) b <;> cases r : Nat.beq (coord i y) b <;> rw [l,r] at eq
  · have o : Orth (radical x y) (probe i b) := ⟨0,by rw [eq,ind_false]; ring⟩
    rw [nzO (orth_side h o),ind_false]; exact zle_of_eq (by ring)
  · rw [ind_false,ind_true]; zlin u
  · have ne : coord i x ≠ coord i y := fun z => nbeq_ne r (z.symm.trans (nbeq_eq l))
    rw [nbeq_false ne]; exact u
  rw [show coord i x = coord i y from (nbeq_eq l).trans (nbeq_eq r).symm,nbeq_refl]
  rcases values far e with z|z
  · rw [z]; exact u
  rw [z] at eq ⊢
  have o : Orth (radical x y) (probe i b) := ⟨44,eq⟩
  rw [nzO (orth_side h o)]; decide

theorem edgeCost (far : Far 8 x y) (e : irr x y = 1) (h : side (radical x y) v) :
    effort v ≤ 22-ag x y*ag x y := by
  have l : ∀ i, i < 11 → S 4 (fun b => nz (probe i b) v) ≤ 2-ag x y*posEq i x y := by
    intro i hi
    have p := S_le (n:=4) (fun b hb => probeRule far e h hi hb)
    rw [S_add,S_beq' (c_lt x) (fun _ => 1-ag x y*posEq i x y),S_beq' (c_lt y) (fun _ => 1)] at p
    zlin p
  have b := S_le l
  rw [S_sub,S_const,S_mul,show S 11 (fun i => posEq i x y) = ag x y from agS x y] at b
  exact b

theorem seen (far : Far 8 x y) (e : irr x y = 1) (m : hitsAll T f) (r : radical x y ∈ T)
    (hi : i < 11) : 1-(ag x y-1)*posEq i x y ≤ ind (f i (coord i x)) ∧
      1-(ag x y-1)*posEq i x y ≤ ind (f i (coord i y)) := by
  have a : ∀ b, b < 4 → f i b = false →
      Tri (44*ind (Nat.beq (coord i x) b)+ag x y*(44*ind (Nat.beq (coord i y) b))) := by
    intro b hb z; have u := m _ r _ _ hi hb z
    unfold Orth radical at u; rw [linear,probe_eq _ hi hb,probe_eq _ hi hb] at u; exact u
  unfold posEq
  cases l : Nat.beq (coord i x) (coord i y) with
  | false =>
    have u : f i (coord i x) = true := by
      cases z : f i (coord i x) with
      | true => rfl
      | false =>
        have b := a _ (c_lt x) z; rw [nbeq_refl,nbeq_false (nbeq_ne l).symm,ind_false,ind_true] at b
        rw [show 44*1+ag x y*(44*0) = 44 by ring] at b
        exact absurd b (notTriGap 14 44 (by decide) (by decide))
    have v : f i (coord i y) = true := by
      cases z : f i (coord i y) with
      | true => rfl
      | false =>
        have b := a _ (c_lt y) z; rw [nbeq_refl,l] at b
        rcases values far e with w|w <;> rw [w] at b
        · exact absurd b (notTriGap 14 44 (by decide) (by decide))
        exact absurd b (notTriGap 29 88 (by decide) (by decide))
    rw [u,v,ind_false,ind_true]; constructor <;> exact zle_of_eq (by ring)
  | true =>
    rw [nbeq_eq l]
    rcases values far e with w|w <;> rw [w]
    · cases z : f i (coord i y) with
      | true => decide
      | false =>
        have b := a _ (c_lt y) z; rw [nbeq_refl,l,w] at b
        exact absurd b (notTriGap 29 88 (by decide) (by decide))
    exact ⟨ind_nonneg _,ind_nonneg _⟩

def fee (x y : W) := effort (radical x y)+effort (invV (radical x y))

theorem feeBound (far : Far 8 x y) (e : irr x y = 1) (m : hitsAll T f) (r : radical x y ∈ T) :
    fee x y + 18 ≤ 3*(wage f x+wage f y) ∧ 2*fee x y ≤ 3*(wage f x+wage f y)+18 := by
  have l := S_le (n:=11) (fun _ hi => (seen far e m r hi).1)
  have u := S_le (n:=11) (fun _ hi => (seen far e m r hi).2)
  rw [S_sub,S_const,S_mul,show S 11 (fun i => posEq i x y) = ag x y from agS x y] at l u
  have d : fee x y ≤ (22-ag x y*ag x y)+(22-ag x y*ag x y) :=
    zadd_le_add (edgeCost far e (.inl rfl)) (edgeCost far e (.inr rfl))
  change 11-(ag x y-1)*ag x y ≤ wage f x at l
  change 11-(ag x y-1)*ag x y ≤ wage f y at u
  have k := zmul_le_mul_left (by decide : (0:Int) ≤ 3) (zadd_le_add l u)
  rcases values far e with b|b <;> rw [b] at k d
  · exact ⟨by zlin zadd_le_add (zadd_le_add k d) (by decide : (0:Int) ≤ 6),
      by zlin zadd_le_add k (zmul_le_mul_left (by decide : (0:Int) ≤ 2) d)⟩
  exact ⟨by zlin zadd_le_add k d,by zlin zadd_le_add k (zmul_le_mul_left (by decide : (0:Int) ≤ 2) d)⟩
end
end EdgeProfiles
#print axioms EdgeProfiles.probeRule
#print axioms EdgeProfiles.edgeCost
#print axioms EdgeProfiles.seen
#print axioms EdgeProfiles.feeBound

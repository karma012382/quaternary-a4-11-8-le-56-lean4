import QuaternaryA4118.Peeling.Profile
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Peeling
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells
noncomputable section

instance n71 (ρ : List Int) : Reify ρ (71 : Int) (.num 71) ρ := reifyNum ρ 71

 
theorem missing_weight {C : Code} {D : List PV} {R T : List V}
    (h : Pack C D R) (s : Signed R T) (len : (D.length:Int)+(R.length:Int) ≤ 45+1)
    {i b : Nat} (hi : i < 11) (hb : b < 4) (absent : ∀ x, x ∈ C → coord i x ≠ b) :
    2*(D.length:Int)+(R.length:Int) ≤ 71 := by
  let v := probe i b
  have vo : ∀ x, x ∈ C → Orth v (liftW x) := by
    intro x hx
    apply symO; unfold Orth v
    rw [probe_eq x hi hb,nbeq_false (absent x hx),ind_false]
    exact ⟨0,rfl⟩
  let L : List PV := (v,v)::D
  have l : Ladder prodV L := by
    refine ⟨?_,?_,h.diag⟩
    · change ¬Tri (prodV (probe i b) (probe i b))
      rw [probe_norm hi hb]; exact notTriGap 124 374 (by decide) (by decide)
    · intro p hp
      obtain ⟨x,hx,e⟩ := h.fromC p hp
      rw [e]; exact vo x hx
  rcases zle_or_lt (R.length:Int) 5 with a|a
  · have r : (D.length:Int)+1 ≤ 34 := ladder_bound L l
    zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) r) a
  rcases zle_or_lt (R.length:Int) 14 with m|m
  · have g : pow3 2 < 2*(R.length:Int)-1 := by
      change (9:Int) < _
      apply zlt_of_add_one_le
      zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt a)) zzero_le_one
    have r : (D.length:Int)+2*(2+1) ≤ 34 := s.rank h 2 g
    zlin zadd_le_add (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) r) m) zzero_le_one
  have iso : ∀ u, u ∈ T → ∀ w, w ∈ T → Orth u w := by
    intro u hu w hw
    obtain ⟨x,hx,t⟩ := s.src u hu
    obtain ⟨y,hy,r⟩ := s.src w hw
    exact orth_side t (symO (orth_side r (h.isot y hy x hx)))
  have orth : ∀ u, u ∈ T → ∀ p, p ∈ L → Orth u p.1 ∧ Orth u p.2 := by
    intro u hu p hp
    obtain ⟨x,hx,t⟩ := s.src u hu
    unfold L at hp
    cases hp with
    | head =>
      have z := orth_side t (symO (cross_rad (h.desc x hx) vo))
      exact ⟨z,z⟩
    | tail _ hp => exact ⟨orth_side t (h.ortho x hx p hp).1,orth_side t (h.ortho x hx p hp).2⟩
  have gt : pow3 3 < (T.length:Int) := by
    rw [s.n]; change (27:Int) < _
    apply zlt_of_add_one_le
    zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt m)) zzero_le_one
  have r : (D.length:Int)+1+2*(3+1) ≤ 34 :=
    grow 3 T s.sep iso L l (fun u hu w hw p hp =>
      ⟨difO (orth u hu p hp).1 (orth w hw p hp).1,difO (orth u hu p hp).2 (orth w hw p hp).2⟩) gt
  zlin zadd_le_add r len

def omitCell (C : Code) (i b : Nat) := lfilter (fun x => !(Nat.beq (coord i x) b)) C

theorem outside12 {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57)
    {i b : Nat} (hi : i < 11) (hb : b < 4) (small : size C i b = 12) :
    40 ≤ count (omitCell C i b) := by
  let L := omitCell C i b
  have l : IsCode 4 11 8 L := isCode_lfilter _ hc
  have m : mass L = 45 := by
    unfold L omitCell mass
    rw [lfilter_length,lsum_congr' (fun x => ind_not (Nat.beq (coord i x) b)),
      lsum_sub,lsum_one,← lfilter_length (fun x => Nat.beq (coord i x) b)]
    change mass C-size C i b = 45
    rw [hm,small]; rfl
  obtain ⟨A,q,r,t⟩ := peel 2 L.length l (zle_refl _)
  obtain ⟨ha,sub,u,nq,nr,e,f,_⟩ := t.stats l
  obtain ⟨D,R,T,p,s,len,_⟩ := matching A.length ha (zle_refl _) u
  have z : mass A = 45-q := by rw [m] at e; lin_eq e.symm
  have sz : (D.length:Int)+(R.length:Int) ≤ 45+1 := by
    rw [z] at len
    zlin zadd_le_add (zle_of_eq len.symm) nq
  have a : ∀ x, x ∈ A → coord i x ≠ b := by
    intro x hx h
    have v := (mem_lfilter (fun y => !(Nat.beq (coord i y) b)) C x (sub x hx)).2
    rw [h,nbeq_refl] at v; exact absurd v (by decide)
  have k := missing_weight p s sz hi hb a
  have v := p.weight; rw [z] at v
  change 40 ≤ count L
  rw [f]
  zlin zadd_le_add (zadd_le_add v (zmul_le_mul_left (by decide : (0:Int) ≤ 2) k))
    (zmul_le_mul_left (by decide : (0:Int) ≤ 2) nr)

end
end Peeling
#print axioms Peeling.missing_weight
#print axioms Peeling.outside12

import QuaternaryA4118.SupportBounds.Real
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace SupportBounds
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles SliceBounds
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}

variable {T X Y : List V} {D U : List PV} {P v : V} {y a : W} {B : Code}

variable {g : TestV}
def Uniform (X : List V) (P : V) :=
  (∀ v, v ∈ X → ¬ Orth v centerV → Orth v P) ∨
  (∀ v, v ∈ X → ¬ Orth v centerV → ¬ Orth v P)

theorem colorCost (r : Prize g T A C) (hi : i < 11) (hb : b < 4)
    (u : Uniform (lfilter g T) (probe i b)) :
    size A i b = 0 ∨ mass A ≤ 2*size A i b := by
  have n : ∀ x y, ag x y = 1 → ¬ Orth (radical x y) centerV := by
    intro x y e; unfold Orth radical; rw [symmetric,centerDot,e]; exact notTriGap 7 22 (by decide) (by decide)
  rw [size_occ]; unfold occB
  rcases u with s|s
  · left
    have h := r.2.2.2 (fun x => 0-ind (Nat.beq (coord i x) b)) (by
      intro x y t e k
      have l := s _ (mem_lfilter_of _ _ _ t k) (n _ _ e)
      unfold Orth radical at l
      rw [linear,e,probe_eq _ hi hb,probe_eq _ hi hb] at l
      cases q : Nat.beq (coord i x) b <;> cases w : Nat.beq (coord i y) b <;> rw [q,w] at l
      · decide
      · exact absurd l (notTriGap 14 44 (by decide) (by decide))
      · exact absurd l (notTriGap 14 44 (by decide) (by decide))
      exact absurd l (notTriGap 29 88 (by decide) (by decide)))
    rw [lsum_sub,lsum_zero] at h
    exact zle_antisymm (by zlin h) (lsum_nonneg (fun _ _ => ind_nonneg _))
  right
  have h := r.2.2.2 (fun x => 2*ind (Nat.beq (coord i x) b)-1) (by
    intro x y t e k
    have l := s _ (mem_lfilter_of _ _ _ t k) (n _ _ e)
    unfold Orth radical at l
    rw [linear,e,probe_eq _ hi hb,probe_eq _ hi hb] at l
    cases q : Nat.beq (coord i x) b <;> cases w : Nat.beq (coord i y) b <;> rw [q,w] at l
    · exact False.elim (l ⟨0,rfl⟩)
    all_goals decide)
  rw [lsum_sub,lsum_one,lsum_mul] at h
  unfold mass; zlin h

theorem evenWin (g : TestV) (e : EvenV g) (s : Realized C T t) :
    ∃ n : Int, lsum T (win g) = 2*n := by
  induction s with
  | nil => exact ⟨0,by rw [lsum_cons,win,nzO (zero _),lsum_nil]; ring⟩
  | skip _ _ _ ih => exact ih
  | pair f j _ _ _ _ _ _ ih =>
    obtain ⟨n,h⟩ := ih; rw [winBoth,h]
    rcases wonPair e f j with a|⟨a,_⟩
    · exact ⟨n,by rw [a]; ring⟩
    exact ⟨n+1,by rw [a]; ring⟩
  | tri f j k a b c _ _ _ _ _ _ _ ih =>
    obtain ⟨n,h⟩ := ih; rw [winBoth,winBoth,winBoth,h]
    rcases wonPair e f a with l|⟨l,_⟩ <;> rcases wonPair e j b with m|⟨m,_⟩ <;>
      rcases wonPair e k c with r|⟨r,_⟩ <;> rw [l,m,r]
    all_goals first | exact ⟨n,by ring⟩ | exact ⟨n+1,by ring⟩ | exact ⟨n+2,by ring⟩ | exact ⟨n+3,by ring⟩

theorem fivePositive (hc : Valid C) (s : Realized C T t) (o : ∀ v, v ∈ T → Perp v C)
    (eg : EvenV g) (k : ∀ i, i < 11 → ∃ b, b < 4 ∧ Uniform (lfilter g T) (probe i b)) :
    lsum (lfilter g T) (nz centerV) ≤ 10 := by
  obtain ⟨A,r⟩ := collectPrize hc s o eg
  have a := S_le (n:=11) (f:=fun _ => mass A*mass A) (g:=fun i => 3*collision A i) (by
    intro i hi
    obtain ⟨b,hb,h⟩ := k i hi
    exact third A i hb (colorCost r hi hb h))
  rw [S_const,S_mul,show (↑(11:Nat):Int)=11 by rfl] at a
  have b := smoothBound r.2.1
  rw [enSum] at b
  rw [filterSum]; change lsum T (win g) ≤ 10
  rw [← r.2.2.1]
  obtain ⟨n,j⟩ := evenWin g eg s
  have y := r.2.2.1.trans j
  rcases zle_or_lt n 5 with l|l
  · rw [y]; zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) l
  have m : 12 ≤ mass A := by rw [y]; zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt l)
  have f : 4*(mass A*mass A) ≤ 45*mass A := by
    zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) a)
      (zmul_le_mul_left (by decide : (0:Int) ≤ 3) b)
  have pos : 0 < mass A := zlt_of_le_of_lt (zle_refl _) (zlt_of_add_one_le (zle_trans (by decide : (1:Int) ≤ 12) m))
  have r : 4*mass A ≤ 45 := zle_of_mul_le_mul_right pos (by zlin f)
  exact absurd (zle_trans (zmul_le_mul_left (by decide : (0:Int) ≤ 4) m) r) (by decide)

theorem fourPositive (hc : Valid C) (s : Realized C T t) (o : ∀ v, v ∈ T → Perp v C)
    (eg : EvenV g) (k : ∀ i, i < 11 → ∃ b, b < 4 ∧ Uniform (lfilter g T) (probe i b)) :
    lsum (lfilter g T) (nz centerV) ≤ 8 := by
  have h := fivePositive hc s o eg k
  rw [filterSum] at h ⊢
  change lsum T (win g) ≤ 10 at h
  change lsum T (win g) ≤ 8
  obtain ⟨n,a⟩ := evenWin g eg s
  rw [a] at h ⊢
  rcases zle_or_lt n 4 with l|l
  · exact zmul_le_mul_left (by decide) l
  have u := zle_antisymm h (zmul_le_mul_left (by decide) (zadd_one_le_of_lt l))
  obtain ⟨A,r⟩ := collectPrize hc s o eg
  have m := r.2.2.1.trans (a.trans u)
  have z := S_le (n:=11) (f:=fun _ => 34) (g:=collision A) (by
    intro i hi
    obtain ⟨b,hb,t⟩ := k i hi
    have f := third A i hb (colorCost r hi hb t)
    rw [m] at f
    rcases zle_or_lt (collision A i) 33 with j|j
    · exact False.elim (absurd (zle_trans f (zmul_le_mul_left (by decide) j)) (by decide))
    exact zadd_one_le_of_lt j)
  rw [S_const,show (↑(11:Nat):Int)=11 by rfl] at z
  obtain ⟨j,v,w⟩ := r.2.1
  rw [enSum,m] at v; rw [m] at w
  rcases zle_or_lt j 12 with y|y
  · have f := zle_trans v (zmul_le_mul_left (by decide) y)
    exact absurd (zle_trans (show 11*34-3*10*10 ≤ S 11 (collision A)-3*10*10 by zlin z) f) (by decide)
  exact absurd (zle_trans (zmul_le_mul_left (by decide) (zadd_one_le_of_lt y)) w) (by decide)
end
end SupportBounds
#print axioms SupportBounds.colorCost
#print axioms SupportBounds.evenWin
#print axioms SupportBounds.fivePositive
#print axioms SupportBounds.fourPositive

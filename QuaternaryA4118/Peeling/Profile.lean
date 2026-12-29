import QuaternaryA4118.Peeling.Six
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Peeling
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells
noncomputable section

theorem W2_even (C : Code) : ∃ w : Int, W2 C = 2*w := by
  let f := fun i j => if i < j then cco C i j*dl C i j else 0
  let n := S 11 (fun i => S 11 (f i))
  have r : S 11 (fun i => S 11 (fun j => f j i)) = n := S_swap 11 11 (fun i j => f j i)
  refine ⟨n,?_⟩
  rw [show 2*n = n+S 11 (fun i => S 11 (fun j => f j i)) by rw [r]; ring]
  unfold n W2; rw [← S_add]; apply S_congr; intro i _
  rw [← S_add]; apply S_congr; intro j _
  have sym : cco C j i = cco C i j := by unfold cco off; rw [nbeq_comm]; ring
  unfold f
  rcases Nat.lt_or_ge i j with a|a
  · rw [ite_eq_left a,ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt a))]; ring
  rcases Nat.eq_or_lt_of_le a with e|e
  · rw [e,ite_eq_right (Nat.lt_irrefl i)]; unfold cco; rw [off_self]; ring
  · rw [ite_eq_left e,ite_eq_right (Nat.not_lt.mpr a),sym,dl_symm C j i]; ring

def Border108 (C : Code) : Prop :=
  ((cc C = 6 ∧ W2 C = 4) ∨ (cc C = 7 ∧ W2 C = 8)) ∧
  (∃ o, o ∈ C ∧ tx C o = cc C ∧ count C-88+3*W2 C ≤ 4*deg C o) ∧
  ∀ k, k < 11 → isC C k = false →
    (∃ b, Clean C k b) ∧ ∀ e, e < 4 → dd (cell C k e) k = 0

theorem border108 {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    (g : count C = 108) : Border108 C := by
  obtain ⟨c,o,ho,t⟩ := shape108 hc hm hn g
  have q := count_le hc hm hn
  rw [g] at q
  obtain ⟨w,h⟩ := W2_even C
  have alt : (cc C = 6 ∧ W2 C = 4) ∨ (cc C = 7 ∧ W2 C = 8) := by
    rcases c with c|⟨c,r⟩
    · rw [c] at q
      rcases zle_or_lt w 1 with l|l
      · have a : W2 C ≤ 2 := by rw [h]; zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) l
        exact False.elim (no_six_lowW hc hm hn c a g ho t)
      exact .inl ⟨c,zle_antisymm (by zlin q)
        (by rw [h]; zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt l))⟩
    · rw [c] at q
      rcases zle_or_lt w 3 with l|l
      · rw [h] at r
        exact absurd (zle_trans r (zmul_le_mul_left (by decide) l)) (by decide)
      exact .inr ⟨c,zle_antisymm (by zlin q)
        (by rw [h]; zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt l))⟩
  have eq : count C = 88+4*cc C-W2 C := by
    rcases alt with ⟨a,b⟩|⟨a,b⟩ <;> rw [g,a,b] <;> rfl
  exact ⟨alt,⟨o,ho,t,center_degree hc hm hn ho t⟩,fun _ hk nk => tight_col hc hm hn eq hk nk⟩

def Profile106 (c w t : Int) : Prop :=
  ((c = 5 ∧ (t ≤ 2 ∨ t = 5)) ∨
      (c = 6 ∧ (t = 6 ∨ (w = 6 ∧ (t = 3 ∨ t = 5)))) ∨
      (c = 7 ∧ 7 ≤ w ∧ (t = 6 ∨ t = 7)) ∨
      (c = 8 ∧ 10 ≤ w ∧ (t = 7 ∨ t = 8)) ∨
      (c = 9 ∧ 15 ≤ w ∧ t = 9))

def bound106 (c w t : Int) : Bool :=
  !(decide (t ≤ c) && decide (w + 18 ≤ 4 * c) && decide (2 * ((c - t) * (t - 2)) ≤ w) &&
      decide ((c - sval c w t) * (3 * c * c - 15 * c - w - t * (t - 2)) ≤
        sval c w t * (4 * w - (c - t) * (t - 2)))) ||
    decide ((c = 5 ∧ (t ≤ 2 ∨ t = 5)) ∨
      (c = 6 ∧ (t = 6 ∨ (w = 6 ∧ (t = 3 ∨ t = 5)))) ∨
      (c = 7 ∧ 7 ≤ w ∧ (t = 6 ∨ t = 7)) ∨
      (c = 8 ∧ 10 ≤ w ∧ (t = 7 ∨ t = 8)) ∨
      (c = 9 ∧ 15 ≤ w ∧ t = 9))

theorem table106 : allN 12 (fun c => allN 29 (fun w => allN 12 (fun t =>
    bound106 (c : Int) (w : Int) (t : Int)))) = true := by decide +kernel

theorem b106_get {c w t : Nat} (hc : c < 12) (hw : w < 29) (ht : t < 12) :
    bound106 (c : Int) (w : Int) (t : Int) = true :=
  allN_sound 12 _ (allN_sound 29 _ (allN_sound 12 _ table106 c hc) w hw) t ht

theorem b106_dec {c w t : Int} (h : bound106 c w t = true) (htc : t ≤ c) (hw : w + 18 ≤ 4 * c)
    (hx : 2 * ((c - t) * (t - 2)) ≤ w)
    (h1 : (c - sval c w t) * (3 * c * c - 15 * c - w - t * (t - 2)) ≤
      sval c w t * (4 * w - (c - t) * (t - 2))) : Profile106 c w t := by
  unfold bound106 at h
  have h2 := or_r h (by
    rw [decide_eq_true htc, decide_eq_true hw, decide_eq_true hx, decide_eq_true h1]; rfl)
  unfold Profile106
  exact of_decide_eq_true h2


instance n106 (ρ : List Int) : Reify ρ (106 : Int) (.num 106) ρ := reifyNum ρ 106
theorem profile106 {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    (g : count C = 106) :
    ∃ o, o ∈ C ∧ (∀ x, x ∈ C → tx C x ≤ tx C o) ∧ Profile106 (cc C) (W2 C) (tx C o) := by
  have u : W2 C + 18 ≤ 4*cc C := by have p := count_le hc hm hn; rw [g] at p; zlin p
  have v : W2 C ≤ 28 := by
    zlin zadd_le_add (zadd_le_add u (zmul_le_mul_left (by decide : (0:Int) ≤ 4) (cc_le C)))
      (by decide : (0:Int) ≤ 2)
  obtain ⟨o,ho,ma,a,b,f⟩ := core28 hc hm hn v
  obtain ⟨cn,wn,tn,h1,h2,h3,h4,h5,h6⟩ := nat29 hc hm hn v o
  have h : bound106 (cc C) (W2 C) (tx C o) = true := by
    rw [h1,h2,h3]; exact b106_get h4 h5 h6
  exact ⟨o,ho,ma,b106_dec h a u b f⟩

end
end Peeling
#print axioms Peeling.W2_even
#print axioms Peeling.border108
#print axioms Peeling.table106
#print axioms Peeling.b106_get
#print axioms Peeling.b106_dec
#print axioms Peeling.profile106

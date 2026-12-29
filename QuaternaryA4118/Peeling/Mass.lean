import QuaternaryA4118.Peeling.Pair
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Peeling
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells
noncomputable section

 
theorem thin {L : Code} (hc : IsCode 4 11 8 L) (f : W → Int)
    (bitf : ∀ x, x ∈ L → f x = 0 ∨ f x = 1)
    (no : ∀ x, x ∈ L → ∀ y, y ∈ L → Far 8 x y → f x = 1 → f y = 1 → False) :
    lsum L f ≤ 1 := by
  induction L with
  | nil => exact zzero_le_one
  | cons x L ih =>
    rw [lsum_cons]
    rcases bitf x (.head _) with z|a
    · rw [z,zzero_add]
      exact ih hc.2 (fun y hy => bitf y (.tail _ hy))
        (fun y hy w hw => no y (.tail _ hy) w (.tail _ hw))
    · have r : lsum L f = 0 := by
        rw [lsum_congr (g:=fun _ => 0) (fun y hy => by
          rcases bitf y (.tail _ hy) with q|q
          · exact q
          · exact False.elim (no _ (.head _) _ (.tail _ hy) (allFar_mem hc.1 _ hy) a q))]
        exact lsum_zero L
      rw [a,r]; decide

def mark (C : Code) (p : Int) (x : W) := decide (tx C x = 2+p)
def rich (C : Code) (p : Int) (x : W) := ind (mark C p x) * tx C x
def remW (C : Code) (x : W) := tx C x - rich C 0 x

theorem disjoint_sum {C L : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    (hl : IsCode 4 11 8 L) (sub : ∀ x, x ∈ L → x ∈ C)
    {k : Nat} (hk : k < 11) (nk : isC C k = false)
    {p : Int} (m : ∀ x, x ∈ L → ∀ y, y ∈ L → Mode C x y k p)
    (lt : W2 C < 2*(p*(cc C-(2+p)) + cc C - (2+p) - (2+p) + 2 + 1-p-3)) :
    lsum L (rich C p) ≤ cc C := by
  let A := lfilter (mark C p) L
  have r : lsum L (rich C p) = lsum A (tx C) := (filterSum _ _ _).symm
  rw [r]; unfold tx cc; rw [lsum_S]
  apply S_le; intro i hi
  cases ci : isC C i with
  | false =>
    have z : ∀ x : W, lab C x i = 0 := by intro x; unfold lab labB; rw [ci]; rfl
    rw [lsum_congr' z,lsum_zero]; exact cind_nonneg _ _
  | true =>
    have c : cind C i = 1 := by unfold cind; rw [ci]; rfl
    rw [c]
    apply thin (isCode_lfilter (mark C p) hl)
    · intro x _
      rcases lab_cases C x i with z|z
      · exact .inl z
      · exact .inr z.1
    · intro x hx y hy far lx ly
      obtain ⟨a,b⟩ := mem_lfilter (mark C p) L x hx
      obtain ⟨d,e⟩ := mem_lfilter (mark C p) L y hy
      exact znot_lt_of_le (pair_bound hc hm hn (sub _ a) (sub _ d) far hk nk (m _ a _ d)
        (of_decide_eq_true b) (of_decide_eq_true e) hi lx ly) lt

theorem mark_hit {C : Code} {p : Int} {x : W} (h : tx C x = 2+p) :
    rich C p x = tx C x := by
  unfold rich mark; rw [decide_eq_true h,ind_true,zone_mul]

theorem rem_nonneg (C : Code) (x : W) : 0 ≤ remW C x := by
  unfold remW rich
  zlin zmul_le_mul_right (tx_nonneg C x) (ind_le_one (mark C 0 x))

theorem rem_small {C : Code} {x : W} (u : tx C x ≤ 2) :
    remW C x ≤ 1 ∧ remW C x ≤ 0 - tx C x*(tx C x-2) := by
  rcases zle_or_lt (tx C x) 1 with a|a
  · have v : remW C x ≤ tx C x := by
      unfold remW rich; zlin zmul_nonneg (ind_nonneg (mark C 0 x)) (tx_nonneg C x)
    exact ⟨zle_trans v a,by zlin zadd_le_add v (zmul_nonneg (tx_nonneg C x) (zsub_nonneg a))⟩
  · have e := zle_antisymm u (show 2 ≤ tx C x from zadd_one_le_of_lt a)
    unfold remW; rw [mark_hit (p:=0) e,e]; decide

theorem rem_bounds {C : Code} {o : W} (u : ∀ x, x ∈ C → diag o x = 0 → tx C x ≤ 2)
    (co : cc C = 6) {x : W} (hx : x ∈ C) :
    remW C x ≤ 1+5*diag o x ∧ remW C x ≤ 30*diag o x - tx C x*(tx C x-2) := by
  rcases ind_cases (Nat.beq (AqIV.hd o x) 0) with ⟨_,a⟩|⟨_,a⟩
  · have z : diag o x = 0 := a
    rw [z]; exact rem_small (u x hx z)
  · have d : diag o x = 1 := a
    have q := tx_le_cc C x
    rw [co] at q
    have v : remW C x ≤ tx C x := by
      unfold remW rich; zlin zmul_nonneg (ind_nonneg (mark C 0 x)) (tx_nonneg C x)
    rw [d]
    exact ⟨zle_trans v q,by zlin zadd_le_add v (zmul_nonneg (zsub_nonneg q)
      (show 0 ≤ tx C x+5 by zlin zadd_le_add (tx_nonneg C x) (by decide : (0:Int) ≤ 5)))⟩

theorem Light.rem {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    (co : cc C = 6) (w : W2 C ≤ 2) {k b : Nat} (h : Light C k b) :
    12 ≤ lsum (cell C k b) (remW C) := by
  have a := disjoint_sum hc hm hn (isCell hc k b) (subcell C k b) h.hk h.nb (p:=0)
    (fun x hx y hy => .inr ⟨rfl,b,h,fixed_cell _ _ _ _ hx,fixed_cell _ _ _ _ hy⟩)
    (by rw [co]; exact zlt_of_le_of_lt w (by decide))
  have t : S 11 (fun j => 3*cind C j) ≤ lsum (cell C k b) (tx C) := by
    unfold tx; rw [lsum_S]; apply S_le; intro j hj
    cases cj : isC C j with
    | false =>
      have z : cind C j = 0 := by unfold cind; rw [cj]; rfl
      rw [z]; exact lsum_nonneg (fun _ _ => lab_nonneg _ _ _)
    | true =>
      have e : cind C j = 1 := by unfold cind; rw [cj]; rfl
      rw [e,lsum_congr' (fun x => lab_eq C x j),e,lsum_mul,zone_mul]
      have v := h.lb j hj cj _ (sg_lt C j)
      rw [size_occ] at v
      exact v
  rw [S_mul,show S 11 (cind C) = 6 from co] at t
  rw [co] at a
  unfold remW; rw [lsum_sub]
  zlin zadd_le_add a t

end
end Peeling
#print axioms Peeling.thin
#print axioms Peeling.disjoint_sum
#print axioms Peeling.mark_hit
#print axioms Peeling.rem_nonneg
#print axioms Peeling.rem_small
#print axioms Peeling.rem_bounds
#print axioms Peeling.Light.rem

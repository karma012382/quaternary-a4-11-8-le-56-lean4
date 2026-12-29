import QuaternaryA4118.ColumnLoss.Labels



set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace ColumnLoss
open CodeLab AqIV CodeFoundation

 

def okU (c w t u : Int) : Bool :=
  decide (3 ≤ u) && decide (u ≤ t) && decide (u ≤ c + 3 - t) && decide (2 * (c - u) * (u - 2) ≤ w)

def sFindL (c w t : Int) : List Int → Int
  | [] => 0
  | u :: us => cond (okU c w t u) u (sFindL c w t us)

 
def sval (c w t : Int) : Int := sFindL c w t [11, 10, 9, 8, 7, 6, 5, 4, 3]

 
def ptOK (c w t u : Int) : Bool :=
  !(decide (t ≤ c)) || (decide (0 ≤ sval c w t) && decide (sval c w t ≤ c) &&
    (!(okU c w t u) ||
      decide (u * (u - 2) * (c - sval c w t) ≤ sval c w t * ((c - u) * (u - 2)))))

 
def mainOK (c w t : Int) : Bool :=
  !(decide (t ≤ c) && decide (w + 25 ≤ 4 * c) && decide (2 * ((c - t) * (t - 2)) ≤ w)) ||
    !(decide ((c - sval c w t) * (3 * c * c - 15 * c - w - t * (t - 2)) ≤
      sval c w t * (4 * w - (c - t) * (t - 2))))

theorem table_pt : allN 12 (fun c => allN 21 (fun w => allN 12 (fun t => allN 12 (fun u =>
    ptOK (c : Int) (w : Int) (t : Int) (u : Int))))) = true := by decide +kernel

theorem table_main : allN 12 (fun c => allN 20 (fun w => allN 12 (fun t =>
    mainOK (c : Int) (w : Int) (t : Int)))) = true := by decide +kernel

theorem pt_get {c w t u : Nat} (hc : c < 12) (hw : w < 21) (ht : t < 12) (hu : u < 12) :
    ptOK (c : Int) (w : Int) (t : Int) (u : Int) = true :=
  allN_sound 12 _ (allN_sound 12 _ (allN_sound 21 _ (allN_sound 12 _ table_pt c hc) w hw) t ht) u hu

theorem main_get {c w t : Nat} (hc : c < 12) (hw : w < 20) (ht : t < 12) :
    mainOK (c : Int) (w : Int) (t : Int) = true :=
  allN_sound 12 _ (allN_sound 20 _ (allN_sound 12 _ table_main c hc) w hw) t ht

 
def shapeOK (c w t : Int) : Bool :=
  !(decide (t ≤ c) && decide (w + 24 ≤ 4 * c) && decide (2 * ((c - t) * (t - 2)) ≤ w) &&
      decide ((c - sval c w t) * (3 * c * c - 15 * c - w - t * (t - 2)) ≤
        sval c w t * (4 * w - (c - t) * (t - 2)))) ||
    (decide (c = 6) && decide (w = 0) && decide (t = 6))

theorem table_shape : allN 12 (fun c => allN 21 (fun w => allN 12 (fun t =>
    shapeOK (c : Int) (w : Int) (t : Int)))) = true := by decide +kernel

theorem shape_get {c w t : Nat} (hc : c < 12) (hw : w < 21) (ht : t < 12) :
    shapeOK (c : Int) (w : Int) (t : Int) = true :=
  allN_sound 12 _ (allN_sound 21 _ (allN_sound 12 _ table_shape c hc) w hw) t ht

theorem shape_dec {c w t : Int} (h : shapeOK c w t = true) (htc : t ≤ c) (hw : w + 24 ≤ 4 * c)
    (hx : 2 * ((c - t) * (t - 2)) ≤ w)
    (h1 : (c - sval c w t) * (3 * c * c - 15 * c - w - t * (t - 2)) ≤
      sval c w t * (4 * w - (c - t) * (t - 2))) : c = 6 ∧ w = 0 ∧ t = 6 := by
  unfold shapeOK at h
  have h2 := or_r h (by
    rw [decide_eq_true htc, decide_eq_true hw, decide_eq_true hx, decide_eq_true h1]; rfl)
  exact ⟨of_decide_eq_true (and_l (and_l h2)), of_decide_eq_true (and_r (and_l h2)),
    of_decide_eq_true (and_r h2)⟩

theorem pt_dec {c w t u : Int} (h : ptOK c w t u = true) (htc : t ≤ c) :
    0 ≤ sval c w t ∧ sval c w t ≤ c ∧
      (okU c w t u = true →
        u * (u - 2) * (c - sval c w t) ≤ sval c w t * ((c - u) * (u - 2))) := by
  unfold ptOK at h
  have h1 := or_r h (by rw [decide_eq_true htc]; rfl)
  have a := and_l h1
  have b := and_r h1
  refine ⟨of_decide_eq_true (and_l a), of_decide_eq_true (and_r a), fun hok => ?_⟩
  have b' := or_r b (by rw [hok]; rfl)
  exact of_decide_eq_true b'

theorem main_dec {c w t : Int} (h : mainOK c w t = true) (htc : t ≤ c) (hw : w + 25 ≤ 4 * c)
    (hx : 2 * ((c - t) * (t - 2)) ≤ w)
    (h1 : (c - sval c w t) * (3 * c * c - 15 * c - w - t * (t - 2)) ≤
      sval c w t * (4 * w - (c - t) * (t - 2))) : False := by
  unfold mainOK at h
  have h2 := or_r h (by rw [decide_eq_true htc, decide_eq_true hw, decide_eq_true hx]; rfl)
  rw [decide_eq_true h1] at h2
  exact absurd h2 (by decide)

theorem nat_lt_of {a : Int} {n : Nat} (k : Nat) (e : a = (n : Int)) (h : a ≤ (k : Int)) :
    n < k + 1 :=
  Nat.lt_succ_of_le (nat_le_of_zcast (e ▸ h))

theorem exists_max' {α : Type} (f : α → Int) {L : List α} (h : L ≠ []) :
    ∃ m, m ∈ L ∧ ∀ b, b ∈ L → f b ≤ f m := by
  cases L with
  | nil => exact absurd rfl h
  | cons a L => exact exists_max f a L

noncomputable section

 

theorem lam_nonneg {C : Code} (hc : IsCode 4 11 8 C) (h57 : mass C = 57) (no16 : No16 C)
    (x : W) : 0 ≤ Lam C x := by
  unfold Lam
  apply S_nonneg; intro j hj
  rw [← S_mul]
  apply S_nonneg; intro i hi
  rcases clab_cases C x j with z|⟨hcj, hlj, hCj, hne⟩
  · rw [z]; exact zle_of_eq (by ring)
  rcases lab_cases C x i with w|⟨w, _, _, _⟩
  · rw [w]; exact zle_of_eq (by ring)
  have hij : i ≠ j := fun h => by
    rw [h, hlj] at w; exact absurd w (by decide)
  rw [hcj, hlj, w]
  have b := (Y_bounds hc h57 no16 hi hj hij hCj (c_lt (i := j) x) hne).1
  zlin b

 

def Qf (C : Code) (s : Int) (x : W) : Int := tx C x * (tx C x - 2) * (cc C - s) - s * Lam C x

theorem ineq1 {C : Code} (hc : IsCode 4 11 8 C) (h57 : mass C = 57) (no16 : No16 C)
    {x0 : W} (hx0 : x0 ∈ C) (hmax : ∀ x, x ∈ C → tx C x ≤ tx C x0)
    (s : Int) (hs0 : 0 ≤ s) (hsc : s ≤ cc C)
    (hpt : ∀ x, x ∈ C → okU (cc C) (W2 C) (tx C x0) (tx C x) = true →
      tx C x * (tx C x - 2) * (cc C - s) ≤ s * ((cc C - tx C x) * (tx C x - 2))) :
    (cc C - s) * (BB C - tx C x0 * (tx C x0 - 2)) ≤
      s * (4 * W2 C - (cc C - tx C x0) * (tx C x0 - 2)) := by
  have hQ : ∀ x, x ∈ C → (1 - diag x0 x) * Qf C s x ≤ 0 := by
    intro x hx
    unfold diag Qf
    cases q : Nat.beq (AqIV.hd x0 x) 0 with
    | true => rw [ind_true]; exact zle_of_eq (by ring)
    | false =>
      rw [ind_false]
      have hfar : Far 8 x0 x := by
        rcases code_two hc x0 hx0 x hx with h|h
        · rw [h] at q; exact absurd q (by decide)
        · exact h
      have hp := tx_pair C x0 x (low hfar)
      have hl := lam_lb hc h57 no16 hx
      have hW := lam_W hc h57 no16 x
      have hn := lam_nonneg hc h57 no16 x
      have hu0 := tx_nonneg C x
      rcases zle_or_lt (tx C x) 2 with h2|h3
      · have a : 0 ≤ tx C x * (2 - tx C x) := zmul_nonneg hu0 (by zlin h2)
        have b := zmul_nonneg a (show 0 ≤ cc C - s by zlin hsc)
        have c := zmul_nonneg hs0 hn
        zlin zadd_le_add b c
      · have h3' : 3 ≤ tx C x := by zlin zadd_one_le_of_lt h3
        have hb : tx C x ≤ cc C + 3 - tx C x0 := by zlin hp
        have hw2 : 2 * (cc C - tx C x) * (tx C x - 2) ≤ W2 C := by
          have := zle_trans (zmul_le_mul_left (show (0:Int) ≤ 2 by decide) hl) hW
          zlin this
        have hok : okU (cc C) (W2 C) (tx C x0) (tx C x) = true := by
          unfold okU
          rw [decide_eq_true h3', decide_eq_true (hmax x hx), decide_eq_true hb,
            decide_eq_true hw2]
          all_goals rfl
        have m := hpt x hx hok
        have k := zmul_le_mul_left hs0 hl
        zlin zadd_le_add m k
  have hsum : lsum C (fun x => Qf C s x) =
      (cc C - s) * BB C - s * lsum C (fun x => Lam C x) := by
    unfold BB
    rw [← lsum_mul, ← lsum_mul, ← lsum_sub]
    exact lsum_congr' (fun x => by unfold Qf; ring)
  have hsplit : lsum C (fun x => Qf C s x) =
      lsum C (fun x => diag x0 x * Qf C s x) + lsum C (fun x => (1 - diag x0 x) * Qf C s x) := by
    rw [← lsum_add]; exact lsum_congr' (fun x => by ring)
  have hd0 : lsum C (fun x => diag x0 x * Qf C s x) = Qf C s x0 := lsum_diag hc x0 hx0 (Qf C s)
  have hneg : lsum C (fun x => (1 - diag x0 x) * Qf C s x) ≤ 0 := by
    have h := lsum_le (L := C) (g := fun _ => (0:Int)) hQ
    have z : lsum C (fun _ => (0:Int)) = 0 := by rw [lsum_const]; ring
    rw [z] at h
    exact h
  have A : (cc C - s) * BB C - s * lsum C (fun x => Lam C x) ≤
      tx C x0 * (tx C x0 - 2) * (cc C - s) - s * Lam C x0 := by
    rw [← hsum]
    have e : Qf C s x0 = tx C x0 * (tx C x0 - 2) * (cc C - s) - s * Lam C x0 := rfl
    rw [← e, hsplit, hd0]
    zlin hneg
  have B := zmul_le_mul_left hs0 (lam_sum hc h57 no16)
  have Cc := zmul_le_mul_left hs0 (lam_lb hc h57 no16 hx0)
  zlin zadd_le_add (zadd_le_add A B) Cc

 

theorem core {C : Code} (hc : IsCode 4 11 8 C) (h57 : mass C = 57) (no16 : No16 C)
    (hw20 : W2 C ≤ 20) :
    ∃ x0, x0 ∈ C ∧ (∀ x, x ∈ C → tx C x ≤ tx C x0) ∧ tx C x0 ≤ cc C ∧
      2 * ((cc C - tx C x0) * (tx C x0 - 2)) ≤ W2 C ∧
      (cc C - sval (cc C) (W2 C) (tx C x0)) *
          (3 * cc C * cc C - 15 * cc C - W2 C - tx C x0 * (tx C x0 - 2)) ≤
        sval (cc C) (W2 C) (tx C x0) * (4 * W2 C - (cc C - tx C x0) * (tx C x0 - 2)) := by
  have hw0 := W2_nonneg hc h57 no16
  have hc0 := cc_nonneg C
  have hc1 := cc_le C
  have hne : C ≠ [] := fun h => by
    rw [h] at h57; exact absurd h57 (by decide)
  obtain ⟨x0, hx0, hmax⟩ := exists_max' (tx C) hne
  have ht0 := tx_nonneg C x0
  have htc := tx_le_cc C x0
  have l0 := lam_lb hc h57 no16 hx0
  have hxw : 2 * ((cc C - tx C x0) * (tx C x0 - 2)) ≤ W2 C :=
    zle_trans (zmul_le_mul_left (show (0:Int) ≤ 2 by decide) l0) (lam_W hc h57 no16 x0)
  obtain ⟨cn, hcn0⟩ := (znn_iff _).1 hc0
  obtain ⟨wn, hwn0⟩ := (znn_iff _).1 hw0
  obtain ⟨tn, htn0⟩ := (znn_iff _).1 ht0
  have hcn : cc C = (cn : Int) := hcn0
  have hwn : W2 C = (wn : Int) := hwn0
  have htn : tx C x0 = (tn : Int) := htn0
  have hcn12 : cn < 12 := nat_lt_of 11 hcn hc1
  have hwn21 : wn < 21 := nat_lt_of 20 hwn hw20
  have htn12 : tn < 12 := nat_lt_of 11 htn (zle_trans htc hc1)
  have hpt : ∀ x, x ∈ C → ptOK (cc C) (W2 C) (tx C x0) (tx C x) = true := by
    intro x hx
    obtain ⟨un, hun0⟩ := (znn_iff _).1 (tx_nonneg C x)
    have hun : tx C x = (un : Int) := hun0
    have hun12 : un < 12 := nat_lt_of 11 hun (zle_trans (tx_le_cc C x) hc1)
    rw [hcn, hwn, htn, hun]
    exact pt_get hcn12 hwn21 htn12 hun12
  have P0 := pt_dec (hpt x0 hx0) htc
  have I1 := ineq1 hc h57 no16 hx0 hmax (sval (cc C) (W2 C) (tx C x0)) P0.1 P0.2.1
    (fun x hx hok => (pt_dec (hpt x hx) htc).2.2 hok)
  rw [BB_eq] at I1
  exact ⟨x0, hx0, hmax, htc, hxw, I1⟩

 
theorem nat3 {C : Code} (hc : IsCode 4 11 8 C) (h57 : mass C = 57) (no16 : No16 C)
    (hw20 : W2 C ≤ 20) (x0 : W) :
    ∃ cn wn tn : Nat, cc C = (cn : Int) ∧ W2 C = (wn : Int) ∧ tx C x0 = (tn : Int) ∧
      cn < 12 ∧ wn < 21 ∧ tn < 12 := by
  obtain ⟨cn, hcn0⟩ := (znn_iff _).1 (cc_nonneg C)
  obtain ⟨wn, hwn0⟩ := (znn_iff _).1 (W2_nonneg hc h57 no16)
  obtain ⟨tn, htn0⟩ := (znn_iff _).1 (tx_nonneg C x0)
  have hcn : cc C = (cn : Int) := hcn0
  have hwn : W2 C = (wn : Int) := hwn0
  have htn : tx C x0 = (tn : Int) := htn0
  exact ⟨cn, wn, tn, hcn, hwn, htn, nat_lt_of 11 hcn (cc_le C), nat_lt_of 20 hwn hw20,
    nat_lt_of 11 htn (zle_trans (tx_le_cc C x0) (cc_le C))⟩

 

theorem high_bound {C : Code} (hc : IsCode 4 11 8 C) (h57 : mass C = 57) (no16 : No16 C) :
    count C ≤ 112 := by
  rcases zle_or_lt (count C) 112 with hle|hlt
  · exact hle
  exfalso
  have hcnt := count_le hc h57 no16
  have hw : W2 C + 25 ≤ 4 * cc C := by
    have := zadd_le_add (zadd_one_le_of_lt hlt) hcnt
    zlin this
  have hw19 : W2 C ≤ 19 := by
    have := zadd_le_add hw (zmul_le_mul_left (show (0:Int) ≤ 4 by decide) (cc_le C))
    zlin this
  have hw20 : W2 C ≤ 20 := zle_trans hw19 (by decide)
  obtain ⟨x0, _, _, htc, hxw, I1⟩ := core hc h57 no16 hw20
  obtain ⟨cn, wn, tn, hcn, hwn, htn, hc12, _, ht12⟩ := nat3 hc h57 no16 hw20 x0
  have hwn20 : wn < 20 := nat_lt_of 19 hwn hw19
  have M : mainOK (cc C) (W2 C) (tx C x0) = true := by
    rw [hcn, hwn, htn]
    exact main_get hc12 hwn20 ht12
  exact main_dec M htc hw hxw I1

 

theorem shape112 {C : Code} (hc : IsCode 4 11 8 C) (h57 : mass C = 57) (no16 : No16 C)
    (h112 : 112 ≤ count C) :
    cc C = 6 ∧ W2 C = 0 ∧ ∃ x0, x0 ∈ C ∧ tx C x0 = 6 ∧
      ∀ x, x ∈ C → diag x0 x = 0 → tx C x ≤ 2 := by
  have hcnt := count_le hc h57 no16
  have hw : W2 C + 24 ≤ 4 * cc C := by
    have := zadd_le_add h112 hcnt
    zlin this
  have hw20 : W2 C ≤ 20 := by
    have := zadd_le_add hw (zmul_le_mul_left (show (0:Int) ≤ 4 by decide) (cc_le C))
    zlin this
  obtain ⟨x0, hx0, _, htc, hxw, I1⟩ := core hc h57 no16 hw20
  obtain ⟨cn, wn, tn, hcn, hwn, htn, hc12, hw21, ht12⟩ := nat3 hc h57 no16 hw20 x0
  have M : shapeOK (cc C) (W2 C) (tx C x0) = true := by
    rw [hcn, hwn, htn]
    exact shape_get hc12 hw21 ht12
  obtain ⟨e1, e2, e3⟩ := shape_dec M htc hw hxw I1
  refine ⟨e1, e2, x0, hx0, e3, fun x hx hd => ?_⟩
  have hfar : Far 8 x0 x := by
    rcases code_two hc x0 hx0 x hx with h|h
    · have q : Nat.beq (AqIV.hd x0 x) 0 = true := by rw [h]; rfl
      have z : diag x0 x = 1 := by unfold diag; rw [q]; rfl
      rw [z] at hd; exact absurd hd (by decide)
    · exact h
  have hp := tx_pair C x0 x (low hfar)
  rw [e1, e3] at hp
  have hl := lam_lb hc h57 no16 hx
  have hW := lam_W hc h57 no16 x
  have h2 : 2 * ((cc C - tx C x) * (tx C x - 2)) ≤ W2 C :=
    zle_trans (zmul_le_mul_left (show (0:Int) ≤ 2 by decide) hl) hW
  rw [e1, e2] at h2
  rcases zle_or_lt (tx C x) 2 with h|h
  · exact h
  · have h3 : 3 ≤ tx C x := by zlin zadd_one_le_of_lt h
    have h3' : tx C x ≤ 3 := by zlin hp
    have e : tx C x = 3 := zle_antisymm h3' h3
    rw [e] at h2
    exact absurd h2 (by decide)

end
end ColumnLoss

#print axioms ColumnLoss.table_pt
#print axioms ColumnLoss.table_main
#print axioms ColumnLoss.count_le
#print axioms ColumnLoss.BB_eq
#print axioms ColumnLoss.lam_sum
#print axioms ColumnLoss.lam_W
#print axioms ColumnLoss.tx_pair
#print axioms ColumnLoss.ineq1
#print axioms ColumnLoss.high_bound
#print axioms ColumnLoss.table_shape
#print axioms ColumnLoss.shape112
#print axioms ColumnLoss.core

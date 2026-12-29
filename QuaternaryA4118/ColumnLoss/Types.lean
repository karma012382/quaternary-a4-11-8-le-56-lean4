import QuaternaryA4118.ColumnLoss.Cost



set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

namespace ColumnLoss
open CodeLab AqIV CodeFoundation

 

 
def allN : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, p => allN n p && p n

theorem allN_sound : ∀ (n : Nat) (p : Nat → Bool), allN n p = true → ∀ k, k < n → p k = true
  | 0, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n+1, p, h, k, hk => by
    have h' : (allN n p && p n) = true := h
    cases e1 : allN n p with
    | false => rw [e1] at h'; exact absurd (show false = true from h') (by decide)
    | true =>
      cases e2 : p n with
      | false => rw [e1, e2] at h'; exact absurd h' (by decide)
      | true =>
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with q|q
        · rw [q]; exact e2
        · exact allN_sound n p e1 k q

 
def bI (b : Bool) : Int := cond b 1 0

theorem ind_eq_bI (b : Bool) : ind b = bI b := by cases b <;> rfl

 
def pick4 (a b c d e : Nat) : Nat := cond (Nat.beq e 0) a (cond (Nat.beq e 1) b (cond (Nat.beq e 2) c d))

 
def sgN (a b c _d : Nat) : Nat := cond (Nat.beq a 12) 0 (cond (Nat.beq b 12) 1 (cond (Nat.beq c 12) 2 3))

 
def isCN (a b c d : Nat) : Bool := Nat.beq (pick4 a b c d (sgN a b c d)) 12

def cpI (n : Nat) : Int := capPoly (n : Int)

 
def colOK (a b c d : Nat) : Bool :=
  !(Nat.beq (a + b + c + d) 57) ||
   (decide (cpI a + cpI b + cpI c + cpI d ≤ 8 + 4 * bI (isCN a b c d)) &&
    (!(isCN a b c d) ||
      ((Nat.beq (sgN a b c d) 0 || Nat.beq a 15) && (Nat.beq (sgN a b c d) 1 || Nat.beq b 15) &&
       (Nat.beq (sgN a b c d) 2 || Nat.beq c 15) && (Nat.beq (sgN a b c d) 3 || Nat.beq d 15))) &&
    (isCN a b c d ||
      (!(Nat.beq a 12) && !(Nat.beq b 12) && !(Nat.beq c 12) && !(Nat.beq d 12))))

theorem colOK_table : allN 16 (fun a => allN 16 (fun b => allN 16 (fun c => allN 16 (fun d =>
    colOK a b c d)))) = true := by decide +kernel

theorem colOK_all {a b c d : Nat} (ha : a ≤ 15) (hb : b ≤ 15) (hc : c ≤ 15) (hd : d ≤ 15) :
    colOK a b c d = true :=
  allN_sound 16 _ (allN_sound 16 _ (allN_sound 16 _ (allN_sound 16 _ colOK_table a
    (Nat.lt_succ_of_le ha)) b (Nat.lt_succ_of_le hb)) c (Nat.lt_succ_of_le hc)) d (Nat.lt_succ_of_le hd)

 

theorem and_l {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a
  · exact absurd h (by cases b <;> decide)
  · rfl

theorem and_r {a b : Bool} (h : (a && b) = true) : b = true := by
  cases b
  · exact absurd h (by cases a <;> decide)
  · rfl

theorem or_r {a b : Bool} (h : (a || b) = true) (ha : a = false) : b = true := by
  rw [ha] at h; exact h

theorem not_true {a : Bool} (h : (!a) = true) : a = false := by
  cases a
  · rfl
  · exact absurd h (by decide)

end ColumnLoss

 

namespace ColumnLoss
open CodeLab AqIV CodeFoundation
noncomputable section

 
def len (C : Code) (i b : Nat) : Nat := (cell C i b).length

theorem size_len (C : Code) (i b : Nat) : size C i b = (len C i b : Int) := rfl

 
def sg (C : Code) (i : Nat) : Nat := sgN (len C i 0) (len C i 1) (len C i 2) (len C i 3)

 
def isC (C : Code) (i : Nat) : Bool := isCN (len C i 0) (len C i 1) (len C i 2) (len C i 3)

 
def cind (C : Code) (i : Nat) : Int := ind (isC C i)

theorem pick4_spec (C : Code) (i : Nat) {e : Nat} (he : e < 4) :
    pick4 (len C i 0) (len C i 1) (len C i 2) (len C i 3) e = len C i e := by
  rcases tiny (Nat.le_of_lt_succ he) with h|h|h|h <;> rw [h] <;> rfl

theorem sgN_lt (a b c d : Nat) : sgN a b c d < 4 := by
  unfold sgN
  cases Nat.beq a 12 <;> cases Nat.beq b 12 <;> cases Nat.beq c 12 <;> decide

theorem sg_lt (C : Code) (i : Nat) : sg C i < 4 := sgN_lt _ _ _ _

 
theorem col_ok {C : Code} {i : Nat} (no16 : ∀ b, b < 4 → size C i b ≤ 15) :
    colOK (len C i 0) (len C i 1) (len C i 2) (len C i 3) = true :=
  colOK_all (nat_le_of_zcast (no16 0 (by decide))) (nat_le_of_zcast (no16 1 (by decide)))
    (nat_le_of_zcast (no16 2 (by decide))) (nat_le_of_zcast (no16 3 (by decide)))

theorem S4_eq (f : Nat → Int) : S 4 f = f 0 + f 1 + f 2 + f 3 := by
  show 0 + f 0 + f 1 + f 2 + f 3 = _
  ring

 
theorem len_sum {C : Code} (h57 : mass C = 57) (i : Nat) :
    Nat.beq (len C i 0 + len C i 1 + len C i 2 + len C i 3) 57 = true := by
  have e := size_sum C i
  rw [S4_eq, h57] at e
  change ((len C i 0 : Nat) : Int) + (len C i 1 : Nat) + (len C i 2 : Nat) + (len C i 3 : Nat) = 57 at e
  rw [← Int.natCast_add, ← Int.natCast_add, ← Int.natCast_add] at e
  rw [Int.ofNat.inj e]
  rfl

 
theorem col_parts {C : Code} (h57 : mass C = 57) {i : Nat} (no16 : ∀ b, b < 4 → size C i b ≤ 15) :
    decide (cpI (len C i 0) + cpI (len C i 1) + cpI (len C i 2) + cpI (len C i 3) ≤
        8 + 4 * bI (isC C i)) = true ∧
    ((!(isC C i)) || ((Nat.beq (sg C i) 0 || Nat.beq (len C i 0) 15) &&
        (Nat.beq (sg C i) 1 || Nat.beq (len C i 1) 15) &&
        (Nat.beq (sg C i) 2 || Nat.beq (len C i 2) 15) &&
        (Nat.beq (sg C i) 3 || Nat.beq (len C i 3) 15))) = true ∧
    (isC C i || (!(Nat.beq (len C i 0) 12) && !(Nat.beq (len C i 1) 12) &&
        !(Nat.beq (len C i 2) 12) && !(Nat.beq (len C i 3) 12))) = true := by
  have h := col_ok no16
  unfold colOK at h
  have hs := len_sum h57 i
  rw [hs] at h
  have h' := or_r h (by decide)
  exact ⟨and_l (and_l h'), and_r (and_l h'), and_r h'⟩

 
theorem budget_le {C : Code} (h57 : mass C = 57) {i : Nat} (no16 : ∀ b, b < 4 → size C i b ≤ 15) :
    budget C i ≤ 8 + 4 * cind C i := by
  have h := of_decide_eq_true (col_parts h57 no16).1
  unfold budget cind
  rw [S4_eq, ind_eq_bI]
  exact h

 
theorem isC_sg {C : Code} {i : Nat} (h : isC C i = true) : size C i (sg C i) = 12 := by
  have e : Nat.beq (pick4 (len C i 0) (len C i 1) (len C i 2) (len C i 3) (sg C i)) 12 = true := h
  rw [pick4_spec C i (sg_lt C i)] at e
  rw [size_len, nbeq_eq e]
  rfl

 
theorem isC_other {C : Code} (h57 : mass C = 57) {i : Nat} (no16 : ∀ b, b < 4 → size C i b ≤ 15)
    (h : isC C i = true) {e : Nat} (he : e < 4) (hne : e ≠ sg C i) : size C i e = 15 := by
  have p := or_r (col_parts h57 no16).2.1 (by rw [h]; rfl)
  have p0 := and_l (and_l (and_l p))
  have p1 := and_r (and_l (and_l p))
  have p2 := and_r (and_l p)
  have p3 := and_r p
  rw [size_len]
  rcases tiny (Nat.le_of_lt_succ he) with q|q|q|q <;> rw [q] at hne ⊢
  · rw [nbeq_false (fun z => hne z.symm)] at p0; rw [nbeq_eq p0]; rfl
  · rw [nbeq_false (fun z => hne z.symm)] at p1; rw [nbeq_eq p1]; rfl
  · rw [nbeq_false (fun z => hne z.symm)] at p2; rw [nbeq_eq p2]; rfl
  · rw [nbeq_false (fun z => hne z.symm)] at p3; rw [nbeq_eq p3]; rfl

 
theorem notC_no12 {C : Code} (h57 : mass C = 57) {i : Nat} (no16 : ∀ b, b < 4 → size C i b ≤ 15)
    (h : isC C i = false) {e : Nat} (he : e < 4) : size C i e ≠ 12 := by
  have p := or_r (col_parts h57 no16).2.2 h
  have p0 := not_true (and_l (and_l (and_l p)))
  have p1 := not_true (and_r (and_l (and_l p)))
  have p2 := not_true (and_r (and_l p))
  have p3 := not_true (and_r p)
  intro z
  rw [size_len] at z
  have z' : len C i e = 12 := Int.ofNat.inj z
  rcases tiny (Nat.le_of_lt_succ he) with q|q|q|q <;> rw [q] at z'
  · rw [z'] at p0; exact absurd p0 (by decide)
  · rw [z'] at p1; exact absurd p1 (by decide)
  · rw [z'] at p2; exact absurd p2 (by decide)
  · rw [z'] at p3; exact absurd p3 (by decide)

theorem cind_01 (C : Code) (i : Nat) : cind C i = 0 ∨ cind C i = 1 := by
  unfold cind; cases isC C i
  · exact .inl rfl
  · exact .inr rfl

theorem cind_nonneg (C : Code) (i : Nat) : 0 ≤ cind C i := ind_nonneg _

theorem cind_le_one (C : Code) (i : Nat) : cind C i ≤ 1 := ind_le_one _

theorem cind_sq (C : Code) (i : Nat) : cind C i * cind C i = cind C i := ind_mul_self _

end
end ColumnLoss

#print axioms ColumnLoss.allN_sound
#print axioms ColumnLoss.colOK_table
#print axioms ColumnLoss.budget_le
#print axioms ColumnLoss.isC_sg
#print axioms ColumnLoss.isC_other
#print axioms ColumnLoss.notC_no12

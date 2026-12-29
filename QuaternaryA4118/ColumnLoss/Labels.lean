import QuaternaryA4118.ColumnLoss.Types



set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

namespace ColumnLoss
open CodeLab AqIV CodeFoundation
noncomputable section

 


instance columnNum17 (ρ : List Int) : Reify ρ (17 : Int) (.num 17) ρ := reifyNum ρ 17
instance columnNum19 (ρ : List Int) : Reify ρ (19 : Int) (.num 19) ρ := reifyNum ρ 19
instance columnNum21 (ρ : List Int) : Reify ρ (21 : Int) (.num 21) ρ := reifyNum ρ 21
instance columnNum23 (ρ : List Int) : Reify ρ (23 : Int) (.num 23) ρ := reifyNum ρ 23
instance columnNum24 (ρ : List Int) : Reify ρ (24 : Int) (.num 24) ρ := reifyNum ρ 24
instance columnNum25 (ρ : List Int) : Reify ρ (25 : Int) (.num 25) ρ := reifyNum ρ 25
instance columnNum26 (ρ : List Int) : Reify ρ (26 : Int) (.num 26) ρ := reifyNum ρ 26
instance columnNum28 (ρ : List Int) : Reify ρ (28 : Int) (.num 28) ρ := reifyNum ρ 28
instance columnNum32 (ρ : List Int) : Reify ρ (32 : Int) (.num 32) ρ := reifyNum ρ 32
instance columnNum36 (ρ : List Int) : Reify ρ (36 : Int) (.num 36) ρ := reifyNum ρ 36
instance columnNum38 (ρ : List Int) : Reify ρ (38 : Int) (.num 38) ρ := reifyNum ρ 38
instance columnNum45 (ρ : List Int) : Reify ρ (45 : Int) (.num 45) ρ := reifyNum ρ 45
instance columnNum53 (ρ : List Int) : Reify ρ (53 : Int) (.num 53) ρ := reifyNum ρ 53
instance columnNum56 (ρ : List Int) : Reify ρ (56 : Int) (.num 56) ρ := reifyNum ρ 56
instance columnNum57 (ρ : List Int) : Reify ρ (57 : Int) (.num 57) ρ := reifyNum ρ 57
instance columnNum60 (ρ : List Int) : Reify ρ (60 : Int) (.num 60) ρ := reifyNum ρ 60
instance columnNum64 (ρ : List Int) : Reify ρ (64 : Int) (.num 64) ρ := reifyNum ρ 64
instance columnNum72 (ρ : List Int) : Reify ρ (72 : Int) (.num 72) ρ := reifyNum ρ 72
instance columnNum88 (ρ : List Int) : Reify ρ (88 : Int) (.num 88) ρ := reifyNum ρ 88
instance columnNum96 (ρ : List Int) : Reify ρ (96 : Int) (.num 96) ρ := reifyNum ρ 96
instance columnNum100 (ρ : List Int) : Reify ρ (100 : Int) (.num 100) ρ := reifyNum ρ 100
instance columnNum112 (ρ : List Int) : Reify ρ (112 : Int) (.num 112) ρ := reifyNum ρ 112
instance columnNum113 (ρ : List Int) : Reify ρ (113 : Int) (.num 113) ρ := reifyNum ρ 113
instance columnNum120 (ρ : List Int) : Reify ρ (120 : Int) (.num 120) ρ := reifyNum ρ 120
instance columnNum132 (ρ : List Int) : Reify ρ (132 : Int) (.num 132) ρ := reifyNum ρ 132
instance columnNum176 (ρ : List Int) : Reify ρ (176 : Int) (.num 176) ρ := reifyNum ρ 176


theorem mem_lfilter_of {α : Type} (p : α → Bool) :
    ∀ (L : List α) (a : α), a ∈ L → p a = true → a ∈ lfilter p L
  | [], _, h, _ => nomatch h
  | b :: L, a, h, hp => by
    show a ∈ cond (p b) (b :: lfilter p L) (lfilter p L)
    cases h with
    | head => rw [hp]; exact List.Mem.head _
    | tail _ h' =>
      cases p b
      · exact mem_lfilter_of p L a h' hp
      · exact List.Mem.tail _ (mem_lfilter_of p L a h' hp)

theorem ind_cases (b : Bool) : (b = false ∧ ind b = 0) ∨ (b = true ∧ ind b = 1) := by
  cases b
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

 
theorem size_self (C : Code) (i b : Nat) : size (cell C i b) i b = size C i b := by
  rw [size2, size_occ]
  unfold occB
  exact lsum_congr' (fun x => ind_mul_self _)

 
theorem pp_ge (u : Int) : 2 * (3 - u) ≤ pp u := by
  have h := consec_nonneg (u - 2)
  unfold pp
  zlin h

theorem S4_const3 : S 4 (fun _ => (3:Int)) = 12 := by decide
theorem S11_const16 : S 11 (fun _ => (16:Int)) = 176 := by decide

theorem pair_aux {A K d : Int} (eA : A = K * A) (hA : A ≤ 1) (hK : 0 ≤ K * d) : A * d ≤ K * d := by
  have h2 := zmul_le_mul_right hK hA
  have e : A * d = A * (K * d) := by
    calc A * d = (K * A) * d := by rw [← eA]
      _ = A * (K * d) := by ring
  rw [e]; zlin h2

theorem aux4 (p q r s : Bool) :
    (ind (p && r) * (ind q - ind (q && s)) + ind (q && s) * (ind p - ind (p && r)) =
      ind p * ind q * 1 * (ind (p && r) * (ind q - ind (q && s)) + ind (q && s) * (ind p - ind (p && r)))) ∧
    ind (p && r) * (ind q - ind (q && s)) + ind (q && s) * (ind p - ind (p && r)) ≤ 1 := by
  cases p <;> cases q <;> cases r <;> cases s <;> decide

theorem exists_max {α : Type} (f : α → Int) : ∀ (a : α) (L : List α),
    ∃ m, m ∈ a :: L ∧ ∀ b, b ∈ a :: L → f b ≤ f m
  | a, [] => ⟨a, List.Mem.head _, fun b hb => by
      cases hb with
      | head => exact zle_refl _
      | tail _ h => nomatch h⟩
  | a, c :: L => by
    obtain ⟨m, hm, hmax⟩ := exists_max f c L
    rcases zle_or_lt (f a) (f m) with h|h
    · exact ⟨m, List.Mem.tail _ hm, fun b hb => by
        cases hb with
        | head => exact h
        | tail _ hb' => exact hmax b hb'⟩
    · exact ⟨a, List.Mem.head _, fun b hb => by
        cases hb with
        | head => exact zle_refl _
        | tail _ hb' =>
          exact zle_trans (hmax b hb')
            (by zlin zadd_le_add (zadd_one_le_of_lt h) (show (0:Int) ≤ 1 by decide))⟩

 
def No16 (C : Code) : Prop := ∀ i b, i < 11 → b < 4 → size C i b ≤ 15

 

 
def SS (C : Code) (i : Nat) : Code := cell C i (sg C i)

def labB (C : Code) (x : W) (i : Nat) : Bool := isC C i && Nat.beq (coord i x) (sg C i)

 
def lab (C : Code) (x : W) (i : Nat) : Int := ind (labB C x i)

 
def tx (C : Code) (x : W) : Int := S 11 (lab C x)

 
def cc (C : Code) : Int := S 11 (cind C)

 
def Y (C : Code) (i j e : Nat) : Int := size (SS C i) j e

 
def X (C : Code) (i j : Nat) : Int := Y C i j (sg C j)

 
def dl (C : Code) (i j : Nat) : Int := 3 - X C i j

 
def cco (C : Code) (i j : Nat) : Int := cind C i * cind C j * off i j

 
def W2 (C : Code) : Int := S 11 (fun i => S 11 (fun j => cco C i j * dl C i j))

 
def quadExcess (C : Code) : Int := S 11 (fun i => S 4 (fun b => dd (cell C i b) i))

 
def BB (C : Code) : Int := lsum C (fun x => tx C x * (tx C x - 2))

 
def Lam (C : Code) (x : W) : Int :=
  S 11 (fun j => (cind C j - lab C x j) * S 11 (fun i => lab C x i * (Y C i j (coord j x) - 3)))

 
def Gam (C : Code) (x : W) : Int :=
  S 11 (fun j => S 11 (fun i => lab C x i * (cind C j - lab C x j) * dl C i j))

 

theorem lab_eq (C : Code) (x : W) (i : Nat) :
    lab C x i = cind C i * ind (Nat.beq (coord i x) (sg C i)) := ind_and _ _

theorem lab_nonneg (C : Code) (x : W) (i : Nat) : 0 ≤ lab C x i := ind_nonneg _

theorem lab_le_one (C : Code) (x : W) (i : Nat) : lab C x i ≤ 1 := ind_le_one _

theorem lab_le_cind (C : Code) (x : W) (i : Nat) : lab C x i ≤ cind C i := by
  rw [lab_eq]
  have h := ind_le_one (Nat.beq (coord i x) (sg C i))
  have h0 := cind_nonneg C i
  have := zmul_le_mul_left h0 h
  zlin this

theorem lab_cind (C : Code) (x : W) (i : Nat) : cind C i * lab C x i = lab C x i := by
  rw [lab_eq, ← zmul_assoc, cind_sq]

theorem lab_sq (C : Code) (x : W) (i : Nat) : lab C x i * lab C x i = lab C x i := ind_mul_self _

theorem lab_clab (C : Code) (x : W) (i : Nat) : lab C x i * (cind C i - lab C x i) = 0 := by
  have a := lab_cind C x i
  have b := lab_sq C x i
  rw [show lab C x i * (cind C i - lab C x i) = cind C i * lab C x i - lab C x i * lab C x i by ring,
    a, b]
  ring

theorem off_self (i : Nat) : off i i = 0 := by unfold off; rw [nbeq_refl]; rfl

theorem off_ne {i j : Nat} (h : j ≠ i) : off i j = 1 := by unfold off; rw [nbeq_false h]; rfl

theorem cco_nonneg (C : Code) (i j : Nat) : 0 ≤ cco C i j :=
  zmul_nonneg (zmul_nonneg (cind_nonneg C i) (cind_nonneg C j)) (off_nonneg i j)

theorem tx_nonneg (C : Code) (x : W) : 0 ≤ tx C x := S_nonneg (fun i _ => lab_nonneg C x i)

theorem tx_le_cc (C : Code) (x : W) : tx C x ≤ cc C := S_le (fun i _ => lab_le_cind C x i)

theorem cc_nonneg (C : Code) : 0 ≤ cc C := S_nonneg (fun i _ => cind_nonneg C i)

theorem cc_le (C : Code) : cc C ≤ 11 := by
  have h := S_le (n := 11) (g := fun _ => 1) (fun i _ => cind_le_one C i)
  have e : S 11 (fun _ => (1:Int)) = 11 := by decide
  rw [e] at h
  exact h

 
theorem clab_cases (C : Code) (x : W) (j : Nat) :
    cind C j - lab C x j = 0 ∨
      (cind C j = 1 ∧ lab C x j = 0 ∧ isC C j = true ∧ coord j x ≠ sg C j) := by
  unfold lab labB cind
  cases e1 : isC C j with
  | false => exact .inl rfl
  | true =>
    cases e2 : Nat.beq (coord j x) (sg C j) with
    | true => exact .inl rfl
    | false => exact .inr ⟨rfl, rfl, rfl, nbeq_ne e2⟩

theorem lab_cases (C : Code) (x : W) (i : Nat) :
    lab C x i = 0 ∨ (lab C x i = 1 ∧ cind C i = 1 ∧ isC C i = true ∧ coord i x = sg C i) := by
  unfold lab labB cind
  cases e1 : isC C i with
  | false => exact .inl rfl
  | true =>
    cases e2 : Nat.beq (coord i x) (sg C i) with
    | false => exact .inl rfl
    | true => exact .inr ⟨rfl, rfl, rfl, nbeq_eq e2⟩

 

theorem SS_mass {C : Code} {i : Nat} (hC : isC C i = true) : mass (SS C i) = 12 := isC_sg hC

theorem X_symm (C : Code) (i j : Nat) : X C i j = X C j i := by
  unfold X Y SS
  exact size_symm C i (sg C i) j (sg C j)

theorem dl_symm (C : Code) (i j : Nat) : dl C i j = dl C j i := by
  unfold dl; rw [X_symm]

 
theorem Y_bounds {C : Code} (hc : IsCode 4 11 8 C) (h57 : mass C = 57) (no16 : No16 C)
    {i j : Nat} (hi : i < 11) (hj : j < 11) (hne : i ≠ j)
    (hCj : isC C j = true) {e : Nat} (he : e < 4) (hes : e ≠ sg C j) :
    3 ≤ Y C i j e ∧ Y C i j e ≤ 4 := by
  have h15 : size C j e = 15 := isC_other h57 (fun b hb => no16 j b hj hb) hCj he hes
  unfold Y SS
  rw [size_symm]
  exact fifteen_cells hc hj h15 hi hne (sg_lt C i)

 
theorem dl_split {C : Code} {i : Nat} (j : Nat) (hCi : isC C i = true) :
    dl C i j = S 4 (fun e => (1 - ind (Nat.beq e (sg C j))) * (Y C i j e - 3)) := by
  have hs : S 4 (fun e => Y C i j e) = 12 := by
    have h := size_sum (SS C i) j
    rw [SS_mass hCi] at h
    exact h
  have e1 : S 4 (fun e => (1 - ind (Nat.beq e (sg C j))) * (Y C i j e - 3)) =
      S 4 (fun e => Y C i j e) - S 4 (fun _ => 3) -
        S 4 (fun e => ind (Nat.beq e (sg C j)) * (Y C i j e - 3)) := by
    rw [← S_sub, ← S_sub]
    exact S_congr (fun _ _ => by ring)
  have e2 : S 4 (fun e => ind (Nat.beq e (sg C j)) * (Y C i j e - 3)) = Y C i j (sg C j) - 3 :=
    S_beq (sg_lt C j) (fun e => Y C i j e - 3)
  rw [e1, hs, S4_const3, e2]
  unfold dl X
  ring

 
theorem dl_nonneg {C : Code} (hc : IsCode 4 11 8 C) (h57 : mass C = 57) (no16 : No16 C)
    {i j : Nat} (hi : i < 11) (hj : j < 11) (hne : i ≠ j)
    (hCi : isC C i = true) (hCj : isC C j = true) : 0 ≤ dl C i j := by
  rw [dl_split j hCi]
  apply S_nonneg
  intro e he
  show 0 ≤ (1 - ind (Nat.beq e (sg C j))) * (Y C i j e - 3)
  cases q : Nat.beq e (sg C j) with
  | true => rw [ind_true]; exact zle_of_eq (by ring)
  | false =>
    rw [ind_false]
    have b := (Y_bounds hc h57 no16 hi hj hne hCj he (nbeq_ne q)).1
    zlin b

theorem cco_dl_nonneg {C : Code} (hc : IsCode 4 11 8 C) (h57 : mass C = 57) (no16 : No16 C)
    {i j : Nat} (hi : i < 11) (hj : j < 11) : 0 ≤ cco C i j * dl C i j := by
  unfold cco
  rcases ind_cases (isC C i) with ⟨_, z1⟩|⟨e1, z1⟩
  · have z : cind C i = 0 := z1
    rw [z]; exact zle_of_eq (by ring)
  rcases ind_cases (isC C j) with ⟨_, z2⟩|⟨e2, z2⟩
  · have z : cind C j = 0 := z2
    rw [z]; exact zle_of_eq (by ring)
  cases q : Nat.beq j i with
  | true =>
    rw [nbeq_eq q, off_self]; exact zle_of_eq (by ring)
  | false =>
    have z1' : cind C i = 1 := z1
    have z2' : cind C j = 1 := z2
    rw [off_ne (nbeq_ne q), z1', z2']
    have d := dl_nonneg hc h57 no16 hi hj (fun z => nbeq_ne q z.symm) e1 e2
    zlin d

theorem W2_nonneg {C : Code} (hc : IsCode 4 11 8 C) (h57 : mass C = 57) (no16 : No16 C) :
    0 ≤ W2 C :=
  S_nonneg (fun _ hi => S_nonneg (fun _ hj => cco_dl_nonneg hc h57 no16 hi hj))

 

theorem quadExcess_ge (C : Code) : 2 * W2 C ≤ quadExcess C := by
  unfold W2 quadExcess
  rw [← S_mul]
  apply S_le
  intro i _
  have s1 := ssingle (sg_lt C i) (fun b => dd (cell C i b) i) (fun b _ => dd_nonneg _ _)
  have s2 : cind C i * dd (SS C i) i ≤ dd (SS C i) i := by
    have := zmul_le_mul_right (dd_nonneg (SS C i) i) (cind_le_one C i)
    zlin this
  have s3 : S 11 (fun j => off i j * (cind C j * pp (X C i j))) ≤ dd (SS C i) i := by
    unfold dd
    apply S_le
    intro j _
    apply zmul_le_mul_left (off_nonneg i j)
    have u : pp (X C i j) ≤ colPP (SS C i) j :=
      ssingle (sg_lt C j) (fun e => pp (size (SS C i) j e)) (fun _ _ => pp_nonneg _)
    have v := zmul_le_mul_right (pp_nonneg (X C i j)) (cind_le_one C j)
    exact zle_trans (by zlin v) u
  have s4 : 2 * S 11 (fun j => cco C i j * dl C i j) ≤
      cind C i * S 11 (fun j => off i j * (cind C j * pp (X C i j))) := by
    rw [← S_mul, ← S_mul]
    apply S_le
    intro j _
    have p := pp_ge (X C i j)
    have q := zmul_le_mul_left (cco_nonneg C i j) p
    unfold cco dl
    unfold cco at q
    zlin q
  have s5 := zmul_le_mul_left (cind_nonneg C i) s3
  exact zle_trans s4 (zle_trans s5 (zle_trans s2 s1))

 
theorem count_le {C : Code} (hc : IsCode 4 11 8 C) (h57 : mass C = 57) (no16 : No16 C) :
    count C ≤ 88 + 4 * cc C - W2 C := by
  have e := count_exact hc
  have hb : ∀ i, i < 11 → S 4 (fun b => 2 * capPoly (size C i b)) ≤ 16 + 8 * cind C i := by
    intro i hi
    rw [S_mul]
    have := zmul_le_mul_left (show (0:Int) ≤ 2 by decide)
      (budget_le h57 (fun b hb => no16 i b hi hb))
    unfold budget at this
    zlin this
  have h1 := S_le hb
  rw [S_add, S_mul, S11_const16] at h1
  have h1' : S 11 (fun i => S 4 (fun b => 2 * capPoly (size C i b))) ≤ 176 + 8 * cc C := h1
  have h2 := quadExcess_ge C
  unfold quadExcess at h2
  have e2 : S 11 (fun i => S 4 (fun b => 2 * capPoly (size C i b) - dd (cell C i b) i)) =
      S 11 (fun i => S 4 (fun b => 2 * capPoly (size C i b))) -
        S 11 (fun i => S 4 (fun b => dd (cell C i b) i)) := by
    rw [← S_sub]; exact S_congr (fun i _ => S_sub 4 _ _)
  rw [e2] at e
  have h3 := zadd_le_add h1' h2
  have h4 : 2 * count C ≤ 2 * (88 + 4 * cc C - W2 C) := by
    rw [e]; zlin h3
  exact zle_of_mul_le_mul_left (by decide) h4

 

theorem lsum_lab2 (C : Code) (i j : Nat) :
    lsum C (fun x => lab C x i * lab C x j) = cind C i * cind C j * X C i j := by
  unfold X Y SS
  rw [size2, ← lsum_mul]
  apply lsum_congr'
  intro x
  rw [lab_eq, lab_eq]
  ring

theorem cind_X_self {C : Code} (i : Nat) : cind C i * X C i i = 12 * cind C i := by
  unfold X Y SS
  rw [size_self]
  rcases ind_cases (isC C i) with ⟨_, z⟩|⟨e, z⟩
  · have z' : cind C i = 0 := z
    rw [z']; ring
  · have z' : cind C i = 1 := z
    rw [z', isC_sg e]; ring

theorem lsum_lab (C : Code) (i : Nat) : lsum C (fun x => lab C x i) = 12 * cind C i := by
  rw [lsum_congr' (fun x => (lab_sq C x i).symm), lsum_lab2, zmul_assoc, cind_X_self,
    show cind C i * (12 * cind C i) = 12 * (cind C i * cind C i) by ring, cind_sq]

theorem sum_tx (C : Code) : lsum C (fun x => tx C x) = 12 * cc C := by
  have e : lsum C (fun x => tx C x) = S 11 (fun i => lsum C (fun x => lab C x i)) :=
    lsum_S C 11 (fun x i => lab C x i)
  rw [e, S_congr (fun i _ => lsum_lab C i), S_mul]
  rfl

theorem tx_sq (C : Code) (x : W) :
    tx C x * tx C x = S 11 (fun i => S 11 (fun j => lab C x i * lab C x j)) := by
  unfold tx
  rw [← S_mul_right]
  exact S_congr (fun i _ => (S_mul 11 (lab C x i) (lab C x)).symm)

theorem sum_tx2 (C : Code) : lsum C (fun x => tx C x * tx C x) =
    S 11 (fun i => S 11 (fun j => cind C i * cind C j * X C i j)) := by
  rw [lsum_congr' (fun x => tx_sq C x)]
  have e1 : lsum C (fun x => S 11 (fun i => S 11 (fun j => lab C x i * lab C x j))) =
      S 11 (fun i => lsum C (fun x => S 11 (fun j => lab C x i * lab C x j))) :=
    lsum_S C 11 (fun x i => S 11 (fun j => lab C x i * lab C x j))
  rw [e1]
  apply S_congr; intro i _
  have e2 : lsum C (fun x => S 11 (fun j => lab C x i * lab C x j)) =
      S 11 (fun j => lsum C (fun x => lab C x i * lab C x j)) :=
    lsum_S C 11 (fun x j => lab C x i * lab C x j)
  rw [e2]
  exact S_congr (fun j _ => lsum_lab2 C i j)

theorem split_diag (C : Code) {i : Nat} (hi : i < 11) :
    S 11 (fun j => cind C i * cind C j * X C i j) =
      S 11 (fun j => cco C i j * X C i j) + 12 * cind C i := by
  have s1 : S 11 (fun j => cind C i * cind C j * X C i j) =
      S 11 (fun j => cco C i j * X C i j) +
        S 11 (fun j => ind (Nat.beq j i) * (cind C i * cind C j * X C i j)) := by
    rw [← S_add]; exact S_congr (fun j _ => by unfold cco off; ring)
  have s2 : S 11 (fun j => ind (Nat.beq j i) * (cind C i * cind C j * X C i j)) =
      cind C i * cind C i * X C i i :=
    S_beq hi (fun j => cind C i * cind C j * X C i j)
  rw [s1, s2, zmul_assoc, cind_X_self,
    show cind C i * (12 * cind C i) = 12 * (cind C i * cind C i) by ring, cind_sq]

theorem sum_cco (C : Code) : S 11 (fun i => S 11 (fun j => cco C i j)) = cc C * cc C - cc C := by
  have h : ∀ i, i < 11 → S 11 (fun j => cco C i j) = cind C i * cc C - cind C i := by
    intro i hi
    have s1 : S 11 (fun j => cco C i j) = cind C i * S 11 (fun j => cind C j) -
        S 11 (fun j => ind (Nat.beq j i) * (cind C i * cind C j)) := by
      rw [← S_mul, ← S_sub]; exact S_congr (fun j _ => by unfold cco off; ring)
    have s2 : S 11 (fun j => ind (Nat.beq j i) * (cind C i * cind C j)) = cind C i * cind C i :=
      S_beq hi (fun j => cind C i * cind C j)
    rw [s1, s2, cind_sq]
    rfl
  rw [S_congr h, S_sub, S_mul_right]
  rfl

theorem BB_eq (C : Code) : BB C = 3 * cc C * cc C - 15 * cc C - W2 C := by
  have e1 : BB C = lsum C (fun x => tx C x * tx C x) - 2 * lsum C (fun x => tx C x) := by
    unfold BB
    rw [← lsum_mul, ← lsum_sub]
    exact lsum_congr' (fun x => by ring)
  have e2 : S 11 (fun i => S 11 (fun j => cind C i * cind C j * X C i j)) =
      S 11 (fun i => S 11 (fun j => cco C i j * X C i j)) + 12 * cc C := by
    rw [S_congr (fun i hi => split_diag C hi), S_add, S_mul]
    rfl
  have e3 : S 11 (fun i => S 11 (fun j => cco C i j * X C i j)) =
      3 * (cc C * cc C - cc C) - W2 C := by
    rw [← sum_cco]
    unfold W2
    rw [← S_mul, ← S_sub]
    apply S_congr; intro i _
    rw [← S_mul, ← S_sub]
    apply S_congr; intro j _
    unfold dl; ring
  rw [e1, sum_tx, sum_tx2, e2, e3]
  ring


 

theorem row_two {C : Code} (hc : IsCode 4 11 8 C) {j b : Nat} (hj : j < 11)
    (h15 : size C j b = 15) {x : W} (hx : x ∈ cell C j b) :
    S 11 (fun k => off j k * (4 - size (cell C j b) k (coord k x))) = 2 := by
  have hG := isCell hc j b
  have z := (fifteen hc hj h15).2
  have row0 : lsum (cell C j b) (loss x) = 0 :=
    lsum_zero_each (fun a ha => lsum_nonneg (fun y hy => (pair_facts hG ha hy).1)) z x hx
  have e1 : lsum (cell C j b) (loss x) = lsum (cell C j b) (fun _ => 3) -
      lsum (cell C j b) (fun y => (ag2 x y : Int)) + 8 * lsum (cell C j b) (diag x) := by
    rw [← lsum_mul, ← lsum_sub, ← lsum_add]; exact lsum_congr' (fun y => rfl)
  have e3 : lsum (cell C j b) (fun _ => (3:Int)) = 45 := by
    rw [lsum_const]
    have h : ((cell C j b).length : Int) = 15 := h15
    rw [h]
    try decide
  have e4 : lsum (cell C j b) (diag x) = 1 := lsum_diag_one hG hx
  have e2 : lsum (cell C j b) (fun y => (ag2 x y : Int)) =
      S 11 (fun k => size (cell C j b) k (coord k x)) := by
    rw [lsum_congr' (fun y => (agS x y).symm), lsum_S]
    apply S_congr; intro k _
    rw [size_occ]; unfold occB
    exact lsum_congr' (fun y => by rw [nbeq_comm])
  have hxj : coord j x = b := nbeq_eq (mem_lfilter (fun y => Nat.beq (coord j y) b) C x hx).2
  have s1 : S 11 (fun k => size (cell C j b) k (coord k x)) =
      S 11 (fun k => off j k * size (cell C j b) k (coord k x)) +
        S 11 (fun k => ind (Nat.beq k j) * size (cell C j b) k (coord k x)) := by
    rw [← S_add]; exact S_congr (fun k _ => by unfold off; ring)
  have s2 : S 11 (fun k => ind (Nat.beq k j) * size (cell C j b) k (coord k x)) = 15 := by
    have t : S 11 (fun k => ind (Nat.beq k j) * size (cell C j b) k (coord k x)) =
        size (cell C j b) j (coord j x) := S_beq hj (fun k => size (cell C j b) k (coord k x))
    rw [t, hxj, size_self, h15]
  have e6 : S 11 (fun k => off j k * (4 - size (cell C j b) k (coord k x))) =
      4 * S 11 (off j) - S 11 (fun k => off j k * size (cell C j b) k (coord k x)) := by
    rw [← S_mul, ← S_sub]; exact S_congr (fun k _ => by ring)
  rw [e6, offsum hj]
  rw [e1, e3, e4, e2, s1, s2] at row0
  lin_eq row0

 

 
theorem lam_lb {C : Code} (hc : IsCode 4 11 8 C) (h57 : mass C = 57) (no16 : No16 C)
    {x : W} (hx : x ∈ C) : (cc C - tx C x) * (tx C x - 2) ≤ Lam C x := by
  have key : ∀ j, j < 11 → (cind C j - lab C x j) * (tx C x - 2) ≤
      (cind C j - lab C x j) * S 11 (fun i => lab C x i * (Y C i j (coord j x) - 3)) := by
    intro j hj
    rcases clab_cases C x j with z|⟨hcj, hlj, hCj, hne⟩
    · rw [z]; exact zle_of_eq (by ring)
    rw [hcj, hlj]
    have h15 : size C j (coord j x) = 15 :=
      isC_other h57 (fun b hb => no16 j b hj hb) hCj (c_lt x) hne
    have hxG : x ∈ cell C j (coord j x) := mem_lfilter_of _ C x hx (nbeq_refl _)
    have row := row_two hc hj h15 hxG
    have e1 : S 11 (fun i => lab C x i * (Y C i j (coord j x) - 3)) =
        S 11 (fun i => lab C x i * (size (cell C j (coord j x)) i (coord i x) - 3)) := by
      apply S_congr; intro i _
      rcases lab_cases C x i with w|⟨_, _, _, hci⟩
      · rw [w]; ring
      · unfold Y SS; rw [size_symm, ← hci]
    have e2 : S 11 (fun i => lab C x i * (4 - size (cell C j (coord j x)) i (coord i x))) ≤ 2 := by
      rw [← row]
      apply S_le; intro i hi
      cases q : Nat.beq i j with
      | true =>
        have hij : i = j := nbeq_eq q
        rw [hij, hlj, off_self]; exact zle_of_eq (by ring)
      | false =>
        have hij : i ≠ j := nbeq_ne q
        rw [off_ne hij]
        have u := (fifteen_cells hc hj h15 hi hij (c_lt (i := i) x)).2
        have v := zmul_le_mul_right
          (show 0 ≤ 4 - size (cell C j (coord j x)) i (coord i x) by zlin u) (lab_le_one C x i)
        zlin v
    have e3 : S 11 (fun i => lab C x i * (size (cell C j (coord j x)) i (coord i x) - 3)) =
        tx C x - S 11 (fun i => lab C x i * (4 - size (cell C j (coord j x)) i (coord i x))) := by
      unfold tx; rw [← S_sub]; exact S_congr (fun i _ => by ring)
    rw [e1, e3]
    zlin e2
  have h := S_le key
  rw [S_mul_right, S_sub] at h
  unfold Lam
  exact h

 
theorem lam_le_gam {C : Code} (hc : IsCode 4 11 8 C) (h57 : mass C = 57) (no16 : No16 C)
    (x : W) : Lam C x ≤ Gam C x := by
  unfold Lam Gam
  apply S_le; intro j hj
  rw [← S_mul]
  apply S_le; intro i hi
  rcases clab_cases C x j with z|⟨hcj, hlj, hCj, hne⟩
  · rw [z]; exact zle_of_eq (by ring)
  rcases lab_cases C x i with w|⟨w, _, hCi, _⟩
  · rw [w]; exact zle_of_eq (by ring)
  have hij : i ≠ j := fun h => by
    rw [h, hlj] at w; exact absurd w (by decide)
  rw [hcj, hlj, w, dl_split j hCi]
  have u := ssingle (c_lt (i := j) x) (fun e => (1 - ind (Nat.beq e (sg C j))) * (Y C i j e - 3))
    (fun e he => by
      show 0 ≤ (1 - ind (Nat.beq e (sg C j))) * (Y C i j e - 3)
      cases q : Nat.beq e (sg C j) with
      | true => rw [ind_true]; exact zle_of_eq (by ring)
      | false =>
        rw [ind_false]
        have b := (Y_bounds hc h57 no16 hi hj hij hCj he (nbeq_ne q)).1
        zlin b)
  have u' : (1 - ind (Nat.beq (coord j x) (sg C j))) * (Y C i j (coord j x) - 3) ≤
      S 4 (fun e => (1 - ind (Nat.beq e (sg C j))) * (Y C i j e - 3)) := u
  rw [nbeq_false hne, ind_false] at u'
  zlin u'

 
theorem gam_W {C : Code} (hc : IsCode 4 11 8 C) (h57 : mass C = 57) (no16 : No16 C)
    (x : W) : 2 * Gam C x ≤ W2 C := by
  have s : S 11 (fun j => S 11 (fun i => lab C x i * (cind C j - lab C x j) * dl C i j)) =
      S 11 (fun i => S 11 (fun j => lab C x i * (cind C j - lab C x j) * dl C i j)) :=
    S_swap 11 11 (fun j i => lab C x i * (cind C j - lab C x j) * dl C i j)
  have e : 2 * Gam C x =
      S 11 (fun i => S 11 (fun j => lab C x i * (cind C j - lab C x j) * dl C i j)) +
      S 11 (fun i => S 11 (fun j => lab C x j * (cind C i - lab C x i) * dl C j i)) := by
    unfold Gam; rw [← s]; ring
  rw [e, ← S_add]
  unfold W2
  apply S_le; intro i hi
  rw [← S_add]
  apply S_le; intro j hj
  rw [dl_symm C j i]
  have hrw : lab C x i * (cind C j - lab C x j) * dl C i j +
      lab C x j * (cind C i - lab C x i) * dl C i j =
      (lab C x i * (cind C j - lab C x j) + lab C x j * (cind C i - lab C x i)) * dl C i j := by
    ring
  rw [hrw]
  cases q : Nat.beq j i with
  | true =>
    have hji : j = i := nbeq_eq q
    rw [hji, lab_clab]; unfold cco; rw [off_self]; exact zle_of_eq (by ring)
  | false =>
    have h1 := cco_dl_nonneg hc h57 no16 hi hj
    unfold cco at h1 ⊢
    rw [off_ne (nbeq_ne q)] at h1 ⊢
    have A := aux4 (isC C i) (isC C j) (Nat.beq (coord i x) (sg C i)) (Nat.beq (coord j x) (sg C j))
    exact pair_aux A.1 A.2 h1

 
theorem lam_W {C : Code} (hc : IsCode 4 11 8 C) (h57 : mass C = 57) (no16 : No16 C)
    (x : W) : 2 * Lam C x ≤ W2 C :=
  zle_trans (zmul_le_mul_left (show (0:Int) ≤ 2 by decide) (lam_le_gam hc h57 no16 x))
    (gam_W hc h57 no16 x)

 
theorem lam_pair {C : Code} (hc : IsCode 4 11 8 C) (h57 : mass C = 57) (no16 : No16 C)
    {i j : Nat} (hi : i < 11) (hj : j < 11) :
    lsum C (fun x => (cind C j - lab C x j) * (lab C x i * (Y C i j (coord j x) - 3))) ≤
      4 * (cco C i j * dl C i j) := by
  cases q : Nat.beq j i with
  | true =>
    have hji : j = i := nbeq_eq q
    rw [hji]
    have z : ∀ x, (cind C i - lab C x i) * (lab C x i * (Y C i i (coord i x) - 3)) =
        0 * (Y C i i (coord i x) - 3) := by
      intro x
      rw [show (cind C i - lab C x i) * (lab C x i * (Y C i i (coord i x) - 3)) =
        (lab C x i * (cind C i - lab C x i)) * (Y C i i (coord i x) - 3) by ring, lab_clab]
    unfold cco
    rw [lsum_congr' z, lsum_mul, off_self]
    exact zle_of_eq (by ring)
  | false =>
    have hij : i ≠ j := fun h => nbeq_ne q h.symm
    have f1 : lsum C (fun x => (cind C j - lab C x j) * (lab C x i * (Y C i j (coord j x) - 3))) =
        lsum C (fun x => ind (Nat.beq (coord i x) (sg C i)) * (cind C i * cind C j *
          ((1 - ind (Nat.beq (coord j x) (sg C j))) * (Y C i j (coord j x) - 3)))) :=
      lsum_congr' (fun x => by rw [lab_eq, lab_eq]; ring)
    have f2 : lsum (SS C i) (fun x => cind C i * cind C j *
          ((1 - ind (Nat.beq (coord j x) (sg C j))) * (Y C i j (coord j x) - 3))) =
        lsum C (fun x => ind (Nat.beq (coord i x) (sg C i)) * (cind C i * cind C j *
          ((1 - ind (Nat.beq (coord j x) (sg C j))) * (Y C i j (coord j x) - 3)))) :=
      filterSum _ _ _
    have f3 : S 4 (fun e => lsum (cell (SS C i) j e)
          (fun _ => (1 - ind (Nat.beq e (sg C j))) * (Y C i j e - 3))) =
        lsum (SS C i) (fun x => (1 - ind (Nat.beq (coord j x) (sg C j))) * (Y C i j (coord j x) - 3)) :=
      sumCell (SS C i) j (fun e _ => (1 - ind (Nat.beq e (sg C j))) * (Y C i j e - 3))
    have f4 : S 4 (fun e => lsum (cell (SS C i) j e)
          (fun _ => (1 - ind (Nat.beq e (sg C j))) * (Y C i j e - 3))) =
        S 4 (fun e => Y C i j e * ((1 - ind (Nat.beq e (sg C j))) * (Y C i j e - 3))) :=
      S_congr (fun e _ => lsum_const _ _)
    rw [f1, ← f2, lsum_mul, ← f3, f4]
    unfold cco
    rw [off_ne (fun h => hij h.symm)]
    rcases ind_cases (isC C i) with ⟨_, z1⟩|⟨hCi, z1⟩
    · have z : cind C i = 0 := z1
      rw [z]; exact zle_of_eq (by ring)
    rcases ind_cases (isC C j) with ⟨_, z2⟩|⟨hCj, z2⟩
    · have z : cind C j = 0 := z2
      rw [z]; exact zle_of_eq (by ring)
    have z1' : cind C i = 1 := z1
    have z2' : cind C j = 1 := z2
    rw [z1', z2', dl_split j hCi]
    have m : S 4 (fun e => Y C i j e * ((1 - ind (Nat.beq e (sg C j))) * (Y C i j e - 3))) ≤
        S 4 (fun e => 4 * ((1 - ind (Nat.beq e (sg C j))) * (Y C i j e - 3))) := by
      apply S_le; intro e he
      cases q2 : Nat.beq e (sg C j) with
      | true => rw [ind_true]; exact zle_of_eq (by ring)
      | false =>
        rw [ind_false]
        have b := Y_bounds hc h57 no16 hi hj hij hCj he (nbeq_ne q2)
        have m := zmul_nonneg (show 0 ≤ Y C i j e - 3 by zlin b.1)
          (show 0 ≤ 4 - Y C i j e by zlin b.2)
        zlin m
    rw [S_mul] at m
    zlin m

 
theorem lam_sum {C : Code} (hc : IsCode 4 11 8 C) (h57 : mass C = 57) (no16 : No16 C) :
    lsum C (fun x => Lam C x) ≤ 4 * W2 C := by
  have e1 : ∀ x, Lam C x = S 11 (fun j => S 11 (fun i =>
      (cind C j - lab C x j) * (lab C x i * (Y C i j (coord j x) - 3)))) := by
    intro x; unfold Lam
    exact S_congr (fun j _ => (S_mul 11 _ _).symm)
  have e2 : ∀ j, j < 11 → lsum C (fun x => S 11 (fun i =>
      (cind C j - lab C x j) * (lab C x i * (Y C i j (coord j x) - 3)))) =
      S 11 (fun i => lsum C (fun x =>
        (cind C j - lab C x j) * (lab C x i * (Y C i j (coord j x) - 3)))) :=
    fun j _ => lsum_S C 11 (fun x i => (cind C j - lab C x j) * (lab C x i * (Y C i j (coord j x) - 3)))
  rw [lsum_congr' e1, lsum_S, S_congr e2, S_swap]
  unfold W2
  rw [← S_mul]
  apply S_le; intro i hi
  rw [← S_mul]
  apply S_le; intro j hj
  exact lam_pair hc h57 no16 hi hj

 

theorem tx_pair (C : Code) (x y : W) (hag : ag2 x y ≤ 3) : tx C x + tx C y ≤ cc C + 3 := by
  have h : ∀ i, i < 11 → lab C x i + lab C y i ≤ cind C i + ind (Nat.beq (coord i x) (coord i y)) := by
    intro i _
    rcases lab_cases C x i with a|⟨a, ca, _, ha⟩
    · rw [a]
      have u := lab_le_cind C y i
      have v := ind_nonneg (Nat.beq (coord i x) (coord i y))
      zlin zadd_le_add u v
    · rcases lab_cases C y i with b|⟨b, _, _, hb⟩
      · rw [a, b, ca]
        have v := ind_nonneg (Nat.beq (coord i x) (coord i y))
        zlin v
      · rw [a, b, ca, ha, hb, nbeq_refl]; exact zle_of_eq (by decide)
  have s := S_le h
  rw [S_add, S_add, agS x y] at s
  have s' : tx C x + tx C y ≤ cc C + (ag2 x y : Int) := s
  have hz : (ag2 x y : Int) ≤ 3 := zcast_le hag
  zlin zadd_le_add s' hz

end
end ColumnLoss

import Init
 

 
section


set_option genInjectivity false
set_option genCtorIdx false

namespace CodeLab

 

theorem nmul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem nadd_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nadd_left_cancel {a b c : Nat} (h : a + b = a + c) : b = c := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ a ih => rw [Nat.succ_add, Nat.succ_add] at h; exact ih (Nat.succ.inj h)

theorem nadd_right_cancel {a b c : Nat} (h : a + c = b + c) : a = b := by
  rw [Nat.add_comm a, Nat.add_comm b] at h; exact nadd_left_cancel h

theorem nadd_sub_cancel (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ, Nat.succ_sub_succ]; exact ih

theorem nadd_sub_cancel_left (a b : Nat) : b + a - b = a := by
  rw [Nat.add_comm]; exact nadd_sub_cancel a b

theorem nsub_add_cancel {a b : Nat} (h : b ≤ a) : a - b + b = a := by
  obtain ⟨c, hc⟩ := Nat.le.dest h
  rw [← hc, nadd_sub_cancel_left, Nat.add_comm]

theorem nadd_sub_of_le {a b : Nat} (h : b ≤ a) : b + (a - b) = a := by
  rw [Nat.add_comm]; exact nsub_add_cancel h

theorem nle_of_mul_le {a b c : Nat} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b :=
  Nat.le_of_mul_le_mul_left h hc

theorem nmul_left_cancel {a b c : Nat} (hc : 0 < c) (h : c * a = c * b) : a = b :=
  Nat.le_antisymm (nle_of_mul_le hc (Nat.le_of_eq h)) (nle_of_mul_le hc (Nat.le_of_eq h.symm))

theorem npos_of_mul_pos_left {a b : Nat} (h : 0 < a * b) : 0 < a := by
  cases a with
  | zero => rw [Nat.zero_mul] at h; exact h
  | succ a => exact Nat.succ_pos a

theorem npos_of_mul_pos_right {a b : Nat} (h : 0 < a * b) : 0 < b := by
  rw [Nat.mul_comm] at h; exact npos_of_mul_pos_left h

theorem nsucc_ne_zero (n : Nat) : n + 1 ≠ 0 := fun h => Nat.noConfusion h

 
theorem nat_strong {p : Nat → Prop} (h : ∀ n, (∀ m, m < n → p m) → p n) (n : Nat) : p n := by
  have key : ∀ k m, m < k → p m := by
    intro k
    induction k with
    | zero => intro m hm; exact absurd hm (Nat.not_lt_zero _)
    | succ k ih =>
      intro m hm
      exact h m (fun l hl => ih l (Nat.lt_of_lt_of_le hl (Nat.le_of_lt_succ hm)))
  exact key (n+1) n (Nat.lt_succ_self n)

 
theorem nat_search (p : Nat → Prop) [DecidablePred p] (n : Nat) :
    (∃ m, m < n ∧ p m) ∨ (∀ m, m < n → ¬ p m) := by
  induction n with
  | zero => exact Or.inr (fun m hm => absurd hm (Nat.not_lt_zero _))
  | succ n ih =>
    cases ih with
    | inl h => obtain ⟨m, h1, h2⟩ := h; exact Or.inl ⟨m, Nat.lt_succ_of_lt h1, h2⟩
    | inr h =>
      by_cases hp : p n
      · exact Or.inl ⟨n, Nat.lt_succ_self n, hp⟩
      · refine Or.inr (fun m hm => ?_)
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hm) with
        | inl e => rw [e]; exact hp
        | inr l => exact h m l

 
theorem nat_least (p : Nat → Prop) [DecidablePred p] {n : Nat} (hn : p n) :
    ∃ m, m ≤ n ∧ p m ∧ ∀ l, l < m → ¬ p l := by
  induction n using nat_strong with
  | h n ih =>
    cases nat_search p n with
    | inl h =>
      obtain ⟨m, h1, h2⟩ := h
      obtain ⟨k, h3, h4, h5⟩ := ih m h1 h2
      exact ⟨k, Nat.le_trans h3 (Nat.le_of_lt h1), h4, h5⟩
    | inr h => exact ⟨n, Nat.le_refl n, hn, h⟩

 

theorem div_go_spec (y : Nat) (hy : 0 < y) : ∀ (fuel x : Nat) (h : x < fuel),
    ∃ r, r < y ∧ x = y * (Nat.div.go y hy fuel x h) + r := by
  intro fuel
  induction fuel with
  | zero => intro x h; exact absurd h (Nat.not_lt_zero _)
  | succ fuel ih =>
    intro x h
    show ∃ r, r < y ∧ x = y * (dite (y ≤ x) (fun _ => _ + 1) (fun _ => 0)) + r
    by_cases hx : y ≤ x
    · rw [dite_eq_left hx]
      obtain ⟨r, hr, e⟩ := ih (x - y) (Nat.div_rec_fuel_lemma hy hx h)
      refine ⟨r, hr, ?_⟩
      rw [Nat.mul_succ, Nat.add_right_comm, ← e]
      exact (nsub_add_cancel hx).symm
    · rw [dite_eq_right hx]
      exact ⟨x, Nat.lt_of_not_le hx, (Nat.zero_add x).symm⟩

theorem div_spec (x y : Nat) (hy : 0 < y) : ∃ r, r < y ∧ x = y * (x / y) + r := by
  have h := div_go_spec y hy (x+1) x (Nat.lt_succ_self x)
  have e : x / y = Nat.div.go y hy (x+1) x (Nat.lt_succ_self x) := by
    show Nat.div x y = _
    delta Nat.div
    exact dite_eq_left hy
  rw [e]; exact h

 
theorem quot_unique {y q q' r r' : Nat} (hr : r < y) (hr' : r' < y)
    (h : y * q + r = y * q' + r') : q = q' := by
  have aux : ∀ {q q' r r' : Nat}, r' < y → y * q + r = y * q' + r' → q ≤ q' := by
    intro q q' r r' hr' h
    cases Nat.lt_or_ge q' q with
    | inr h1 => exact h1
    | inl h1 =>
      exfalso
      have h2 : y * (q' + 1) ≤ y * q := Nat.mul_le_mul_left y h1
      have h3 : y * q' + r' < y * (q' + 1) := by
        rw [Nat.mul_succ]; exact Nat.add_lt_add_left hr' _
      have h4 : y * q' + r' < y * q + r :=
        Nat.lt_of_lt_of_le h3 (Nat.le_trans h2 (Nat.le_add_right _ _))
      rw [h] at h4
      exact Nat.lt_irrefl _ h4
  exact Nat.le_antisymm (aux hr' h) (aux hr h.symm)

theorem mul_div_self {g : Nat} (c : Nat) (hg : 0 < g) : g * c / g = c := by
  obtain ⟨r, hr, e⟩ := div_spec (g * c) g hg
  exact (quot_unique hg hr (by rw [Nat.add_zero]; exact e)).symm

theorem modCore_go_spec (y : Nat) (hy : 0 < y) : ∀ (fuel x : Nat) (h : x < fuel),
    ∃ q, x = y * q + Nat.modCore.go y hy fuel x h := by
  intro fuel
  induction fuel with
  | zero => intro x h; exact absurd h (Nat.not_lt_zero _)
  | succ fuel ih =>
    intro x h
    show ∃ q, x = y * q + (dite (y ≤ x) (fun _ => _) (fun _ => x))
    by_cases hx : y ≤ x
    · rw [dite_eq_left hx]
      obtain ⟨q, e⟩ := ih (x - y) (Nat.div_rec_fuel_lemma hy hx h)
      refine ⟨q+1, ?_⟩
      rw [Nat.mul_succ, Nat.add_right_comm, ← e]
      exact (nsub_add_cancel hx).symm
    · rw [dite_eq_right hx]
      exact ⟨0, (Nat.zero_add x).symm⟩

theorem mod_spec (x y : Nat) (hy : 0 < y) : ∃ q, x = y * q + x % y := by
  cases x with
  | zero => exact ⟨0, rfl⟩
  | succ n =>
    show ∃ q, n + 1 = y * q + (if y ≤ n + 1 then Nat.modCore (n+1) y else n + 1)
    by_cases h : y ≤ n + 1
    · rw [ite_eq_left h]
      have e : Nat.modCore (n+1) y = Nat.modCore.go y hy (n+1+1) (n+1) (Nat.lt_succ_self _) := by
        delta Nat.modCore
        exact dite_eq_left hy
      rw [e]; exact modCore_go_spec y hy _ _ _
    · rw [ite_eq_right h]; exact ⟨0, (Nat.zero_add _).symm⟩

theorem mod_unique {x y q r : Nat} (hr : r < y) (h : x = y * q + r) : x % y = r := by
  have hy : 0 < y := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  obtain ⟨q', e⟩ := mod_spec x y hy
  have h1 : y * q + r = y * q' + x % y := h.symm.trans e
  have h2 : q = q' := quot_unique hr (Nat.mod_lt x hy) h1
  rw [h2] at h1
  exact (nadd_left_cancel h1).symm

 

 
noncomputable def gaux : Nat → Nat → Nat → Nat
  | 0, _, n => n
  | f+1, m, n => if m = 0 then n else gaux f (n % m) m

theorem gaux_fuel : ∀ (f g m n : Nat), m < f → m < g → gaux f m n = gaux g m n
  | 0, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _+1, 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | f+1, g+1, m, n, hf, hg => by
    show (if m = 0 then n else gaux f (n % m) m) = (if m = 0 then n else gaux g (n % m) m)
    by_cases h : m = 0
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
      have hm : n % m < m := Nat.mod_lt _ (Nat.pos_of_ne_zero h)
      exact gaux_fuel f g _ _ (Nat.lt_of_lt_of_le hm (Nat.le_of_lt_succ hf))
        (Nat.lt_of_lt_of_le hm (Nat.le_of_lt_succ hg))

theorem gcd_eq_gaux (m n : Nat) : Nat.gcd m n = gaux (m+1) m n := by
  have key : ∀ (f m n : Nat) (h : m < f),
      WellFounded.Nat.fix.go (α := (_ : Nat) ×' Nat) (motive := fun _ => Nat) (fun x => x.1)
        (fun x a => if h : x.1 = 0 then x.2
          else a ⟨x.2 % x.1, x.1⟩ (Nat.mod_lt _ (Nat.pos_of_ne_zero h))) f ⟨m, n⟩ h
        = gaux f m n := by
    intro f
    induction f with
    | zero => intro m n h; exact absurd h (Nat.not_lt_zero _)
    | succ f ih =>
      intro m n h
      show (if h : m = 0 then n else _) = (if m = 0 then n else gaux f (n % m) m)
      by_cases hm : m = 0
      · rw [dite_eq_left hm, ite_eq_left hm]
      · rw [dite_eq_right hm, ite_eq_right hm]
        exact ih _ _ _
  have e : WellFounded.Nat.eager (m+1) = m+1 := WellFounded.Nat.eager_eq _
  have h2 : ∀ (k : Nat), k = m + 1 → gaux k m n = gaux (m+1) m n := by
    intro k hk; rw [hk]
  have h3 : m < WellFounded.Nat.eager (m+1) := by rw [e]; exact Nat.lt_succ_self m
  have h4 := (key _ m n h3).trans (h2 _ e)
  delta Nat.gcd Nat.gcd._unary WellFounded.Nat.fix
  exact h4

theorem gcd_zero_left (n : Nat) : Nat.gcd 0 n = n := gcd_eq_gaux 0 n

theorem gcd_step (m n : Nat) (h : 0 < m) : Nat.gcd m n = Nat.gcd (n % m) m := by
  rw [gcd_eq_gaux, gcd_eq_gaux]
  have hm : n % m < m := Nat.mod_lt _ h
  show (if m = 0 then n else gaux m (n % m) m) = _
  rw [ite_eq_right (Nat.ne_of_gt h)]
  exact gaux_fuel _ _ _ _ hm (Nat.lt_succ_self _)

 
theorem gcd_ind {p : Nat → Nat → Prop} (h0 : ∀ n, p 0 n)
    (h1 : ∀ m n, 0 < m → p (n % m) m → p m n) (m n : Nat) : p m n := by
  induction m using nat_strong generalizing n with
  | h m ih =>
    cases Nat.eq_zero_or_pos m with
    | inl h => rw [h]; exact h0 n
    | inr h => exact h1 m n h (ih _ (Nat.mod_lt _ h) m)

theorem ndvd_refl (a : Nat) : a ∣ a := ⟨1, (Nat.mul_one a).symm⟩

theorem ndvd_zero (a : Nat) : a ∣ 0 := ⟨0, rfl⟩

theorem ndvd_trans {a b c : Nat} (h1 : a ∣ b) (h2 : b ∣ c) : a ∣ c := by
  obtain ⟨x, hx⟩ := h1; obtain ⟨y, hy⟩ := h2
  exact ⟨x * y, by rw [hy, hx, nmul_assoc]⟩

theorem ndvd_mul_right (a b : Nat) : a ∣ a * b := ⟨b, rfl⟩

theorem ndvd_mul_left (a b : Nat) : a ∣ b * a := ⟨b, Nat.mul_comm b a⟩

theorem ndvd_add {a b c : Nat} (h1 : a ∣ b) (h2 : a ∣ c) : a ∣ b + c := by
  obtain ⟨x, hx⟩ := h1; obtain ⟨y, hy⟩ := h2
  exact ⟨x + y, by rw [hx, hy, Nat.mul_add]⟩

theorem nle_of_mul_add_le {a x y : Nat} (ha : 0 < a) {z : Nat} (h : a * x + z = a * y) : x ≤ y :=
  nle_of_mul_le ha (by rw [← h]; exact Nat.le_add_right _ _)

theorem ndvd_add_cancel {a b c : Nat} (h1 : a ∣ b) (h2 : a ∣ b + c) : a ∣ c := by
  obtain ⟨x, hx⟩ := h1; obtain ⟨y, hy⟩ := h2
  cases Nat.eq_zero_or_pos a with
  | inl h =>
    rw [h, Nat.zero_mul] at hx hy
    rw [hx, Nat.zero_add] at hy
    exact ⟨0, by rw [hy, Nat.mul_zero]⟩
  | inr h =>
    rw [hx] at hy
    obtain ⟨d, hd⟩ := Nat.le.dest (nle_of_mul_add_le h hy)
    rw [← hd, Nat.mul_add] at hy
    exact ⟨d, nadd_left_cancel hy⟩

theorem ndvd_le {a b : Nat} (h : a ∣ b) (hb : 0 < b) : a ≤ b := by
  obtain ⟨c, hc⟩ := h
  rw [hc] at hb ⊢
  calc a = a * 1 := (Nat.mul_one a).symm
    _ ≤ a * c := Nat.mul_le_mul_left a (npos_of_mul_pos_right hb)

theorem ndvd_antisymm {a b : Nat} (h1 : a ∣ b) (h2 : b ∣ a) : a = b := by
  cases Nat.eq_zero_or_pos a with
  | inl h =>
    rw [h] at h1 ⊢
    obtain ⟨x, hx⟩ := h1
    rw [hx, Nat.zero_mul]
  | inr h =>
    cases Nat.eq_zero_or_pos b with
    | inl h' =>
      rw [h'] at h2 ⊢
      obtain ⟨x, hx⟩ := h2
      rw [hx, Nat.zero_mul]
    | inr h' => exact Nat.le_antisymm (ndvd_le h1 h') (ndvd_le h2 h)

theorem gcd_dvd (m n : Nat) : Nat.gcd m n ∣ m ∧ Nat.gcd m n ∣ n := by
  induction m, n using gcd_ind with
  | h0 n => rw [gcd_zero_left]; exact ⟨ndvd_zero n, ndvd_refl n⟩
  | h1 m n h ih =>
    rw [gcd_step m n h]
    refine ⟨ih.2, ?_⟩
    obtain ⟨q, e⟩ := mod_spec n m h
    have h2 : Nat.gcd (n % m) m ∣ m * q + n % m :=
      ndvd_add (ndvd_trans ih.2 (ndvd_mul_right m q)) ih.1
    rw [← e] at h2; exact h2

theorem dvd_gcd {k m n : Nat} (h1 : k ∣ m) (h2 : k ∣ n) : k ∣ Nat.gcd m n := by
  induction m, n using gcd_ind with
  | h0 n => rw [gcd_zero_left]; exact h2
  | h1 m n h ih =>
    rw [gcd_step m n h]
    obtain ⟨q, e⟩ := mod_spec n m h
    rw [e] at h2
    exact ih (ndvd_add_cancel (ndvd_trans h1 (ndvd_mul_right m q)) h2) h1

theorem gcd_comm (m n : Nat) : Nat.gcd m n = Nat.gcd n m :=
  ndvd_antisymm (dvd_gcd (gcd_dvd m n).2 (gcd_dvd m n).1) (dvd_gcd (gcd_dvd n m).2 (gcd_dvd n m).1)

theorem gcd_mul_left {k : Nat} (hk : 0 < k) (m n : Nat) :
    Nat.gcd (k * m) (k * n) = k * Nat.gcd m n := by
  induction m, n using gcd_ind with
  | h0 n => rw [Nat.mul_zero, gcd_zero_left, gcd_zero_left]
  | h1 m n h ih =>
    rw [gcd_step m n h, gcd_step (k*m) (k*n) (Nat.mul_pos hk h), ← ih]
    have e : (k * n) % (k * m) = k * (n % m) := by
      obtain ⟨q, e⟩ := mod_spec n m h
      refine mod_unique (q := q) (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n h) hk) ?_
      rw [nmul_assoc, ← Nat.mul_add, ← e]
    rw [e]

 
theorem coprime_dvd {a b c : Nat} (h : Nat.gcd a b = 1) (hd : a ∣ b * c) : a ∣ c := by
  cases Nat.eq_zero_or_pos c with
  | inl hc => rw [hc]; exact ndvd_zero a
  | inr hc =>
    have h1 : a ∣ Nat.gcd (c * a) (c * b) :=
      dvd_gcd (ndvd_mul_left a c) (by rw [Nat.mul_comm c b]; exact hd)
    rw [gcd_mul_left hc, h, Nat.mul_one] at h1
    exact h1

theorem gcd_pos_right (m : Nat) {n : Nat} (hn : 0 < n) : 0 < Nat.gcd m n := by
  cases Nat.eq_zero_or_pos (Nat.gcd m n) with
  | inr h => exact h
  | inl h =>
    obtain ⟨x, hx⟩ := (gcd_dvd m n).2
    rw [h, Nat.zero_mul] at hx
    rw [hx] at hn; exact absurd hn (Nat.lt_irrefl 0)

theorem gcd_div_coprime (m : Nat) {n : Nat} (hn : 0 < n) :
    Nat.gcd (m / Nat.gcd m n) (n / Nat.gcd m n) = 1 := by
  have hg : 0 < Nat.gcd m n := gcd_pos_right m hn
  obtain ⟨x, hx⟩ := (gcd_dvd m n).1
  obtain ⟨y, hy⟩ := (gcd_dvd m n).2
  have e1 : m / Nat.gcd m n = x := by
    have h := mul_div_self x hg
    rw [← hx] at h; exact h
  have e2 : n / Nat.gcd m n = y := by
    have h := mul_div_self y hg
    rw [← hy] at h; exact h
  rw [e1, e2]
  have h1 : Nat.gcd m n * Nat.gcd x y = Nat.gcd m n * 1 := by
    rw [← gcd_mul_left hg, ← hx, ← hy, Nat.mul_one]
  exact nmul_left_cancel hg h1

theorem mul_div_cancel_dvd {g m : Nat} (hg : 0 < g) (h : g ∣ m) : g * (m / g) = m := by
  obtain ⟨x, hx⟩ := h
  rw [hx, mul_div_self x hg]

theorem gcd_one_right (n : Nat) : Nat.gcd n 1 = 1 :=
  ndvd_antisymm (gcd_dvd n 1).2 ⟨_, (Nat.one_mul _).symm⟩

 

 
abbrev fz {n : Nat} : Fin (n+1) := ⟨0, Nat.succ_pos n⟩

theorem fin_cases0 {n : Nat} (i : Fin (n+1)) : i = fz ∨ ∃ j : Fin n, i = j.succ :=
  match i with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨k+1, h⟩ => Or.inr ⟨⟨k, Nat.lt_of_succ_lt_succ h⟩, rfl⟩

theorem fz_ne_succ {n : Nat} (j : Fin n) : (fz : Fin (n+1)) ≠ j.succ := by
  intro h
  have h1 : (0 : Nat) = j.val + 1 := congrArg Fin.val h
  exact absurd h1 (Nat.ne_of_lt (Nat.succ_pos _))

theorem succ_ne_fz {n : Nat} (j : Fin n) : j.succ ≠ (fz : Fin (n+1)) := fun h => fz_ne_succ j h.symm

theorem fin_succ_inj {n : Nat} {i j : Fin n} (h : i.succ = j.succ) : i = j := by
  have h1 : i.val + 1 = j.val + 1 := congrArg Fin.val h
  exact Fin.ext (Nat.succ.inj h1)

theorem succ_ne_succ {n : Nat} {i j : Fin n} (h : i ≠ j) : i.succ ≠ j.succ :=
  fun e => h (fin_succ_inj e)

 
def fcons {α : Type} {n : Nat} (a : α) (f : Fin n → α) : Fin (n+1) → α
  | ⟨0, _⟩ => a
  | ⟨k+1, h⟩ => f ⟨k, Nat.lt_of_succ_lt_succ h⟩

theorem fcons_zero {α : Type} {n : Nat} (a : α) (f : Fin n → α) : fcons a f fz = a := rfl

theorem fcons_succ {α : Type} {n : Nat} (a : α) (f : Fin n → α) (i : Fin n) :
    fcons a f i.succ = f i := rfl

 
theorem fin_choice {α : Type} : ∀ {n : Nat} {p : Fin n → α → Prop},
    (∀ i, ∃ a, p i a) → ∃ f : Fin n → α, ∀ i, p i (f i)
  | 0, _, _ => ⟨fun i => i.elim0, fun i => i.elim0⟩
  | n+1, p, h => by
    obtain ⟨a, ha⟩ := h fz
    obtain ⟨f, hf⟩ := fin_choice (p := fun i a => p i.succ a) (fun i => h i.succ)
    refine ⟨fcons a f, fun i => ?_⟩
    cases fin_cases0 i with
    | inl e => rw [e]; exact ha
    | inr e => obtain ⟨j, e⟩ := e; rw [e]; exact hf j

 
theorem fin_or : ∀ {n : Nat} {p q : Fin n → Prop},
    (∀ i, p i ∨ q i) → (∀ i, p i) ∨ ∃ i, q i
  | 0, _, _, _ => Or.inl (fun i => i.elim0)
  | n+1, p, q, h => by
    cases h fz with
    | inr h0 => exact Or.inr ⟨_, h0⟩
    | inl h0 =>
      cases fin_or (p := fun i => p i.succ) (q := fun i => q i.succ) (fun i => h i.succ) with
      | inr h1 => obtain ⟨i, hi⟩ := h1; exact Or.inr ⟨_, hi⟩
      | inl h1 =>
        refine Or.inl (fun i => ?_)
        cases fin_cases0 i with
        | inl e => rw [e]; exact h0
        | inr e => obtain ⟨j, e⟩ := e; rw [e]; exact h1 j

theorem fin_em {n : Nat} (p : Fin n → Prop) [∀ i, Decidable (p i)] :
    (∀ i, p i) ∨ ∃ i, ¬ p i :=
  fin_or (fun i => Decidable.em (p i))

theorem fin_em' {n : Nat} (p : Fin n → Prop) [∀ i, Decidable (p i)] :
    (∃ i, p i) ∨ ∀ i, ¬ p i := by
  cases fin_or (p := fun i => ¬ p i) (q := p) (fun i => (Decidable.em (p i)).symm) with
  | inl h => exact Or.inr h
  | inr h => exact Or.inl h

 
def skip {n : Nat} (c : Fin (n+1)) (j : Fin n) : Fin (n+1) :=
  if j.val < c.val then ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ else j.succ

theorem skip_surj {n : Nat} (c i : Fin (n+1)) (h : i ≠ c) : ∃ j : Fin n, skip c j = i := by
  have hv : i.val ≠ c.val := fun e => h (Fin.ext e)
  cases Nat.lt_or_ge i.val c.val with
  | inl hl =>
    refine ⟨⟨i.val, Nat.lt_of_lt_of_le hl (Nat.le_of_lt_succ c.isLt)⟩, ?_⟩
    unfold skip
    rw [ite_eq_left hl]
  | inr hg =>
    have hlt : c.val < i.val := Nat.lt_of_le_of_ne hg (fun e => hv e.symm)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt))
    have hkn : k < n := Nat.lt_of_succ_lt_succ (by rw [← hk]; exact i.isLt)
    refine ⟨⟨k, hkn⟩, ?_⟩
    unfold skip
    have hn : ¬ (k < c.val) := by
      intro hc
      rw [hk] at hlt
      exact absurd (Nat.lt_of_lt_of_le hc (Nat.le_of_lt_succ hlt)) (Nat.lt_irrefl _)
    rw [ite_eq_right hn]
    exact Fin.ext hk.symm

 
theorem pigeon : ∀ {n m : Nat} (f : Fin m → Fin n), (∀ i j, f i = f j → i = j) → m ≤ n
  | 0, 0, _, _ => Nat.le_refl 0
  | 0, _+1, f, _ => (f fz).elim0
  | _+1, 0, _, _ => Nat.zero_le _
  | n+1, m+1, f, hf => by
    have h : ∀ i : Fin m, ∃ j : Fin n, skip (f fz) j = f i.succ :=
      fun i => skip_surj _ _ (fun e => succ_ne_fz i (hf _ _ e))
    obtain ⟨g, hg⟩ := fin_choice h
    refine Nat.succ_le_succ (pigeon g (fun i j e => ?_))
    refine fin_succ_inj (hf _ _ ?_)
    rw [← hg i, ← hg j, e]

end CodeLab

end

 
section


set_option genInjectivity false
set_option genCtorIdx false

namespace CodeLab

 

 
abbrev sn (m n : Nat) : Int := Int.subNatNat m n

theorem sn_succ (m n : Nat) : sn (m+1) (n+1) = sn m n := by
  show Int.subNatNat (m+1) (n+1) = Int.subNatNat m n
  unfold Int.subNatNat
  rw [Nat.succ_sub_succ, Nat.succ_sub_succ]

theorem sn_shift (k m n : Nat) : sn (k+m) (k+n) = sn m n := by
  induction k with
  | zero => rw [Nat.zero_add, Nat.zero_add]
  | succ k ih => rw [Nat.succ_add, Nat.succ_add, Nat.succ_eq_add_one, Nat.succ_eq_add_one, sn_succ, ih]

theorem sn_zero (m : Nat) : sn m 0 = Int.ofNat m := by
  show Int.subNatNat m 0 = _
  unfold Int.subNatNat
  rw [Nat.zero_sub]; rfl

theorem sn_pos (n k : Nat) : sn (n+k) n = Int.ofNat k := (sn_shift n k 0).trans (sn_zero k)

theorem sn_negv (m k : Nat) : sn m (m+(k+1)) = Int.negSucc k := sn_shift m 0 (k+1)

theorem sn_congr {m n p q : Nat} (h : m + q = p + n) : sn m n = sn p q := by
  rw [← sn_shift q m n, ← sn_shift n p q, Nat.add_comm q m, h, Nat.add_comm p n, Nat.add_comm q n]

theorem sn_rep (a : Int) : ∃ m n, a = sn m n := by
  cases a with
  | ofNat m => exact ⟨m, 0, (sn_zero m).symm⟩
  | negSucc n => exact ⟨0, n+1, rfl⟩

theorem nat_split (m n : Nat) : (∃ k, m = n + k) ∨ (∃ k, n = m + (k+1)) := by
  cases Nat.lt_or_ge m n with
  | inl h =>
    obtain ⟨k, hk⟩ := Nat.le.dest h
    exact Or.inr ⟨k, by rw [← hk, Nat.succ_add]; rfl⟩
  | inr h =>
    obtain ⟨k, hk⟩ := Nat.le.dest h
    exact Or.inl ⟨k, hk.symm⟩

theorem sn_add (a b c d : Nat) : sn a b + sn c d = sn (a+c) (b+d) := by
  cases nat_split a b with
  | inl h =>
    obtain ⟨k, rfl⟩ := h
    cases nat_split c d with
    | inl h' =>
      obtain ⟨l, rfl⟩ := h'
      rw [sn_pos, sn_pos, Nat.add_add_add_comm, sn_pos]; rfl
    | inr h' =>
      obtain ⟨l, rfl⟩ := h'
      rw [sn_pos, sn_negv]
      show sn k (l+1) = _
      apply sn_congr
      rw [Nat.add_left_comm k b, ← Nat.add_assoc k c, Nat.add_comm k c, Nat.add_assoc c k,
        Nat.add_assoc (b+k) c, Nat.add_assoc b k, Nat.add_left_comm k c]
  | inr h =>
    obtain ⟨k, rfl⟩ := h
    cases nat_split c d with
    | inl h' =>
      obtain ⟨l, rfl⟩ := h'
      rw [sn_negv, sn_pos]
      show sn l (k+1) = _
      apply sn_congr
      rw [Nat.add_assoc a, Nat.add_left_comm l a, Nat.add_assoc a, Nat.add_comm (k+1) d,
        ← Nat.add_assoc l d, Nat.add_comm l d]
    | inr h' =>
      obtain ⟨l, rfl⟩ := h'
      rw [sn_negv, sn_negv, Nat.add_add_add_comm]
      show Int.negSucc (k+l+1) = _
      have e : (k+1) + (l+1) = (k+l+1)+1 := by rw [Nat.add_add_add_comm]
      rw [e, sn_negv]

theorem neg_sn (a b : Nat) : -(sn a b) = sn b a := by
  cases nat_split a b with
  | inl h =>
    obtain ⟨k, rfl⟩ := h
    rw [sn_pos]
    cases k with
    | zero => exact (sn_pos b 0).symm
    | succ k => rw [sn_negv]; rfl
  | inr h => obtain ⟨k, rfl⟩ := h; rw [sn_negv, sn_pos]; rfl

theorem zadd_comm (a b : Int) : a + b = b + a := by
  obtain ⟨m, n, rfl⟩ := sn_rep a
  obtain ⟨p, q, rfl⟩ := sn_rep b
  rw [sn_add, sn_add, Nat.add_comm m, Nat.add_comm n]

theorem zadd_assoc (a b c : Int) : a + b + c = a + (b + c) := by
  obtain ⟨m, n, rfl⟩ := sn_rep a
  obtain ⟨p, q, rfl⟩ := sn_rep b
  obtain ⟨r, s, rfl⟩ := sn_rep c
  rw [sn_add, sn_add, sn_add, sn_add, Nat.add_assoc, Nat.add_assoc]

theorem zzero_add (a : Int) : 0 + a = a := by rw [zadd_comm, Int.add_zero]

theorem zneg_add (a : Int) : -a + a = 0 := by
  obtain ⟨m, n, rfl⟩ := sn_rep a
  rw [neg_sn, sn_add, Nat.add_comm n m]
  exact sn_pos (m+n) 0

 
theorem zsign (a : Int) : (∃ n : Nat, a = Int.ofNat n) ∨ (∃ n : Nat, a = -Int.ofNat (n+1)) := by
  cases a with
  | ofNat m => exact Or.inl ⟨m, rfl⟩
  | negSucc n => exact Or.inr ⟨n, rfl⟩

theorem zmul_comm (a b : Int) : a * b = b * a := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact congrArg Int.ofNat (Nat.mul_comm m n)
    | negSucc n => exact congrArg Int.negOfNat (Nat.mul_comm m (n+1))
  | negSucc m =>
    cases b with
    | ofNat n => exact congrArg Int.negOfNat (Nat.mul_comm (m+1) n)
    | negSucc n => exact congrArg Int.ofNat (Nat.mul_comm (m+1) (n+1))

theorem negOfNat_eq (n : Nat) : Int.negOfNat n = -(Int.ofNat n) := by cases n <;> rfl

theorem zneg_mul (a b : Int) : -a * b = -(a * b) := by
  cases a with
  | ofNat m =>
    cases m with
    | zero =>
      cases b with
      | ofNat n =>
        show Int.ofNat (0 * n) = -(Int.ofNat (0 * n))
        rw [Nat.zero_mul]; rfl
      | negSucc n =>
        show Int.negOfNat (0 * (n+1)) = -(Int.negOfNat (0 * (n+1)))
        rw [Nat.zero_mul]; rfl
    | succ m =>
      cases b with
      | ofNat n => exact negOfNat_eq _
      | negSucc n =>
        show Int.ofNat ((m+1) * (n+1)) = -(Int.negOfNat ((m+1) * (n+1)))
        rw [negOfNat_eq, Int.neg_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      show Int.ofNat ((m+1) * n) = -(Int.negOfNat ((m+1) * n))
      rw [negOfNat_eq, Int.neg_neg]
    | negSucc n =>
      show Int.negOfNat ((m+1) * (n+1)) = -(Int.ofNat ((m+1) * (n+1)))
      exact negOfNat_eq _

theorem zmul_neg (a b : Int) : a * -b = -(a * b) := by
  rw [zmul_comm, zneg_mul, zmul_comm]

theorem zneg_add_distrib (a b : Int) : -(a + b) = -a + -b := by
  obtain ⟨m, n, rfl⟩ := sn_rep a
  obtain ⟨p, q, rfl⟩ := sn_rep b
  rw [sn_add, neg_sn, neg_sn, neg_sn, sn_add]

theorem zsucc_mul (m : Nat) (a : Int) : Int.ofNat (m+1) * a = Int.ofNat m * a + a := by
  cases a with
  | ofNat n => exact congrArg Int.ofNat (Nat.succ_mul m n)
  | negSucc n =>
    show Int.negOfNat ((m+1) * (n+1)) = Int.negOfNat (m * (n+1)) + Int.negSucc n
    rw [Nat.succ_mul]
    cases m * (n+1) with
    | zero => rw [Nat.zero_add]; rfl
    | succ k =>
      show Int.negSucc (k+1+n) = Int.negSucc (k+n+1)
      rw [Nat.add_right_comm]

theorem zofNat_mul_add (m : Nat) (a b : Int) :
    Int.ofNat m * (a + b) = Int.ofNat m * a + Int.ofNat m * b := by
  have h0 : ∀ x : Int, Int.ofNat 0 * x = 0 := by
    intro x
    cases x with
    | ofNat n => show Int.ofNat (0 * n) = 0; rw [Nat.zero_mul]; rfl
    | negSucc n => show Int.negOfNat (0 * (n+1)) = 0; rw [Nat.zero_mul]; rfl
  induction m with
  | zero => rw [h0, h0, h0]; rfl
  | succ m ih =>
    rw [zsucc_mul, zsucc_mul, zsucc_mul, ih, zadd_assoc, zadd_assoc]
    rw [← zadd_assoc (Int.ofNat m * b) a b, zadd_comm (Int.ofNat m * b) a, zadd_assoc a]

theorem zmul_add (a b c : Int) : a * (b + c) = a * b + a * c := by
  cases zsign a with
  | inl h => obtain ⟨m, rfl⟩ := h; exact zofNat_mul_add m b c
  | inr h =>
    obtain ⟨m, rfl⟩ := h
    rw [zneg_mul, zneg_mul, zneg_mul, zofNat_mul_add, zneg_add_distrib]

theorem zadd_mul (a b c : Int) : (a + b) * c = a * c + b * c := by
  rw [zmul_comm, zmul_add, zmul_comm c a, zmul_comm c b]

theorem zmul_assoc (a b c : Int) : a * b * c = a * (b * c) := by
  have pos : ∀ (l m n : Nat), Int.ofNat l * Int.ofNat m * Int.ofNat n
      = Int.ofNat l * (Int.ofNat m * Int.ofNat n) :=
    fun l m n => congrArg Int.ofNat (nmul_assoc l m n)
  cases zsign a with
  | inl ha =>
    obtain ⟨l, rfl⟩ := ha
    cases zsign b with
    | inl hb =>
      obtain ⟨m, rfl⟩ := hb
      cases zsign c with
      | inl hc => obtain ⟨n, rfl⟩ := hc; exact pos l m n
      | inr hc => obtain ⟨n, rfl⟩ := hc; rw [zmul_neg, zmul_neg, zmul_neg, pos]
    | inr hb =>
      obtain ⟨m, rfl⟩ := hb
      cases zsign c with
      | inl hc => obtain ⟨n, rfl⟩ := hc; rw [zmul_neg, zneg_mul, zneg_mul, zmul_neg, pos]
      | inr hc =>
        obtain ⟨n, rfl⟩ := hc
        rw [zmul_neg, zmul_neg, zneg_mul, zneg_mul, zmul_neg, zmul_neg, zmul_neg, pos]
  | inr ha =>
    obtain ⟨l, rfl⟩ := ha
    rw [zneg_mul, zneg_mul, zneg_mul]
    cases zsign b with
    | inl hb =>
      obtain ⟨m, rfl⟩ := hb
      cases zsign c with
      | inl hc => obtain ⟨n, rfl⟩ := hc; rw [pos]
      | inr hc => obtain ⟨n, rfl⟩ := hc; rw [zmul_neg, zmul_neg, zmul_neg, pos]
    | inr hb =>
      obtain ⟨m, rfl⟩ := hb
      cases zsign c with
      | inl hc => obtain ⟨n, rfl⟩ := hc; rw [zmul_neg, zneg_mul, zneg_mul, zmul_neg, pos]
      | inr hc =>
        obtain ⟨n, rfl⟩ := hc
        rw [zmul_neg, zmul_neg, zneg_mul, zneg_mul, zmul_neg, zmul_neg, zmul_neg, pos]

theorem zone_mul (a : Int) : 1 * a = a := by
  cases a with
  | ofNat n => exact congrArg Int.ofNat (Nat.one_mul n)
  | negSucc n =>
    show Int.negOfNat (1 * (n+1)) = Int.negSucc n
    rw [Nat.one_mul]; rfl

 

 
class CRing (R : Type) [Add R] [Mul R] [Neg R] [Sub R] [∀ n, OfNat R n] : Prop where
  add_comm : ∀ a b : R, a + b = b + a
  add_assoc : ∀ a b c : R, a + b + c = a + (b + c)
  zero_add : ∀ a : R, 0 + a = a
  neg_add : ∀ a : R, -a + a = 0
  sub_eq : ∀ a b : R, a - b = a + -b
  mul_comm : ∀ a b : R, a * b = b * a
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  one_mul : ∀ a : R, 1 * a = a
  add_mul : ∀ a b c : R, (a + b) * c = a * c + b * c
  nat_succ : ∀ n : Nat, (OfNat.ofNat (n+1) : R) = OfNat.ofNat n + 1

instance : CRing Int where
  add_comm := zadd_comm
  add_assoc := zadd_assoc
  zero_add := zzero_add
  neg_add := zneg_add
  sub_eq := fun _ _ => rfl
  mul_comm := zmul_comm
  mul_assoc := zmul_assoc
  one_mul := zone_mul
  add_mul := zadd_mul
  nat_succ := fun _ => rfl

section
variable {R : Type} [Add R] [Mul R] [Neg R] [Sub R] [∀ n, OfNat R n] [CRing R]

theorem radd_zero (a : R) : a + 0 = a := by rw [CRing.add_comm, CRing.zero_add]

theorem radd_neg (a : R) : a + -a = 0 := by rw [CRing.add_comm, CRing.neg_add]

theorem radd_left_comm (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← CRing.add_assoc, CRing.add_comm a b, CRing.add_assoc]

theorem radd_add_add_comm (a b c d : R) : a + b + (c + d) = a + c + (b + d) := by
  rw [CRing.add_assoc, radd_left_comm b c d, ← CRing.add_assoc]

theorem radd_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  rw [← CRing.zero_add b, ← CRing.neg_add a, CRing.add_assoc, h, ← CRing.add_assoc,
    CRing.neg_add, CRing.zero_add]

theorem rneg_unique {a b : R} (h : a + b = 0) : b = -a :=
  radd_left_cancel (h.trans (radd_neg a).symm)

theorem rneg_neg (a : R) : - -a = a := (rneg_unique (CRing.neg_add a)).symm

theorem rneg_zero : -(0 : R) = 0 := (rneg_unique (CRing.zero_add 0)).symm

theorem rneg_add (a b : R) : -(a + b) = -a + -b := by
  refine (rneg_unique ?_).symm
  rw [radd_add_add_comm, radd_neg, radd_neg, CRing.zero_add]

theorem rmul_add (a b c : R) : a * (b + c) = a * b + a * c := by
  rw [CRing.mul_comm, CRing.add_mul, CRing.mul_comm b, CRing.mul_comm c]

theorem rzero_mul (a : R) : 0 * a = 0 := by
  have h : (0 : R) * a + 0 * a = 0 * a + 0 := by
    rw [← CRing.add_mul, CRing.zero_add, radd_zero]
  exact radd_left_cancel h

theorem rmul_zero (a : R) : a * 0 = 0 := by rw [CRing.mul_comm, rzero_mul]

theorem rmul_one (a : R) : a * 1 = a := by rw [CRing.mul_comm, CRing.one_mul]

theorem rneg_mul (a b : R) : -a * b = -(a * b) := by
  refine rneg_unique ?_
  rw [← CRing.add_mul, radd_neg, rzero_mul]

theorem rmul_neg (a b : R) : a * -b = -(a * b) := by
  rw [CRing.mul_comm, rneg_mul, CRing.mul_comm]

theorem rmul_left_comm (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← CRing.mul_assoc, CRing.mul_comm a b, CRing.mul_assoc]

theorem rsub_self (a : R) : a - a = 0 := by rw [CRing.sub_eq, radd_neg]

theorem req_of_sub_zero {a b : R} (h : a - b = 0) : a = b := by
  rw [CRing.sub_eq] at h
  have h1 : -b + a = 0 := by rw [CRing.add_comm]; exact h
  exact (rneg_unique h1).trans (rneg_neg b)

 

 
abbrev nc (n : Nat) : R := OfNat.ofNat n

theorem nc_add (m n : Nat) : (nc (m + n) : R) = nc m + nc n := by
  induction n with
  | zero => exact (radd_zero _).symm
  | succ n ih =>
    show (nc (m + n + 1) : R) = nc m + nc (n + 1)
    have h1 : (nc (m + n + 1) : R) = nc (m + n) + 1 := CRing.nat_succ (m + n)
    have h2 : (nc (n + 1) : R) = nc n + 1 := CRing.nat_succ n
    rw [h1, h2, ih, CRing.add_assoc]

theorem nc_mul (m n : Nat) : (nc (m * n) : R) = nc m * nc n := by
  induction n with
  | zero => exact (rmul_zero _).symm
  | succ n ih =>
    have h2 : (nc (n + 1) : R) = nc n + 1 := CRing.nat_succ n
    show (nc (m * (n + 1)) : R) = nc m * nc (n + 1)
    rw [Nat.mul_succ, nc_add, ih, h2, rmul_add, rmul_one]

 
noncomputable def zc : Int → R
  | .ofNat n => nc n
  | .negSucc n => -(nc (n+1))

theorem zc_sn (m n : Nat) : (zc (sn m n) : R) = nc m + -(nc n) := by
  cases nat_split m n with
  | inl h =>
    obtain ⟨k, rfl⟩ := h
    rw [sn_pos, nc_add, CRing.add_comm (nc n), CRing.add_assoc, radd_neg, radd_zero]; rfl
  | inr h =>
    obtain ⟨k, rfl⟩ := h
    rw [sn_negv, nc_add, rneg_add, ← CRing.add_assoc, radd_neg, CRing.zero_add]; rfl

theorem zc_add (a b : Int) : (zc (a + b) : R) = zc a + zc b := by
  obtain ⟨m, n, rfl⟩ := sn_rep a
  obtain ⟨p, q, rfl⟩ := sn_rep b
  rw [sn_add, zc_sn, zc_sn, zc_sn, nc_add, nc_add, rneg_add, radd_add_add_comm]

theorem zc_neg (a : Int) : (zc (-a) : R) = -(zc a) := by
  obtain ⟨m, n, rfl⟩ := sn_rep a
  rw [neg_sn, zc_sn, zc_sn, rneg_add, rneg_neg, CRing.add_comm]

theorem zc_mul (a b : Int) : (zc (a * b) : R) = zc a * zc b := by
  have pos : ∀ m n : Nat, (zc (Int.ofNat m * Int.ofNat n) : R)
      = zc (Int.ofNat m) * zc (Int.ofNat n) := fun m n => nc_mul m n
  cases zsign a with
  | inl ha =>
    obtain ⟨m, rfl⟩ := ha
    cases zsign b with
    | inl hb => obtain ⟨n, rfl⟩ := hb; exact pos m n
    | inr hb => obtain ⟨n, rfl⟩ := hb; rw [zmul_neg, zc_neg, zc_neg, pos, rmul_neg]
  | inr ha =>
    obtain ⟨m, rfl⟩ := ha
    cases zsign b with
    | inl hb => obtain ⟨n, rfl⟩ := hb; rw [zneg_mul, zc_neg, zc_neg, pos, rneg_mul]
    | inr hb =>
      obtain ⟨n, rfl⟩ := hb
      rw [zneg_mul, zmul_neg, zc_neg, zc_neg, zc_neg, zc_neg, pos, rneg_mul, rmul_neg]

end

 

 
inductive Ex where
  | var (i : Nat)
  | num (k : Nat)
  | add (a b : Ex)
  | mul (a b : Ex)
  | neg (a : Ex)
  | sub (a b : Ex)

 
abbrev Mono := List Nat

 
abbrev Poly := List (Mono × Int)

 
noncomputable def cmpM : Mono → Mono → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: s, b :: t => if a = b then cmpM s t else if a < b then .lt else .gt

theorem cmpM_eq : ∀ (s t : Mono), cmpM s t = .eq → s = t
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: s, b :: t, h => by
    by_cases e : a = b
    · have h1 : cmpM (a :: s) (b :: t) = cmpM s t := ite_eq_left e
      rw [h1] at h
      rw [e, cmpM_eq s t h]
    · have h1 : cmpM (a :: s) (b :: t) = if a < b then .lt else .gt := ite_eq_right e
      rw [h1] at h
      by_cases l : a < b
      · rw [ite_eq_left l] at h; cases h
      · rw [ite_eq_right l] at h; cases h

 
noncomputable def insV (i : Nat) : Mono → Mono
  | [] => [i]
  | j :: s => if i ≤ j then i :: j :: s else j :: insV i s

 
noncomputable def mulM : Mono → Mono → Mono
  | [], t => t
  | i :: s, t => insV i (mulM s t)

 
noncomputable def addT (m : Mono) (c : Int) : Poly → Poly
  | [] => [(m, c)]
  | (m', c') :: p =>
    match cmpM m m' with
    | .lt => (m, c) :: (m', c') :: p
    | .eq => if c + c' = 0 then p else (m', c + c') :: p
    | .gt => (m', c') :: addT m c p

noncomputable def addP : Poly → Poly → Poly
  | [], q => q
  | (m, c) :: p, q => addT m c (addP p q)

noncomputable def mulT (m : Mono) (c : Int) : Poly → Poly
  | [] => []
  | (m', c') :: p => addT (mulM m m') (c * c') (mulT m c p)

noncomputable def mulP : Poly → Poly → Poly
  | [], _ => []
  | (m, c) :: p, q => addP (mulT m c q) (mulP p q)

noncomputable def negP : Poly → Poly
  | [] => []
  | (m, c) :: p => (m, -c) :: negP p

noncomputable def Ex.norm : Ex → Poly
  | .var i => [([i], 1)]
  | .num k => if k = 0 then [] else [([], Int.ofNat k)]
  | .add a b => addP a.norm b.norm
  | .mul a b => mulP a.norm b.norm
  | .neg a => negP a.norm
  | .sub a b => addP a.norm (negP b.norm)

 
noncomputable def Ex.same (a b : Ex) : Bool :=
  match (Ex.sub a b).norm with
  | [] => true
  | _ :: _ => false

 

section
variable {R : Type} [Add R] [Mul R] [Neg R] [Sub R] [∀ n, OfNat R n]

 
noncomputable def look : List R → Nat → R
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, i+1 => look l i

noncomputable def Ex.eval (ρ : List R) : Ex → R
  | .var i => look ρ i
  | .num k => OfNat.ofNat k
  | .add a b => a.eval ρ + b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ
  | .neg a => -(a.eval ρ)
  | .sub a b => a.eval ρ - b.eval ρ

noncomputable def evM (ρ : List R) : Mono → R
  | [] => 1
  | i :: s => look ρ i * evM ρ s

noncomputable def evP (ρ : List R) : Poly → R
  | [] => 0
  | (m, c) :: p => zc c * evM ρ m + evP ρ p

variable [CRing R] (ρ : List R)

theorem evM_insV (i : Nat) (s : Mono) : evM ρ (insV i s) = look ρ i * evM ρ s := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    show evM ρ (if i ≤ j then i :: j :: s else j :: insV i s) = _
    by_cases h : i ≤ j
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h]
      show look ρ j * evM ρ (insV i s) = look ρ i * (look ρ j * evM ρ s)
      rw [ih, rmul_left_comm]

theorem evM_mulM (s t : Mono) : evM ρ (mulM s t) = evM ρ s * evM ρ t := by
  induction s with
  | nil => exact (CRing.one_mul _).symm
  | cons i s ih =>
    show evM ρ (insV i (mulM s t)) = look ρ i * evM ρ s * evM ρ t
    rw [evM_insV, ih, CRing.mul_assoc]

theorem evP_addT (m : Mono) (c : Int) (p : Poly) :
    evP ρ (addT m c p) = zc c * evM ρ m + evP ρ p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨m', c'⟩ := t
    show evP ρ (match cmpM m m' with
      | .lt => (m, c) :: (m', c') :: p
      | .eq => if c + c' = 0 then p else (m', c + c') :: p
      | .gt => (m', c') :: addT m c p) = zc c * evM ρ m + (zc c' * evM ρ m' + evP ρ p)
    cases h : cmpM m m' with
    | lt => rfl
    | eq =>
      have e := cmpM_eq m m' h
      show evP ρ (if c + c' = 0 then p else (m', c + c') :: p) = _
      rw [e, ← CRing.add_assoc, ← CRing.add_mul, ← zc_add]
      by_cases h0 : c + c' = 0
      · rw [ite_eq_left h0, h0]
        show _ = (0 : R) * _ + _
        rw [rzero_mul, CRing.zero_add]
      · rw [ite_eq_right h0]; rfl
    | gt =>
      show zc c' * evM ρ m' + evP ρ (addT m c p) = _
      rw [ih, radd_left_comm]

theorem evP_addP (p q : Poly) : evP ρ (addP p q) = evP ρ p + evP ρ q := by
  induction p with
  | nil => exact (CRing.zero_add _).symm
  | cons t p ih =>
    obtain ⟨m, c⟩ := t
    show evP ρ (addT m c (addP p q)) = zc c * evM ρ m + evP ρ p + evP ρ q
    rw [evP_addT, ih, CRing.add_assoc]

theorem evP_mulT (m : Mono) (c : Int) (p : Poly) :
    evP ρ (mulT m c p) = zc c * evM ρ m * evP ρ p := by
  induction p with
  | nil => exact (rmul_zero _).symm
  | cons t p ih =>
    obtain ⟨m', c'⟩ := t
    show evP ρ (addT (mulM m m') (c * c') (mulT m c p))
      = zc c * evM ρ m * (zc c' * evM ρ m' + evP ρ p)
    rw [evP_addT, ih, evM_mulM, zc_mul, rmul_add, CRing.mul_assoc, CRing.mul_assoc,
      CRing.mul_assoc, rmul_left_comm (zc c') (evM ρ m)]

theorem evP_mulP (p q : Poly) : evP ρ (mulP p q) = evP ρ p * evP ρ q := by
  induction p with
  | nil => exact (rzero_mul _).symm
  | cons t p ih =>
    obtain ⟨m, c⟩ := t
    show evP ρ (addP (mulT m c q) (mulP p q)) = (zc c * evM ρ m + evP ρ p) * evP ρ q
    rw [evP_addP, ih, evP_mulT, CRing.add_mul]

theorem evP_negP (p : Poly) : evP ρ (negP p) = -(evP ρ p) := by
  induction p with
  | nil => exact rneg_zero.symm
  | cons t p ih =>
    obtain ⟨m, c⟩ := t
    show zc (-c) * evM ρ m + evP ρ (negP p) = -(zc c * evM ρ m + evP ρ p)
    rw [ih, zc_neg, rneg_mul, rneg_add]

theorem Ex.norm_sound (e : Ex) : evP ρ e.norm = e.eval ρ := by
  induction e with
  | var i =>
    show zc 1 * (look ρ i * 1) + 0 = look ρ i
    have h : (zc 1 : R) = 1 := rfl
    rw [h, CRing.one_mul, rmul_one, radd_zero]
  | num k =>
    show evP ρ (if k = 0 then [] else [([], Int.ofNat k)]) = OfNat.ofNat k
    by_cases h : k = 0
    · rw [ite_eq_left h, h]; rfl
    · rw [ite_eq_right h]
      show (nc k : R) * 1 + 0 = _
      rw [rmul_one, radd_zero]
  | add a b iha ihb =>
    show evP ρ (addP a.norm b.norm) = a.eval ρ + b.eval ρ
    rw [evP_addP, iha, ihb]
  | mul a b iha ihb =>
    show evP ρ (mulP a.norm b.norm) = a.eval ρ * b.eval ρ
    rw [evP_mulP, iha, ihb]
  | neg a iha =>
    show evP ρ (negP a.norm) = -(a.eval ρ)
    rw [evP_negP, iha]
  | sub a b iha ihb =>
    show evP ρ (addP a.norm (negP b.norm)) = a.eval ρ - b.eval ρ
    rw [evP_addP, evP_negP, iha, ihb, CRing.sub_eq]

theorem Ex.same_sound {a b : Ex} (h : a.same b = true) : a.eval ρ = b.eval ρ := by
  have h1 : (Ex.sub a b).norm = [] := by
    unfold Ex.same at h
    cases hp : (Ex.sub a b).norm with
    | nil => rfl
    | cons t p => rw [hp] at h; cases h
  have h2 := Ex.norm_sound ρ (Ex.sub a b)
  rw [h1] at h2
  exact req_of_sub_zero h2.symm

end

 

section
variable {R : Type}

theorem app_assoc (a b c : List R) : a ++ b ++ c = a ++ (b ++ c) := by
  induction a with
  | nil => rfl
  | cons x a ih => exact congrArg (x :: ·) ih

theorem app_nil (a : List R) : a ++ [] = a := by
  induction a with
  | nil => rfl
  | cons x a ih => exact congrArg (x :: ·) ih

theorem ext_trans {ρ ρ1 ρ2 : List R} (h1 : ∃ t, ρ1 = ρ ++ t) (h2 : ∃ t, ρ2 = ρ1 ++ t) :
    ∃ t, ρ2 = ρ ++ t := by
  obtain ⟨s, rfl⟩ := h1
  obtain ⟨t, rfl⟩ := h2
  exact ⟨s ++ t, app_assoc _ _ _⟩

variable [Add R] [Mul R] [Neg R] [Sub R] [∀ n, OfNat R n]

 
class Idx (ρ : List R) (x : R) (i : outParam Nat) (ρ' : outParam (List R)) : Prop where
  ext : ∃ t, ρ' = ρ ++ t
  out : ∀ t, look (ρ' ++ t) i = x

instance idxNil (x : R) : Idx [] x 0 [x] := ⟨⟨[x], rfl⟩, fun _ => rfl⟩

instance (priority := low) idxThere (y x : R) (ρ ρ' : List R) (i : Nat) [h : Idx ρ x i ρ'] :
    Idx (y :: ρ) x (i+1) (y :: ρ') :=
  ⟨by obtain ⟨t, e⟩ := h.ext; exact ⟨t, congrArg (y :: ·) e⟩, fun t => h.out t⟩

instance idxHere (x : R) (ρ : List R) : Idx (x :: ρ) x 0 (x :: ρ) :=
  ⟨⟨[], (app_nil _).symm⟩, fun _ => rfl⟩

 
class Reify (ρ : List R) (x : R) (e : outParam Ex) (ρ' : outParam (List R)) : Prop where
  ext : ∃ t, ρ' = ρ ++ t
  out : ∀ t, e.eval (ρ' ++ t) = x

instance (priority := low) reifyAtom (ρ ρ' : List R) (x : R) (i : Nat) [h : Idx ρ x i ρ'] :
    Reify ρ x (.var i) ρ' := ⟨h.ext, h.out⟩

theorem out_mono {ρ1 ρ2 : List R} {x : R} {e : Ex} (h : ∀ t, e.eval (ρ1 ++ t) = x)
    (h2 : ∃ t, ρ2 = ρ1 ++ t) (t : List R) : e.eval (ρ2 ++ t) = x := by
  obtain ⟨s, rfl⟩ := h2
  rw [app_assoc]; exact h _

theorem reifyNum (ρ : List R) (k : Nat) : Reify ρ (OfNat.ofNat k : R) (.num k) ρ :=
  ⟨⟨[], (app_nil _).symm⟩, fun _ => rfl⟩


instance (ρ : List R) : Reify ρ (0 : R) (.num 0) ρ := reifyNum ρ 0
instance (ρ : List R) : Reify ρ (1 : R) (.num 1) ρ := reifyNum ρ 1
instance (ρ : List R) : Reify ρ (2 : R) (.num 2) ρ := reifyNum ρ 2
instance (ρ : List R) : Reify ρ (3 : R) (.num 3) ρ := reifyNum ρ 3
instance (ρ : List R) : Reify ρ (4 : R) (.num 4) ρ := reifyNum ρ 4

instance reifyAdd (ρ ρ1 ρ2 : List R) (x y : R) (a b : Ex) [h1 : Reify ρ x a ρ1]
    [h2 : Reify ρ1 y b ρ2] : Reify ρ (x + y) (.add a b) ρ2 :=
  ⟨ext_trans h1.ext h2.ext, fun t => by
    show a.eval _ + b.eval _ = _
    rw [out_mono h1.out h2.ext, h2.out]⟩

instance reifyMul (ρ ρ1 ρ2 : List R) (x y : R) (a b : Ex) [h1 : Reify ρ x a ρ1]
    [h2 : Reify ρ1 y b ρ2] : Reify ρ (x * y) (.mul a b) ρ2 :=
  ⟨ext_trans h1.ext h2.ext, fun t => by
    show a.eval _ * b.eval _ = _
    rw [out_mono h1.out h2.ext, h2.out]⟩

instance reifySub (ρ ρ1 ρ2 : List R) (x y : R) (a b : Ex) [h1 : Reify ρ x a ρ1]
    [h2 : Reify ρ1 y b ρ2] : Reify ρ (x - y) (.sub a b) ρ2 :=
  ⟨ext_trans h1.ext h2.ext, fun t => by
    show a.eval _ - b.eval _ = _
    rw [out_mono h1.out h2.ext, h2.out]⟩

instance reifyNeg (ρ ρ1 : List R) (x : R) (a : Ex) [h1 : Reify ρ x a ρ1] :
    Reify ρ (-x) (.neg a) ρ1 :=
  ⟨h1.ext, fun t => by show -(a.eval _) = _; rw [h1.out]⟩

theorem ring_solve [CRing R] {x y : R} {a b : Ex} {ρ1 ρ2 : List R} [h1 : Reify [] x a ρ1]
    [h2 : Reify ρ1 y b ρ2] (h : a.same b = true) : x = y := by
  have e1 := out_mono h1.out h2.ext []
  have e2 := h2.out []
  rw [← e1, ← e2]
  exact Ex.same_sound _ h

 
theorem eq_of_diff [CRing R] {a b c d : R} (h : c = d) (e : a - b = c - d) : a = b := by
  rw [h, rsub_self] at e
  exact req_of_sub_zero e

end

 
macro "ring" : tactic => `(tactic| exact ring_solve (by decide +kernel))

 
macro "lin_eq " h:term : tactic => `(tactic| exact eq_of_diff $h (by ring))

example (a b c : Int) : (a + b) * (a - b) + 2 * c = a * a - b * b + c + c := by ring
example (a b c d : Int) (h : a * b = c) : a * b * d + 1 = d * c + 1 := by lin_eq congrArg (· * d) h

end CodeLab

end

 
section


set_option genInjectivity false
set_option genCtorIdx false

namespace CodeLab


section
variable {R : Type} [Add R] [Mul R] [Neg R] [Sub R] [∀ n, OfNat R n]
instance (ρ : List R) : Reify ρ (5 : R) (.num 5) ρ := reifyNum ρ 5
instance (ρ : List R) : Reify ρ (6 : R) (.num 6) ρ := reifyNum ρ 6
instance (ρ : List R) : Reify ρ (7 : R) (.num 7) ρ := reifyNum ρ 7
instance (ρ : List R) : Reify ρ (8 : R) (.num 8) ρ := reifyNum ρ 8
instance (ρ : List R) : Reify ρ (9 : R) (.num 9) ρ := reifyNum ρ 9
instance (ρ : List R) : Reify ρ (16 : R) (.num 16) ρ := reifyNum ρ 16
end

 

theorem znn_iff (a : Int) : 0 ≤ a ↔ ∃ n : Nat, a = Int.ofNat n := by
  have e : a - 0 = a := by ring
  constructor
  · intro h
    have h1 : Int.NonNeg (a - 0) := h
    rw [e] at h1
    cases h1 with
    | mk n => exact ⟨n, rfl⟩
  · intro h
    obtain ⟨n, hn⟩ := h
    show Int.NonNeg (a - 0)
    rw [e, hn]; exact Int.NonNeg.mk n

theorem zle_iff (a b : Int) : a ≤ b ↔ 0 ≤ b - a := by
  have e : b - a - 0 = b - a := by ring
  constructor
  · intro h
    show Int.NonNeg (b - a - 0)
    rw [e]; exact h
  · intro h
    have h1 : Int.NonNeg (b - a - 0) := h
    rw [e] at h1; exact h1

theorem znn_add {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  obtain ⟨m, rfl⟩ := (znn_iff a).1 ha
  obtain ⟨n, rfl⟩ := (znn_iff b).1 hb
  exact (znn_iff _).2 ⟨m + n, rfl⟩

theorem znn_mul {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  obtain ⟨m, rfl⟩ := (znn_iff a).1 ha
  obtain ⟨n, rfl⟩ := (znn_iff b).1 hb
  exact (znn_iff _).2 ⟨m * n, rfl⟩

theorem znn_total (a : Int) : 0 ≤ a ∨ 0 ≤ -a := by
  cases a with
  | ofNat n => exact Or.inl ((znn_iff _).2 ⟨n, rfl⟩)
  | negSucc n => exact Or.inr ((znn_iff _).2 ⟨n+1, rfl⟩)

theorem znn_antisymm {a : Int} (h1 : 0 ≤ a) (h2 : 0 ≤ -a) : a = 0 := by
  obtain ⟨m, rfl⟩ := (znn_iff a).1 h1
  obtain ⟨n, hn⟩ := (znn_iff _).1 h2
  cases m with
  | zero => rfl
  | succ m => cases hn

theorem znn_ofNat (n : Nat) : (0 : Int) ≤ (n : Int) := (znn_iff _).2 ⟨n, rfl⟩

 

theorem zle_of_diff {a b c d : Int} (h : c ≤ d) (e : b - a = d - c) : a ≤ b :=
  (zle_iff a b).2 (by rw [e]; exact (zle_iff c d).1 h)

 
macro "zlin " h:term : tactic => `(tactic| exact zle_of_diff $h (by ring))

theorem zle_refl (a : Int) : a ≤ a := (zle_iff a a).2 (by rw [rsub_self]; exact znn_ofNat 0)

theorem zle_of_eq {a b : Int} (h : a = b) : a ≤ b := by rw [h]; exact zle_refl b

theorem znonneg_of_le {a b : Int} (h : a ≤ b) : 0 ≤ b - a := (zle_iff a b).1 h

theorem zle_of_nonneg {a b : Int} (h : 0 ≤ b - a) : a ≤ b := (zle_iff a b).2 h

theorem zadd_le_add {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have h := znn_add (znonneg_of_le h1) (znonneg_of_le h2)
  zlin h

theorem zle_trans {a b c : Int} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  zlin zadd_le_add h1 h2

theorem zle_antisymm {a b : Int} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  have h3 := znonneg_of_le h1
  have h4 := znonneg_of_le h2
  have e : a - b = -(b - a) := by ring
  rw [e] at h4
  exact (req_of_sub_zero (znn_antisymm h3 h4)).symm

theorem zle_total (a b : Int) : a ≤ b ∨ b ≤ a := by
  cases znn_total (b - a) with
  | inl h => exact Or.inl (zle_of_nonneg h)
  | inr h =>
    have e : -(b - a) = a - b := by ring
    rw [e] at h
    exact Or.inr (zle_of_nonneg h)

theorem zle_add_nonneg {a b : Int} (h : 0 ≤ b) : a ≤ a + b := by zlin h

theorem zle_add_of_le {a b c : Int} (h1 : a ≤ b) (h2 : 0 ≤ c) : a ≤ b + c := by
  zlin zadd_le_add h1 h2

theorem zsub_nonneg {a b : Int} (h : b ≤ a) : 0 ≤ a - b := znonneg_of_le h

theorem zneg_le_neg {a b : Int} (h : a ≤ b) : -b ≤ -a := by zlin h

theorem zneg_nonneg {a : Int} (h : a ≤ 0) : 0 ≤ -a := by zlin h

theorem znonpos_of_neg {a : Int} (h : 0 ≤ -a) : a ≤ 0 := by zlin h

 

theorem zmul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := znn_mul ha hb

theorem zmul_le_mul_left {a b c : Int} (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
  zlin znn_mul hc (znonneg_of_le h)

theorem zmul_le_mul_right {a b c : Int} (hc : 0 ≤ c) (h : a ≤ b) : a * c ≤ b * c := by
  zlin znn_mul hc (znonneg_of_le h)

theorem zmul_nonpos_left {a b : Int} (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 := by
  zlin znn_mul ha (zneg_nonneg hb)

theorem zmul_le_mul {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * d :=
  zle_trans (zmul_le_mul_right hc h1) (zmul_le_mul_left hb h2)

theorem zsq_nonneg (a : Int) : 0 ≤ a * a := by
  cases znn_total a with
  | inl h => exact znn_mul h h
  | inr h =>
    have e : a * a = -a * -a := by ring
    rw [e]; exact znn_mul h h

 

theorem zlt_iff (a b : Int) : a < b ↔ a + 1 ≤ b := Iff.rfl

theorem zlt_of_add_one_le {a b : Int} (h : a + 1 ≤ b) : a < b := h

theorem zadd_one_le_of_lt {a b : Int} (h : a < b) : a + 1 ≤ b := h

theorem zzero_le_one : (0 : Int) ≤ 1 := (znn_iff _).2 ⟨1, rfl⟩

theorem zle_of_lt {a b : Int} (h : a < b) : a ≤ b := by
  have h1 : a + 1 ≤ b := h
  zlin zadd_le_add h1 zzero_le_one

theorem zlt_irrefl (a : Int) : ¬ a < a := by
  intro h
  have h1 : a + 1 ≤ a := h
  have h2 : (0 : Int) ≤ -1 := by zlin h1
  exact (by decide : ¬ ((0 : Int) ≤ -1)) h2

theorem znot_lt_of_le {a b : Int} (h : a ≤ b) : ¬ b < a := fun h1 =>
  zlt_irrefl b (zle_trans (zadd_one_le_of_lt h1) h)

theorem zofNat_succ (m : Nat) : Int.ofNat (m+1) = Int.ofNat m + 1 := rfl

theorem zle_or_lt (a b : Int) : a ≤ b ∨ b < a := by
  cases h : b - a with
  | ofNat m => exact Or.inl (zle_of_nonneg ((znn_iff _).2 ⟨m, h⟩))
  | negSucc m =>
    right
    apply zlt_of_add_one_le
    apply zle_of_nonneg
    have h2 : a - b = Int.ofNat m + 1 := by
      have e : a - b = -(b - a) := by ring
      rw [e, h]; rfl
    have e3 : a - (b + 1) = (a - b) - 1 := by ring
    rw [e3, h2]
    have e4 : Int.ofNat m + 1 - 1 = Int.ofNat m := by ring
    rw [e4]; exact (znn_iff _).2 ⟨m, rfl⟩

theorem zlt_of_not_le {a b : Int} (h : ¬ a ≤ b) : b < a :=
  (zle_or_lt a b).elim (fun h1 => absurd h1 h) id

theorem zle_of_not_lt {a b : Int} (h : ¬ b < a) : a ≤ b :=
  (zle_or_lt a b).elim id (fun h1 => absurd h1 h)

theorem zlt_of_lt_of_le {a b c : Int} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  zlt_of_add_one_le (zle_trans (zadd_one_le_of_lt h1) h2)

theorem zlt_of_le_of_lt {a b c : Int} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  zlt_of_add_one_le (by zlin zadd_le_add h1 (zadd_one_le_of_lt h2))

theorem zcast_le {m n : Nat} (h : m ≤ n) : (m : Int) ≤ (n : Int) := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  rw [Int.natCast_add]
  zlin znn_ofNat k

theorem zcast_lt {m n : Nat} (h : m < n) : (m : Int) < (n : Int) := by
  apply zlt_of_add_one_le
  have h1 : ((m + 1 : Nat) : Int) ≤ (n : Int) := zcast_le h
  rw [Int.natCast_add, Int.natCast_one] at h1
  exact h1

theorem zpos_of_cast {n : Nat} (h : 0 < n) : (0 : Int) < (n : Int) := zcast_lt h

theorem nat_le_of_zcast {m n : Nat} (h : (m : Int) ≤ (n : Int)) : m ≤ n := by
  cases Nat.lt_or_ge n m with
  | inl h1 => exact absurd h (znot_lt_of_le' (zcast_lt h1))
  | inr h1 => exact h1
where
  znot_lt_of_le' {a b : Int} (h : a < b) : ¬ b ≤ a := fun h2 => znot_lt_of_le h2 h

 
theorem zle_of_mul_le_mul_left {a b c : Int} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  cases zle_or_lt a b with
  | inl h1 => exact h1
  | inr h1 =>
    
    have h2 : 0 ≤ (a - (b + 1)) := znonneg_of_le (zadd_one_le_of_lt h1)
    have h3 : 0 ≤ c * (a - (b + 1)) := znn_mul (zle_of_lt hc) h2
    have h4 : c * b < c * a := by
      apply zlt_of_add_one_le
      have h5 : 0 + 1 ≤ c := zadd_one_le_of_lt hc
      zlin zadd_le_add h3 h5
    exact absurd h (znot_lt_of_le' h4)
where
  znot_lt_of_le' {a b : Int} (h : a < b) : ¬ b ≤ a := fun h2 => znot_lt_of_le h2 h

theorem zle_of_mul_le_mul_right {a b c : Int} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  apply zle_of_mul_le_mul_left hc
  have e1 : c * a = a * c := by ring
  have e2 : c * b = b * c := by ring
  rw [e1, e2]; exact h

theorem zmul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  apply zlt_of_add_one_le
  have h1 : 0 ≤ (a - 1) * (b - 1) := znn_mul (by zlin zadd_one_le_of_lt ha) (by zlin zadd_one_le_of_lt hb)
  have h2 : 0 + 1 ≤ a := zadd_one_le_of_lt ha
  have h3 : 0 + 1 ≤ b := zadd_one_le_of_lt hb
  zlin zadd_le_add h1 (zadd_le_add h2 h3)

theorem zpos_of_mul_pos {a b : Int} (ha : 0 ≤ a) (h : 0 < a * b) : 0 < b := by
  cases zle_or_lt b 0 with
  | inl hb => exact absurd h (fun h1 => znot_lt_of_le (zmul_nonpos_left ha hb) h1)
  | inr hb => exact hb

end CodeLab

end

 
section


set_option genInjectivity false
set_option genCtorIdx false

namespace CodeLab

 

 
noncomputable def pw (a : Int) : Nat → Int
  | 0 => 1
  | n+1 => pw a n * a

theorem pw_zero (a : Int) : pw a 0 = 1 := rfl
theorem pw_succ (a : Int) (n : Nat) : pw a (n+1) = pw a n * a := rfl

theorem pw_one (a : Int) : pw a 1 = a := by rw [pw_succ, pw_zero]; ring

theorem pw_add (a : Int) (m n : Nat) : pw a (m + n) = pw a m * pw a n := by
  induction n with
  | zero => rw [Nat.add_zero, pw_zero]; ring
  | succ n ih => rw [← Nat.add_assoc, pw_succ, pw_succ, ih]; ring

theorem pw_mul (a b : Int) (n : Nat) : pw (a * b) n = pw a n * pw b n := by
  induction n with
  | zero => show (1 : Int) = 1 * 1; ring
  | succ n ih => rw [pw_succ, pw_succ, pw_succ, ih]; ring

theorem pw_nonneg {a : Int} (h : 0 ≤ a) (n : Nat) : 0 ≤ pw a n := by
  induction n with
  | zero => exact zzero_le_one
  | succ n ih => rw [pw_succ]; exact zmul_nonneg ih h

theorem pw_pos {a : Int} (h : 0 < a) (n : Nat) : 0 < pw a n := by
  induction n with
  | zero => exact zlt_of_add_one_le (zle_refl 1)
  | succ n ih => rw [pw_succ]; exact zmul_pos ih h

theorem pw_one_base (n : Nat) : pw 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pw_succ, ih]; ring

theorem pw_ge_one {a : Int} (h : 1 ≤ a) (k : Nat) : 1 ≤ pw a k := by
  induction k with
  | zero => exact zle_refl 1
  | succ k ih =>
    rw [pw_succ]
    have h2 := zmul_le_mul ih h (zle_trans zzero_le_one ih) zzero_le_one
    zlin h2

theorem pw_mono {a : Int} (h : 1 ≤ a) {m n : Nat} (hmn : m ≤ n) : pw a m ≤ pw a n := by
  obtain ⟨k, rfl⟩ := Nat.le.dest hmn
  rw [pw_add]
  have h0 : 0 ≤ a := zle_trans zzero_le_one h
  have h3 := zmul_le_mul_left (pw_nonneg h0 m) (pw_ge_one h k)
  zlin h3

 
noncomputable def sg : Nat → Int
  | 0 => 1
  | j+1 => -sg j

theorem sg_zero : sg 0 = 1 := rfl
theorem sg_succ (j : Nat) : sg (j+1) = -sg j := rfl

theorem sg_add (i j : Nat) : sg (i + j) = sg i * sg j := by
  induction j with
  | zero => rw [Nat.add_zero, sg_zero]; ring
  | succ j ih => rw [← Nat.add_assoc, sg_succ, sg_succ, ih]; ring

theorem sg_mul_self (j : Nat) : sg j * sg j = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [sg_succ]
    have e : -sg j * -sg j = sg j * sg j := by ring
    rw [e, ih]

theorem sg_two (j : Nat) : sg (j + 2) = sg j := by
  rw [sg_succ, sg_succ]; ring

 

 
noncomputable def S : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => S n f + f n

theorem S_zero (f : Nat → Int) : S 0 f = 0 := rfl
theorem S_succ (n : Nat) (f : Nat → Int) : S (n+1) f = S n f + f n := rfl

theorem S_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) : S n f = S n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [S_succ, S_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem S_eq_zero {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → f i = 0) : S n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [S_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]; rfl

theorem S_add (n : Nat) (f g : Nat → Int) : S n (fun i => f i + g i) = S n f + S n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [S_succ, S_succ, S_succ, ih]; ring

theorem S_neg (n : Nat) (f : Nat → Int) : S n (fun i => -f i) = -S n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [S_succ, S_succ, ih]; ring

theorem S_sub (n : Nat) (f g : Nat → Int) : S n (fun i => f i - g i) = S n f - S n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [S_succ, S_succ, S_succ, ih]; ring

theorem S_mul (n : Nat) (c : Int) (f : Nat → Int) : S n (fun i => c * f i) = c * S n f := by
  induction n with
  | zero => show (0 : Int) = c * 0; ring
  | succ n ih => rw [S_succ, S_succ, ih]; ring

theorem S_mul_right (n : Nat) (c : Int) (f : Nat → Int) : S n (fun i => f i * c) = S n f * c := by
  induction n with
  | zero => show (0 : Int) = 0 * c; ring
  | succ n ih => rw [S_succ, S_succ, ih]; ring

theorem S_const (n : Nat) (c : Int) : S n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => show (0 : Int) = ((0 : Nat) : Int) * c; show (0 : Int) = 0 * c; ring
  | succ n ih => rw [S_succ, ih, Int.natCast_add, Int.natCast_one]; ring

theorem S_swap (m n : Nat) (f : Nat → Nat → Int) :
    S m (fun i => S n (fun j => f i j)) = S n (fun j => S m (fun i => f i j)) := by
  induction m with
  | zero => exact (S_eq_zero (fun _ _ => rfl)).symm
  | succ m ih => rw [S_succ, ih, ← S_add]; rfl

theorem S_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ S n f := by
  induction n with
  | zero => exact zle_refl 0
  | succ n ih =>
    rw [S_succ]
    exact znn_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem S_le {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) : S n f ≤ S n g := by
  have h1 : 0 ≤ S n (fun i => g i - f i) := S_nonneg (fun i hi => znonneg_of_le (h i hi))
  rw [S_sub] at h1
  exact zle_of_nonneg h1

theorem S_succ_left (n : Nat) (f : Nat → Int) : S (n+1) f = f 0 + S n (fun i => f (i+1)) := by
  induction n with
  | zero => show (0 : Int) + f 0 = f 0 + 0; ring
  | succ n ih => rw [S_succ, ih, S_succ]; ring

theorem S_split (m k : Nat) (f : Nat → Int) :
    S (m + k) f = S m f + S k (fun i => f (m + i)) := by
  induction k with
  | zero => show S m f = S m f + 0; ring
  | succ k ih => rw [← Nat.add_assoc, S_succ, ih, S_succ]; ring

 
theorem S_single {n p : Nat} (hp : p < n) (f : Nat → Int) (h : ∀ i, i < n → i ≠ p → f i = 0) :
    S n f = f p := by
  induction n with
  | zero => exact absurd hp (Nat.not_lt_zero p)
  | succ n ih =>
    rw [S_succ]
    cases Nat.lt_or_ge p n with
    | inl hlt =>
      rw [ih hlt (fun i hi hne => h i (Nat.lt_succ_of_lt hi) hne),
        h n (Nat.lt_succ_self n) (fun e => Nat.lt_irrefl n (e ▸ hlt))]
      ring
    | inr hge =>
      have e : p = n := Nat.le_antisymm (Nat.le_of_lt_succ hp) hge
      subst e
      rw [S_eq_zero (fun i hi => h i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))]; ring

 

 
noncomputable def ind : Bool → Int
  | true => 1
  | false => 0

theorem ind_true : ind true = 1 := rfl
theorem ind_false : ind false = 0 := rfl

theorem ind_nonneg (b : Bool) : 0 ≤ ind b := by
  cases b
  · exact zle_refl 0
  · exact zzero_le_one

theorem ind_le_one (b : Bool) : ind b ≤ 1 := by
  cases b
  · exact zzero_le_one
  · exact zle_refl 1

theorem ind_mul_self (b : Bool) : ind b * ind b = ind b := by cases b <;> rfl

theorem ind_and (a b : Bool) : ind (a && b) = ind a * ind b := by cases a <;> cases b <;> rfl

theorem ind_not (a : Bool) : ind (!a) = 1 - ind a := by cases a <;> rfl

theorem ind_false_mul (x : Int) : ind false * x = 0 := by show (0 : Int) * x = 0; ring
theorem ind_true_mul (x : Int) : ind true * x = x := by show (1 : Int) * x = x; ring

theorem nbeq_refl : ∀ i : Nat, Nat.beq i i = true
  | 0 => rfl
  | i+1 => nbeq_refl i

theorem nbeq_eq {i j : Nat} (h : Nat.beq i j = true) : i = j := Nat.eq_of_beq_eq_true h

theorem nbeq_ne {i j : Nat} (h : Nat.beq i j = false) : i ≠ j := Nat.ne_of_beq_eq_false h

theorem nbeq_false {i j : Nat} (h : i ≠ j) : Nat.beq i j = false := by
  cases e : Nat.beq i j with
  | true => exact absurd (nbeq_eq e) h
  | false => rfl

theorem nbeq_comm (i j : Nat) : Nat.beq i j = Nat.beq j i := by
  cases e : Nat.beq i j with
  | true => rw [nbeq_eq e, nbeq_refl]
  | false =>
    cases e2 : Nat.beq j i with
    | true => exact absurd (nbeq_eq e2).symm (nbeq_ne e)
    | false => rfl

 
theorem S_beq {n p : Nat} (hp : p < n) (g : Nat → Int) :
    S n (fun i => ind (Nat.beq i p) * g i) = g p := by
  rw [S_single hp _ (fun i _ hne => by rw [nbeq_false hne]; exact ind_false_mul _), nbeq_refl]
  exact ind_true_mul _

theorem S_beq' {n p : Nat} (hp : p < n) (g : Nat → Int) :
    S n (fun i => ind (Nat.beq p i) * g i) = g p := by
  rw [← S_beq hp g]; exact S_congr (fun i _ => by rw [nbeq_comm])

 

 
def Word (q : Nat) : Nat → List Nat → Prop
  | 0, [] => True
  | 0, _ :: _ => False
  | _+1, [] => False
  | n+1, a :: x => a < q ∧ Word q n x

theorem word_nil (q : Nat) : Word q 0 [] := True.intro

theorem word_cons {q n a : Nat} {x : List Nat} (ha : a < q) (hx : Word q n x) :
    Word q (n+1) (a :: x) := ⟨ha, hx⟩

theorem word_length : ∀ {q n : Nat} {x : List Nat}, Word q n x → x.length = n
  | _, 0, [], _ => rfl
  | _, 0, _ :: _, h => h.elim
  | _, _+1, [], h => h.elim
  | _, _+1, _ :: _, h => congrArg (· + 1) (word_length h.2)

 
noncomputable def weq : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: x, b :: y => Nat.beq a b && weq x y

theorem weq_refl : ∀ x : List Nat, weq x x = true
  | [] => rfl
  | a :: x => by show (Nat.beq a a && weq x x) = true; rw [nbeq_refl, weq_refl x]; rfl

theorem weq_eq : ∀ {x y : List Nat}, weq x y = true → x = y
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | a :: x, b :: y, h => by
    have h1 : (Nat.beq a b && weq x y) = true := h
    cases e : Nat.beq a b with
    | true =>
      rw [e] at h1
      rw [nbeq_eq e, weq_eq h1]
    | false => rw [e] at h1; exact nomatch h1

theorem weq_false {x y : List Nat} (h : x ≠ y) : weq x y = false := by
  cases e : weq x y with
  | true => exact absurd (weq_eq e) h
  | false => rfl

theorem weq_comm (x y : List Nat) : weq x y = weq y x := by
  cases e : weq x y with
  | true => rw [weq_eq e, weq_refl]
  | false =>
    cases e2 : weq y x with
    | true => exact absurd (weq_eq e2).symm (fun h => by rw [h, weq_refl] at e; exact nomatch e)
    | false => rfl

theorem cons_ne_of_head {a b : Nat} {x y : List Nat} (h : a ≠ b) : a :: x ≠ b :: y :=
  fun e => h (List.cons.inj e).1

theorem cons_ne_of_tail {a b : Nat} {x y : List Nat} (h : x ≠ y) : a :: x ≠ b :: y :=
  fun e => h (List.cons.inj e).2

 

 
noncomputable def SW (q : Nat) : Nat → (List Nat → Int) → Int
  | 0, f => f []
  | n+1, f => S q (fun a => SW q n (fun x => f (a :: x)))

theorem SW_zero (q : Nat) (f : List Nat → Int) : SW q 0 f = f [] := rfl
theorem SW_succ (q n : Nat) (f : List Nat → Int) :
    SW q (n+1) f = S q (fun a => SW q n (fun x => f (a :: x))) := rfl

theorem SW_congr {q n : Nat} {f g : List Nat → Int} (h : ∀ x, Word q n x → f x = g x) :
    SW q n f = SW q n g := by
  induction n generalizing f g with
  | zero => exact h [] (word_nil q)
  | succ n ih =>
    rw [SW_succ, SW_succ]
    exact S_congr (fun a ha => ih (fun x hx => h (a :: x) (word_cons ha hx)))

theorem SW_add (q n : Nat) (f g : List Nat → Int) :
    SW q n (fun x => f x + g x) = SW q n f + SW q n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [SW_succ, SW_succ, SW_succ, ← S_add]
    exact S_congr (fun a _ => ih (fun x => f (a :: x)) (fun x => g (a :: x)))

theorem SW_neg (q n : Nat) (f : List Nat → Int) : SW q n (fun x => -f x) = -SW q n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [SW_succ, SW_succ, ← S_neg]
    exact S_congr (fun a _ => ih (fun x => f (a :: x)))

theorem SW_sub (q n : Nat) (f g : List Nat → Int) :
    SW q n (fun x => f x - g x) = SW q n f - SW q n g := by
  have e : ∀ x, f x - g x = f x + -g x := fun x => by ring
  rw [SW_congr (fun x _ => e x), SW_add, SW_neg]; ring

theorem SW_mul (q n : Nat) (c : Int) (f : List Nat → Int) :
    SW q n (fun x => c * f x) = c * SW q n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [SW_succ, SW_succ, ← S_mul]
    exact S_congr (fun a _ => ih (fun x => f (a :: x)))

theorem SW_mul_right (q n : Nat) (c : Int) (f : List Nat → Int) :
    SW q n (fun x => f x * c) = SW q n f * c := by
  rw [SW_congr (fun x _ => zmul_comm (f x) c), SW_mul]; ring

theorem SW_zero_fun (q n : Nat) : SW q n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [SW_succ]; exact S_eq_zero (fun _ _ => ih)

theorem SW_eq_zero {q n : Nat} {f : List Nat → Int} (h : ∀ x, Word q n x → f x = 0) :
    SW q n f = 0 := by
  rw [SW_congr h]; exact SW_zero_fun q n

theorem SW_const (q n : Nat) (c : Int) : SW q n (fun _ => c) = pw (q : Int) n * c := by
  induction n with
  | zero => show c = 1 * c; ring
  | succ n ih =>
    rw [SW_succ]
    rw [S_congr (fun a _ => ih), S_const, pw_succ]; ring

theorem SW_S_swap (q n m : Nat) (f : List Nat → Nat → Int) :
    SW q n (fun x => S m (fun i => f x i)) = S m (fun i => SW q n (fun x => f x i)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [SW_succ, S_congr (fun a _ => ih (fun x i => f (a :: x) i)), S_swap]
    exact S_congr (fun i _ => (SW_succ q n (fun x => f x i)).symm)

theorem SW_swap (q m n : Nat) (f : List Nat → List Nat → Int) :
    SW q m (fun x => SW q n (fun y => f x y)) = SW q n (fun y => SW q m (fun x => f x y)) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [SW_succ, S_congr (fun a _ => ih (fun x y => f (a :: x) y))]
    rw [← SW_S_swap]
    exact SW_congr (fun y _ => (SW_succ q m (fun x => f x y)).symm)

theorem SW_nonneg {q n : Nat} {f : List Nat → Int} (h : ∀ x, Word q n x → 0 ≤ f x) :
    0 ≤ SW q n f := by
  induction n generalizing f with
  | zero => exact h [] (word_nil q)
  | succ n ih =>
    rw [SW_succ]
    exact S_nonneg (fun a ha => ih (fun x hx => h (a :: x) (word_cons ha hx)))

theorem SW_le {q n : Nat} {f g : List Nat → Int} (h : ∀ x, Word q n x → f x ≤ g x) :
    SW q n f ≤ SW q n g := by
  have h1 : 0 ≤ SW q n (fun x => g x - f x) := SW_nonneg (fun x hx => znonneg_of_le (h x hx))
  rw [SW_sub] at h1
  exact zle_of_nonneg h1

 
theorem SW_point {q n : Nat} {z : List Nat} (hz : Word q n z) (g : List Nat → Int) :
    SW q n (fun x => ind (weq x z) * g x) = g z := by
  induction n generalizing z g with
  | zero =>
    cases z with
    | nil => exact ind_true_mul _
    | cons _ _ => exact hz.elim
  | succ n ih =>
    cases z with
    | nil => exact hz.elim
    | cons b z =>
      rw [SW_succ]
      rw [S_single hz.1 _ (fun a _ hne => by
        apply SW_eq_zero
        intro x _
        show ind (Nat.beq a b && weq x z) * g (a :: x) = 0
        rw [nbeq_false hne]; exact ind_false_mul _)]
      have e : ∀ x, ind (weq (b :: x) (b :: z)) * g (b :: x) = ind (weq x z) * g (b :: x) := by
        intro x
        show ind (Nat.beq b b && weq x z) * g (b :: x) = _
        rw [nbeq_refl]; rfl
      rw [SW_congr (fun x _ => e x)]
      exact ih hz.2 (fun x => g (b :: x))

theorem SW_point' {q n : Nat} {z : List Nat} (hz : Word q n z) (g : List Nat → Int) :
    SW q n (fun x => ind (weq z x) * g x) = g z := by
  rw [← SW_point hz g]; exact SW_congr (fun x _ => by rw [weq_comm])

theorem exists_of_S_ne {n : Nat} {g : Nat → Int} (h : S n g ≠ 0) : ∃ i, i < n ∧ g i ≠ 0 := by
  induction n with
  | zero => exact absurd rfl h
  | succ n ih =>
    rw [S_succ] at h
    by_cases e : g n = 0
    · rw [e] at h
      have h' : S n g ≠ 0 := fun h2 => h (by rw [h2]; rfl)
      obtain ⟨i, hi, gi⟩ := ih h'
      exact ⟨i, Nat.lt_succ_of_lt hi, gi⟩
    · exact ⟨n, Nat.lt_succ_self n, e⟩

 
theorem exists_of_SW_ne {q n : Nat} {f : List Nat → Int} (h : SW q n f ≠ 0) :
    ∃ x, Word q n x ∧ f x ≠ 0 := by
  induction n generalizing f with
  | zero => exact ⟨[], word_nil q, h⟩
  | succ n ih =>
    rw [SW_succ] at h
    obtain ⟨a, ha, h1⟩ := exists_of_S_ne h
    obtain ⟨x, hx, h2⟩ := ih h1
    exact ⟨a :: x, word_cons ha hx, h2⟩

 
theorem SW_nonneg_eq_zero {q n : Nat} {f : List Nat → Int} (h0 : ∀ x, Word q n x → 0 ≤ f x)
    (h : SW q n f = 0) : ∀ x, Word q n x → f x = 0 := by
  intro x hx
  cases zle_or_lt (f x) 0 with
  | inl h1 => exact zle_antisymm h1 (h0 x hx)
  | inr h1 =>
    
    have h2 : f x ≤ SW q n f := by
      have h3 : SW q n (fun y => ind (weq y x) * f y) ≤ SW q n f := by
        apply SW_le
        intro y hy
        cases weq y x
        · rw [ind_false_mul]; exact h0 y hy
        · rw [ind_true_mul]; exact zle_refl _
      rw [SW_point hx] at h3; exact h3
    rw [h] at h2
    exact absurd h2 (znot_lt_of_le' h1)
where
  znot_lt_of_le' {a b : Int} (h : a < b) : ¬ b ≤ a := fun h2 => znot_lt_of_le h2 h

end CodeLab

end

 
section



set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

namespace AqIV
open CodeLab

 

 
abbrev Word (q n : Nat) : Type := Fin n → Fin q

 
def w0 {α : Type} {n : Nat} (x : Fin (n+1) → α) : α := x ⟨0, Nat.succ_pos n⟩

 
def tl {α : Type} {n : Nat} (x : Fin (n+1) → α) : Fin n → α := fun i => x i.succ

 
def feq {q : Nat} (a b : Fin q) : Bool := Nat.beq a.val b.val

 
def nb : Bool → Nat
  | true => 1
  | false => 0

 
def hd {q : Nat} : {n : Nat} → Word q n → Word q n → Nat
  | 0, _, _ => 0
  | _+1, x, y => nb (!(feq (w0 x) (w0 y))) + hd (tl x) (tl y)

 
def ag2 {q : Nat} : {n : Nat} → Word q n → Word q n → Nat
  | 0, _, _ => 0
  | _+1, x, y => nb (feq (w0 x) (w0 y)) + ag2 (tl x) (tl y)

 
def ag3 {q : Nat} : {n : Nat} → Word q n → Word q n → Word q n → Nat
  | 0, _, _, _ => 0
  | _+1, x, y, z => nb (feq (w0 x) (w0 y) && feq (w0 x) (w0 z)) + ag3 (tl x) (tl y) (tl z)

 
def eq2 {q : Nat} : {n : Nat} → Word q n → Word q n → Word q n → Nat
  | 0, _, _, _ => 0
  | _+1, x, y, z => nb (feq (w0 y) (w0 z) && !(feq (w0 x) (w0 y))) + eq2 (tl x) (tl y) (tl z)

 

theorem feq_refl {q : Nat} (a : Fin q) : feq a a = true := nbeq_refl a.val

theorem feq_comm {q : Nat} (a b : Fin q) : feq a b = feq b a := nbeq_comm a.val b.val

theorem feq_val {q : Nat} {a b : Fin q} (h : feq a b = true) : a.val = b.val := nbeq_eq h

theorem feq_of_val {q : Nat} {a b : Fin q} (h : a.val = b.val) : feq a b = true := by
  show Nat.beq a.val b.val = true
  rw [h]; exact nbeq_refl b.val

 
theorem feq_trans_left {q : Nat} {a b : Fin q} (h : feq a b = true) (c : Fin q) : feq a c = feq b c := by
  show Nat.beq a.val c.val = Nat.beq b.val c.val
  rw [feq_val h]

theorem nb_le_one (b : Bool) : nb b ≤ 1 := by cases b <;> decide

theorem nb_not (b : Bool) : nb (!b) + nb b = 1 := by cases b <;> rfl

 

theorem hd_zero {q : Nat} (x y : Word q 0) : hd x y = 0 := rfl

theorem hd_succ {q n : Nat} (x y : Word q (n+1)) :
    hd x y = nb (!(feq (w0 x) (w0 y))) + hd (tl x) (tl y) := rfl

theorem ag2_succ {q n : Nat} (x y : Word q (n+1)) :
    ag2 x y = nb (feq (w0 x) (w0 y)) + ag2 (tl x) (tl y) := rfl

theorem ag3_succ {q n : Nat} (x y z : Word q (n+1)) :
    ag3 x y z = nb (feq (w0 x) (w0 y) && feq (w0 x) (w0 z)) + ag3 (tl x) (tl y) (tl z) := rfl

theorem eq2_succ {q n : Nat} (x y z : Word q (n+1)) :
    eq2 x y z = nb (feq (w0 y) (w0 z) && !(feq (w0 x) (w0 y))) + eq2 (tl x) (tl y) (tl z) := rfl

 
theorem ag2_add_hd {q : Nat} : ∀ {n : Nat} (x y : Word q n), ag2 x y + hd x y = n
  | 0, _, _ => rfl
  | n+1, x, y => by
    rw [ag2_succ, hd_succ]
    have e := ag2_add_hd (tl x) (tl y)
    have e1 := nb_not (feq (w0 x) (w0 y))
    rw [Nat.add_add_add_comm, Nat.add_comm (nb (feq (w0 x) (w0 y))), e1, e, Nat.add_comm]

theorem hd_le {q n : Nat} (x y : Word q n) : hd x y ≤ n :=
  Nat.le.intro ((Nat.add_comm _ _).trans (ag2_add_hd x y))

theorem ag2_le {q n : Nat} (x y : Word q n) : ag2 x y ≤ n := Nat.le.intro (ag2_add_hd x y)

theorem hd_self {q : Nat} : ∀ {n : Nat} (x : Word q n), hd x x = 0
  | 0, _ => rfl
  | _+1, x => by rw [hd_succ, feq_refl, hd_self (tl x)]; rfl

theorem hd_comm {q : Nat} : ∀ {n : Nat} (x y : Word q n), hd x y = hd y x
  | 0, _, _ => rfl
  | _+1, x, y => by rw [hd_succ, hd_succ, feq_comm, hd_comm (tl x) (tl y)]

 
theorem three_one {q : Nat} (a b c : Fin q) :
    nb (feq a b && feq a c) + nb (feq b c && !(feq a b)) + nb (!(feq b c)) = 1 := by
  cases hab : feq a b with
  | true =>
    have e : feq a c = feq b c := feq_trans_left hab c
    rw [e]
    cases feq b c <;> rfl
  | false =>
    cases hbc : feq b c with
    | true =>
      
      have e : feq a c = false := by
        have h1 : feq c b = true := by rw [feq_comm]; exact hbc
        have h2 : feq a c = feq a b := by
          rw [feq_comm a c, feq_comm a b]; exact feq_trans_left h1 a
        rw [h2, hab]
      rw [e]; rfl
    | false =>
      cases feq a c <;> rfl

theorem shuffle6 (u A v E w D : Nat) : u + A + (v + E) + (w + D) = (u + v + w) + (A + E + D) := by
  rw [Nat.add_add_add_comm u A v E, Nat.add_add_add_comm (u + v) (A + E) w D]

 
theorem ag3_eq2_hd {q : Nat} : ∀ {n : Nat} (x y z : Word q n), ag3 x y z + eq2 x y z + hd y z = n
  | 0, _, _, _ => rfl
  | n+1, x, y, z => by
    rw [ag3_succ, eq2_succ, hd_succ, shuffle6, three_one, ag3_eq2_hd (tl x) (tl y) (tl z), Nat.add_comm]

theorem ag3_le {q n : Nat} (x y z : Word q n) : ag3 x y z ≤ n :=
  Nat.le.intro ((Nat.add_assoc _ _ _).symm.trans (ag3_eq2_hd x y z))

theorem eq2_le {q n : Nat} (x y z : Word q n) : eq2 x y z ≤ n := by
  have e := ag3_eq2_hd x y z
  rw [Nat.add_comm (ag3 x y z), Nat.add_assoc] at e
  exact Nat.le.intro e

 

 
def lsum {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | a :: L, f => f a + lsum L f

section lsum
variable {α β : Type}

theorem lsum_nil (f : α → Int) : lsum [] f = 0 := rfl

theorem lsum_cons (a : α) (L : List α) (f : α → Int) : lsum (a :: L) f = f a + lsum L f := rfl

theorem lsum_add (L : List α) (f g : α → Int) : lsum L (fun a => f a + g a) = lsum L f + lsum L g := by
  induction L with
  | nil => show (0 : Int) = 0 + 0; ring
  | cons a L ih =>
    show f a + g a + lsum L (fun a => f a + g a) = f a + lsum L f + (g a + lsum L g)
    rw [ih]; ring

theorem lsum_neg (L : List α) (f : α → Int) : lsum L (fun a => -f a) = -lsum L f := by
  induction L with
  | nil => show (0 : Int) = -0; ring
  | cons a L ih =>
    show -f a + lsum L (fun a => -f a) = -(f a + lsum L f)
    rw [ih]; ring

theorem lsum_sub (L : List α) (f g : α → Int) : lsum L (fun a => f a - g a) = lsum L f - lsum L g := by
  induction L with
  | nil => show (0 : Int) = 0 - 0; ring
  | cons a L ih =>
    show f a - g a + lsum L (fun a => f a - g a) = f a + lsum L f - (g a + lsum L g)
    rw [ih]; ring

theorem lsum_mul (L : List α) (c : Int) (f : α → Int) : lsum L (fun a => c * f a) = c * lsum L f := by
  induction L with
  | nil => show (0 : Int) = c * 0; ring
  | cons a L ih =>
    show c * f a + lsum L (fun a => c * f a) = c * (f a + lsum L f)
    rw [ih]; ring

theorem lsum_mul_right (L : List α) (c : Int) (f : α → Int) :
    lsum L (fun a => f a * c) = lsum L f * c := by
  induction L with
  | nil => show (0 : Int) = 0 * c; ring
  | cons a L ih =>
    show f a * c + lsum L (fun a => f a * c) = (f a + lsum L f) * c
    rw [ih]; ring

theorem lsum_zero (L : List α) : lsum L (fun _ => (0 : Int)) = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih => show (0 : Int) + lsum L (fun _ => (0 : Int)) = 0; rw [ih]; rfl

theorem lsum_const (L : List α) (c : Int) : lsum L (fun _ => c) = (L.length : Int) * c := by
  induction L with
  | nil => show (0 : Int) = 0 * c; ring
  | cons a L ih =>
    show c + lsum L (fun _ => c) = ((L.length + 1 : Nat) : Int) * c
    rw [ih]
    show c + (L.length : Int) * c = ((L.length : Int) + 1) * c
    ring

theorem lsum_one (L : List α) : lsum L (fun _ => (1 : Int)) = (L.length : Int) := by
  rw [lsum_const]; ring

theorem lsum_congr {L : List α} {f g : α → Int} (h : ∀ a, a ∈ L → f a = g a) : lsum L f = lsum L g := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    show f b + lsum L f = g b + lsum L g
    rw [h b (List.Mem.head L), ih (fun a ha => h a (List.Mem.tail b ha))]

theorem lsum_congr' {L : List α} {f g : α → Int} (h : ∀ a, f a = g a) : lsum L f = lsum L g :=
  lsum_congr (fun a _ => h a)

theorem lsum_nonneg {L : List α} {f : α → Int} (h : ∀ a, a ∈ L → 0 ≤ f a) : 0 ≤ lsum L f := by
  induction L with
  | nil => exact zle_refl 0
  | cons b L ih =>
    show 0 ≤ f b + lsum L f
    exact znn_add (h b (List.Mem.head L)) (ih (fun a ha => h a (List.Mem.tail b ha)))

theorem lsum_le {L : List α} {f g : α → Int} (h : ∀ a, a ∈ L → f a ≤ g a) : lsum L f ≤ lsum L g := by
  induction L with
  | nil => exact zle_refl 0
  | cons b L ih =>
    show f b + lsum L f ≤ g b + lsum L g
    exact zadd_le_add (h b (List.Mem.head L)) (ih (fun a ha => h a (List.Mem.tail b ha)))

theorem lsum_swap (L : List α) (M : List β) (f : α → β → Int) :
    lsum L (fun a => lsum M (fun b => f a b)) = lsum M (fun b => lsum L (fun a => f a b)) := by
  induction L with
  | nil => show (0 : Int) = lsum M (fun _ => (0 : Int)); rw [lsum_zero]
  | cons a L ih =>
    show lsum M (fun b => f a b) + lsum L (fun a => lsum M (fun b => f a b))
      = lsum M (fun b => f a b + lsum L (fun a => f a b))
    rw [ih, lsum_add]

theorem lsum_map (L : List α) (g : α → β) (f : β → Int) : lsum (L.map g) f = lsum L (fun a => f (g a)) := by
  induction L with
  | nil => rfl
  | cons a L ih => show f (g a) + lsum (L.map g) f = f (g a) + lsum L (fun a => f (g a)); rw [ih]

theorem lsum_S (L : List α) (m : Nat) (f : α → Nat → Int) :
    lsum L (fun a => S m (fun i => f a i)) = S m (fun i => lsum L (fun a => f a i)) := by
  induction L with
  | nil => show (0 : Int) = S m (fun _ => (0 : Int)); rw [S_eq_zero (fun _ _ => rfl)]
  | cons a L ih =>
    show S m (fun i => f a i) + lsum L (fun a => S m (fun i => f a i))
      = S m (fun i => f a i + lsum L (fun a => f a i))
    rw [ih, S_add]

theorem lsum_ind_nonneg (L : List α) (p : α → Bool) : 0 ≤ lsum L (fun a => ind (p a)) :=
  lsum_nonneg (fun a _ => ind_nonneg (p a))

end lsum

 
theorem lsum_sq_nonneg {α : Type} (L : List α) (f : α → Int) : 0 ≤ lsum L (fun a => f a * f a) :=
  lsum_nonneg (fun a _ => zsq_nonneg (f a))

 
theorem lsum_outer {α : Type} (L : List α) (f : α → Int) :
    lsum L (fun a => lsum L (fun b => f a * f b)) = lsum L f * lsum L f := by
  rw [← lsum_mul_right L (lsum L f) f]
  exact lsum_congr' (fun a => lsum_mul L (f a) f)

 

 
def Far {q n : Nat} (d : Nat) (x y : Word q n) : Prop := d ≤ hd x y ∧ 0 < hd x y

 
def AllFar {q n : Nat} (d : Nat) (x : Word q n) : List (Word q n) → Prop
  | [] => True
  | y :: ys => Far d x y ∧ AllFar d x ys



def IsCode (q n d : Nat) : List (Word q n) → Prop
  | [] => True
  | x :: xs => AllFar d x xs ∧ IsCode q n d xs

 
def IsUB (q n d B : Nat) : Prop := ∀ C : List (Word q n), IsCode q n d C → C.length ≤ B

theorem isCode_nil (q n d : Nat) : IsCode q n d [] := True.intro

theorem allFar_mem {q n d : Nat} {x : Word q n} : ∀ {L : List (Word q n)}, AllFar d x L →
    ∀ y, y ∈ L → Far d x y
  | [], _, _, hy => nomatch hy
  | _ :: _, h, _, hy => by
    cases hy with
    | head => exact h.1
    | tail _ hy => exact allFar_mem h.2 _ hy

theorem allFar_of_mem {q n d : Nat} {x : Word q n} : ∀ {L : List (Word q n)},
    (∀ y, y ∈ L → Far d x y) → AllFar d x L
  | [], _ => True.intro
  | y :: L, h => ⟨h y (List.Mem.head L), allFar_of_mem (fun z hz => h z (List.Mem.tail y hz))⟩

 
theorem code_two {q n d : Nat} : ∀ {C : List (Word q n)}, IsCode q n d C →
    ∀ x, x ∈ C → ∀ y, y ∈ C → hd x y = 0 ∨ Far d x y
  | [], _, _, hx, _, _ => nomatch hx
  | c :: C, hC, x, hx, y, hy => by
    cases hx with
    | head =>
      cases hy with
      | head => exact Or.inl (hd_self c)
      | tail _ hy => exact Or.inr (allFar_mem hC.1 y hy)
    | tail _ hx =>
      cases hy with
      | head =>
        have f := allFar_mem hC.1 x hx
        refine Or.inr ⟨?_, ?_⟩
        · rw [hd_comm]; exact f.1
        · rw [hd_comm]; exact f.2
      | tail _ hy => exact code_two hC.2 x hx y hy

 
theorem lsum_diag {q n d : Nat} : ∀ {C : List (Word q n)}, IsCode q n d C →
    ∀ x, x ∈ C → ∀ f : Word q n → Int, lsum C (fun y => ind (Nat.beq (hd x y) 0) * f y) = f x
  | [], _, _, hx, _ => nomatch hx
  | c :: C, hC, x, hx, f => by
    cases hx with
    | head =>
      show ind (Nat.beq (hd c c) 0) * f c + lsum C (fun y => ind (Nat.beq (hd c y) 0) * f y) = f c
      have e : lsum C (fun y => ind (Nat.beq (hd c y) 0) * f y) = 0 := by
        rw [← lsum_zero C]
        refine lsum_congr (fun y hy => ?_)
        have hf := allFar_mem hC.1 y hy
        rw [nbeq_false (Nat.ne_of_gt hf.2)]; exact ind_false_mul _
      rw [e, hd_self]; show (1 : Int) * f c + 0 = f c; ring
    | tail _ hx =>
      show ind (Nat.beq (hd x c) 0) * f c + lsum C (fun y => ind (Nat.beq (hd x y) 0) * f y) = f x
      have hf := allFar_mem hC.1 x hx
      have h0 : Nat.beq (hd x c) 0 = false := by rw [hd_comm]; exact nbeq_false (Nat.ne_of_gt hf.2)
      rw [h0, lsum_diag hC.2 x hx f, ind_false_mul]; exact zzero_add (f x)

 
theorem lsum_diag_one {q n d : Nat} {C : List (Word q n)} (hC : IsCode q n d C) {x : Word q n}
    (hx : x ∈ C) : lsum C (fun y => ind (Nat.beq (hd x y) 0)) = 1 := by
  have e := lsum_diag hC x hx (fun _ => 1)
  rw [← e]; exact lsum_congr' (fun y => by show ind _ = ind _ * 1; ring)

end AqIV

end

 
section



set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

namespace AqIV
open CodeLab

 

 
def ltake {α : Type} : Nat → List α → List α
  | 0, _ => []
  | _+1, [] => []
  | k+1, a :: L => a :: ltake k L

theorem ltake_length {α : Type} : ∀ (k : Nat) (L : List α), k ≤ L.length → (ltake k L).length = k
  | 0, _, _ => rfl
  | k+1, [], h => absurd h (Nat.not_succ_le_zero k)
  | k+1, _ :: L, h => congrArg (· + 1) (ltake_length k L (Nat.le_of_succ_le_succ h))

theorem mem_ltake {α : Type} : ∀ (k : Nat) (L : List α) (a : α), a ∈ ltake k L → a ∈ L
  | 0, _, _, h => nomatch h
  | _+1, [], _, h => nomatch h
  | k+1, b :: L, a, h => by
    cases h with
    | head => exact List.Mem.head L
    | tail _ h => exact List.Mem.tail b (mem_ltake k L a h)

 
def lfilter {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | a :: L => cond (p a) (a :: lfilter p L) (lfilter p L)

 
def lmap {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | a :: L => f a :: lmap f L

theorem lmap_length {α β : Type} (f : α → β) : ∀ L : List α, (lmap f L).length = L.length
  | [] => rfl
  | _ :: L => congrArg (· + 1) (lmap_length f L)

theorem mem_lmap {α β : Type} (f : α → β) : ∀ (L : List α) (b : β), b ∈ lmap f L → ∃ a, a ∈ L ∧ b = f a
  | [], _, h => nomatch h
  | a :: L, b, h => by
    cases h with
    | head => exact ⟨a, List.Mem.head L, rfl⟩
    | tail _ h =>
      obtain ⟨c, hc, e⟩ := mem_lmap f L b h
      exact ⟨c, List.Mem.tail a hc, e⟩

theorem mem_lfilter {α : Type} (p : α → Bool) : ∀ (L : List α) (a : α), a ∈ lfilter p L → a ∈ L ∧ p a = true
  | [], _, h => nomatch h
  | b :: L, a, h => by
    cases hb : p b with
    | true =>
      have h' : a ∈ b :: lfilter p L := by
        have e : lfilter p (b :: L) = b :: lfilter p L := by show cond (p b) _ _ = _; rw [hb]; rfl
        rw [← e]; exact h
      cases h' with
      | head => exact ⟨List.Mem.head L, hb⟩
      | tail _ h' =>
        obtain ⟨h1, h2⟩ := mem_lfilter p L a h'
        exact ⟨List.Mem.tail b h1, h2⟩
    | false =>
      have h' : a ∈ lfilter p L := by
        have e : lfilter p (b :: L) = lfilter p L := by show cond (p b) _ _ = _; rw [hb]; rfl
        rw [← e]; exact h
      obtain ⟨h1, h2⟩ := mem_lfilter p L a h'
      exact ⟨List.Mem.tail b h1, h2⟩

 
theorem lfilter_length {α : Type} (p : α → Bool) : ∀ L : List α,
    ((lfilter p L).length : Int) = lsum L (fun a => ind (p a))
  | [] => rfl
  | a :: L => by
    show ((cond (p a) (a :: lfilter p L) (lfilter p L)).length : Int) = ind (p a) + lsum L (fun a => ind (p a))
    rw [← lfilter_length p L]
    cases p a with
    | true => show ((lfilter p L).length : Int) + 1 = 1 + ((lfilter p L).length : Int); ring
    | false => show (((lfilter p L).length : Nat) : Int) = 0 + ((lfilter p L).length : Int); ring

 

 
theorem allFar_mono {q n d d' : Nat} (h : d ≤ d') {x : Word q n} : ∀ {L : List (Word q n)},
    AllFar d' x L → AllFar d x L
  | [], _ => True.intro
  | _ :: _, hL => ⟨⟨Nat.le_trans h hL.1.1, hL.1.2⟩, allFar_mono h hL.2⟩

theorem isCode_mono {q n d d' : Nat} (h : d ≤ d') : ∀ {C : List (Word q n)}, IsCode q n d' C → IsCode q n d C
  | [], _ => True.intro
  | _ :: _, hC => ⟨allFar_mono h hC.1, isCode_mono h hC.2⟩

 
theorem isCode_ltake {q n d : Nat} : ∀ (k : Nat) (C : List (Word q n)), IsCode q n d C → IsCode q n d (ltake k C)
  | 0, _, _ => True.intro
  | _+1, [], _ => True.intro
  | k+1, _ :: C, h => ⟨allFar_of_mem (fun y hy => allFar_mem h.1 y (mem_ltake k C y hy)), isCode_ltake k C h.2⟩

 
theorem isCode_lfilter {q n d : Nat} (p : Word q n → Bool) : ∀ {C : List (Word q n)}, IsCode q n d C →
    IsCode q n d (lfilter p C)
  | [], _ => True.intro
  | c :: C, h => by
    show IsCode q n d (cond (p c) (c :: lfilter p C) (lfilter p C))
    cases p c with
    | true => exact ⟨allFar_of_mem (fun y hy => allFar_mem h.1 y (mem_lfilter p C y hy).1), isCode_lfilter p h.2⟩
    | false => exact isCode_lfilter p h.2

 

 
theorem exact_size_reduction {q n d N : Nat} (_hN : 1 ≤ N)
    (h : ∀ C : List (Word q n), IsCode q n d C → C.length = N → False) :
    ∀ C : List (Word q n), IsCode q n d C → C.length ≤ N - 1 := by
  intro C hC
  cases Nat.lt_or_ge C.length N with
  | inl hlt => exact Nat.le_pred_of_lt hlt
  | inr hge => exact (h (ltake N C) (isCode_ltake N C hC) (ltake_length N C hge)).elim

 
theorem exact_size_reduction' {q n d N : Nat}
    (h : ∀ C : List (Word q n), IsCode q n d C → C.length = N → False) :
    IsUB q n d (N - 1) := by
  intro C hC
  cases Nat.lt_or_ge C.length N with
  | inl hlt => exact Nat.le_pred_of_lt hlt
  | inr hge => exact (h (ltake N C) (isCode_ltake N C hC) (ltake_length N C hge)).elim

 
theorem exact_size_iff {q n d N : Nat} (hN : 1 ≤ N) :
    (∀ C : List (Word q n), IsCode q n d C → C.length = N → False) ↔ IsUB q n d (N - 1) := by
  refine ⟨exact_size_reduction', fun h C hC e => ?_⟩
  have h1 := h C hC
  rw [e] at h1
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt h1 (Nat.pred_lt (Nat.ne_of_gt hN)))

 
theorem no_code_above {q n d N : Nat}
    (h : ∀ C : List (Word q n), IsCode q n d C → C.length = N → False) :
    ∀ C : List (Word q n), IsCode q n d C → N ≤ C.length → False :=
  fun C hC hge => h (ltake N C) (isCode_ltake N C hC) (ltake_length N C hge)

 

 
theorem ub_mono_dist {q n d d' B : Nat} (h : d ≤ d') (hB : IsUB q n d B) : IsUB q n d' B :=
  fun C hC => hB C (isCode_mono h hC)

 

theorem hd_tl_ge {q n : Nat} (x y : Word q (n+1)) : hd x y ≤ hd (tl x) (tl y) + 1 := by
  rw [hd_succ, Nat.add_comm]
  exact Nat.add_le_add_left (nb_le_one _) _

theorem far_punct {q n d : Nat} (hd1 : 1 ≤ d) {x y : Word q (n+1)} (h : Far (d+1) x y) :
    Far d (tl x) (tl y) := by
  have h1 : d + 1 ≤ hd (tl x) (tl y) + 1 := Nat.le_trans h.1 (hd_tl_ge x y)
  have h2 : d ≤ hd (tl x) (tl y) := Nat.le_of_succ_le_succ h1
  exact ⟨h2, Nat.lt_of_lt_of_le hd1 h2⟩

theorem allFar_punct {q n d : Nat} (hd1 : 1 ≤ d) {x : Word q (n+1)} : ∀ {L : List (Word q (n+1))},
    AllFar (d+1) x L → AllFar d (tl x) (lmap tl L)
  | [], _ => True.intro
  | _ :: _, h => ⟨far_punct hd1 h.1, allFar_punct hd1 h.2⟩

 
theorem isCode_punct {q n d : Nat} (hd1 : 1 ≤ d) : ∀ {C : List (Word q (n+1))},
    IsCode q (n+1) (d+1) C → IsCode q n d (lmap tl C)
  | [], _ => True.intro
  | _ :: _, h => ⟨allFar_punct hd1 h.1, isCode_punct hd1 h.2⟩

 
theorem puncture_ub {q n d B : Nat} (hd1 : 1 ≤ d) (hB : IsUB q n d B) : IsUB q (n+1) (d+1) B := by
  intro C hC
  have h := hB (lmap tl C) (isCode_punct hd1 hC)
  rw [lmap_length] at h
  exact h

 

 
def shortC {q n : Nat} (a : Nat) (C : List (Word q (n+1))) : List (Word q n) :=
  lmap tl (lfilter (fun x => Nat.beq (w0 x).val a) C)

theorem hd_same_head {q n : Nat} {x y : Word q (n+1)} (h : (w0 x).val = (w0 y).val) :
    hd x y = hd (tl x) (tl y) := by
  rw [hd_succ, feq_of_val h]; exact Nat.zero_add _

 
theorem isCode_short {q n d : Nat} (a : Nat) {C : List (Word q (n+1))} (hC : IsCode q (n+1) d C) :
    IsCode q n d (shortC a C) := by
  have hF := isCode_lfilter (fun x => Nat.beq (w0 x).val a) hC
  
  have key : ∀ (L : List (Word q (n+1))), IsCode q (n+1) d L →
      (∀ x, x ∈ L → (w0 x).val = a) → IsCode q n d (lmap tl L) := by
    intro L
    induction L with
    | nil => intro _ _; exact True.intro
    | cons c L ih =>
      intro hL hall
      refine ⟨?_, ih hL.2 (fun x hx => hall x (List.Mem.tail c hx))⟩
      refine allFar_of_mem (fun y hy => ?_)
      obtain ⟨z, hz, e⟩ := mem_lmap tl L y hy
      subst e
      have f := allFar_mem hL.1 z hz
      have e2 : (w0 c).val = (w0 z).val := (hall c (List.Mem.head L)).trans (hall z (List.Mem.tail c hz)).symm
      refine ⟨?_, ?_⟩
      · rw [← hd_same_head e2]; exact f.1
      · rw [← hd_same_head e2]; exact f.2
  exact key _ hF (fun x hx => nbeq_eq (mem_lfilter _ C x hx).2)

theorem shortC_length {q n : Nat} (a : Nat) (C : List (Word q (n+1))) :
    ((shortC a C).length : Int) = lsum C (fun x => ind (Nat.beq (w0 x).val a)) := by
  show ((lmap tl (lfilter _ C)).length : Int) = _
  rw [lmap_length]; exact lfilter_length _ C

 
theorem shortC_sum {q n : Nat} (C : List (Word q (n+1))) :
    S q (fun a => ((shortC a C).length : Int)) = (C.length : Int) := by
  have e : S q (fun a => ((shortC a C).length : Int)) = S q (fun a => lsum C (fun x => ind (Nat.beq (w0 x).val a))) :=
    S_congr (fun a _ => shortC_length a C)
  rw [e, ← lsum_S]
  have e2 : lsum C (fun x => S q (fun a => ind (Nat.beq (w0 x).val a))) = lsum C (fun _ => 1) :=
    lsum_congr' (fun x => by
      have h := S_beq' (w0 x).isLt (fun _ => (1 : Int))
      rw [← h]; exact S_congr (fun i _ => by show _ = _ * 1; ring))
  rw [e2, lsum_const]; ring

 
theorem shorten_ub {q n d B : Nat} (hB : IsUB q n d B) : IsUB q (n+1) d (q * B) := by
  intro C hC
  have hs := shortC_sum C
  have hle : S q (fun a => ((shortC a C).length : Int)) ≤ S q (fun _ => (B : Int)) :=
    S_le (fun a _ => zcast_le (hB _ (isCode_short a hC)))
  rw [hs, S_const] at hle
  exact nat_le_of_zcast (by show (C.length : Int) ≤ (q : Int) * (B : Int); exact hle)

 
theorem shortening_exists {q n : Nat} (hq : 1 ≤ q) (C : List (Word q (n+1))) :
    ∃ a, a < q ∧ C.length ≤ q * (shortC a C).length := by
  cases nat_search (fun a => C.length ≤ q * (shortC a C).length) q with
  | inl h => exact h
  | inr h =>
    
    have hlt : S q (fun a => (q : Int) * ((shortC a C).length : Int)) ≤ S q (fun _ => (C.length : Int) - 1) :=
      S_le (fun a ha => by
        have h1 : q * (shortC a C).length < C.length := Nat.lt_of_not_le (h a ha)
        have h2 : ((q * (shortC a C).length : Nat) : Int) + 1 ≤ (C.length : Int) := zcast_lt h1
        have h3 : (q : Int) * ((shortC a C).length : Int) + 1 ≤ (C.length : Int) := h2
        zlin h3)
    rw [S_mul, shortC_sum, S_const] at hlt
    have hq' : (1 : Int) ≤ (q : Int) := zcast_le hq
    have : (q : Int) * (C.length : Int) ≤ (q : Int) * ((C.length : Int) - 1) := hlt
    have h3 : (0 : Int) ≤ -(q : Int) := by zlin this
    exact absurd (zle_trans hq' (znonpos_of_neg h3)) (by decide)

 

 
def ext0 {q n : Nat} (hq : 0 < q) (x : Word q n) : Word q (n+1) := fcons ⟨0, hq⟩ x

theorem hd_ext0 {q n : Nat} (hq : 0 < q) (x y : Word q n) : hd (ext0 hq x) (ext0 hq y) = hd x y := by
  rw [hd_succ]
  show nb (!(Nat.beq 0 0)) + hd x y = hd x y
  exact Nat.zero_add _

theorem allFar_ext0 {q n d : Nat} (hq : 0 < q) {x : Word q n} : ∀ {L : List (Word q n)},
    AllFar d x L → AllFar d (ext0 hq x) (lmap (ext0 hq) L)
  | [], _ => True.intro
  | y :: _, h => ⟨by unfold Far; rw [hd_ext0]; exact h.1, allFar_ext0 hq h.2⟩

theorem isCode_ext0 {q n d : Nat} (hq : 0 < q) : ∀ {C : List (Word q n)}, IsCode q n d C →
    IsCode q (n+1) d (lmap (ext0 hq) C)
  | [], _ => True.intro
  | _ :: _, h => ⟨allFar_ext0 hq h.1, isCode_ext0 hq h.2⟩

 
theorem ub_mono_length {q n d B : Nat} (hq : 0 < q) (hB : IsUB q (n+1) d B) : IsUB q n d B := by
  intro C hC
  have h := hB _ (isCode_ext0 hq hC)
  rw [lmap_length] at h
  exact h

end AqIV

end

 
section



set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

namespace AqIV
open CodeLab

 

 
def ivc (Y κ : Int) : Int := (Y - κ) * (Y - κ - 1)

 
def ivc3 (B Y κ : Int) : Int := (B - Y) * ivc Y κ

 
theorem consec_nonneg (u : Int) : 0 ≤ u * (u - 1) := by
  cases zle_or_lt u 0 with
  | inl h =>
    have h1 : 0 ≤ -u := zneg_nonneg h
    have h2 : 0 ≤ -(u - 1) := zle_trans h1 (by zlin zzero_le_one)
    have h3 := zmul_nonneg h1 h2
    zlin h3
  | inr h =>
    have h1 : 0 + 1 ≤ u := zadd_one_le_of_lt h
    have h2 : 0 ≤ u - 1 := by zlin h1
    exact zmul_nonneg (zle_trans (by zlin zzero_le_one) h1) h2

 
theorem ivc_nonneg (Y κ : Int) : 0 ≤ ivc Y κ := consec_nonneg (Y - κ)

 
theorem ivc3_nonneg {B Y : Int} (κ : Int) (h : Y ≤ B) : 0 ≤ ivc3 B Y κ :=
  zmul_nonneg (zsub_nonneg h) (ivc_nonneg Y κ)

theorem ivc_expand (Y κ : Int) : ivc Y κ = Y * Y - (2 * κ + 1) * Y + κ * (κ + 1) := by
  unfold ivc; ring

theorem ivc3_expand (B Y κ : Int) :
    ivc3 B Y κ = -(Y * Y * Y) + (B + 2 * κ + 1) * (Y * Y) - (B * (2 * κ + 1) + κ * (κ + 1)) * Y
      + B * (κ * (κ + 1)) := by
  unfold ivc3 ivc; ring

 

section sel
variable {α γ : Type}

 
noncomputable def occ (L : List α) (sel : γ → α → Bool) (c : γ) : Int := lsum L (fun a => ind (sel c a))

theorem occ_sq (L : List α) (sel : γ → α → Bool) (c : γ) :
    occ L sel c * occ L sel c = lsum L (fun a => lsum L (fun b => ind (sel c a && sel c b))) := by
  unfold occ
  rw [← lsum_outer]
  exact lsum_congr' (fun a => lsum_congr' (fun b => (ind_and _ _).symm))

theorem occ_cube (L : List α) (sel : γ → α → Bool) (c : γ) :
    occ L sel c * occ L sel c * occ L sel c =
      lsum L (fun a => lsum L (fun b => lsum L (fun e => ind (sel c a && sel c b && sel c e)))) := by
  rw [occ_sq, ← lsum_mul_right]
  refine lsum_congr' (fun a => ?_)
  rw [← lsum_mul_right]
  refine lsum_congr' (fun b => ?_)
  unfold occ
  rw [← lsum_mul]
  exact lsum_congr' (fun e => by rw [ind_and (sel c a && sel c b)])



theorem ivcut_nonneg (K : List γ) (L : List α) (sel : γ → α → Bool) (κ : Int) :
    0 ≤ lsum K (fun c => ivc (occ L sel c) κ) :=
  lsum_nonneg (fun _ _ => ivc_nonneg _ κ)

 
theorem ivcut_expand (K : List γ) (L : List α) (sel : γ → α → Bool) (κ : Int) :
    lsum K (fun c => ivc (occ L sel c) κ) =
      lsum K (fun c => lsum L (fun a => lsum L (fun b => ind (sel c a && sel c b))))
      - (2 * κ + 1) * lsum K (fun c => lsum L (fun a => ind (sel c a)))
      + (K.length : Int) * (κ * (κ + 1)) := by
  have e : ∀ c, ivc (occ L sel c) κ =
      lsum L (fun a => lsum L (fun b => ind (sel c a && sel c b))) - (2 * κ + 1) * occ L sel c
        + κ * (κ + 1) := fun c => by rw [ivc_expand, occ_sq]
  rw [lsum_congr' e, lsum_add, lsum_sub, lsum_mul, lsum_const]
  rfl

 
theorem ivcut3_nonneg (K : List γ) (L : List α) (sel : γ → α → Bool) (B κ : Int)
    (hB : ∀ c, c ∈ K → occ L sel c ≤ B) : 0 ≤ lsum K (fun c => ivc3 B (occ L sel c) κ) :=
  lsum_nonneg (fun c hc => ivc3_nonneg κ (hB c hc))

 
theorem ivcut3_expand (K : List γ) (L : List α) (sel : γ → α → Bool) (B κ : Int) :
    lsum K (fun c => ivc3 B (occ L sel c) κ) =
      -lsum K (fun c => lsum L (fun a => lsum L (fun b => lsum L (fun e => ind (sel c a && sel c b && sel c e)))))
      + (B + 2 * κ + 1) * lsum K (fun c => lsum L (fun a => lsum L (fun b => ind (sel c a && sel c b))))
      - (B * (2 * κ + 1) + κ * (κ + 1)) * lsum K (fun c => lsum L (fun a => ind (sel c a)))
      + (K.length : Int) * (B * (κ * (κ + 1))) := by
  have e : ∀ c, ivc3 B (occ L sel c) κ =
      -lsum L (fun a => lsum L (fun b => lsum L (fun e => ind (sel c a && sel c b && sel c e))))
      + (B + 2 * κ + 1) * lsum L (fun a => lsum L (fun b => ind (sel c a && sel c b)))
      - (B * (2 * κ + 1) + κ * (κ + 1)) * occ L sel c + B * (κ * (κ + 1)) := fun c => by
    rw [ivc3_expand, occ_cube, occ_sq]
  rw [lsum_congr' e, lsum_add, lsum_sub, lsum_add, lsum_neg, lsum_mul, lsum_mul, lsum_const]
  rfl

end sel

 

section part
variable {α : Type}

 
noncomputable def occB (L : List α) (π : α → Nat) (b : Nat) : Int := lsum L (fun a => ind (Nat.beq (π a) b))

 
noncomputable def pairsSame (L : List α) (π : α → Nat) : Int := lsum L (fun a => lsum L (fun a' => ind (Nat.beq (π a) (π a'))))

 
noncomputable def triplesSame (L : List α) (π : α → Nat) : Int :=
  lsum L (fun a => lsum L (fun a' => lsum L (fun a'' => ind (Nat.beq (π a) (π a') && Nat.beq (π a) (π a'')))))

theorem part_sum {L : List α} {π : α → Nat} {m : Nat} (hπ : ∀ a, a ∈ L → π a < m) :
    S m (fun b => occB L π b) = (L.length : Int) := by
  unfold occB
  rw [← lsum_S, ← lsum_one L]
  refine lsum_congr (fun a ha => ?_)
  have h := S_beq' (hπ a ha) (fun _ => (1 : Int))
  rw [← h]; exact S_congr (fun b _ => by show _ = _ * 1; ring)

theorem part_sq {L : List α} {π : α → Nat} {m : Nat} (hπ : ∀ a, a ∈ L → π a < m) :
    S m (fun b => occB L π b * occB L π b) = pairsSame L π := by
  unfold occB pairsSame
  have e : ∀ b, lsum L (fun a => ind (Nat.beq (π a) b)) * lsum L (fun a => ind (Nat.beq (π a) b))
      = lsum L (fun a => lsum L (fun a' => ind (Nat.beq (π a) b) * ind (Nat.beq (π a') b))) :=
    fun b => (lsum_outer L _).symm
  rw [S_congr (fun b _ => e b), ← lsum_S]
  refine lsum_congr (fun a ha => ?_)
  rw [← lsum_S]
  refine lsum_congr (fun a' _ => ?_)
  rw [S_beq' (hπ a ha) (fun b => ind (Nat.beq (π a') b)), nbeq_comm]

theorem part_cube {L : List α} {π : α → Nat} {m : Nat} (hπ : ∀ a, a ∈ L → π a < m) :
    S m (fun b => occB L π b * occB L π b * occB L π b) = triplesSame L π := by
  unfold triplesSame
  have e : ∀ b, occB L π b * occB L π b * occB L π b =
      lsum L (fun a => lsum L (fun a' => lsum L (fun a'' =>
        ind (Nat.beq (π a) b) * (ind (Nat.beq (π a') b) * ind (Nat.beq (π a'') b))))) := fun b => by
    unfold occB
    rw [← lsum_outer L (fun a => ind (Nat.beq (π a) b)), ← lsum_mul_right]
    refine lsum_congr' (fun a => ?_)
    rw [← lsum_mul_right]
    refine lsum_congr' (fun a' => ?_)
    rw [← lsum_mul]
    exact lsum_congr' (fun a'' => by ring)
  rw [S_congr (fun b _ => e b), ← lsum_S]
  refine lsum_congr (fun a ha => ?_)
  rw [← lsum_S]
  refine lsum_congr' (fun a' => ?_)
  rw [← lsum_S]
  refine lsum_congr' (fun a'' => ?_)
  rw [S_beq' (hπ a ha) (fun b => ind (Nat.beq (π a') b) * ind (Nat.beq (π a'') b)), nbeq_comm (π a') (π a),
    nbeq_comm (π a'') (π a), ← ind_and]

 
theorem part_cut_nonneg (L : List α) (π : α → Nat) (m : Nat) (κ : Int) :
    0 ≤ S m (fun b => ivc (occB L π b) κ) :=
  S_nonneg (fun _ _ => ivc_nonneg _ κ)

 
theorem part_cut_expand {L : List α} {π : α → Nat} {m : Nat} (hπ : ∀ a, a ∈ L → π a < m) (κ : Int) :
    S m (fun b => ivc (occB L π b) κ) =
      pairsSame L π - (2 * κ + 1) * (L.length : Int) + (m : Int) * (κ * (κ + 1)) := by
  rw [S_congr (fun b _ => ivc_expand (occB L π b) κ), S_add, S_sub, S_mul, part_sq hπ, part_sum hπ, S_const]

 
theorem part_cut3_nonneg (L : List α) (π : α → Nat) (m : Nat) (B κ : Int)
    (hB : ∀ b, b < m → occB L π b ≤ B) : 0 ≤ S m (fun b => ivc3 B (occB L π b) κ) :=
  S_nonneg (fun b hb => ivc3_nonneg κ (hB b hb))

 
theorem part_cut3_expand {L : List α} {π : α → Nat} {m : Nat} (hπ : ∀ a, a ∈ L → π a < m) (B κ : Int) :
    S m (fun b => ivc3 B (occB L π b) κ) =
      -triplesSame L π + (B + 2 * κ + 1) * pairsSame L π - (B * (2 * κ + 1) + κ * (κ + 1)) * (L.length : Int)
      + (m : Int) * (B * (κ * (κ + 1))) := by
  rw [S_congr (fun b _ => ivc3_expand B (occB L π b) κ), S_add, S_sub, S_add, S_neg, S_mul, S_mul,
    part_cube hπ, part_sq hπ, part_sum hπ, S_const]

end part

 

 
noncomputable def pairsDist {q n : Nat} (C : List (Word q n)) (π : Word q n → Nat) : Int :=
  lsum C (fun x => lsum C (fun y => ind (Nat.beq (π x) (π y)) * ind (!(Nat.beq (hd x y) 0))))

 
theorem pairsSame_code {q n d : Nat} {C : List (Word q n)} (hC : IsCode q n d C) (π : Word q n → Nat) :
    pairsSame C π = pairsDist C π + (C.length : Int) := by
  unfold pairsSame pairsDist
  rw [← lsum_one C, ← lsum_add]
  refine lsum_congr (fun x hx => ?_)
  have e : lsum C (fun y => ind (Nat.beq (π x) (π y))) =
      lsum C (fun y => ind (Nat.beq (π x) (π y)) * ind (!(Nat.beq (hd x y) 0)))
        + lsum C (fun y => ind (Nat.beq (hd x y) 0) * ind (Nat.beq (π x) (π y))) := by
    rw [← lsum_add]
    exact lsum_congr' (fun y => by rw [ind_not]; ring)
  rw [e, lsum_diag hC x hx (fun y => ind (Nat.beq (π x) (π y))), nbeq_refl]
  rfl



theorem code_cut {q n d : Nat} {C : List (Word q n)} (hC : IsCode q n d C) {π : Word q n → Nat} {m : Nat}
    (hπ : ∀ x, π x < m) (κ : Int) :
    S m (fun b => ivc (occB C π b) κ) = pairsDist C π - 2 * κ * (C.length : Int) + (m : Int) * (κ * (κ + 1))
    ∧ 0 ≤ pairsDist C π - 2 * κ * (C.length : Int) + (m : Int) * (κ * (κ + 1)) := by
  have e : S m (fun b => ivc (occB C π b) κ) =
      pairsDist C π - 2 * κ * (C.length : Int) + (m : Int) * (κ * (κ + 1)) := by
    rw [part_cut_expand (fun x _ => hπ x) κ, pairsSame_code hC π]; ring
  exact ⟨e, e ▸ part_cut_nonneg C π m κ⟩

 
theorem code_cut_exact {q n d N : Nat} {C : List (Word q n)} (hC : IsCode q n d C) (hN : C.length = N)
    {π : Word q n → Nat} {m : Nat} (hπ : ∀ x, π x < m) (κ : Int) :
    2 * κ * (N : Int) - (m : Int) * (κ * (κ + 1)) ≤ pairsDist C π := by
  have h := (code_cut hC hπ κ).2
  rw [hN] at h
  zlin h

 



theorem cond2_cut {q n : Nat} (C : List (Word q n)) {π : Word q n → Word q n → Nat} {m : Nat}
    (hπ : ∀ u w, π u w < m) (κ : Int) :
    lsum C (fun u => S m (fun b => ivc (occB C (π u) b) κ)) =
      lsum C (fun u => lsum C (fun w => lsum C (fun w' => ind (Nat.beq (π u w) (π u w')))))
      - (2 * κ + 1) * ((C.length : Int) * (C.length : Int)) + (C.length : Int) * ((m : Int) * (κ * (κ + 1)))
    ∧ 0 ≤ lsum C (fun u => S m (fun b => ivc (occB C (π u) b) κ)) := by
  refine ⟨?_, lsum_nonneg (fun u _ => part_cut_nonneg C (π u) m κ)⟩
  rw [lsum_congr' (fun u => part_cut_expand (fun w _ => hπ u w) κ), lsum_add, lsum_sub, lsum_const, lsum_const]
  unfold pairsSame
  ring



theorem cond3_cut {q n : Nat} (C : List (Word q n)) {π : Word q n → Word q n → Word q n → Nat} {m : Nat}
    (hπ : ∀ u v w, π u v w < m) (κ : Int) :
    lsum C (fun u => lsum C (fun v => S m (fun b => ivc (occB C (π u v) b) κ))) =
      lsum C (fun u => lsum C (fun v => lsum C (fun w => lsum C (fun w' => ind (Nat.beq (π u v w) (π u v w'))))))
      - (2 * κ + 1) * ((C.length : Int) * (C.length : Int) * (C.length : Int))
      + (C.length : Int) * (C.length : Int) * ((m : Int) * (κ * (κ + 1)))
    ∧ 0 ≤ lsum C (fun u => lsum C (fun v => S m (fun b => ivc (occB C (π u v) b) κ))) := by
  refine ⟨?_, lsum_nonneg (fun u _ => lsum_nonneg (fun v _ => part_cut_nonneg C (π u v) m κ))⟩
  have e : ∀ u, lsum C (fun v => S m (fun b => ivc (occB C (π u v) b) κ)) =
      lsum C (fun v => lsum C (fun w => lsum C (fun w' => ind (Nat.beq (π u v w) (π u v w')))))
      - (2 * κ + 1) * ((C.length : Int) * (C.length : Int)) + (C.length : Int) * ((m : Int) * (κ * (κ + 1))) :=
    fun u => (cond2_cut C (π := π u) (hπ u) κ).1
  rw [lsum_congr' e, lsum_add, lsum_sub, lsum_const, lsum_const]
  ring

 



theorem code_cut3 {q n : Nat} (C : List (Word q n)) {π : Word q n → Nat} {m : Nat}
    (hπ : ∀ x, π x < m) (B κ : Int) (hB : ∀ b, b < m → occB C π b ≤ B) :
    S m (fun b => ivc3 B (occB C π b) κ) =
      -triplesSame C π + (B + 2 * κ + 1) * pairsSame C π - (B * (2 * κ + 1) + κ * (κ + 1)) * (C.length : Int)
      + (m : Int) * (B * (κ * (κ + 1)))
    ∧ 0 ≤ S m (fun b => ivc3 B (occB C π b) κ) :=
  ⟨part_cut3_expand (fun x _ => hπ x) B κ, part_cut3_nonneg C π m B κ hB⟩

 
theorem occB_le_length {α : Type} (L : List α) (π : α → Nat) (b : Nat) : occB L π b ≤ (L.length : Int) := by
  unfold occB
  rw [← lsum_one L]
  exact lsum_le (fun a _ => ind_le_one _)

 

 
def ivcQ (s a Y : Int) : Int := (s * Y - a) * (s * Y - a - s)

 
theorem ivcQ_int (s k Y : Int) : 0 ≤ ivcQ s (s * k) Y := by
  have h : ivcQ s (s * k) Y = (s * s) * ivc Y k := by unfold ivcQ ivc; ring
  rw [h]; exact zmul_nonneg (zsq_nonneg s) (ivc_nonneg Y k)

 
theorem ivcQ_frac_neg (s k ρ : Int) (h1 : 0 < ρ) (h2 : ρ < s) : ivcQ s (s * k + ρ) (k + 1) < 0 := by
  have e : ivcQ s (s * k + ρ) (k + 1) = -((s - ρ) * ρ) := by unfold ivcQ; ring
  rw [e]
  have h3 : 0 < s - ρ := by
    have := zadd_one_le_of_lt h2
    exact zlt_of_add_one_le (by zlin this)
  have h4 := zmul_pos h3 h1
  exact zlt_of_add_one_le (by have := zadd_one_le_of_lt h4; zlin this)

 
def b0 : Word 2 1 := fun _ => ⟨0, Nat.succ_pos 1⟩
def b1 : Word 2 1 := fun _ => ⟨1, Nat.lt_succ_self 1⟩

theorem code_b0 : IsCode 2 1 1 [b0] := ⟨True.intro, True.intro⟩

theorem code_b01 : IsCode 2 1 1 [b0, b1] :=
  ⟨⟨⟨Nat.le_refl 1, Nat.succ_pos 0⟩, True.intro⟩, ⟨True.intro, True.intro⟩⟩



theorem kappa_int_needed :
    ¬ (∀ C : List (Word 2 1), IsCode 2 1 1 C → 0 ≤ S 1 (fun b => ivcQ 2 1 (occB C (fun _ => 0) b))) := by
  intro h
  have h1 := h [b0] code_b0
  have e : S 1 (fun b => ivcQ 2 1 (occB [b0] (fun _ => 0) b)) = -1 := rfl
  rw [e] at h1
  exact absurd h1 (by decide)

 
theorem bound_needed :
    ¬ (∀ C : List (Word 2 1), IsCode 2 1 1 C → ∀ B κ : Int,
        0 ≤ S 1 (fun b => ivc3 B (occB C (fun _ => 0) b) κ)) := by
  intro h
  have h1 := h [b0, b1] code_b01 1 0
  have e : S 1 (fun b => ivc3 1 (occB [b0, b1] (fun _ => 0) b) 0) = -2 := rfl
  rw [e] at h1
  exact absurd h1 (by decide)



theorem kappa_int_needed3 :
    ¬ (∀ C : List (Word 2 1), IsCode 2 1 1 C → ∀ B : Int, (∀ b, b < 1 → occB C (fun _ => 0) b ≤ B) →
        0 ≤ S 1 (fun b => (B - occB C (fun _ => 0) b) * ivcQ 2 1 (occB C (fun _ => 0) b))) := by
  intro h
  have hb : ∀ b, b < 1 → occB [b0] (fun _ => 0) b ≤ 2 := fun b _ => by
    unfold occB
    exact zle_trans (lsum_le (fun _ _ => ind_le_one _)) (by decide)
  have h1 := h [b0] code_b0 2 hb
  have e : S 1 (fun b => (2 - occB [b0] (fun _ => 0) b) * ivcQ 2 1 (occB [b0] (fun _ => 0) b)) = -1 := rfl
  rw [e] at h1
  exact absurd h1 (by decide)

end AqIV

end

 
section

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

namespace CodeFoundation
open CodeLab AqIV
noncomputable section


instance num5 (ρ : List Int) : Reify ρ (5 : Int) (.num 5) ρ := reifyNum ρ 5
instance num7 (ρ : List Int) : Reify ρ (7 : Int) (.num 7) ρ := reifyNum ρ 7
instance num8 (ρ : List Int) : Reify ρ (8 : Int) (.num 8) ρ := reifyNum ρ 8
instance num10 (ρ : List Int) : Reify ρ (10 : Int) (.num 10) ρ := reifyNum ρ 10
instance num11 (ρ : List Int) : Reify ρ (11 : Int) (.num 11) ρ := reifyNum ρ 11
instance num12 (ρ : List Int) : Reify ρ (12 : Int) (.num 12) ρ := reifyNum ρ 12
instance num13 (ρ : List Int) : Reify ρ (13 : Int) (.num 13) ρ := reifyNum ρ 13
instance num15 (ρ : List Int) : Reify ρ (15 : Int) (.num 15) ρ := reifyNum ρ 15
instance num16 (ρ : List Int) : Reify ρ (16 : Int) (.num 16) ρ := reifyNum ρ 16
instance num34 (ρ : List Int) : Reify ρ (34 : Int) (.num 34) ρ := reifyNum ρ 34
instance num40 (ρ : List Int) : Reify ρ (40 : Int) (.num 40) ρ := reifyNum ρ 40
instance num48 (ρ : List Int) : Reify ρ (48 : Int) (.num 48) ρ := reifyNum ρ 48
instance num59 (ρ : List Int) : Reify ρ (59 : Int) (.num 59) ρ := reifyNum ρ 59

 
def Tri (x : Int) : Prop := ∃ k : Int, x = 3*k

theorem tadd {x y : Int} (hx : Tri x) (hy : Tri y) : Tri (x+y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a+b, by rw [ha,hb]; ring⟩

theorem tmul (z : Int) {x : Int} (h : Tri x) : Tri (z*x) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨z*a, by rw [ha]; ring⟩

theorem triOr (x : Int) : Tri x ∨ ∃ d : Int, Tri (d*x-1) := by
  have aux : ∀ n : Nat, Tri (n:Int) ∨ Tri ((n:Int)-1) ∨ Tri ((n:Int)+1) := by
    intro n
    induction n with
    | zero => exact .inl ⟨0,rfl⟩
    | succ n ih =>
      rw [Int.natCast_succ]
      rcases ih with h|h|h
      · exact .inr (.inl (by rw [show (n:Int)+1-1=(n:Int) by ring]; exact h))
      · right; right
        obtain ⟨a,ha⟩ := h
        exact ⟨a+1, by lin_eq ha⟩
      · exact .inl h
  have pos : ∀ n : Nat, Tri (n:Int) ∨ ∃ d : Int, Tri (d*(n:Int)-1) := by
    intro n
    rcases aux n with h|h|h
    · exact .inl h
    · exact .inr ⟨1,by rw [show (1:Int)*n-1=n-1 by ring]; exact h⟩
    · obtain ⟨a,ha⟩ := h
      exact .inr ⟨-1,-a,by lin_eq ha.symm⟩
  cases x with
  | ofNat n => exact pos n
  | negSucc n =>
    change Tri (-((n+1:Nat):Int)) ∨ ∃ d : Int, Tri (d*(-((n+1:Nat):Int))-1)
    rcases pos (n+1) with h|⟨d,h⟩
    · left; obtain ⟨a,ha⟩ := h
      exact ⟨-a,by lin_eq ha.symm⟩
    · right; refine ⟨-d,?_⟩
      rw [show -d*(-((n+1:Nat):Int))-1 = d*((n+1:Nat):Int)-1 by ring]
      exact h

theorem notTriGap (a b : Int) (h1 : 3*a < b) (h2 : b < 3*(a+1)) : ¬ Tri b := by
  rintro ⟨t,ht⟩
  rw [ht] at h1 h2
  rcases zle_or_lt t a with h|h
  · exact znot_lt_of_le (zmul_le_mul_left (by decide : (0:Int) ≤ 3) h) h1
  · exact znot_lt_of_le (zmul_le_mul_left (by decide : (0:Int) ≤ 3) (zadd_one_le_of_lt h)) h2

section
variable {α : Type}
abbrev Terms (α : Type) := List ((α → Int) × (α → Int))
def ev (s : Terms α) (x y : α) := lsum s (fun p => p.1 x * p.2 y)

theorem mappedLen {β : Type} (f : α → β) (s : List α) : (s.map f).length = s.length := by
  induction s with
  | nil => rfl
  | cons a s ih => exact congrArg (· + 1) ih

theorem evShift (s : Terms α) (b : α → Int) (x u v : α) :
    ev (s.map (fun p => (fun w => p.1 w - b w * p.1 x, p.2))) u v =
      ev s u v - b u * ev s x v := by
  unfold ev
  rw [lsum_map, ← lsum_mul, ← lsum_sub]
  exact lsum_congr' (fun p => by dsimp only; ring)

 
theorem peel (x : α) (s : Terms α) :
    (∀ v, Tri (ev s x v)) ∨
    ∃ (t : Terms α) (b : α → Int), t.length + 1 = s.length ∧
      ∀ u v, Tri (ev t u v - ev s u v + b u * ev s x v) := by
  induction s with
  | nil => exact .inl (fun _ => ⟨0,rfl⟩)
  | cons p s ih =>
    have e : ∀ u v, ev (p::s) u v = p.1 u * p.2 v + ev s u v := fun _ _ => rfl
    rcases triOr (p.1 x) with hp|⟨d,hd⟩
    · rcases ih with h|⟨t,b,hlen,h⟩
      · left; intro v
        rw [e,show p.1 x * p.2 v = p.2 v * p.1 x by ring]
        exact tadd (tmul _ hp) (h v)
      · right; refine ⟨p::t,b,congrArg (· + 1) hlen,?_⟩
        intro u v
        change Tri (p.1 u*p.2 v + ev t u v - _ + _)
        rw [e,e]
        obtain ⟨k,hk⟩ := tadd (h u v) (tmul (b u * p.2 v) hp)
        exact ⟨k, by lin_eq hk⟩
    · right
      let b := fun u => p.1 u * d
      refine ⟨s.map (fun q => (fun w => q.1 w - b w * q.1 x, q.2)), b, ?_, ?_⟩
      · rw [mappedLen]; rfl
      · intro u v
        rw [evShift,e,e]
        obtain ⟨k,hk⟩ := tmul (p.1 u * p.2 v) hd
        exact ⟨k, by unfold b; lin_eq hk⟩



theorem tri_rank (g : α → α → Int) (L : List α)
    (hg : ∀ x, x ∈ L → ∀ y, y ∈ L → 0 ≤ g x y)
    (hs : ∀ x y, g x y = g y x) (s : Terms α)
    (hd : ∀ x, x ∈ L → ¬ Tri (ev s x x))
    (hup : ∀ x, x ∈ L → ∀ y, y ∈ L → x ≠ y → g x y = 0 → Tri (ev s x y))
    (hn : L.Pairwise (fun x y => x ≠ y)) :
    2*((L.length:Int) - s.length) ≤ lsum L (fun x => lsum L (g x)) := by
  induction L generalizing s with
  | nil =>
    change 2*(0 - (s.length:Int)) ≤ 0
    zlin zmul_nonneg (by decide : (0:Int) ≤ 2) (znn_ofNat s.length)
  | cons x L ih =>
    have hx := List.Mem.head (a:=x) L
    have mem := fun y (hy : y ∈ L) => List.Mem.tail x hy
    have ne : ∀ y, y ∈ L → x ≠ y := by cases hn with | cons h _ => exact h
    have hn' : L.Pairwise (fun i j => i ≠ j) := by cases hn with | cons _ h => exact h
    have ih' := ih (fun u hu v hv => hg u (mem u hu) v (mem v hv)) 
    have cross : lsum L (fun u => g u x) = lsum L (g x) := lsum_congr' (fun u => hs u x)
    change 2*(((L.length:Int)+1) - s.length) ≤
      (g x x + lsum L (g x)) + lsum L (fun y => g y x + lsum L (g y))
    rw [lsum_add,cross]
    have hxx := hg x hx x hx
    have nn := fun y (hy : y ∈ L) => hg x hx y (mem y hy)
    have hsum := lsum_nonneg (f:=g x) nn
    rcases zle_or_lt (lsum L (g x)) 0 with hz|hz
    · have he : ∀ y, y ∈ L → g x y = 0 := by
        have aux : ∀ (T : List α), (∀ y, y ∈ T → 0 ≤ g x y) → lsum T (g x) ≤ 0 →
            ∀ y, y ∈ T → g x y = 0 := by
          intro T
          induction T with
          | nil => intro _ _ y hy; nomatch hy
          | cons z T ht =>
            intro h h' y hy
            have a := h z (List.Mem.head T)
            have b := fun u (hu : u ∈ T) => h u (List.Mem.tail z hu)
            have c := lsum_nonneg (f:=g x) b
            rw [lsum_cons] at h'
            cases hy with
            | head => exact zle_antisymm (by zlin zadd_le_add h' c) a
            | tail _ hu => exact ht b (by zlin zadd_le_add h' a) y hu
        exact aux L nn hz
      rcases peel x s with h|⟨t,b,hlen,h⟩
      · exact (hd x hx (h x)).elim
      have rem : ∀ u v, v ∈ L → Tri (ev t u v - ev s u v) := by
        intro u v hv
        obtain ⟨k,hk⟩ := tadd (h u v) (tmul (-(b u)) (hup x hx v (mem v hv) (ne v hv) (he v hv)))
        exact ⟨k,by lin_eq hk⟩
      have hrec := ih' t (fun u hu htri => hd u (mem u hu) (by
        obtain ⟨k,hk⟩ := tadd htri (tmul (-1) (rem u u hu))
        exact ⟨k,by lin_eq hk⟩))
        (fun u hu v hv hne h0 => by
          obtain ⟨k,hk⟩ := tadd (rem u v hv) (hup u (mem u hu) v (mem v hv) hne h0)
          exact ⟨k,by lin_eq hk⟩) hn'
      rw [← hlen, Int.natCast_succ]
      zlin zadd_le_add (zadd_le_add hxx (zadd_le_add hsum hsum)) hrec
    · have hrec := ih' s (fun u hu => hd u (mem u hu))
        (fun u hu v hv => hup u (mem u hu) v (mem v hv)) hn'
      have hp := zadd_one_le_of_lt hz
      zlin zadd_le_add (zadd_le_add hxx (zadd_le_add hp hp)) hrec
end

end
end CodeFoundation
#print axioms CodeFoundation.tri_rank

end

 
section

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

namespace CodeFoundation
open CodeLab AqIV
noncomputable section

abbrev W := AqIV.Word 4 11
abbrev Code := List W

def coord {n : Nat} (i : Nat) (x : AqIV.Word 4 n) : Nat :=
  if h : i < n then (x ⟨i,h⟩).val else 0

theorem c_lt {n i : Nat} (x : AqIV.Word 4 n) : coord i x < 4 := by
  unfold coord
  split
  · exact (x _).isLt
  · decide

theorem agS {n : Nat} (x y : AqIV.Word 4 n) :
    S n (fun i => ind (Nat.beq (coord i x) (coord i y))) = (ag2 x y : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [S_succ_left,ag2_succ,Int.natCast_add]
    have e : ∀ (z : AqIV.Word 4 (n+1)) i, i < n → coord (i+1) z = coord i (tl z) := by
      intro z i h
      unfold coord
      rw [dite_eq_left (Nat.succ_lt_succ h), dite_eq_left h]
      rfl
    rw [S_congr (g:=fun i => ind (Nat.beq (coord i (tl x)) (coord i (tl y))))
      (fun i h => by rw [e x i h,e y i h]), ih]
    have e0 : ∀ z : AqIV.Word 4 (n+1), coord 0 z = (w0 z).val := by
      intro z
      unfold coord
      rw [dite_eq_left (Nat.succ_pos n)]
      rfl
    rw [e0,e0]
    change ind (feq (w0 x) (w0 y)) + _ = _
    cases feq (w0 x) (w0 y) <;> rfl

def ag (x y : W) : Int := ag2 x y
def posEq (i : Nat) (x y : W) := ind (Nat.beq (coord i x) (coord i y))
def irr (x y : W) : Int := ind (Nat.beq (ag2 x y) 1 || Nat.beq (ag2 x y) 2)
def diag (x y : W) : Int := ind (Nat.beq (AqIV.hd x y) 0)
def loss (x y : W) : Int := 3 - ag x y + 8 * diag x y
def count (C : Code) := lsum C (fun x => lsum C (irr x))

theorem iNN (x y : W) : 0 ≤ irr x y := ind_nonneg _

theorem ag_comm (x y : W) : ag2 x y = ag2 y x := by
  apply nadd_right_cancel (c:=AqIV.hd x y)
  rw [ag2_add_hd,hd_comm,ag2_add_hd]

theorem iSym (x y : W) : irr x y = irr y x := by unfold irr; rw [ag_comm]

theorem ag_self (x : W) : ag2 x x = 11 := by
  have e := ag2_add_hd x x
  rw [hd_self] at e
  exact e

theorem low {x y : W} (f : Far 8 x y) : ag2 x y ≤ 3 := by
  have h : ag2 x y + 8 ≤ 3 + 8 :=
    Nat.le_trans (Nat.add_le_add_left f.1 _) (Nat.le_of_eq (ag2_add_hd x y))
  have aux : ∀ (i a b : Nat), a + i ≤ b + i → a ≤ b := by
    intro i a b
    induction i with
    | zero => exact fun hz => hz
    | succ i ih => exact fun hz => ih (Nat.le_of_succ_le_succ hz)
  exact aux 8 _ _ h

theorem tiny {n : Nat} (h : n ≤ 3) : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by
  cases n with
  | zero => exact .inl rfl
  | succ n =>
    right
    cases n with
    | zero => exact .inl rfl
    | succ n =>
      right
      cases n with
      | zero => exact .inl rfl
      | succ n =>
        have e := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)))
        rw [e]; exact .inr rfl

theorem pair_facts {C : Code} (hc : IsCode 4 11 8 C) {x y : W} (hx : x ∈ C) (hy : y ∈ C) :
    0 ≤ loss x y ∧ ag x y * loss x y = 2 * irr x y ∧
      (irr x y = 0 → diag x y = 0 → Tri (ag x y)) := by
  unfold loss irr ag diag
  rcases code_two hc x hx y hy with h|h
  · have ha := ag2_add_hd x y
    rw [h] at ha
    rw [h,show ag2 x y = 11 from ha]
    exact ⟨by decide,by decide,fun _ e => absurd e (by decide)⟩
  · rw [nbeq_false (Nat.ne_of_gt h.2)]
    rcases tiny (low h) with t|t|t|t <;> rw [t]
    · exact ⟨by decide,by decide,fun _ _ => ⟨0,rfl⟩⟩
    · exact ⟨by decide,by decide,fun e => absurd e (by decide)⟩
    · exact ⟨by decide,by decide,fun e => absurd e (by decide)⟩
    · exact ⟨by decide,by decide,fun _ _ => ⟨1,rfl⟩⟩

theorem far_pair {C : Code} (hc : IsCode 4 11 8 C) (x : W) (hx : x ∈ C) (y : W) (hy : y ∈ C)
    (hn : x ≠ y) : Far 8 x y := by
  induction C with
  | nil => nomatch hx
  | cons a C ih =>
    cases hx with
    | head =>
      cases hy with
      | head => exact absurd rfl hn
      | tail _ h => exact allFar_mem hc.1 y h
    | tail _ h =>
      cases hy with
      | head =>
        have hf := allFar_mem hc.1 x h
        unfold Far; rw [hd_comm]; exact hf
      | tail _ h' => exact ih hc.2 h h'

def bit (a x : Nat) := ind (Nat.beq a x)
theorem four (x y : Nat) (hx : x < 4) (hy : y < 4) :
    bit 0 x * (bit 0 y - bit 3 y) + (bit 1 x * (bit 1 y - bit 3 y) +
      (bit 2 x * (bit 2 y - bit 3 y) + bit 3 y)) = ind (Nat.beq x y) := by
  rcases tiny (Nat.le_of_lt_succ hx) with h|h|h|h <;>
    rcases tiny (Nat.le_of_lt_succ hy) with k|k|k|k <;> rw [h,k] <;> decide

def feat (i a : Nat) : (W → Int) × (W → Int) :=
  (fun x => bit a (coord i x), fun y => bit a (coord i y) - bit 3 (coord i y))
def extras : Nat → Terms W
  | 0 => []
  | i+1 => feat i 0 :: feat i 1 :: feat i 2 :: extras i
def features : Terms W :=
  ((fun _ => 1), (fun y => S 11 (fun i => bit 3 (coord i y)))) :: extras 11

theorem evAgree (x y : W) : ev features x y = ag x y := by
  have aux : ∀ n, S n (fun i => bit 3 (coord i y)) + ev (extras n) x y =
      S n (fun i => posEq i x y) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [S_succ,S_succ,← ih]
      change _ + (bit 0 (coord n x) * (bit 0 (coord n y) - bit 3 (coord n y)) +
        (bit 1 (coord n x) * (bit 1 (coord n y) - bit 3 (coord n y)) +
        (bit 2 (coord n x) * (bit 2 (coord n y) - bit 3 (coord n y)) + ev (extras n) x y))) = _
      unfold posEq
      lin_eq four (coord n x) (coord n y) (c_lt x) (c_lt y)
  change 1*S 11 (fun i => bit 3 (coord i y)) + ev (extras 11) x y = _
  rw [show ∀ z : Int, 1*z = z from fun z => by ring,aux]
  exact agS x y

theorem rank_bound {C : Code} (hc : IsCode 4 11 8 C) :
    2*((C.length:Int)-34) ≤ count C := by
  have nd : C.Pairwise (fun x y => x ≠ y) := by
    induction C with
    | nil => exact .nil
    | cons x L ih =>
      refine .cons (fun y hy h => ?_) (ih hc.2)
      have hf := (allFar_mem hc.1 y hy).2
      rw [h,hd_self] at hf
      exact Nat.lt_irrefl 0 hf
  refine tri_rank irr C (fun x _ y _ => iNN x y) iSym features ?_ ?_ nd
  · intro x _
    rw [evAgree,ag,ag_self]
    exact notTriGap 3 11 (by decide) (by decide)
  · intro x hx y hy hn he
    rw [evAgree]
    apply (pair_facts hc hx hy).2.2 he
    unfold diag
    rw [nbeq_false (Nat.ne_of_gt (far_pair hc x hx y hy hn).2)]
    rfl

end
end CodeFoundation
#print axioms CodeFoundation.rank_bound

end

 
section

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

namespace CodeFoundation
open CodeLab AqIV
noncomputable section

def cell (C : Code) (i b : Nat) := lfilter (fun x => Nat.beq (coord i x) b) C
def size (C : Code) (i b : Nat) : Int := (cell C i b).length
def mass (C : Code) : Int := C.length
def fixed (C : Code) (i b : Nat) := ∀ x, x ∈ C → coord i x = b
def collision (C : Code) (i : Nat) : Int := pairsSame C (coord i)
def localLoss (C : Code) := lsum C (fun x => lsum C (loss x))
def capPoly (t : Int) := (t-16)*(t-15)

theorem ssingle {n i : Nat} (hi : i < n) (f : Nat → Int) (hn : ∀ j, j < n → 0 ≤ f j) :
    f i ≤ S n f := by
  have h := S_le (n:=n) (f:=fun j => ind (Nat.beq j i)*f j) (g:=f) (by
    intro j hj
    cases e : Nat.beq j i with
    | true => rw [ind_true_mul]; exact zle_refl _
    | false => rw [ind_false_mul]; exact hn j hj)
  rw [S_beq hi] at h
  exact h

theorem fixed_cell (C : Code) (i b : Nat) : fixed (cell C i b) i b :=
  fun x hx => nbeq_eq (mem_lfilter (fun y => Nat.beq (coord i y) b) C x hx).2

theorem isCell {C : Code} (hc : IsCode 4 11 8 C) (i b : Nat) : IsCode 4 11 8 (cell C i b) :=
  isCode_lfilter _ hc

theorem size_occ (C : Code) (i b : Nat) : size C i b = occB C (coord i) b :=
  lfilter_length (fun x => Nat.beq (coord i x) b) C

theorem size_sum (C : Code) (i : Nat) : S 4 (size C i) = mass C := by
  rw [S_congr (fun b _ => size_occ C i b)]
  exact part_sum (fun a _ => c_lt a)

theorem size_sq (C : Code) (i : Nat) : S 4 (fun b => size C i b * size C i b) = collision C i := by
  rw [S_congr (g:=fun b => occB C (coord i) b * occB C (coord i) b) (fun b _ => by rw [size_occ])]
  exact part_sq (fun a _ => c_lt a)

theorem fixed_coll {C : Code} {i b : Nat} (hf : fixed C i b) :
    collision C i = mass C * mass C := by
  unfold collision pairsSame mass
  rw [← lsum_const C (C.length:Int)]
  apply lsum_congr
  intro x hx
  rw [← lsum_one C]
  exact lsum_congr (fun y hy => by rw [hf x hx,hf y hy,nbeq_refl]; rfl)

theorem loss_nn {C : Code} (hc : IsCode 4 11 8 C) : 0 ≤ localLoss C :=
  lsum_nonneg (fun _ hx => lsum_nonneg (fun _ hy => (pair_facts hc hx hy).1))

theorem loss_eq {C : Code} (hc : IsCode 4 11 8 C) :
    localLoss C = 3 * mass C * mass C + 8 * mass C - S 11 (collision C) := by
  have d : ∀ x, x ∈ C → lsum C (loss x) = (C.length : Int)*3 - lsum C (ag x) + 8 := by
    intro x hx
    unfold loss diag
    rw [lsum_add, lsum_sub, lsum_const, lsum_mul, lsum_diag_one hc hx]
    ring
  have a : lsum C (fun x => lsum C (ag x)) = S 11 (collision C) := by
    unfold collision pairsSame
    rw [← lsum_S]
    apply lsum_congr'
    intro x
    rw [← lsum_S]
    exact lsum_congr' (fun y => (agS x y).symm)
  unfold localLoss mass
  rw [lsum_congr d,lsum_add,lsum_sub,lsum_const,lsum_const,a]
  ring



theorem moment (C : Code) (j : Nat) :
    S 4 (fun b => (4*size C j b-mass C)*(4*size C j b-mass C)) =
      4*(4*collision C j - mass C * mass C) := by
  rw [S_congr (g:=fun b => 16*(size C j b*size C j b) - (8*mass C)*size C j b + mass C*mass C)
     (fun b _ => by ring), S_add,S_sub,S_mul,S_mul,S_const,size_sum,size_sq]
  change 16*collision C j - 8*mass C*mass C + 4*(mass C*mass C) = _
  ring

 
def centered (b a : Nat) := 4*ind (Nat.beq a b)-1
theorem gram4 {a c : Nat} (ha : a < 4) (hc : c < 4) :
    S 4 (fun b => centered b a * centered b c) = 4*(4*ind (Nat.beq a c)-1) := by
  rcases tiny (Nat.le_of_lt_succ ha) with h|h|h|h <;>
    rcases tiny (Nat.le_of_lt_succ hc) with k|k|k|k <;> rw [h,k] <;> decide

def form (L : Code) (j : Nat) (v : W → Int) : Int :=
  lsum L (fun y => lsum L (fun z => v y*v z*(4*posEq j y z-1)))

theorem gram_sos (L : Code) (j : Nat) (v : W → Int) :
    4 * form L j v =
      S 4 (fun b => lsum L (fun y => v y * centered b (coord j y)) *
                    lsum L (fun y => v y * centered b (coord j y))) := by
  rw [S_congr (n:=4) (fun b _ => (lsum_outer L (fun y => v y * centered b (coord j y))).symm),
      ← lsum_S,form,← lsum_mul]
  apply lsum_congr'
  intro y
  rw [← lsum_S,← lsum_mul]
  apply lsum_congr'
  intro z
  rw [S_congr (g:=fun b => v y*v z*(centered b (coord j y)*centered b (coord j z)))
        (fun b _ => by ring), S_mul,gram4 (c_lt y) (c_lt z)]
  unfold posEq
  ring

theorem gram_psd (L : Code) (j : Nat) (v : W → Int) : 0 ≤ form L j v := by
  apply zle_of_mul_le_mul_left (by decide : (0:Int) < 4)
  rw [gram_sos,show (4:Int)*0=0 from rfl]
  exact S_nonneg (fun _ _ => zsq_nonneg _)

theorem uniform_form (C : Code) (j : Nat) :
    form C j (fun _ => 1) = 4*collision C j - mass C * mass C := by
  unfold form collision pairsSame mass
  rw [lsum_congr' (g:=fun y => 4 * lsum C (posEq j y) - (C.length:Int)) (by
    intro y
    rw [← lsum_mul, ← lsum_one C, ← lsum_sub]
    exact lsum_congr' (fun z => by ring)), lsum_sub,lsum_mul,lsum_const]
  rfl

theorem moment_nn (C : Code) (j : Nat) : mass C * mass C ≤ 4 * collision C j := by
  have h := gram_psd C j (fun _ => 1)
  rw [uniform_form] at h
  zlin h

theorem mInt (C : Code) (j : Nat) : 7*mass C - 48 ≤ collision C j := by
  have h := part_cut_nonneg C (coord j) 4 3
  rw [part_cut_expand (fun x _ => c_lt x)] at h
  change 0 ≤ collision C j - (2*3+1)*mass C + 4*(3*(3+1)) at h
  zlin h

def off (i j : Nat) := 1 - ind (Nat.beq j i)
theorem offsum {i : Nat} (hi : i < 11) : S 11 (off i) = 10 := by
  unfold off
  rw [S_sub,S_const, S_single hi (fun j => ind (Nat.beq j i)) (fun j _ h => by rw [nbeq_false h];rfl),nbeq_refl]
  rfl

def gap (C : Code) (i j : Nat) : Int :=
  4*collision C j - (1 + 3*ind (Nat.beq j i))*(mass C*mass C)

theorem gap_nn {C : Code} {i b : Nat} (hf : fixed C i b) (j : Nat) : 0 ≤ gap C i j := by
  unfold gap
  cases h : Nat.beq j i with
  | false => rw [ind_false]; zlin moment_nn C j
  | true => rw [nbeq_eq h,fixed_coll hf,ind_true]; zlin zle_refl (0:Int)

theorem gap_sum {C : Code} (hc : IsCode 4 11 8 C) {i : Nat} (hi : i < 11) :
    S 11 (gap C i) + 4*localLoss C = 2*mass C*(16-mass C) := by
  unfold gap
  rw [S_sub,S_mul,S_mul_right,S_add,S_const,S_mul,
    S_single hi (fun j => ind (Nat.beq j i)) (fun j _ h => by rw [nbeq_false h];rfl),nbeq_refl,ind_true,loss_eq hc]
  change 4 * S 11 (collision C) - (11*1+3*1)*(mass C*mass C) + _ = _
  ring

theorem cap {C : Code} (hc : IsCode 4 11 8 C) {i b : Nat} (hi : i < 11) (hf : fixed C i b) :
    mass C ≤ 16 := by
  have h := znn_add (S_nonneg (n:=11) (fun j _ => gap_nn hf j))
      (zmul_nonneg (by decide : (0:Int) ≤ 4) (loss_nn hc))
  rw [gap_sum hc hi] at h
  apply zle_of_not_lt
  intro hm
  have hp := zlt_of_le_of_lt (by decide : (0:Int) ≤ 16) hm
  have hh := zmul_pos (zmul_pos (by decide : (0:Int) < 2) hp)
    (show 0 < mass C - 16 by apply zlt_of_add_one_le; zlin zadd_one_le_of_lt hm)
  exact znot_lt_of_le (by zlin h : 2*mass C*(mass C-16) ≤ 0) hh

theorem full_uniform {C : Code} (hc : IsCode 4 11 8 C) {i b : Nat} (hi : i < 11)
    (hf : fixed C i b) (hm : mass C = 16) {j : Nat} (hj : j < 11) (hne : j ≠ i)
    {a : Nat} (ha : a < 4) : size C j a = 4 := by
  have h := gap_sum hc hi
  rw [hm] at h
  have e := ssingle hj (gap C i) (fun k _ => gap_nn hf k)
  have h0 : gap C i j ≤ 0 :=
    zle_trans (zle_add_of_le e (zmul_nonneg (by decide : (0:Int) ≤ 4) (loss_nn hc))) (zle_of_eq h)
  unfold gap at h0
  rw [nbeq_false hne,ind_false] at h0
  have u := ssingle ha (fun z => (4*size C j z-mass C)*(4*size C j z-mass C)) (fun z _ => zsq_nonneg _)
  rw [moment] at u
  have u0 : (4*size C j a-mass C)*(4*size C j a-mass C) ≤ 0 := by
    zlin zadd_le_add u (zmul_le_mul_left (by decide : (0:Int) ≤ 4) h0)
  rw [hm] at u0
  have eq : (4*size C j a-16)*(4*size C j a-16) = 0 := zle_antisymm u0 (zsq_nonneg _)
  have z : 4*size C j a-16 = 0 := by
    have l := consec_nonneg (4*size C j a-16)
    have r := consec_nonneg (-(4*size C j a-16))
    exact zle_antisymm (by zlin zadd_le_add l (zle_of_eq eq)) (by zlin zadd_le_add r (zle_of_eq eq))
  exact zle_antisymm (zle_of_mul_le_mul_left (by decide : (0:Int) < 4) (by zlin zle_of_eq z))
    (zle_of_mul_le_mul_left (by decide : (0:Int) < 4) (by zlin zle_of_eq z.symm))

theorem loss_cap {C : Code} (hc : IsCode 4 11 8 C) {i b : Nat} (hi : i < 11)
    (hf : fixed C i b) : localLoss C ≤ 2*capPoly (mass C) := by
  have h : S 11 (fun j => ind (Nat.beq j i)*(mass C*mass C) + off i j*(7*mass C-48))
        ≤ S 11 (collision C) := by
    apply S_le
    intro j _
    unfold off
    cases e : Nat.beq j i with
    | false => rw [ind_false]; zlin mInt C j
    | true => rw [ind_true,nbeq_eq e,fixed_coll hf]; zlin zle_refl (0:Int)
  rw [S_add, S_beq hi (fun _ => mass C*mass C), S_mul_right, offsum hi] at h
  rw [loss_eq hc]
  unfold capPoly
  zlin h

end
end CodeFoundation
#print axioms CodeFoundation.gram_sos
#print axioms CodeFoundation.gram_psd
#print axioms CodeFoundation.cap
#print axioms CodeFoundation.full_uniform
#print axioms CodeFoundation.loss_cap

end

 
section

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

namespace CodeFoundation
open CodeLab AqIV
noncomputable section


theorem filterSum {α : Type} (p : α → Bool) (f : α → Int) (L : List α) :
    lsum (lfilter p L) f = lsum L (fun x => ind (p x)*f x) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    change lsum (cond (p x) (x::lfilter p L) (lfilter p L)) f = ind (p x)*f x +
      lsum L (fun y => ind (p y)*f y)
    cases p x with
    | true => rw [ind_true_mul,← ih]; rfl
    | false => rw [ind_false_mul,zzero_add]; exact ih



theorem anchor (C : Code) (x : W) (i j : Nat) :
    form C j (posEq i x) = 4 * collision (cell C i (coord i x)) j -
        mass (cell C i (coord i x)) * mass (cell C i (coord i x)) := by
  rw [← uniform_form]
  unfold form cell
  rw [filterSum]
  apply lsum_congr'
  intro y
  rw [filterSum,← lsum_mul]
  apply lsum_congr'
  intro z
  unfold posEq
  rw [nbeq_comm (coord i y) (coord i x),nbeq_comm (coord i z) (coord i x)]
  ring

theorem three_point (C : Code) (i j : Nat) (w : W → Int) (hw : ∀ x, x ∈ C → 0 ≤ w x) :
    0 ≤ lsum C (fun x => w x * form C j (posEq i x)) :=
  lsum_nonneg (fun x hx => zmul_nonneg (hw x hx) (gram_psd C j (posEq i x)))

def budget (C : Code) (i : Nat) := S 4 (fun b => capPoly (size C i b))
def full (C : Code) (i b : Nat) := ind (Nat.beq (cell C i b).length 16)
def howmany (C : Code) (i : Nat) := S 4 (full C i)
def flag (C : Code) (i : Nat) (x : W) := full C i (coord i x)

theorem sumCell (C : Code) (i : Nat) (f : Nat → W → Int) :
    S 4 (fun b => lsum (cell C i b) (f b)) = lsum C (fun x => f (coord i x) x) := by
  unfold cell
  rw [S_congr (fun b _ => filterSum (fun z => Nat.beq (coord i z) b) (f b) C),← lsum_S]
  exact lsum_congr' (fun x => S_beq' (c_lt x) (fun b => f b x))

theorem sumLoss (C : Code) (i : Nat) :
    S 4 (fun b => localLoss (cell C i b)) =
      lsum C (fun x => lsum C (fun y => posEq i x y * loss x y)) := by
  unfold localLoss
  rw [sumCell C i (fun b x => lsum (cell C i b) (loss x))]
  apply lsum_congr'
  intro x
  unfold cell
  rw [filterSum]
  exact lsum_congr' (fun y => by unfold posEq; rw [nbeq_comm])

theorem upper {C : Code} (hc : IsCode 4 11 8 C) :
    count C ≤ S 11 (budget C) := by
  have h := S_le (n:=11) (fun i hi => S_le (n:=4) (fun b _ =>
    loss_cap (isCell hc i b) hi (fixed_cell C i b)))
  have a : ∀ i, S 4 (fun b => 2 * capPoly (mass (cell C i b))) = 2 * budget C i :=
    fun i => S_mul 4 2 (fun b => capPoly (size C i b))
  rw [S_congr (fun i _ => sumLoss C i), S_congr (fun i _ => a i), S_mul, ← lsum_S] at h
  have e : ∀ x, x ∈ C →
      S 11 (fun i => lsum C (fun y => posEq i x y * loss x y)) = 2 * lsum C (irr x) := by
    intro x hx
    rw [← lsum_S,← lsum_mul]
    refine lsum_congr (fun y hy => ?_)
    rw [S_mul_right,show S 11 (fun i => posEq i x y) = ag x y from agS x y]
    exact (pair_facts hc hx hy).2.1
  rw [lsum_congr e,lsum_mul] at h
  exact zle_of_mul_le_mul_left (by decide : (0:Int) < 2) h

theorem full_card (C : Code) (i b : Nat) (h : Nat.beq (cell C i b).length 16 = true) :
    mass (cell C i b) = 16 := congrArg (fun n : Nat => (n:Int)) (nbeq_eq h)

theorem flag_sum (C : Code) (i : Nat) :
    lsum C (flag C i) = 16*howmany C i := by
  change lsum C (fun x => full C i (coord i x)) = _
  rw [← sumCell C i (fun b _ => full C i b),howmany,← S_mul]
  apply S_congr
  intro b _
  rw [lsum_const]
  unfold full
  cases e : Nat.beq (cell C i b).length 16 with
  | false => rw [ind_false]; ring
  | true => rw [nbeq_eq e]; rfl

theorem notSame {x y : W} {i : Nat} (hi : i < 11) (hn : coord i x ≠ coord i y) :
    diag x y = 0 := by
  unfold diag
  cases h : Nat.beq (AqIV.hd x y) 0 with
  | false => rfl
  | true =>
    have h1 := ag2_add_hd x y
    rw [nbeq_eq h] at h1
    have h2 : S 11 (fun j => 1 - posEq j x y) = 0 := by
      rw [S_sub,S_const, show S 11 (fun j => posEq j x y) = (ag2 x y:Int) from agS x y,
        show ag2 x y = 11 from h1]
      rfl
    have h3 := ssingle hi (fun j => 1 - posEq j x y) (fun _ _ => zsub_nonneg (ind_le_one _))
    rw [h2, posEq, nbeq_false hn, ind_false] at h3
    exact absurd h3 (by decide)

theorem sum_ag_outside {L : Code} (hc : IsCode 4 11 8 L) {i b : Nat}
    (hi : i < 11) (hf : fixed L i b) (hm : mass L = 16) {x : W} (hne : coord i x ≠ b) :
    lsum L (ag x) = 40 := by
  have k : ∀ j, j < 11 → lsum L (fun y => posEq j x y) = off i j*4 := by
    intro j hj
    unfold off
    cases e : Nat.beq j i with
    | true =>
      rw [nbeq_eq e,ind_true]
      have h0 : lsum L (fun y => posEq i x y) = 0 := by
        rw [← lsum_zero L]
        exact lsum_congr (fun y hy => by unfold posEq; rw [hf y hy,nbeq_false hne];rfl)
      exact h0
    | false =>
      rw [ind_false]
      have a := full_uniform hc hi hf hm hj (nbeq_ne e) (c_lt (i:=j) x)
      rw [size_occ] at a
      unfold occB at a
      rw [← show (4:Int) = (1-0)*4 from rfl,← a]
      exact lsum_congr' (fun y => by unfold posEq; rw [nbeq_comm])
  rw [lsum_congr' (f:=ag x) (g:=fun y => S 11 (fun j => posEq j x y)) (fun y => (agS x y).symm),
    lsum_S,S_congr k,S_mul_right,offsum hi]
  rfl

theorem sumTri {α : Type} (L : List α) (f g : α → Int)
    (h : ∀ y, y ∈ L → 0 ≤ g y ∧ (g y = 0 → Tri (f y))) (e : lsum L g ≤ 0) :
    Tri (lsum L f) := by
  induction L with
  | nil => exact ⟨0,rfl⟩
  | cons a L ih =>
    have ha := h a (List.Mem.head _)
    have hb := fun y (hy : y ∈ L) => h y (List.Mem.tail a hy)
    have hc := lsum_nonneg (f:=g) (fun y hy => (hb y hy).1)
    rw [lsum_cons] at e
    exact tadd (ha.2 (zle_antisymm (by zlin zadd_le_add e hc) ha.1)) (ih hb (by zlin zadd_le_add e ha.1))

theorem outside {C : Code} (hc : IsCode 4 11 8 C) {i b : Nat} (hi : i < 11)
    (hm : mass (cell C i b) = 16) {x : W} (hx : x ∈ C) (hne : coord i x ≠ b) :
    1 ≤ lsum (cell C i b) (irr x) := by
  rcases zle_or_lt (lsum (cell C i b) (irr x)) 0 with h|h
  · have tr := sumTri (cell C i b) (ag x) (irr x) (fun y hy =>
      ⟨iNN x y, fun gy => (pair_facts hc hx (mem_lfilter _ C y hy).1).2.2 gy
        (notSame hi (by rw [fixed_cell C i b y hy]; exact hne))⟩) h
    rw [sum_ag_outside (isCell hc i b) hi (fixed_cell C i b) hm hne] at tr
    exact absurd tr (notTriGap 13 40 (by decide) (by decide))
  · exact zadd_one_le_of_lt h

theorem duty {C : Code} (hc : IsCode 4 11 8 C) {i : Nat} (hi : i < 11) {x : W} (hx : x ∈ C) :
    howmany C i - flag C i x ≤ lsum C (fun y => irr x y * flag C i y) := by
  have h := S_le (n:=4) (f:=fun b => full C i b - ind (Nat.beq (coord i x) b)*full C i b)
    (g:=fun b => lsum (cell C i b) (fun y => irr x y * full C i b)) (by
      intro b _
      rw [lsum_mul_right]
      unfold full
      cases e : Nat.beq (cell C i b).length 16 with
      | false => rw [ind_false]; zlin zle_refl (0:Int)
      | true =>
        rw [ind_true]
        cases t : Nat.beq (coord i x) b with
        | true => rw [ind_true]; zlin lsum_nonneg (L:=cell C i b) (f:=irr x) (fun y _ => iNN x y)
        | false => rw [ind_false]; zlin outside hc hi (full_card C i b e) hx (nbeq_ne t))
  rw [S_sub,S_beq' (c_lt x),sumCell C i (fun b y => irr x y * full C i b)] at h
  exact h

def charge (C : Code) (i : Nat) (x y : W) := (2-flag C i x)*(irr x y * flag C i y)

theorem charge_le (C : Code) (i : Nat) (x y : W) :
    charge C i x y + charge C i y x ≤ 2*irr x y := by
  unfold charge flag full
  rw [iSym y x]
  cases Nat.beq (cell C i (coord i x)).length 16 <;> cases Nat.beq (cell C i (coord i y)).length 16 <;>
    first | (rw [ind_false,ind_true]; zlin zle_refl (0:Int))
          | (rw [ind_true]; zlin zle_refl (0:Int))
          | (rw [ind_false]; zlin zmul_nonneg (by decide : (0:Int) ≤ 2) (iNN x y))

theorem lower {C : Code} (hc : IsCode 4 11 8 C) {i : Nat} (hi : i < 11) :
    2*mass C*howmany C i - (1 + howmany C i)*(16*howmany C i) ≤ count C := by
  let f := charge C i
  have h := lsum_le (L:=C) (fun x _ => lsum_le (L:=C) (fun y _ => charge_le C i x y))
  change lsum C (fun x => lsum C (fun y => f x y + f y x)) ≤
    lsum C (fun x => lsum C (fun y => 2*irr x y)) at h
  rw [lsum_congr' (fun x => lsum_add C (f x) (fun y => f y x)),lsum_add,
      lsum_swap C C (fun x y => f y x),lsum_congr' (fun x => lsum_mul C 2 (irr x)),lsum_mul] at h
  have hu : lsum C (fun x => lsum C (f x)) ≤ count C :=
    zle_of_mul_le_mul_left (by decide : (0:Int) < 2) (by unfold count; zlin h)
  have hl : lsum C (fun x => 2*howmany C i - (1+howmany C i)*flag C i x) ≤
      lsum C (fun x => lsum C (f x)) := by
    apply lsum_le
    intro x hx
    have z : 0 ≤ 2-flag C i x := by
      unfold flag full; cases Nat.beq (cell C i (coord i x)).length 16 <;> decide
    have h1 := zmul_le_mul_left z (duty hc hi hx)
    have e : 2*howmany C i - (1+howmany C i)*flag C i x = (2-flag C i x)*(howmany C i - flag C i x) := by
      unfold flag full
      cases Nat.beq (cell C i (coord i x)).length 16
      · rw [ind_false]; ring
      · rw [ind_true]; ring
    rw [e]
    unfold f charge; rw [lsum_mul]
    exact h1
  rw [lsum_sub,lsum_const,lsum_mul,flag_sum] at hl
  unfold mass
  zlin zle_trans hl hu

end
end CodeFoundation
#print axioms CodeFoundation.anchor
#print axioms CodeFoundation.three_point
#print axioms CodeFoundation.upper
#print axioms CodeFoundation.lower

end

 
section

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

namespace CodeFoundation
open CodeLab AqIV
noncomputable section


instance num6 (ρ : List Int) : Reify ρ (6 : Int) (.num 6) ρ := reifyNum ρ 6
instance num9 (ρ : List Int) : Reify ρ (9 : Int) (.num 9) ρ := reifyNum ρ 9
instance num14 (ρ : List Int) : Reify ρ (14 : Int) (.num 14) ρ := reifyNum ρ 14
instance num18 (ρ : List Int) : Reify ρ (18 : Int) (.num 18) ρ := reifyNum ρ 18
instance num20 (ρ : List Int) : Reify ρ (20 : Int) (.num 20) ρ := reifyNum ρ 20
instance num22 (ρ : List Int) : Reify ρ (22 : Int) (.num 22) ρ := reifyNum ρ 22
instance num27 (ρ : List Int) : Reify ρ (27 : Int) (.num 27) ρ := reifyNum ρ 27
instance num30 (ρ : List Int) : Reify ρ (30 : Int) (.num 30) ρ := reifyNum ρ 30
instance num33 (ρ : List Int) : Reify ρ (33 : Int) (.num 33) ρ := reifyNum ρ 33
instance num42 (ρ : List Int) : Reify ρ (42 : Int) (.num 42) ρ := reifyNum ρ 42
instance num44 (ρ : List Int) : Reify ρ (44 : Int) (.num 44) ρ := reifyNum ρ 44
instance num50 (ρ : List Int) : Reify ρ (50 : Int) (.num 50) ρ := reifyNum ρ 50
instance num58 (ρ : List Int) : Reify ρ (58 : Int) (.num 58) ρ := reifyNum ρ 58
instance num66 (ρ : List Int) : Reify ρ (66 : Int) (.num 66) ρ := reifyNum ρ 66

theorem tsub {x y : Int} (hx : Tri x) (hy : Tri y) : Tri (x-y) := by
  obtain ⟨k,hk⟩ := tadd hx (tmul (-1) hy)
  exact ⟨k,by lin_eq hk⟩

theorem tmove {x y : Int} (h : Tri (x-y)) (hy : Tri y) : Tri x := by
  obtain ⟨k,hk⟩ := tadd h hy
  exact ⟨k,by lin_eq hk⟩

abbrev V := Int × (Nat → Nat → Int)
abbrev Vi := Nat → Int
def tot (u : Vi) := u 0+u 1+u 2+u 3
def cp (a : Nat) (u v : Vi) := (4*u a-tot u)*(v a-v 3)
def blk (u v : Vi) := cp 0 u v + (cp 1 u v + cp 2 u v)
def prodV (u v : V) := 11*u.1*v.1 + S 11 (fun i => blk (u.2 i) (v.2 i))
def mix (x : V) (a : Int) (y : V) : V := (x.1+a*y.1, fun i c => x.2 i c + a*y.2 i c)
def diff (x y : V) := mix x (-1) y
def liftW (x : W) : V := (1,fun i a => bit a (coord i x))
def probe (i a : Nat) : V := (1,fun j b => 11*ind (Nat.beq j i)*bit b a)
def nullV : V := (0, fun _ _ => 0)
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
theorem symmetric (u v : V) : prodV u v = prodV v u := by
  unfold prodV
  rw [show 11*u.1*v.1=11*v.1*u.1 by ring]
  apply congrArg (11*v.1*u.1 + ·)
  exact S_congr (fun i _ => by unfold blk cp tot; ring)

theorem linear (x y z : V) (a : Int) : prodV (mix x a y) z = prodV x z + a*prodV y z := by
  unfold prodV mix
  dsimp only
  rw [S_congr (g:=fun i => blk (x.2 i) (z.2 i) + a*blk (y.2 i) (z.2 i)) (fun i _ => by
    have step : ∀ b, cp b (fun c => x.2 i c+a*y.2 i c) (z.2 i) =
        cp b (x.2 i) (z.2 i)+a*cp b (y.2 i) (z.2 i) := by
      intro b; unfold cp tot; dsimp only; ring
    unfold blk; rw [step,step,step]; ring),S_add,S_mul]
  ring

theorem diff_eq (x y z : V) : prodV (diff x y) z = prodV x z - prodV y z := by
  rw [diff,linear]; ring

theorem null_left (x : V) : prodV nullV x = 0 := by
  unfold prodV nullV
  dsimp only
  rw [S_eq_zero (fun i _ => by unfold blk cp tot; ring)]
  ring

theorem wdot (x y : W) : prodV (liftW x) (liftW y) = 4*ag x y := by
  have step : ∀ a b : Nat, a < 4 → b < 4 →
      blk (fun c => bit c a) (fun c => bit c b) = 4*ind (Nat.beq a b)-1 := by
    intro a b ha hb
    rcases tiny (Nat.le_of_lt_succ ha) with h|h|h|h <;>
      rcases tiny (Nat.le_of_lt_succ hb) with k|k|k|k <;> rw [h,k] <;> decide
  unfold prodV liftW
  dsimp only
  rw [S_congr (n:=11) (fun i _ => step (coord i x) (coord i y) (c_lt x) (c_lt y)),
    S_sub,S_mul,agS,S_const]
  change 11*1*1+(4*ag x y-11*1) = _
  ring

theorem probe_eq (x : W) {i a : Nat} (hi : i < 11) (ha : a < 4) :
    prodV (liftW x) (probe i a) = 44*ind (Nat.beq (coord i x) a) := by
  have step : ∀ b c : Nat, b < 4 → c < 4 →
    11*1*1 + blk (fun d => bit d b) (fun d => 11*1*bit d c) = 44*ind (Nat.beq b c) := by
    intro b c hb hc
    rcases tiny (Nat.le_of_lt_succ hb) with h|h|h|h <;>
      rcases tiny (Nat.le_of_lt_succ hc) with k|k|k|k <;> rw [h,k] <;> decide
  unfold prodV liftW probe
  dsimp only
  rw [S_single hi _ (fun j _ hj => by rw [nbeq_false hj,ind_false]; unfold blk cp; ring),nbeq_refl,ind_true]
  exact step _ _ (c_lt x) ha

def extraV (i a : Nat) : (V → Int) × (V → Int) :=
  (fun v => 4*v.2 i a-tot (v.2 i), fun v => v.2 i a - v.2 i 3)
def featsV : Nat → Terms V
  | 0 => []
  | i+1 => extraV i 0 :: extraV i 1 :: extraV i 2 :: featsV i
def kernelV : Terms V := ((fun u => 11*u.1),(fun v => v.1)) :: featsV 11

theorem evV (u v : V) : ev kernelV u v = prodV u v := by
  have aux : ∀ n, ev (featsV n) u v = S n (fun i => blk (u.2 i) (v.2 i)) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [S_succ,← ih]
      change cp 0 (u.2 n) (v.2 n) + (cp 1 (u.2 n) (v.2 n) +
        (cp 2 (u.2 n) (v.2 n) + ev (featsV n) u v)) = _
      unfold blk
      ring
  exact congrArg (11*u.1*v.1 + ·) (aux 11)

end
end CodeFoundation
#print axioms CodeFoundation.evV
#print axioms CodeFoundation.probe_eq

end

 
section

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 130000
set_option maxRecDepth 6000

namespace CodeFoundation
open CodeLab AqIV
noncomputable section



abbrev PV := V × V
def Ladder (F : V → V → Int) : List PV → Prop
  | [] => True
  | (p::L) => (¬ Tri (F p.1 p.2)) ∧ (∀ q, q ∈ L → Tri (F p.1 q.2)) ∧ Ladder F L

theorem taller (L : List PV) (s : Terms V) (ht : Ladder (ev s) L) : L.length ≤ s.length := by
  induction L generalizing s with
  | nil => exact Nat.zero_le _
  | cons p L ih =>
    rcases peel p.1 s with h|⟨t,b,hlen,h⟩
    · exact absurd (h p.2) ht.1
    have rest : ∀ M : List PV, (∀ q, q ∈ M → q ∈ L) → Ladder (ev s) M → Ladder (ev t) M := by
      intro M
      induction M with
      | nil => intro _ _; exact True.intro
      | cons u M hm =>
        intro sub hh
        have shift : ∀ v, v ∈ L → Tri (ev t u.1 v.2 - ev s u.1 v.2) := by
          intro v hv
          obtain ⟨k,hk⟩ := tsub (h u.1 v.2) (tmul (b u.1) (ht.2.1 v hv))
          exact ⟨k, by lin_eq hk⟩
        have sub' := fun v (hv : v ∈ M) => sub v (List.Mem.tail u hv)
        refine ⟨fun hu => hh.1 ?_,fun v hv => tmove (shift v (sub' v hv)) (hh.2.1 v hv),hm sub' hh.2.2⟩
        obtain ⟨k,hk⟩ := tsub hu (shift u (sub u (List.Mem.head _)))
        exact ⟨k,by lin_eq hk⟩
    rw [← hlen]
    exact Nat.succ_le_succ (ih t (rest L (fun _ h' => h') ht.2.2))

theorem ladder_bound (L : List PV) (ht : Ladder prodV L) : (L.length:Int) ≤ 34 := by
  have trans : ∀ A : List PV, Ladder prodV A → Ladder (ev kernelV) A := by
    intro A
    induction A with
    | nil => intro _; exact True.intro
    | cons a A ih =>
      intro h
      refine ⟨by rw [evV]; exact h.1,fun b hb => ?_,ih h.2.2⟩
      rw [evV]; exact h.2.1 b hb
  exact zcast_le (taller L kernelV (trans L ht))

theorem last_mem {α : Type} (L : List α) (z x : α) (h : x ∈ L ++ [z]) : x ∈ L ∨ x = z := by
  induction L with
  | nil =>
    change x ∈ [z] at h
    cases h with
    | head => exact .inr rfl
    | tail _ h => nomatch h
  | cons y L ih =>
    cases h with
    | head => exact .inl (List.Mem.head _)
    | tail _ h => exact (ih h).elim (fun u => .inl (List.Mem.tail y u)) Or.inr

theorem snoc (L : List PV) (p : PV) (h : Ladder prodV L) (hp : ¬ Tri (prodV p.1 p.2))
    (hz : ∀ q, q ∈ L → Tri (prodV q.1 p.2)) : Ladder prodV (L ++ [p]) := by
  induction L with
  | nil => exact ⟨hp,(fun _ h => nomatch h),True.intro⟩
  | cons q L ih =>
    refine ⟨h.1,fun u hu => ?_,ih h.2.2 (fun z z' => hz z (List.Mem.tail q z'))⟩
    rcases last_mem L p u hu with huv | rfl
    · exact h.2.1 u huv
    · exact hz q (List.Mem.head _)

theorem appendOne {α : Type} (L : List α) (x : α) : (L ++ [x]).length = L.length+1 := by
  induction L with
  | nil => rfl
  | cons a L ih => exact congrArg (·+1) ih

def Sep (u v : V) := ∃ p, ¬ Tri (prodV (diff u v) p)

theorem residues (x : Int) : Tri x ∨ Tri (x-1) ∨ Tri (x+1) := by
  have aux : ∀ n : Nat, Tri (n:Int) ∨ Tri ((n:Int)-1) ∨ Tri ((n:Int)+1) := by
    intro n
    induction n with
    | zero => exact .inl ⟨0,rfl⟩
    | succ n ih =>
      rw [Int.natCast_succ]
      rcases ih with h|h|h
      · exact .inr (.inl (by rw [show (n:Int)+1-1=(n:Int) by ring]; exact h))
      · right; right
        obtain ⟨a,ha⟩ := h
        exact ⟨a+1, by lin_eq ha⟩
      · exact .inl h
  cases x with
  | ofNat n => exact aux n
  | negSucc n =>
    change Tri (-((n+1:Nat):Int)) ∨ Tri (-((n+1:Nat):Int)-1) ∨ Tri (-((n+1:Nat):Int)+1)
    rcases aux (n+1) with ⟨k,h⟩|⟨k,h⟩|⟨k,h⟩
    · exact .inl ⟨-k,by lin_eq h.symm⟩
    · exact .inr (.inr ⟨-k,by lin_eq h.symm⟩)
    · exact .inr (.inl ⟨-k,by lin_eq h.symm⟩)

def Bucket (X : List V) (p : V) (c : Int) (Y : List V) :=
  Y.Pairwise Sep ∧ ∀ x, x ∈ Y → x ∈ X ∧ Tri (prodV x p - c)

theorem buckets (X : List V) (p : V) (hx : X.Pairwise Sep) :
    ∃ A B D : List V, Bucket X p 0 A ∧ Bucket X p 1 B ∧ Bucket X p (-1) D ∧
      X.length = A.length+B.length+D.length := by
  induction X with
  | nil => exact ⟨[],[],[],⟨.nil,fun _ h => nomatch h⟩,⟨.nil,fun _ h => nomatch h⟩,
      ⟨.nil,fun _ h => nomatch h⟩,rfl⟩
  | cons x X ih =>
    cases hx with
    | cons h hx =>
      obtain ⟨A,B,D,ha,hb,hd,e⟩ := ih hx
      have old : ∀ {c Y}, Bucket X p c Y → Bucket (x::X) p c Y :=
        fun hc => ⟨hc.1, fun y hy => ⟨List.Mem.tail x (hc.2 y hy).1,(hc.2 y hy).2⟩⟩
      have new : ∀ {c Y}, Bucket X p c Y → Tri (prodV x p - c) → Bucket (x::X) p c (x::Y) := by
        intro c Y hc he
        refine ⟨.cons (fun y hy => h y (hc.2 y hy).1) hc.1, ?_⟩
        intro y hy
        cases hy with
        | head => exact ⟨List.Mem.head _,he⟩
        | tail _ hy => exact (old hc).2 y hy
      rcases residues (prodV x p) with ha'|hb'|hd'
      · refine ⟨x::A,B,D,new ha (by rw [show prodV x p - 0 = prodV x p by ring]; exact ha'),old hb,old hd,?_⟩
        change X.length+1 = A.length.succ+B.length+D.length
        rw [e,Nat.succ_add,Nat.succ_add]
      · refine ⟨A,x::B,D,old ha,new hb hb',old hd,?_⟩
        change X.length+1 = A.length+B.length.succ+D.length
        rw [e,Nat.add_succ A.length B.length,Nat.succ_add]
      · refine ⟨A,B,x::D,old ha,old hb,new hd (by rw [show prodV x p - (-1) = prodV x p + 1 by ring]; exact hd'),?_⟩
        exact congrArg (·+1) e

def Orth (u v : V) := Tri (prodV u v)

theorem symO {u v : V} (h : Orth u v) : Orth v u := by
  unfold Orth; rw [symmetric]; exact h

theorem difO {u v w : V} (hu : Orth u w) (hv : Orth v w) : Orth (diff u v) w := by
  unfold Orth; rw [diff_eq]; exact tsub hu hv

theorem largest {X : List V} (p : V) (hx : X.Pairwise Sep) {m : Int}
    (hm : 3*m < (X.length : Int)) :
    ∃ Y : List V, Y.Pairwise Sep ∧ m < (Y.length:Int) ∧
      (∀ x, x ∈ Y → x ∈ X) ∧ (∀ x, x ∈ Y → ∀ y, y ∈ Y → Orth (diff x y) p) := by
  obtain ⟨A,B,D,ha,hb,hd,e⟩ := buckets X p hx
  have big : ∃ c Y, Bucket X p c Y ∧ m < (Y.length:Int) := by
    rcases zle_or_lt A.length m with ha'|ha'
    · rcases zle_or_lt B.length m with hb'|hb'
      · rcases zle_or_lt D.length m with hd'|hd'
        · rw [e,Int.natCast_add,Int.natCast_add] at hm
          exact absurd hm (znot_lt_of_le (by zlin zadd_le_add (zadd_le_add ha' hb') hd'))
        · exact ⟨_,_,hd,hd'⟩
      · exact ⟨_,_,hb,hb'⟩
    · exact ⟨_,_,ha,ha'⟩
  obtain ⟨c,Y,h,y⟩ := big
  refine ⟨Y,h.1,y,fun x hx => (h.2 x hx).1,?_⟩
  intro u hu v hv
  obtain ⟨k,hk⟩ := tsub (h.2 u hu).2 (h.2 v hv).2
  unfold Orth
  exact ⟨k,by rw [diff_eq]; lin_eq hk⟩

def pow3 : Nat → Int
  | 0 => 1
  | n+1 => 3*pow3 n

theorem extendChain (n : Nat) (X : List V) (hx : X.Pairwise Sep)
    (hr : ∀ u, u ∈ X → ∀ v, v ∈ X → Orth u v)
    (L : List PV) (hl : Ladder prodV L)
    (ho : ∀ u, u ∈ X → ∀ v, v ∈ X → ∀ p, p ∈ L →
      Orth (diff u v) p.1 ∧ Orth (diff u v) p.2)
    (hb : pow3 n < X.length) :
    ∃ L' : List PV, ∃ p, Ladder prodV L' ∧ (L'.length:Int) = (L.length:Int)+1+1 ∧
    (∀ a, a ∈ X → ∀ b, b ∈ X → Orth (diff a b) p → ∀ q, q ∈ L' →
        Orth (diff a b) q.1 ∧ Orth (diff a b) q.2) := by
  have hp : ∀ k, 1 ≤ pow3 k := by
    intro k
    induction k with
    | zero => exact zle_refl _
    | succ k ih =>
      rw [pow3]
      exact zle_trans (by decide : (1:Int) ≤ 3*1) (zmul_le_mul_left (by decide : (0:Int) ≤ 3) ih)
  have sel : ∃ u v, u ∈ X ∧ v ∈ X ∧ Sep u v := by
    have h2 := zlt_of_le_of_lt (hp _) hb
    cases X with
    | nil => exact absurd h2 (by decide)
    | cons u X =>
      cases X with
      | nil => exact absurd h2 (by decide : ¬ (1:Int) < 1)
      | cons v X =>
        cases hx with
        | cons h _ => exact ⟨u,v,List.Mem.head _,List.Mem.tail u (List.Mem.head _),h v (List.Mem.head _)⟩
  obtain ⟨u,v,hu,hv,p,ht⟩ := sel
  let d := diff u v
  let L' := (d,p)::(L ++ [(p,d)])
  have od : ∀ w, w ∈ X → Orth d w := fun w hw => difO (hr u hu w hw) (hr v hv w hw)
  have h' : Ladder prodV L' := by
    refine ⟨ht,?_,snoc L (p,d) hl (by change ¬ Tri (prodV p d); rw [symmetric]; exact ht)
      (fun q hq => symO (ho u hu v hv q hq).1)⟩
    intro q hq
    rcases last_mem L (p,d) q hq with hq|rfl
    · exact (ho u hu v hv q hq).2
    · exact difO (symO (od _ hu)) (symO (od _ hv))
  have len : (L'.length:Int) = (L.length:Int)+1+1 := by
    change (((L ++ [(p,d)]).length+1:Nat):Int) = _
    rw [appendOne, Int.natCast_succ,Int.natCast_succ]
  refine ⟨L',p,h',len,?_⟩
  intro a ha b hb hp' q hq
  have hab : Orth (diff a b) d := difO (symO (od a ha)) (symO (od b hb))
  change q ∈ (d,p)::(L ++ [(p,d)]) at hq
  cases hq with
  | head => exact ⟨hab,hp'⟩
  | tail _ hq =>
    rcases last_mem L (p,d) q hq with t|rfl
    · exact ho a ha b hb q t
    · exact ⟨hp',hab⟩



theorem grow (n : Nat) (X : List V) (hx : X.Pairwise Sep)
    (hr : ∀ u, u ∈ X → ∀ v, v ∈ X → Orth u v)
    (L : List PV) (hl : Ladder prodV L)
    (ho : ∀ u, u ∈ X → ∀ v, v ∈ X → ∀ p, p ∈ L →
      Orth (diff u v) p.1 ∧ Orth (diff u v) p.2)
    (hb : pow3 n < X.length) : (L.length:Int) + 2*((n:Int)+1) ≤ 34 := by
  induction n generalizing X L with
  | zero =>
    obtain ⟨L',p,h',len,_⟩ := extendChain 0 X hx hr L hl ho hb
    have e := ladder_bound L' h'
    rw [len] at e
    change (L.length:Int)+2 ≤ 34
    zlin e
  | succ k ih =>
    obtain ⟨L',p,h',len,hstep⟩ := extendChain (k+1) X hx hr L hl ho hb
    obtain ⟨Y,hy,hyb,hs,hp⟩ := largest p hx (m:=pow3 k) hb
    have hrec := ih Y hy (fun a ha b hb => hr a (hs a ha) b (hs b hb)) L' h'
       (fun a ha b hb => hstep a (hs a ha) b (hs b hb) (hp a ha b hb)) hyb
    rw [len] at hrec
    rw [Int.natCast_succ]
    zlin hrec

end
end CodeFoundation
#print axioms CodeFoundation.grow

end

 
section

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

namespace CodeFoundation
open CodeLab AqIV
noncomputable section



def deg (C : Code) (x : W) := lsum C (irr x)
def Drop (C : Code) (x : W) := lfilter (fun y => !(Nat.beq (AqIV.hd x y) 0)) C
theorem isDrop {C : Code} (hc : IsCode 4 11 8 C) (x : W) : IsCode 4 11 8 (Drop C x) :=
  isCode_lfilter _ hc

theorem subDrop {C : Code} {x y : W} (h : y ∈ Drop C x) : y ∈ C := (mem_lfilter _ C y h).1

theorem farDrop {C : Code} (hc : IsCode 4 11 8 C) {x : W} (hx : x ∈ C) {y : W}
    (hy : y ∈ Drop C x) : Far 8 x y := by
  rcases code_two hc x hx y (subDrop hy) with e|e
  · have z : (!(Nat.beq (AqIV.hd x y) 0)) = true := (mem_lfilter _ C y hy).2
    rw [e] at z
    exact absurd z (by decide)
  · exact e

theorem sumDrop {C : Code} (hc : IsCode 4 11 8 C) {x : W} (hx : x ∈ C) (f : W → Int) :
    lsum C f = f x + lsum (Drop C x) f := by
  induction C with
  | nil => nomatch hx
  | cons z C ih =>
    cases hx with
    | head =>
      have e : lsum (Drop C x) f = lsum C f := by
        unfold Drop; rw [filterSum]
        exact lsum_congr (fun y hy => by rw [nbeq_false (Nat.ne_of_gt (allFar_mem hc.1 _ hy).2)]; exact ind_true_mul _)
      unfold Drop at *
      rw [lfilter,hd_self,nbeq_refl]
      exact congrArg (f x + ·) e.symm
    | tail _ h =>
      have hz := (allFar_mem hc.1 x h).2
      unfold Drop at *
      rw [lfilter,hd_comm,nbeq_false (Nat.ne_of_gt hz)]
      change f z + lsum C f = f x + (f z + _)
      lin_eq ih hc.2 h

theorem massDrop {C : Code} (hc : IsCode 4 11 8 C) {x : W} (hx : x ∈ C) :
    mass C = 1 + mass (Drop C x) := by
  have h := sumDrop hc hx (fun _ => 1)
  rw [lsum_one,lsum_one] at h
  exact h

theorem zeroSelf (x : W) : irr x x = 0 := by rw [irr,ag_self];rfl

theorem countDrop {C : Code} (hc : IsCode 4 11 8 C) {x : W} (hx : x ∈ C) :
    count C = 2*deg C x + count (Drop C x) := by
  have e := sumDrop hc hx (irr x)
  rw [zeroSelf,zzero_add] at e
  have d : ∀ y, deg C y = irr x y + deg (Drop C x) y :=
    fun y => by unfold deg; rw [sumDrop hc hx (irr y),iSym y x]
  change lsum C (deg C) = _
  rw [sumDrop hc hx, lsum_congr' (L:=Drop C x) d,lsum_add,← e]
  unfold count deg
  ring

theorem singleNN {α : Type} {X : List α} {x : α} (hx : x ∈ X) {f : α → Int}
    (h : ∀ y, y ∈ X → 0 ≤ f y) : f x ≤ lsum X f := by
  induction X with
  | nil => nomatch hx
  | cons a X ih =>
    have ha := h a (List.Mem.head _)
    have hh := fun y (hy : y ∈ X) => h y (List.Mem.tail a hy)
    rw [lsum_cons]
    cases hx with
    | head => exact zle_add_of_le (zle_refl _) (lsum_nonneg hh)
    | tail _ h' => exact (by zlin zadd_le_add ha (ih h' hh))

theorem zeroO {x y : W} (f : Far 8 x y) (h : irr x y = 0) : Orth (liftW x) (liftW y) := by
  have e : IsCode 4 11 8 [x,y] := ⟨⟨f,True.intro⟩,True.intro,True.intro⟩
  have g := (pair_facts e (List.Mem.head _) (List.Mem.tail x (List.Mem.head _))).2.2 h
    (by unfold diag; rw [nbeq_false (Nat.ne_of_gt f.2)];rfl)
  unfold Orth; rw [wdot]
  exact tmul _ g

def radical (x y : W) := mix (liftW x) (ag x y) (liftW y)

theorem oMix {x y z : V} (a : Int) (hx : Orth x z) (hy : Orth y z) :
    Orth (mix x a y) z := by unfold Orth; rw [linear]; exact tadd hx (tmul _ hy)

theorem oPair {x y : W} (f : Far 8 x y) (h : irr x y = 1) :
    Orth (radical x y) (liftW x) ∧ Orth (radical x y) (liftW y) := by
  unfold Orth radical
  rw [linear,linear,wdot,wdot,wdot,wdot]
  unfold ag
  rw [ag_self,ag_self,ag_comm y x]
  unfold irr at h
  rcases tiny (low f) with t|t|t|t <;> rw [t] at h ⊢
  · exact absurd h (by decide)
  · exact ⟨⟨16,rfl⟩,⟨16,rfl⟩⟩
  · exact ⟨⟨20,rfl⟩,⟨32,rfl⟩⟩
  · exact absurd h (by decide)

theorem spare {x y z w : W} (f : Far 8 x y) (g : Far 8 x z) (h : Far 8 x w) :
    ∃ i, i < 11 ∧ coord i y ≠ coord i x ∧ coord i z ≠ coord i x ∧ coord i w ≠ coord i x := by
  have aux : ∀ n, (∃ i, i < n ∧ coord i y ≠ coord i x ∧ coord i z ≠ coord i x ∧ coord i w ≠ coord i x) ∨
      (∀ i, i < n → 1 ≤ posEq i x y + posEq i x z + posEq i x w) := by
    intro n
    induction n with
    | zero => exact .inr (fun i hi => absurd hi (Nat.not_lt_zero i))
    | succ n ih =>
      rcases ih with ⟨i,hi,p⟩|hh
      · exact .inl ⟨i,Nat.lt_succ_of_lt hi,p⟩
      have next : 1 ≤ posEq n x y + posEq n x z + posEq n x w →
          ∀ i, i < n+1 → 1 ≤ posEq i x y + posEq i x z + posEq i x w := by
        intro k i hi
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
        · rw [e];exact k
        · exact hh i e
      cases a : Nat.beq (coord n x) (coord n y) <;>
        cases b : Nat.beq (coord n x) (coord n z) <;>
        cases c : Nat.beq (coord n x) (coord n w)
      · exact .inl ⟨n,Nat.lt_succ_self _, (nbeq_ne a).symm,(nbeq_ne b).symm,(nbeq_ne c).symm⟩
      all_goals exact .inr (next (by unfold posEq; rw [a,b,c];decide))
  rcases aux 11 with e|e
  · exact e
  have l := S_le (f:=fun _ => 1) e
  unfold posEq at l
  rw [S_add,S_add,S_const,agS,agS,agS] at l
  have r := zadd_le_add (zadd_le_add (zcast_le (low f)) (zcast_le (low g))) (zcast_le (low h))
  exact absurd (zle_trans l r) (by decide)

def InRad (C : Code) (u : V) :=
  u = nullV ∨ ∃ x y, x ∈ C ∧ y ∈ C ∧ u = radical x y

theorem cross_rad {C : Code} {u : V} (hu : InRad C u) {z : V}
    (hz : ∀ x, x ∈ C → Orth z (liftW x)) : Orth z u := by
  apply symO
  rcases hu with rfl|⟨x,y,hx,hy,rfl⟩
  · unfold Orth; rw [null_left]; exact ⟨0,rfl⟩
  · exact oMix _ (symO (hz x hx)) (symO (hz y hy))

theorem apart {C : Code} {u : V} (hu : InRad C u) {x y : W}
    (hxy : Far 8 x y) (hf : ∀ w, w ∈ C → Far 8 x w) : Sep (radical x y) u := by
  have e : ∃ i, i < 11 ∧ coord i y ≠ coord i x ∧ prodV u (probe i (coord i x)) = 0 := by
    rcases hu with e|⟨z,w,hz,hw,rfl⟩
    · obtain ⟨i,hi,h,_⟩ := spare hxy hxy hxy
      exact ⟨i,hi,h,by rw [e,null_left]⟩
    · obtain ⟨i,hi,h,h1,h2⟩ := spare hxy (hf _ hz) (hf _ hw)
      refine ⟨i,hi,h,?_⟩
      rw [radical,linear,probe_eq _ hi (c_lt x),probe_eq _ hi (c_lt x),
        nbeq_false h1,nbeq_false h2,ind_false]
      ring
  obtain ⟨i,hi,h,e⟩ := e
  refine ⟨probe i (coord i x),?_⟩
  rw [diff_eq,e,radical,linear,probe_eq _ hi (c_lt x),probe_eq _ hi (c_lt x),
    nbeq_refl,nbeq_false h,ind_false,ind_true,show 44*1+ag x y*(44*0)-0=44 by ring]
  exact notTriGap 14 44 (by decide) (by decide)

structure Pack (C : Code) (D : List PV) (R : List V) : Prop where
  diag : Ladder prodV D
  fromC : ∀ p, p ∈ D → ∃ x, x ∈ C ∧ p = (liftW x,liftW x)
  desc : ∀ u, u ∈ R → InRad C u
  sep : R.Pairwise Sep
  isot : ∀ u, u ∈ R → ∀ v, v ∈ R → Orth u v
  ortho : ∀ u, u ∈ R → ∀ p, p ∈ D → Orth u p.1 ∧ Orth u p.2
  size : (R.length:Int) ≤ (D.length:Int)+1
  weight : 4*mass C + 2 ≤ count C + 4*(D.length:Int) + 2*(R.length:Int)

theorem subRad {C L : Code} (h : ∀ x, x ∈ C → x ∈ L) {u : V} (hu : InRad C u) : InRad L u := by
  rcases hu with e|⟨x,y,hx,hy,e⟩
  · exact .inl e
  · exact .inr ⟨x,y,h _ hx,h _ hy,e⟩

def diagV (x : W) : PV := (liftW x,liftW x)
theorem addD {C : Code} {D : List PV} {R : List V} (h : Pack C D R)
    {x : W} (ho : ∀ z, z ∈ C → Orth (liftW x) (liftW z)) :
    Ladder prodV (diagV x :: D) := by
  refine ⟨?_,?_,h.diag⟩
  · change ¬ Tri (prodV (liftW x) (liftW x))
    rw [wdot,ag,ag_self]
    exact notTriGap 14 44 (by decide) (by decide)
  · intro q hq
    obtain ⟨y,hy,e⟩ := h.fromC _ hq
    rw [e]; exact ho y hy

theorem addO {C : Code} {D : List PV} {R : List V} (h : Pack C D R)
    {x : W} (ho : ∀ z, z ∈ C → Orth (liftW x) (liftW z)) :
    ∀ u, u ∈ R → ∀ p, p ∈ diagV x :: D → Orth u p.1 ∧ Orth u p.2 := by
  intro u hu p hp
  cases hp with
  | head =>
    have k := symO (cross_rad (h.desc _ hu) ho)
    exact ⟨k,k⟩
  | tail _ hp => exact h.ortho _ hu _ hp

theorem addFrom {C L : Code} {D : List PV} {R : List V} (h : Pack L D R)
    {x : W} (hx : x ∈ C) (s : ∀ z, z ∈ L → z ∈ C) :
    ∀ p, p ∈ diagV x :: D → ∃ z, z ∈ C ∧ p = (liftW z,liftW z) := by
  intro p hp
  cases hp with
  | head => exact ⟨x,hx,rfl⟩
  | tail _ hp =>
    obtain ⟨z,hz,e⟩ := h.fromC _ hp
    exact ⟨z,s z hz,e⟩

theorem addEdge {C L : Code} {D : List PV} {R : List V} (h : Pack L D R)
    (s : ∀ z, z ∈ L → z ∈ C) {x y : W} (hx : x ∈ C) (hy : y ∈ C)
    (f : Far 8 x y) (e : irr x y = 1) (hf : ∀ z, z ∈ L → Far 8 x z)
    (ox : ∀ z, z ∈ L → Orth (liftW x) (liftW z))
    (oy : ∀ z, z ∈ L → Orth (liftW y) (liftW z))
    (hh : mass C = 2+mass L) (cc : count C = 2+count L) :
    Pack C (diagV x :: D) (radical x y :: R) := by
  have r := oPair f e
  have o : ∀ z, z ∈ L → Orth (radical x y) (liftW z) :=
    fun z hz => oMix _ (ox z hz) (oy z hz)
  have o' := fun u (hu : u ∈ R) => cross_rad (h.desc _ hu) o
  refine ⟨addD h ox,addFrom h hx s,?_,.cons (fun u hu => apart (h.desc _ hu) f hf) h.sep,
    ?_,?_,?_,?_⟩
  · intro u hu
    cases hu with
    | head => exact .inr ⟨x,y,hx,hy,rfl⟩
    | tail _ hu => exact subRad s (h.desc _ hu)
  · intro u hu v hv
    cases hu with
    | head =>
      cases hv with
      | head => exact oMix _ (symO r.1) (symO r.2)
      | tail _ hv => exact o' _ hv
    | tail _ hu =>
      cases hv with
      | head => exact symO (o' _ hu)
      | tail _ hv => exact h.isot _ hu _ hv
  · intro u hu p hp
    cases hu with
    | head =>
      cases hp with
      | head => exact ⟨r.1,r.1⟩
      | tail _ hp =>
        obtain ⟨z,hz,ep⟩ := h.fromC _ hp
        rw [ep]; exact ⟨o _ hz,o _ hz⟩
    | tail _ hu => exact addO h ox _ hu _ hp
  · change (R.length:Int)+1 ≤ (D.length:Int)+1+1
    zlin h.size
  · change 4*mass C+2 ≤ count C + 4*((D.length:Int)+1) + 2*((R.length:Int)+1)
    rw [hh,cc]; zlin h.weight

end
end CodeFoundation
#print axioms CodeFoundation.apart
#print axioms CodeFoundation.addEdge

end

 
section

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

namespace CodeFoundation
open CodeLab AqIV
noncomputable section



instance num28 (ρ : List Int) : Reify ρ (28 : Int) (.num 28) ρ := reifyNum ρ 28
instance num35 (ρ : List Int) : Reify ρ (35 : Int) (.num 35) ρ := reifyNum ρ 35
instance num36 (ρ : List Int) : Reify ρ (36 : Int) (.num 36) ρ := reifyNum ρ 36
instance num84 (ρ : List Int) : Reify ρ (84 : Int) (.num 84) ρ := reifyNum ρ 84

theorem ir01 (x y : W) : irr x y = 0 ∨ irr x y = 1 := by
  unfold irr
  cases Nat.beq (ag2 x y) 1 || Nat.beq (ag2 x y) 2
  · exact .inl rfl
  · exact .inr rfl

theorem hasEdge (C : Code) (x : W) :
    (∃ y, y ∈ C ∧ irr x y = 1) ∨ deg C x = 0 := by
  induction C with
  | nil => exact .inr rfl
  | cons y C ih =>
    rcases ir01 x y with h|h
    · rcases ih with ⟨z,hz,h'⟩|h'
      · exact .inl ⟨z,List.Mem.tail _ hz,h'⟩
      · right; change irr x y + deg C x = 0; rw [h,h']; rfl
    · exact .inl ⟨y,List.Mem.head _,h⟩

theorem noEdge {C : Code} {x : W} (f : ∀ z, z ∈ C → Far 8 x z) (h : deg C x ≤ 0) :
    ∀ z, z ∈ C → Orth (liftW x) (liftW z) := by
  intro z hz
  exact zeroO (f _ hz) (zle_antisymm
    (zle_trans (singleNN hz (f:=irr x) (fun y _ => iNN x y)) h) (iNN x z))

theorem packing (n : Nat) {C : Code} (hc : IsCode 4 11 8 C) (hn : mass C ≤ (n:Int)) :
    ∃ D R, Pack C D R := by
  induction n generalizing C with
  | zero =>
    cases C with
    | nil =>
      refine ⟨[],[nullV],True.intro,(fun _ h => nomatch h),?_,.cons (fun _ h => nomatch h) .nil,
        ?_,(fun _ _ _ h => nomatch h),by decide,by decide⟩
      · intro u hu
        cases hu with
        | head => exact .inl rfl
        | tail _ e => nomatch e
      · intro u hu v _
        cases hu with
        | head => unfold Orth; rw [null_left]; exact ⟨0,rfl⟩
        | tail _ e => nomatch e
    | cons z L =>
      change (L.length:Int)+1 ≤ 0 at hn
      exact absurd (show (1:Int) ≤ 0 by zlin zadd_le_add (znn_ofNat L.length) hn) (by decide)
  | succ n ih =>
    rw [Int.natCast_succ] at hn
    have shorter : ∀ z, z ∈ C → mass (Drop C z) ≤ (n:Int) := by
      intro z hz
      have w := hn
      rw [massDrop hc hz] at w
      zlin w
    have high : ∀ z, z ∈ C → 2 ≤ deg C z → ∃ D R, Pack C D R := by
      intro z hz hg
      obtain ⟨D,R,h⟩ := ih (isDrop hc z) (shorter _ hz)
      refine ⟨D,R,h.diag,?_,fun u hu => subRad (fun _ hk => subDrop hk) (h.desc _ hu),
        h.sep,h.isot,h.ortho,h.size,?_⟩
      · intro p hp
        obtain ⟨x,hx,e⟩ := h.fromC _ hp
        exact ⟨x,subDrop hx,e⟩
      · rw [massDrop hc hz, countDrop hc hz]
        zlin zadd_le_add h.weight (zmul_le_mul_left (by decide : (0:Int) ≤ 2) hg)
    have non : C = [] ∨ ∃ x, x ∈ C := by
      cases C with
      | nil => exact .inl rfl
      | cons x X => exact .inr ⟨x,List.Mem.head _⟩
    rcases non with e|⟨x,hx⟩
    · rw [e]; exact ih (isCode_nil _ _ _) (znn_ofNat n)
    have l := isDrop hc x
    have a := massDrop hc hx
    have b := countDrop hc hx
    have d := sumDrop hc hx (irr x)
    rw [zeroSelf,zzero_add] at d
    change deg C x = deg (Drop C x) x at d
    rcases hasEdge (Drop C x) x with ⟨y,hy,e⟩|none
    · have hy' := subDrop hy
      have dx := sumDrop l hy (irr x)
      have dy := sumDrop hc hx (irr y)
      rw [iSym y x,e] at dy
      change deg C y = 1 + deg (Drop C x) y at dy
      rw [e] at dx
      change deg (Drop C x) x = 1 + deg (Drop (Drop C x) y) x at dx
      rcases zle_or_lt (deg (Drop C x) y) 0 with gy|gy
      case inr => exact high y hy' (by rw [dy]; zlin zadd_one_le_of_lt gy)
      rcases zle_or_lt (deg (Drop (Drop C x) y) x) 0 with gx|gx
      case inr => exact high x hx (by rw [d,dx]; zlin zadd_one_le_of_lt gx)
      have gy0 := zle_antisymm gy (lsum_nonneg (fun z _ => iNN y z))
      have gx0 := zle_antisymm gx (lsum_nonneg (fun z _ => iNN x z))
      have ax := massDrop l hy
      have bx := countDrop l hy
      have dy' := sumDrop l hy (irr y)
      rw [zeroSelf,zzero_add] at dy'
      change deg (Drop C x) y = deg (Drop (Drop C x) y) y at dy'
      have le := shorter _ hx
      rw [ax] at le
      have le' : mass (Drop (Drop C x) y) ≤ (n:Int) := by zlin zadd_le_add le zzero_le_one
      obtain ⟨D,R,h⟩ := ih (isDrop l y) le'
      have f : ∀ z, z ∈ Drop (Drop C x) y → Far 8 x z := fun _ hz => farDrop hc hx (subDrop hz)
      refine ⟨_,_,addEdge h (fun _ hz => subDrop (subDrop hz)) hx hy' (farDrop hc hx hy) e f (noEdge f gx)
        (noEdge (fun _ hz => farDrop l hy hz) (by rw [← dy']; exact gy)) ?_ ?_⟩
      · rw [a,ax]; ring
      · rw [b,d,dx,gx0,bx,gy0]; ring
    · obtain ⟨D,R,h⟩ := ih l (shorter _ hx)
      have o := noEdge (fun _ hz => farDrop hc hx hz) (zle_of_eq none)
      refine ⟨diagV x::D,R,addD h o,addFrom h hx (fun _ hz => subDrop hz),
        fun _ hu => subRad (fun _ hz => subDrop hz) (h.desc _ hu),h.sep,h.isot,addO h o,?_,?_⟩
      · change (R.length:Int) ≤ (D.length:Int)+1+1
        zlin zadd_le_add h.size zzero_le_one
      · change 4*mass C+2 ≤ count C + 4*((D.length:Int)+1) + 2*(R.length:Int)
        rw [a,b,d,none]; zlin h.weight

theorem sparse_impossible {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 58) (he : count C ≤ 66) : False := by
  obtain ⟨D,R,h⟩ := packing C.length hc (zle_refl _)
  have hw := h.weight
  rw [hm] at hw
  have num : 2*(D.length:Int)+(R.length:Int) ≥ 84 := by
    apply zle_of_mul_le_mul_left (by decide : (0:Int)<2)
    zlin zadd_le_add hw he
  have b := ladder_bound D h.diag
  have ext := fun (n : Nat) => grow n R h.sep h.isot D h.diag (fun u hu v hv p hp =>
    ⟨difO (h.ortho u hu p hp).1 (h.ortho v hv p hp).1,
     difO (h.ortho u hu p hp).2 (h.ortho v hv p hp).2⟩)
  have lo : (16:Int) ≤ R.length := by zlin zadd_le_add num (zmul_le_mul_left (by decide : (0:Int) ≤ 2) b)
  have b' : (D.length:Int)+6 ≤ 34 := ext 2 (zlt_of_lt_of_le (by decide) lo)
  have lo' : (28:Int) ≤ R.length := by zlin zadd_le_add num (zmul_le_mul_left (by decide : (0:Int) ≤ 2) b')
  have b'' : (D.length:Int)+8 ≤ 34 := ext 3 (zlt_of_lt_of_le (by decide) lo')
  exact absurd (show (36:Int) ≤ 35 by zlin zadd_le_add (zadd_le_add lo' h.size) b'') (by decide)

end
end CodeFoundation
#print axioms CodeFoundation.sparse_impossible

end

 
section

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

namespace CodeFoundation
open CodeLab AqIV
noncomputable section


instance num24 (ρ : List Int) : Reify ρ (24 : Int) (.num 24) ρ := reifyNum ρ 24
instance num32 (ρ : List Int) : Reify ρ (32 : Int) (.num 32) ρ := reifyNum ρ 32
instance num38 (ρ : List Int) : Reify ρ (38 : Int) (.num 38) ρ := reifyNum ρ 38
instance num52 (ρ : List Int) : Reify ρ (52 : Int) (.num 52) ρ := reifyNum ρ 52
instance num68 (ρ : List Int) : Reify ρ (68 : Int) (.num 68) ρ := reifyNum ρ 68
instance num76 (ρ : List Int) : Reify ρ (76 : Int) (.num 76) ρ := reifyNum ρ 76
instance num90 (ρ : List Int) : Reify ρ (90 : Int) (.num 90) ρ := reifyNum ρ 90
instance num99 (ρ : List Int) : Reify ρ (99 : Int) (.num 99) ρ := reifyNum ρ 99
instance num100 (ρ : List Int) : Reify ρ (100 : Int) (.num 100) ρ := reifyNum ρ 100
instance num132 (ρ : List Int) : Reify ρ (132 : Int) (.num 132) ρ := reifyNum ρ 132
instance num136 (ρ : List Int) : Reify ρ (136 : Int) (.num 136) ρ := reifyNum ρ 136
instance num150 (ρ : List Int) : Reify ρ (150 : Int) (.num 150) ρ := reifyNum ρ 150
instance num156 (ρ : List Int) : Reify ρ (156 : Int) (.num 156) ρ := reifyNum ρ 156
def rest (C : Code) (i : Nat) := lfilter (fun x => !(Nat.beq (cell C i (coord i x)).length 16)) C
def restI (C : Code) (i : Nat) (x : W) := 1-flag C i x
def leftPair (C : Code) (i : Nat) (x y : W) := restI C i x * (restI C i y * irr x y)
theorem rest_sum (C : Code) (i : Nat) (f : W → Int) :
    lsum (rest C i) f = lsum C (fun x => restI C i x * f x) := by
  unfold rest restI flag full
  rw [filterSum]
  apply lsum_congr'
  intro x
  cases Nat.beq (cell C i (coord i x)).length 16 <;> rfl

theorem left_count (C : Code) (i : Nat) :
    count (rest C i) = lsum C (fun x => lsum C (leftPair C i x)) := by
  unfold count leftPair
  rw [rest_sum]
  exact lsum_congr' (fun x => by rw [rest_sum,lsum_mul])

theorem out_mass (C : Code) (i : Nat) : mass (rest C i) = mass C - 16 * howmany C i := by
  unfold mass
  rw [← lsum_one (rest C i),rest_sum]
  unfold restI
  rw [lsum_mul_right,lsum_sub,lsum_one,flag_sum]
  ring

theorem charge_exact (C : Code) (i : Nat) (x y : W) :
    charge C i x y + charge C i y x + 2*leftPair C i x y ≤ 2*irr x y := by
  unfold leftPair restI charge flag full
  rw [iSym y x]
  cases Nat.beq (cell C i (coord i x)).length 16 <;> cases Nat.beq (cell C i (coord i y)).length 16 <;>
    first | (rw [ind_false,ind_true]; zlin zle_refl (0:Int))
          | (rw [ind_true]; zlin zle_refl (0:Int))
          | (rw [ind_false]; zlin zle_refl (0:Int))

theorem cross_lower {C : Code} (hc : IsCode 4 11 8 C) {i : Nat} (hi : i < 11) :
    2*mass C*howmany C i - (1 + howmany C i)*(16*howmany C i) + count (rest C i) ≤ count C := by
  let f := charge C i
  have h := lsum_le (L:=C) (fun x _ => lsum_le (L:=C) (fun y _ => charge_exact C i x y))
  change lsum C (fun x => lsum C (fun y => f x y + f y x + 2*leftPair C i x y)) ≤
    lsum C (fun x => lsum C (fun y => 2*irr x y)) at h
  rw [lsum_congr' (fun x => lsum_add C (fun y => f x y + f y x) (fun y => 2*leftPair C i x y)),lsum_add,
    lsum_congr' (fun x => lsum_mul C 2 (leftPair C i x)),lsum_mul,← left_count,
    lsum_congr' (fun x => lsum_add C (f x) (fun y => f y x)),lsum_add,
      lsum_swap C C (fun x y => f y x),lsum_congr' (fun x => lsum_mul C 2 (irr x)),lsum_mul] at h
  have hu : lsum C (fun x => lsum C (f x)) + count (rest C i) ≤ count C :=
    zle_of_mul_le_mul_left (by decide : (0:Int) < 2) (by rw [left_count] at h ⊢; unfold count; zlin h)
  have hl : lsum C (fun x => 2*howmany C i - (1+howmany C i)*flag C i x) ≤
      lsum C (fun x => lsum C (f x)) := by
    apply lsum_le
    intro x hx
    have z : 0 ≤ 2-flag C i x := by
      unfold flag full; cases Nat.beq (cell C i (coord i x)).length 16 <;> decide
    have h1 := zmul_le_mul_left z (duty hc hi hx)
    have e : 2*howmany C i - (1+howmany C i)*flag C i x = (2-flag C i x)*(howmany C i - flag C i x) := by
      unfold flag full
      cases Nat.beq (cell C i (coord i x)).length 16
      · rw [ind_false]; ring
      · rw [ind_true]; ring
    rw [e]
    unfold f charge; rw [lsum_mul]
    exact h1
  rw [lsum_sub,lsum_const,lsum_mul,flag_sum] at hl
  unfold mass
  zlin zle_trans (zadd_le_add hl (zle_refl (count (rest C i)))) hu

theorem single_full {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 58) {i : Nat}
    (hi : i < 11) (one : howmany C i = 1) : 100 ≤ count C := by
  have a := cross_lower hc hi
  have b : 2*(mass (rest C i)-34) ≤ count (rest C i) := rank_bound (isCode_lfilter _ hc)
  rw [out_mass,one,hm] at b
  rw [one,hm] at a
  zlin zadd_le_add a b

def shortfall (C : Code) (i b : Nat) := 15 - size C i b + full C i b


theorem short_nn {C : Code} (hc : IsCode 4 11 8 C) {i : Nat} (hi : i < 11) (b : Nat) :
    0 ≤ shortfall C i b := by
  have h : size C i b ≤ 16 := cap (isCell hc i b) hi (fixed_cell C i b)
  unfold shortfall full
  cases e : Nat.beq (cell C i b).length 16 with
  | true => rw [ind_true]; zlin h
  | false =>
    have ht : (cell C i b).length ≤ 16 := nat_le_of_zcast h
    have hs := Nat.lt_of_le_of_ne ht (nbeq_ne e)
    have h15 : size C i b ≤ 15 := zcast_le (Nat.le_of_lt_succ hs)
    rw [ind_false]; zlin h15

theorem short_sum {C : Code} (hm : mass C = 58) (i : Nat) :
    S 4 (shortfall C i) = howmany C i + 2 := by
  unfold shortfall howmany
  rw [S_add,S_sub,S_const,size_sum,hm]
  change 4*15-58+_ = _
  ring

theorem short_cost (C : Code) (i b : Nat) :
    capPoly (size C i b) = (shortfall C i b + 1) * shortfall C i b := by
  unfold shortfall full capPoly
  cases e : Nat.beq (cell C i b).length 16 with
  | false => rw [ind_false]; ring
  | true =>
    rw [show size C i b = 16 from full_card C i b e,ind_true]
    rfl

theorem profile {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 58) {i : Nat} (hi : i < 11)
    {k : Int} (hk : howmany C i ≤ k) (hk0 : 0 ≤ k+3) : budget C i ≤ (k+3)*(k+2) := by
  have h : budget C i ≤ S 4 (fun b => (k+3)*shortfall C i b) := by
    unfold budget
    apply S_le
    intro b hb
    rw [short_cost]
    have h0 := ssingle hb (shortfall C i) (fun z _ => short_nn hc hi z)
    rw [short_sum hm] at h0
    exact zmul_le_mul_right (short_nn hc hi b) (by zlin zadd_le_add h0 hk)
  rw [S_mul,short_sum hm] at h
  exact zle_trans h (zmul_le_mul_left hk0 (by zlin hk))

theorem hit_bound {C : Code} (hc : IsCode 4 11 8 C) {i j : Nat}
    (hi : i < 11) (hj : j < 11) (hne : j ≠ i) {a : Nat} (ha : a < 4) :
    4*howmany C i ≤ size C j a := by
  have e : S 4 (fun b => size (cell C i b) j a) = size C j a := by
    rw [S_congr (fun b _ => size_occ (cell C i b) j a),size_occ]
    unfold occB
    exact sumCell C i (fun _ x => ind (Nat.beq (coord j x) a))
  rw [← e,howmany,← S_mul]
  apply S_le
  intro b _
  unfold full
  cases t : Nat.beq (cell C i b).length 16 with
  | false => rw [ind_false]; exact znn_ofNat _
  | true =>
    rw [ind_true,full_uniform (isCell hc i b) hi (fixed_cell C i b) (full_card C i b t) hj hne ha]
    exact zle_refl _

theorem hmax {C : Code} (hm : mass C = 58) (i : Nat) : howmany C i ≤ 3 := by
  have h := lsum_le (L:=C) (f:=flag C i) (g:=fun _ => 1) (fun x _ => ind_le_one _)
  rw [flag_sum,lsum_one,show (C.length:Int)=58 from hm] at h
  exact zle_of_not_lt (fun t => znot_lt_of_le h (zlt_of_lt_of_le
    (by decide : (58:Int) < 16*(3+1)) (zmul_le_mul_left (by decide) (zadd_one_le_of_lt t))))

theorem hother {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 58) {i : Nat}
    (hi : i < 11) (ht : howmany C i = 3) {j : Nat} (hj : j < 11) (hne : j ≠ i) :
    howmany C j ≤ 2 := by
  have h := S_le (n:=4) (f:=fun a => 12+4*full C j a) (g:=size C j) (by
    intro a ha
    have h1 := hit_bound hc hi hj hne ha
    rw [ht] at h1
    unfold full
    cases t : Nat.beq (cell C j a).length 16 with
    | false => rw [ind_false]; exact h1
    | true => rw [ind_true,show size C j a = 16 from full_card C j a t]; exact zle_refl _)
  rw [S_add,S_const,S_mul,size_sum,hm] at h
  change 4*12+4*howmany C j ≤ 58 at h
  exact zle_of_not_lt (fun t => znot_lt_of_le h (zlt_of_lt_of_le
    (by decide : (58:Int) < 4*12+4*(2+1)) (by zlin zmul_le_mul_left (by decide : (0:Int) ≤ 4) (zadd_one_le_of_lt t))))


end
end CodeFoundation
#print axioms CodeFoundation.single_full
#print axioms CodeFoundation.profile
#print axioms CodeFoundation.hother

end

 
section

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

namespace CodeFoundation
open CodeLab AqIV
noncomputable section



def active (C : Code) (i : Nat) : Int := if 0 < howmany C i then 1 else 0
def numActive (C : Code) := S 11 (active C)
def cost (C : Code) (i : Nat) := S 4 (fun b => localLoss (cell C i b))

theorem total_cost {C : Code} (hc : IsCode 4 11 8 C) : S 11 (cost C) = 2*count C := by
  unfold cost
  rw [S_congr (fun i _ => sumLoss C i), ← lsum_S]
  have e : ∀ x, x ∈ C →
      S 11 (fun i => lsum C (fun y => posEq i x y * loss x y)) = 2 * lsum C (irr x) := by
    intro x hx
    rw [← lsum_S,← lsum_mul]
    refine lsum_congr (fun y hy => ?_)
    rw [S_mul_right,show S 11 (fun i => posEq i x y) = ag x y from agS x y]
    exact (pair_facts hc hx hy).2.1
  rw [lsum_congr e,lsum_mul]; rfl

theorem raw_cost {C : Code} (hc : IsCode 4 11 8 C) {i : Nat} (hi : i < 11) :
    cost C i ≤ 2*budget C i := by
  unfold cost budget; rw [← S_mul]
  exact S_le (fun b _ => loss_cap (isCell hc i b) hi (fixed_cell C i b))

theorem swapSize (C : Code) (i b j a : Nat) :
    size (cell C i b) j a = size (cell C j a) i b := by
  rw [size_occ,size_occ]
  unfold cell occB
  rw [filterSum,filterSum]
  exact lsum_congr' (fun x => by ring)

theorem cut5 {C : Code} (hc : IsCode 4 11 8 C) {i j b : Nat} (hi : i < 11) (hj : j < 11)
    (hne : j ≠ i) (hb : b < 4) :
    5*size C i b - 24 + 2*active C j ≤ collision (cell C i b) j := by
  let B := cell C i b
  have h : S 4 (fun a => 2*full C j a) ≤ S 4 (fun a =>
        size B j a*size B j a - 5*size B j a + 6) := by
    apply S_le
    intro a _
    unfold full
    cases t : Nat.beq (cell C j a).length 16 with
    | true =>
      have h1 : size B j a = 4 := by
        rw [show B = cell C i b from rfl,swapSize]
        exact full_uniform (isCell hc j a) hj (fixed_cell C j a) (full_card C j a t) hi hne.symm hb
      rw [ind_true,h1]; exact zle_refl _
    | false => rw [ind_false]; zlin consec_nonneg (size B j a - 2)
  rw [S_mul,S_add,S_sub,S_mul,S_const,size_sq,size_sum] at h
  change 2*howmany C j ≤ collision B j - 5*size C i b + 4*6 at h
  have a : active C j ≤ howmany C j := by
    unfold active; split
    · rename_i ht; exact zadd_one_le_of_lt ht
    · exact S_nonneg (fun _ _ => ind_nonneg _)
  zlin zadd_le_add h (zmul_le_mul_left (by decide : (0:Int) ≤ 2) a)

theorem act_le (C : Code) (i : Nat) : active C i ≤ 1 := by
  unfold active; split <;> decide

theorem rebate {C : Code} (hc : IsCode 4 11 8 C) {i b : Nat} (hi : i < 11) (hb : b < 4)
    (ha : 5 ≤ numActive C) (ht : size C i b ≤ 13) :
    localLoss (cell C i b) ≤ 2*capPoly (size C i b) - 8*(13-size C i b) := by
  let B := cell C i b
  let t := size C i b
  have h : S 11 (fun j => ind (Nat.beq j i)*(t*t) + off i j*(7*t-48) +
        (2*(13-t))*(active C j - ind (Nat.beq j i))) ≤ S 11 (collision B) := by
    apply S_le
    intro j hj
    unfold off
    cases e : Nat.beq j i with
    | true =>
      rw [nbeq_eq e,ind_true,fixed_coll (fixed_cell C i b)]
      change 1*(t*t)+(1-1)*(7*t-48)+2*(13-t)*(active C i-1) ≤ t*t
      zlin zmul_le_mul_left (zmul_nonneg (by decide : (0:Int) ≤ 2) (zsub_nonneg ht)) (act_le C i)
    | false =>
      rw [ind_false]
      unfold active
      split
      · rename_i hj'
        have r := cut5 hc hi hj (nbeq_ne e) hb
        unfold active at r
        rw [ite_eq_left hj'] at r
        unfold B t
        zlin r
      · have r : 7*t-48 ≤ collision B j := mInt B j
        zlin r
  rw [S_add,S_add,S_beq hi (fun _ => t*t),S_mul_right,offsum hi,S_mul,S_sub,
    S_single hi (fun j => ind (Nat.beq j i)) (fun j _ h' => by rw [nbeq_false h'];rfl),
    nbeq_refl,ind_true] at h
  change t*t+10*(7*t-48)+2*(13-t)*(numActive C-1) ≤ S 11 (collision B) at h
  have mon := zmul_le_mul_left (zmul_nonneg (by decide : (0:Int) ≤ 2) (zsub_nonneg ht)) ha
  rw [loss_eq (isCell hc i b)]
  unfold capPoly
  change 3*t*t + 8*t - S 11 (collision B) ≤ 2*((t-16)*(t-15))-8*(13-t)
  change 2*(13-t)*5 ≤ 2*(13-t)*numActive C at mon
  zlin zadd_le_add mon h

theorem dense_cost {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 58)
    (ha : 5 ≤ numActive C) {i : Nat} (hi : i < 11) (hk : howmany C i ≤ 2) :
    cost C i ≤ 6*(howmany C i + 2) := by
  rw [← short_sum hm,← S_mul]
  apply S_le
  intro b hb
  let x := shortfall C i b
  have nn : 0 ≤ x := short_nn hc hi b
  have ub : x ≤ 4 := by
    have hs := ssingle hb (shortfall C i) (fun z _ => short_nn hc hi z)
    rw [short_sum hm] at hs
    zlin zadd_le_add hs hk
  rcases zle_or_lt x 2 with h|h
  · have l : localLoss (cell C i b) ≤ 2*capPoly (size C i b) :=
      loss_cap (isCell hc i b) hi (fixed_cell C i b)
    rw [short_cost] at l
    zlin zadd_le_add l (zmul_le_mul_left (zmul_nonneg (by decide : (0:Int) ≤ 2) nn) h)
  · have e : x = 15-size C i b := by
      unfold x shortfall full
      cases t : Nat.beq (cell C i b).length 16 with
      | false => rw [ind_false]; ring
      | true =>
        unfold x shortfall full at h
        rw [t,ind_true,show size C i b = 16 from full_card C i b t] at h
        exact absurd h (by decide)
    have t : size C i b ≤ 13 := by
      have h' := zadd_one_le_of_lt h
      rw [e] at h'
      zlin zadd_le_add h' zzero_le_one
    have r := rebate hc hi hb ha t
    rw [short_cost,show 13-size C i b=x-2 by rw [e];ring] at r
    have p := zmul_nonneg (zsub_nonneg (zle_of_lt h)) (zsub_nonneg ub)
    change localLoss (cell C i b) ≤ 6*x
    change localLoss (cell C i b) ≤ 2*((x+1)*x)-8*(x-2) at r
    zlin zadd_le_add r (zmul_le_mul_left (by decide : (0:Int) ≤ 2) p)

theorem few_cost {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 58)
    {i : Nat} (hi : i < 11) {k : Int} (hk : howmany C i ≤ k) (hn : 0 ≤ k+3) :
    cost C i ≤ 12 + (2*((k+3)*(k+2))-12)*active C i := by
  have h := raw_cost hc hi
  unfold active
  split
  · have u := profile hc hm hi hk hn
    zlin zle_trans h (zmul_le_mul_left (by decide : (0:Int) ≤ 2) u)
  · rename_i he
    have u := profile hc hm hi (zle_of_not_lt he) (by decide)
    zlin zle_trans h (zmul_le_mul_left (by decide : (0:Int) ≤ 2) u)

theorem rare {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 58)
    (hf : numActive C ≤ 4) {k : Int} (hk : ∀ i, i < 11 → howmany C i ≤ k)
    (hn : 0 ≤ k+3) (hs : 0 ≤ 2*((k+3)*(k+2))-12) :
    2*count C ≤ 11*12+(2*((k+3)*(k+2))-12)*4 := by
  have h := S_le (n:=11) (fun i hi => few_cost hc hm hi (hk i hi) hn)
  rw [total_cost hc,S_add,S_const,S_mul] at h
  exact zle_trans h (zadd_le_add (zle_refl _) (zmul_le_mul_left hs hf))

theorem frequent {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 58)
    (hf : 5 ≤ numActive C) {k : Int} (hk : ∀ i, i < 11 → howmany C i ≤ k) (hs : k ≤ 2) :
    2*count C ≤ 11*(6*(k+2)) := by
  have h := S_le (n:=11) (f:=cost C) (g:=fun _ => 6*(k+2)) (fun i hi =>
    zle_trans (dense_cost hc hm hf hi (zle_trans (hk i hi) hs))
      (zmul_le_mul_left (by decide) (zadd_le_add (hk i hi) (zle_refl _))))
  rw [total_cost hc,S_const] at h
  exact h

end
end CodeFoundation
#print axioms CodeFoundation.rebate
#print axioms CodeFoundation.dense_cost
#print axioms CodeFoundation.rare
#print axioms CodeFoundation.frequent

end

 
section

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

namespace CodeFoundation
open CodeLab AqIV
noncomputable section


instance num60 (ρ : List Int) : Reify ρ (60 : Int) (.num 60) ρ := reifyNum ρ 60
instance num72 (ρ : List Int) : Reify ρ (72 : Int) (.num 72) ρ := reifyNum ρ 72

theorem rule3 {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 58) :
    ∀ i, i < 11 → howmany C i ≤ 2 := by
  intro i hi
  apply zle_of_not_lt
  intro t
  have ht : howmany C i = 3 := zle_antisymm (hmax hm i) (zadd_one_le_of_lt t)
  have big : cost C i ≤ 60 := zle_trans (raw_cost hc hi)
    (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (profile hc hm hi (hmax hm i) (by decide)))
  have lo := lower hc hi
  rw [hm,ht] at lo
  have lo' := zmul_le_mul_left (by decide : (0:Int) ≤ 2) lo
  rcases zle_or_lt (numActive C) 4 with m|m
  · have h := S_le (n:=11) (f:=cost C)
        (g:=fun j => 12+28*active C j + 48*ind (Nat.beq j i)) (by
      intro j hj
      cases e : Nat.beq j i with
      | true =>
        rw [ind_true,nbeq_eq e]
        unfold active; rw [ht,ite_eq_left (by decide)]
        exact zle_trans big (by decide)
      | false =>
        rw [ind_false]
        have h' : cost C j ≤ 12 + 28*active C j :=
          few_cost hc hm hj (hother hc hm hi ht hj (nbeq_ne e)) (by decide)
        zlin h')
    rw [total_cost hc,S_add,S_add,S_const,S_mul,S_mul,
        S_single hi (fun j => ind (Nat.beq j i)) (fun j _ h' => by rw [nbeq_false h'];rfl),
        nbeq_refl,ind_true] at h
    have z := zmul_le_mul_left (by decide : (0:Int) ≤ 28) m
    have h' : 2 * count C ≤ 11*12+28*4+48*1 :=
      zle_trans h (zadd_le_add (zadd_le_add (zle_refl _) z) (zle_refl _))
    exact absurd (zle_trans lo' h') (by decide)
  · have h := S_le (n:=11) (f:=cost C) (g:=fun j => 24+36*ind (Nat.beq j i)) (by
      intro j hj
      cases e : Nat.beq j i with
      | true => rw [ind_true,nbeq_eq e]; exact big
      | false =>
        rw [ind_false]
        have a := hother hc hm hi ht hj (nbeq_ne e)
        exact zle_trans (dense_cost hc hm (zadd_one_le_of_lt m) hj a)
          (zmul_le_mul_left (by decide : (0:Int) ≤ 6) (zadd_le_add a (zle_refl (2:Int)))))
    rw [total_cost hc,S_add,S_const,S_mul,
        S_single hi (fun j => ind (Nat.beq j i)) (fun j _ h' => by rw [nbeq_false h'];rfl),
        nbeq_refl,ind_true] at h
    exact absurd (zle_trans lo' h) (by decide)

theorem rule2 {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 58) :
    ∀ i, i < 11 → howmany C i ≤ 1 := by
  intro i hi
  apply zle_of_not_lt
  intro t
  have ht : howmany C i = 2 := zle_antisymm (rule3 hc hm i hi) (zadd_one_le_of_lt t)
  have lo := lower hc hi
  rw [hm,ht] at lo
  have lo' := zmul_le_mul_left (by decide : (0:Int) ≤ 2) lo
  rcases zle_or_lt (numActive C) 4 with m|m
  · exact absurd (zle_trans lo' (rare hc hm m (rule3 hc hm) (by decide) (by decide))) (by decide)
  · exact absurd (zle_trans lo' (frequent hc hm (zadd_one_le_of_lt m) (rule3 hc hm) (by decide))) (by decide)

theorem rule1 {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 58) :
    ∀ i, i < 11 → howmany C i ≤ 0 := by
  intro i hi
  apply zle_of_not_lt
  intro t
  have ht : howmany C i = 1 := zle_antisymm (rule2 hc hm i hi) (zadd_one_le_of_lt t)
  have lo := zmul_le_mul_left (by decide : (0:Int) ≤ 2) (single_full hc hm hi ht)
  rcases zle_or_lt (numActive C) 4 with m|m
  · exact absurd (zle_trans lo (rare hc hm m (rule2 hc hm) (by decide) (by decide))) (by decide)
  · exact absurd (zle_trans lo (frequent hc hm (zadd_one_le_of_lt m) (rule2 hc hm) (by decide))) (by decide)

theorem impossible58 (C : Code) (hc : IsCode 4 11 8 C) (hm : C.length = 58) : False := by
  have a : mass C = 58 := by unfold mass; rw [hm];rfl
  have h := S_le (n:=11) (g:=fun _ => 6) (fun i hi => profile hc a hi (rule1 hc a i hi) (by decide))
  rw [S_const] at h
  exact sparse_impossible hc a (zle_trans (upper hc) h)

theorem q4_11_8 : IsUB 4 11 8 57 :=
  exact_size_reduction' (N:=58) impossible58

theorem q4_12_8 : IsUB 4 12 8 228 :=
  shorten_ub q4_11_8

end
end CodeFoundation
#print axioms CodeFoundation.impossible58
#print axioms CodeFoundation.q4_11_8
#print axioms CodeFoundation.q4_12_8

end

import QuaternaryA4118.EdgeProfiles.Table
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace EdgeProfiles
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}

abbrev E := ExtremalBand.edge
def Col (C : Code) (i : Nat) := i < 11 ∧ isC C i = true
def Arc (C : Code) (i j : Nat) := E C i j = 1
theorem Col.one (h : Col C i) : cind C i = 1 := by unfold cind; rw [h.2]; rfl
theorem Arc.flip (h : Arc C i j) : Arc C j i := (edgeSym C j i).trans h
theorem Arc.ne (h : Arc C i j) : i ≠ j := by
  intro e; rw [e] at h
  exact absurd ((edgeSelf C j).symm.trans h) (by decide)

theorem edge01 (a : Top C) (hi : i < 11) (hj : j < 11) :
    E C i j = 0 ∨ Arc C i j := by
  rcases zle_or_lt (E C i j) 0 with e|e
  · exact .inl (zle_antisymm e (a.nn hi hj))
  exact .inr (a.ident hi hj (zadd_one_le_of_lt e)).2.2.2.1

theorem arcDegree (a : Top C) (hi : i < 11) (hj : j < 11) (e : Arc C i j) :
    1 ≤ debt C i := zle_trans (zle_of_eq e.symm) (ssingle hj _ (fun _ h => a.nn hi h))

theorem twoArcs (a : Top C) (hi : i < 11) (v : 2 ≤ debt C i) :
    ∃ j k, Col C j ∧ Col C k ∧ Arc C i j ∧ Arc C i k ∧ j ≠ k := by
  obtain ⟨j,hj,b⟩ := pickEdge (zle_trans (by decide) v)
  obtain ⟨_,_,cj,e,_⟩ := a.ident hi hj b
  have u : S 11 (fun k => ind (Nat.beq k j)*1) < S 11 (E C i) := by
    rw [S_beq hj (fun _ => 1)]; exact v
  obtain ⟨k,hk,r⟩ := some_lt u
  cases h : Nat.beq k j with
  | true =>
    rw [h,ind_true,nbeq_eq h] at r; unfold E at r; rw [e] at r; exact absurd r (by decide)
  | false =>
    rw [h,ind_false] at r
    obtain ⟨_,_,ck,f,_⟩ := a.ident hi hk (zadd_one_le_of_lt r)
    exact ⟨j,k,⟨hj,cj⟩,⟨hk,ck⟩,e,f,(nbeq_ne h).symm⟩

theorem lone (a : Top C) (hi : i < 11) (hj : j < 11) (hk : k < 11)
    (e : Arc C i j) (d : debt C i = 1) (f : Arc C i k) : k = j := by
  cases h : Nat.beq k j with
  | true => exact nbeq_eq h
  | false =>
    have z : E C i k + E C i j ≤ debt C i := twoTerms hk hj (nbeq_ne h) (fun _ ht => a.nn hi ht)
    rw [show E C i k = 1 from f,show E C i j = 1 from e,d] at z; exact absurd z (by decide)

theorem both (a : Top C) (hi : i < 11) (hj : j < 11) (hk : k < 11)
    (e : Arc C i j) (f : Arc C i k) (ne : j ≠ k) (d : debt C i = 2)
    {l : Nat} (hl : l < 11) (u : Arc C i l) : l = j ∨ l = k := by
  have nn : ∀ y, y < 11 → 0 ≤ E C i y-ind (Nat.beq y j)*1-ind (Nat.beq y k)*1 := by
    intro y hy
    cases b : Nat.beq y j with
    | true => rw [nbeq_eq b,nbeq_false ne,show E C i j = 1 from e,ind_true,ind_false]; decide
    | false =>
      rw [ind_false]
      cases c : Nat.beq y k with
      | true => rw [nbeq_eq c,show E C i k = 1 from f,ind_true]; decide
      | false => rw [ind_false]; unfold E; zlin a.nn hi hy
  have z : S 11 (fun y => E C i y-ind (Nat.beq y j)*1-ind (Nat.beq y k)*1) = 0 := by
    rw [S_sub,S_sub,S_beq hj (fun _ => 1),S_beq hk (fun _ => 1),show S 11 (E C i) = 2 from d]; rfl
  have v := S_zero_each nn z hl
  cases g : Nat.beq l j with
  | true => exact .inl (nbeq_eq g)
  | false =>
    cases h : Nat.beq l k with
    | true => exact .inr (nbeq_eq h)
    | false => rw [g,h,show E C i l = 1 from u,ind_false] at v; exact absurd v (by decide)

def Reg (C : Code) := ∀ i, Col C i → 2 ≤ debt C i →
  debt C i = 2 ∧ ∀ j, Col C j → Arc C i j → debt C j = 1

def cut (f : Nat → Int) (i j : Nat) := f j-ind (Nat.beq j i)
def wt (f g : Nat → Int) := S 11 (fun i => f i*g i)
def Closed (C : Code) (f : Nat → Int) :=
  ∀ i j, i < 11 → j < 11 → f i = 1 → Arc C i j → f j = 1
structure Pool (C : Code) (f : Nat → Int) : Prop where
  top : Top C
  ok : ∀ i, i < 11 → f i = 0 ∨ (f i = 1 ∧ Col C i)
variable {f : Nat → Int}
theorem full (a : Top C) : Pool C (cind C) ∧ Closed C (cind C) ∧ wt (cind C) (debt C) = W2 C := by
  refine ⟨⟨a,?_⟩,?_,?_⟩
  · intro i hi; unfold cind; cases h : isC C i
    · exact .inl rfl
    exact .inr ⟨rfl,hi,h⟩
  · intro i j hi hj _ e
    exact Col.one ⟨hj,(a.ident hi hj (zle_of_eq e.symm)).2.2.1⟩
  unfold wt; apply S_congr; intro i _
  unfold debt; rw [← S_mul]; apply S_congr; intro j _
  unfold cco; rcases cind_01 C i with z|z <;> rw [z] <;> ring

theorem Pool.col (a : Pool C f) (hi : i < 11) (e : f i = 1) : Col C i := by
  rcases a.ok i hi with u|u
  · exact absurd (u.symm.trans e) (by decide)
  exact u.2

theorem Pool.drop (a : Pool C f) (e : f i = 1) : Pool C (cut f i) := by
  refine ⟨a.top,?_⟩; intro j hj; unfold cut
  cases h : Nat.beq j i with
  | true => left; rw [nbeq_eq h,e]; rfl
  | false => rw [ind_false,show f j - 0 = f j by ring]; exact a.ok _ hj

theorem keep (e : f j = 1) (ne : j ≠ i) : cut f i j = 1 := by
  unfold cut; rw [e,nbeq_false ne]; rfl

theorem Pool.back (a : Pool C f) (hj : j < 11) (e : cut f i j = 1) :
    f j = 1 ∧ j ≠ i := by
  unfold cut at e
  cases h : Nat.beq j i with
  | true =>
    rw [h,ind_true] at e
    rcases a.ok _ hj with u|⟨u,_⟩ <;> rw [u] at e <;> exact absurd e (by decide)
  | false =>
    rw [h,ind_false,show f j - 0 = f j by ring] at e
    exact ⟨e,nbeq_ne h⟩

theorem eraseSum (hi : i < 11) (_e : f i = 1) : S 11 f = 1 + S 11 (cut f i) := by
  have h : S 11 (fun j => ind (Nat.beq j i)*1) = 1 := S_beq hi (fun _ => 1)
  unfold cut; rw [S_sub]; rw [S_mul_right,rmul_one] at h; rw [h]; ring

theorem takeWt (hi : i < 11) (g : Nat → Int) : wt f g = g i + wt (cut f i) g := by
  unfold wt cut
  rw [S_congr (fun j _ => show (f j-ind (Nat.beq j i))*g j =
    f j*g j-ind (Nat.beq j i)*g j by ring),S_sub,S_beq hi g]; ring

theorem Pool.nn (a : Pool C f) (g : Nat → Int) (h : ∀ i, Col C i → f i = 1 → 0 ≤ g i) :
    0 ≤ wt f g := by
  apply S_nonneg; intro i hi
  rcases a.ok _ hi with z|⟨u,v⟩
  · rw [z,rzero_mul]; exact zle_refl _
  rw [u,zone_mul]; exact h _ v u

theorem Pool.sumN (a : Pool C f) : 0 ≤ wt f (debt C) := a.nn _ (fun _ h _ => a.top.nonneg h.1)

theorem Pool.some (a : Pool C f) (h : 0 < S 11 f) : ∃ i, Col C i ∧ f i = 1 := by
  obtain ⟨i,hi,v⟩ := some_lt (f:=fun _ => 0) (g:=f) (n:=11) (by rw [S_const]; exact h)
  rcases a.ok _ hi with z|⟨u,c⟩
  · rw [z] at v; exact absurd v (by decide)
  exact ⟨_,c,u⟩

theorem Pool.find (a : Pool C f) (h : t*S 11 f < wt f (debt C)) :
    ∃ i, Col C i ∧ f i = 1 ∧ t < debt C i := by
  have z : S 11 (fun i => f i*t) < wt f (debt C) := by rw [S_mul_right,zmul_comm]; exact h
  obtain ⟨i,hi,v⟩ := some_lt z
  rcases a.ok _ hi with u|⟨u,c⟩
  · rw [u,rzero_mul,rzero_mul] at v; exact absurd v (by decide)
  rw [u,zone_mul,zone_mul] at v
  exact ⟨_,c,u,v⟩
end
end EdgeProfiles
#print axioms EdgeProfiles.Col.one
#print axioms EdgeProfiles.Arc.flip
#print axioms EdgeProfiles.Arc.ne
#print axioms EdgeProfiles.edge01
#print axioms EdgeProfiles.arcDegree
#print axioms EdgeProfiles.twoArcs
#print axioms EdgeProfiles.lone
#print axioms EdgeProfiles.both
#print axioms EdgeProfiles.full
#print axioms EdgeProfiles.Pool.col
#print axioms EdgeProfiles.Pool.drop
#print axioms EdgeProfiles.keep
#print axioms EdgeProfiles.Pool.back
#print axioms EdgeProfiles.eraseSum
#print axioms EdgeProfiles.takeWt
#print axioms EdgeProfiles.Pool.nn
#print axioms EdgeProfiles.Pool.sumN
#print axioms EdgeProfiles.Pool.some
#print axioms EdgeProfiles.Pool.find

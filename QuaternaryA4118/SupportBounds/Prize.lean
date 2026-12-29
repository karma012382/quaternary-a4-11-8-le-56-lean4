import QuaternaryA4118.SupportBounds.Energy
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

abbrev TestV := V → Bool
def EvenV (g : TestV) := ∀ u, g (invV u) = g u
def win (g : TestV) (v : V) := ind (g v)*nz centerV v
def Prize (g : TestV) (T : List V) (A C : Code) : Prop :=
  Sub A C ∧ Smooth A ∧ mass A = lsum T (win g) ∧
    ∀ f : W → Int, (∀ x y, radical x y ∈ T → ag x y = 1 → g (radical x y) = true →
      0 ≤ f x+f y) → 0 ≤ lsum A f

variable {g : TestV}
theorem wonPair (e : EvenV g) (p : Far 8 x y) (q : irr x y = 1) :
    (win g (radical x y) + win g (invV (radical x y)) = 0) ∨
    (win g (radical x y) + win g (invV (radical x y)) = 2 ∧
     ag x y = 1 ∧ g (radical x y) = true) := by
  unfold win; rw [e]
  rcases values p q with t|t
  · have n : ¬ Orth (radical x y) centerV := by
      unfold Orth radical; rw [symmetric,centerDot,t]; exact notTriGap 7 22 (by decide) (by decide)
    rw [nzN n,nzN (fun h => n ((sameInv _ _).mp h))]
    cases a : g (radical x y) with
    | false => exact .inl rfl
    | true => exact .inr ⟨rfl,t,rfl⟩
  rw [nzO (centerZero t),nzO (orth_side (.inr rfl) (centerZero t))]
  exact .inl (by ring)

theorem apart (hc : Valid C) (hx : x ∈ C) (sub : Sub B C) (u : Sub A B)
    (w : ∀ f : W → Int, (∀ z, 0 ≤ f z) → f x+lsum B f ≤ lsum C f) :
    Away x A := by
  intro y hy
  apply far_pair hc _ hx _ (sub _ (u _ hy))
  intro h
  have l := singleNN (u y hy) (f:=fun a => ind (Nat.beq (AqIV.hd x a) 0)) (fun _ _ => ind_nonneg _)
  have j := w (diag x) (fun _ => ind_nonneg _)
  unfold diag at j
  rw [lsum_diag_one hc hx,hd_self,nbeq_refl,ind_true] at j
  rw [← h,hd_self,nbeq_refl,ind_true] at l
  exact absurd (show (2:Int) ≤ 1 by zlin zadd_le_add l j) (by decide)

theorem prizeMove (r : Prize g T A B) (s : Sub B C) (h : ∀ v, v ∈ T → v ∈ X)
    (q : lsum X (win g) = lsum T (win g)) : Prize g X A C :=
  ⟨fun _ e => s _ (r.1 _ e),r.2.1,r.2.2.1.trans q.symm,fun f v =>
    r.2.2.2 f (fun _ _ t => v _ _ (h _ t))⟩

def Pays (g : TestV) (X : List V) (x y : W) : Prop :=
  radical x y ∈ X ∧ ag x y = 1 ∧ g (radical x y) = true
theorem prizeTwo (r : Prize g T A B) (s : Sub B C) (h : ∀ v, v ∈ T → v ∈ X)
    (q : lsum X (win g) = 2+lsum T (win g)) (hx : x ∈ C) (hy : y ∈ C)
    (u : Away x A) (v : Away y A) (e : Pays g X x y) : Prize g X (x::y::A) C := by
  refine ⟨?_,smoothTwo r.2.1 u v e.2.1,?_,?_⟩
  · intro z hz; cases hz with
    | head => exact hx
    | tail _ j => cases j with
      | head => exact hy
      | tail _ k => exact s _ (r.1 _ k)
  · change mass A+1+1 = _; rw [q,r.2.2.1]; ring
  intro f p; rw [lsum_cons,lsum_cons]
  zlin zadd_le_add (p _ _ e.1 e.2.1 e.2.2)
    (r.2.2.2 f (fun _ _ t => p _ _ (h _ t)))

theorem prizeFour (r : Prize g T A B) (s : Sub B C) (h : ∀ v, v ∈ T → v ∈ X)
    (q : lsum X (win g) = 4+lsum T (win g)) (hx : x ∈ C) (hy : y ∈ C) (ha : a ∈ C)
    (u : Away x A) (v : Away y A) (w : Away a A) (e : Pays g X x y) (l : Pays g X y a)
    (m : ag a x ≤ 2) : Prize g X (x::y::y::a::A) C := by
  refine ⟨?_,smoothFour r.2.1 u v w e.2.1 l.2.1 m,?_,?_⟩
  · intro z hz; cases hz with
    | head => exact hx
    | tail _ j => cases j with
      | head => exact hy
      | tail _ k => cases k with
        | head => exact hy
        | tail _ n => cases n with
          | head => exact ha
          | tail _ d => exact s _ (r.1 _ d)
  · change mass A+1+1+1+1 = _; rw [q,r.2.2.1]; ring
  intro f p; simp only [lsum_cons]
  zlin zadd_le_add (zadd_le_add (p _ _ e.1 e.2.1 e.2.2) (p _ _ l.1 l.2.1 l.2.2))
    (r.2.2.2 f (fun _ _ t => p _ _ (h _ t)))

end
end SupportBounds
#print axioms SupportBounds.wonPair
#print axioms SupportBounds.apart
#print axioms SupportBounds.prizeMove
#print axioms SupportBounds.prizeTwo
#print axioms SupportBounds.prizeFour

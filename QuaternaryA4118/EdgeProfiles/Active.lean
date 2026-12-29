import QuaternaryA4118.EdgeProfiles.High
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace EdgeProfiles
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}

def divisible (z : Int) := decide (z = 3*((z.natAbs/3 : Nat):Int) ∨ z = -(3*((z.natAbs/3 : Nat):Int)))

theorem natDiv (n : Nat) (e : Tri (n:Int)) : (n:Int) = 3*((n/3 : Nat):Int) := by
  obtain ⟨r,l,v⟩ := div_spec n 3 (by decide)
  have k := congrArg Int.ofNat v
  change (n:Int) = ((3*(n/3)+r : Nat):Int) at k
  rw [Int.natCast_add,Int.natCast_mul] at k
  have g := tsub e (show Tri (3*((n/3 : Nat):Int)) from ⟨_,rfl⟩)
  have f : (n:Int)-3*((n/3 : Nat):Int) = (r:Int) := by
    change (n:Int) = 3*((n/3 : Nat):Int)+(r:Int) at k; lin_eq k
  rw [f] at g
  rcases zle_or_lt (r:Int) 0 with q|q
  · rw [zle_antisymm q (znn_ofNat r)] at f; lin_eq f
  exact absurd g (notTriGap 0 _ q (zcast_le (show r+1 ≤ 3 from l)))

theorem divYes (h : Tri z) : divisible z = true := by
  apply decide_eq_true
  cases z with
  | ofNat n => exact .inl (natDiv n h)
  | negSucc n =>
    change Tri (-((n+1:Nat):Int)) at h
    have t := tmul (-1) h; rw [show (-1:Int)*(-((n+1:Nat):Int)) = ((n+1:Nat):Int) by ring] at t
    exact .inr (congrArg Neg.neg (natDiv (n+1) t))

theorem divOf (h : divisible z = true) : Tri z := by
  rcases of_decide_eq_true h with a|a
  · exact ⟨_,a⟩
  exact ⟨-((z.natAbs/3 : Nat):Int),by lin_eq a⟩

def nz (p v : V) := 1-ind (divisible (prodV v p))
theorem nzO {p v : V} (a : Orth v p) : nz p v = 0 := by unfold nz; rw [divYes a]; rfl
theorem nzN {p v : V} (a : ¬ Orth v p) : nz p v = 1 := by
  unfold nz; cases e : divisible (prodV v p) with
  | false => rfl
  | true => exact absurd (divOf e) a
theorem nzBounds (p v : V) : 0 ≤ nz p v ∧ nz p v ≤ 1 := by
  unfold nz; cases divisible (prodV v p) <;> decide

abbrev Mask := Nat → Nat → Bool
def active (T : List V) (i b : Nat) := decide (0 < lsum T (nz (probe i b)))
def hitsAll (T : List V) (f : Mask) :=
  ∀ v, v ∈ T → ∀ i b, i < 11 → b < 4 → f i b = false → Orth v (probe i b)
def units (f : Mask) := S 11 (fun i => S 4 (fun b => ind (f i b)))
def wage (f : Mask) (x : W) := S 11 (fun i => ind (f i (coord i x)))
def effort (v : V) := S 11 (fun i => S 4 (fun b => nz (probe i b) v))

theorem allActive (T : List V) : hitsAll T (active T) := by
  intro v hv i b _ _ z
  rcases orthoOr v (probe i b) with y|y
  · exact y
  have n := singleNN hv (f:=nz (probe i b)) (fun w _ => (nzBounds _ w).1)
  rw [nzN y] at n
  exact absurd (decide_eq_true (zlt_of_add_one_le n)) (by unfold active at z; rw [z]; decide)

theorem boundUnits (f : Mask) : 0 ≤ units f ∧ units f ≤ 44 := by
  refine ⟨S_nonneg (fun _ _ => S_nonneg (fun _ _ => ind_nonneg _)),?_⟩
  have h := S_le (n:=11) (fun i _ => S_le (n:=4) (fun b _ => ind_le_one (f i b)))
  exact h

theorem boundWage (hn : No16 C) (f : Mask) : lsum C (wage f) ≤ 15*units f := by
  unfold wage units; rw [lsum_S,← S_mul]; apply S_le; intro i hi
  rw [← sumCell C i (fun a _ => ind (f i a)),← S_mul]
  apply S_le; intro b hb; rw [lsum_const]
  exact zmul_le_mul_right (ind_nonneg _) (hn i b hi hb)

theorem chargeProbe {T : List V} (p : V) : QuietPart T p (lsum T (nz p)) := by
  induction T with
  | nil =>
    intro s; exact ⟨[],s,(fun _ e => nomatch e),zle_refl _⟩
  | cons v T ih =>
    rw [lsum_cons]; apply ih.push
    rcases orthoOr v p with a|a
    · exact .inl ⟨nzO a,a⟩
    exact .inr (zle_of_eq (nzN a).symm)

theorem costProbe {T : List V} {U : List PV} (a : Basis T U) (s : T.Pairwise Sep)
    (k : (U.length:Int) ≤ 4) (i b : Nat) :
    ((T.length:Int)-27)*ind (active T i b) ≤ lsum T (nz (probe i b)) := by
  let p := probe i b
  unfold active
  cases e : decide (0 < lsum T (nz (probe i b))) with
  | false =>
    rw [ind_false,rmul_zero]; exact lsum_nonneg (fun _ _ => (nzBounds _ _).1)
  | true =>
    rw [ind_true,rmul_one]
    obtain ⟨X,l,y,b⟩ := chargeProbe (T:=T) p s
    rcases zle_or_lt (X.length:Int) 27 with u|u
    · unfold p at b; zlin zadd_le_add b u
    have z := a.spanFrom (n:=3) k l (fun _ h => (y _ h).1) (fun _ h => (y _ h).2) u
    have h := of_decide_eq_true e
    change 0 < lsum T (nz p) at h
    rw [lsum_congr (g:=fun _ => 0) (fun _ he => nzO (z _ he)),lsum_zero] at h
    exact absurd h (by decide)

theorem sumProbe {T : List V} {U : List PV} (a : Basis T U) (s : T.Pairwise Sep)
    (k : (U.length:Int) ≤ 4) :
    ((T.length:Int)-27)*units (active T) ≤ lsum T effort := by
  unfold effort units; rw [lsum_S,← S_mul]; apply S_le; intro i _
  rw [lsum_S,← S_mul]; exact S_le (fun b _ => costProbe a s k i b)
end
end EdgeProfiles
#print axioms EdgeProfiles.natDiv
#print axioms EdgeProfiles.divYes
#print axioms EdgeProfiles.divOf
#print axioms EdgeProfiles.nzO
#print axioms EdgeProfiles.nzN
#print axioms EdgeProfiles.nzBounds
#print axioms EdgeProfiles.allActive
#print axioms EdgeProfiles.boundUnits
#print axioms EdgeProfiles.boundWage
#print axioms EdgeProfiles.chargeProbe
#print axioms EdgeProfiles.costProbe
#print axioms EdgeProfiles.sumProbe

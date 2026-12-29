import QuaternaryA4118.SupportBounds.Mixed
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

def dark (v : V) := 1 - nz centerV v
def Dark (f : Mask) (A C : Code) (n t : Int) : Prop :=
  Sub A C ∧ 9*mass A ≤ lsum A (wage f) ∧ n-3*t ≤ mass A ∧ en A+n ≤ 8*mass A

variable {f : Mask}
theorem darkTwo (r : Dark f A B n t) (s : Sub B C) (u : Away x A) (v : Away y A)
    (hx : x ∈ C) (hy : y ∈ C) (k : ag x y ≤ 2) (l : litWord f x = true)
    (b : litWord f y = true) (j : t ≤ m) : Dark f (x::y::A) C (2+n) m := by
  have l' : 9 ≤ wage f x := of_decide_eq_true l
  have b' : 9 ≤ wage f y := of_decide_eq_true b
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz; cases hz with
    | head => exact hx
    | tail _ i => cases i with
      | head => exact hy
      | tail _ a => exact s _ (r.1 _ a)
  · rw [lsum_cons,lsum_cons]; change 9*(mass A+1+1) ≤ _
    zlin zadd_le_add r.2.1 (zadd_le_add l' b')
  · change _ ≤ mass A+1+1
    zlin zadd_le_add r.2.2.1 (zmul_le_mul_left (by decide : (0:Int) ≤ 3) j)
  rw [enAdd,enAdd,lsum_cons]
  change _ ≤ 8*(mass A+1+1)
  zlin zadd_le_add r.2.2.2 (zmul_le_mul_left (by decide : (0:Int) ≤ 2)
    (zadd_le_add k (zadd_le_add (awayCost u) (awayCost v))))

theorem darkThree (r : Dark f A B n t) (s : Sub B C) (u : Away x A) (v : Away y A)
    (w : Away a A) (hx : x ∈ C) (hy : y ∈ C) (ha : a ∈ C)
    (k : ag x y ≤ 2) (h : ag y a ≤ 2) (j : ag a x ≤ 2) (l : litWord f x = true)
    (b : litWord f y = true) (c : litWord f a = true)
    (d : m ≤ 6) : Dark f (x::y::a::A) C (m+n) (1+t) := by
  have l' : 9 ≤ wage f x := of_decide_eq_true l
  have b' : 9 ≤ wage f y := of_decide_eq_true b
  have c' : 9 ≤ wage f a := of_decide_eq_true c
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz; cases hz with
    | head => exact hx
    | tail _ i => cases i with
      | head => exact hy
      | tail _ i => cases i with
        | head => exact ha
        | tail _ q => exact s _ (r.1 _ q)
  · simp only [lsum_cons]; change 9*(mass A+1+1+1) ≤ _
    zlin zadd_le_add r.2.1 (zadd_le_add l' (zadd_le_add b' c'))
  · change _ ≤ mass A+1+1+1; zlin zadd_le_add r.2.2.1 d
  rw [enAdd,enAdd,enAdd]
  simp only [lsum_cons,show ag x a = ag a x from congrArg Int.ofNat (ag_comm _ _)]
  change _ ≤ 8*(mass A+1+1+1)
  zlin zadd_le_add (zadd_le_add r.2.2.2 d) (zmul_le_mul_left (by decide : (0:Int) ≤ 2)
    (zadd_le_add (zadd_le_add k (zadd_le_add h j))
      (zadd_le_add (awayCost u) (zadd_le_add (awayCost v) (awayCost w)))))

def DarkMask (T : List V) (f : Mask) := ∀ v, v ∈ T → Orth v centerV →
    ∀ i b, i < 11 → b < 4 → f i b = false → Orth v (probe i b)

theorem darkEdge (a : Far 8 x y) (h : irr x y = 1) (s : DarkMask T f) (r : radical x y ∈ T) :
    dark (radical x y)+dark (invV (radical x y)) = 0 ∨
    (dark (radical x y)+dark (invV (radical x y)) = 2 ∧ litWord f x = true ∧ litWord f y = true) := by
  unfold dark
  rcases orthoOr (radical x y) centerV with q|q
  · rw [nzO q,nzO (orth_side (.inr rfl) q)]
    right; refine ⟨rfl,endpoints (T:=[radical x y]) ?_ a h (.head _)⟩
    intro v hv; cases hv with
    | head => exact s _ r q
    | tail _ b => nomatch b
  rw [nzN q,nzN (fun u => q ((sameInv _ _).mp u))]; exact .inl rfl

theorem darkLen (x y : W) (T : List V) : lsum (GramSpace.both x y T) dark =
    (dark (radical x y) + dark (invV (radical x y))) + lsum T dark := by
  rw [GramSpace.both,lsum_cons,lsum_cons]; ring

end
end SupportBounds
#print axioms SupportBounds.darkTwo
#print axioms SupportBounds.darkThree
#print axioms SupportBounds.darkEdge
#print axioms SupportBounds.darkLen

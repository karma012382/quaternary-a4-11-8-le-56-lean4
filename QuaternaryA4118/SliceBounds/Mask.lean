import QuaternaryA4118.SliceBounds.Nine
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace SliceBounds
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}


variable {T : List V} {B : Code} {e : Int} {f : Mask} {y : W}

def litWord (f : Mask) (x : W) := decide (9 ≤ wage f x)
def focus (C : Code) (f : Mask) := lfilter (litWord f) C

theorem endpoints (s : hitsAll T f) (a : Far 8 x y) (h : irr x y = 1) (r : radical x y ∈ T) :
    litWord f x = true ∧ litWord f y = true := by
  have l := S_le (n:=11) (fun _ hi => (seen a h s r hi).1)
  have u := S_le (n:=11) (fun _ hi => (seen a h s r hi).2)
  rw [S_sub,S_const,S_mul,show S 11 (fun i => posEq i x y) = ag x y from agS x y] at l u
  change 11-(ag x y-1)*ag x y ≤ wage f x at l
  change 11-(ag x y-1)*ag x y ≤ wage f y at u
  have q : 9 ≤ 11-(ag x y-1)*ag x y := by rcases values a h with w|w <;> rw [w] <;> decide
  exact ⟨decide_eq_true (zle_trans q l),decide_eq_true (zle_trans q u)⟩

theorem focusLimit (hc : Valid C) (s : hitsAll T f) (o : Selection C T)
    (w : Forest C p t m e r) (sm : Small C) :
    (T.length:Int)-1 ≤ mass (focus C f)+3*t+e := by
  let A := focus C f
  have va : Valid A := isCode_lfilter _ hc
  have v : PayNine A C (fun _ => 9) T := by
    intro x y hx hy a h r
    obtain ⟨l,b⟩ := endpoints s a h r
    have u : x ∈ A := mem_lfilter_of _ _ _ hx l
    have t : y ∈ A := mem_lfilter_of _ _ _ hy b
    rw [tokenAt va u,tokenAt va t]; decide
  have k := nine hc (fun _ t => (mem_lfilter _ _ _ t).1) (fun _ t => t) o (fun _ _ => by decide) v
  unfold transfer at k; rw [lsum_mul] at k
  have b := zle_of_mul_le_mul_left (by decide : (0:Int)<9) k
  unfold A at b
  rw [filterSum] at b
  have g : ∀ x, x ∈ C →
      2*(ind (litWord f x)*deg C x)+single C x ≤ 2*ind (litWord f x)+deg C x := by
    intro x hx
    have h := sm _ hx
    have y := dn C x
    rcases zle_or_lt (deg C x) 0 with q|q
    · unfold single; rw [zle_antisymm q y]; cases litWord f x <;> decide
    rcases zle_or_lt (deg C x) 1 with l|l
    · unfold single; rw [zle_antisymm l (zadd_one_le_of_lt q)]; cases litWord f x <;> decide
    unfold single; rw [zle_antisymm h (zadd_one_le_of_lt l)]; cases litWord f x <;> decide
  have u := lsum_le g
  rw [lsum_add,lsum_add,lsum_mul,lsum_mul,← lfilter_length,show lsum C (deg C) = _ from w.totals.edgeEq] at u
  unfold focus mass
  apply zle_of_mul_le_mul_left (by decide : (0:Int) < 2)
  zlin zle_trans (zadd_le_add (zmul_le_mul_left (by decide) b) (singles w)) u

theorem focusWage (C : Code) (f : Mask) : 9*mass (focus C f) ≤ lsum (focus C f) (wage f) := by
  have k := lsum_le (L:=focus C f) (g:=wage f) (f:=fun _ => 9)
    (fun _ hx => of_decide_eq_true (show litWord f _ = true from (mem_lfilter _ C _ hx).2))
  rw [lsum_const] at k
  unfold mass; zlin k

theorem focusSize (hc : Valid C) (hn : No16 C) (pe : Peel 3 C B d q) (f : Mask) :
    9*mass (focus B f) ≤ 15*units f := by
  have l : lsum (focus B f) (wage f) ≤ lsum B (wage f) := by
    unfold focus; rw [filterSum]
    exact lsum_le (fun x _ => by zlin zmul_le_mul_right (wageNN f x) (ind_le_one (litWord f x)))
  exact zle_trans (focusWage B f) (zle_trans l (zle_trans (peelW pe hc f) (boundWage hn f)))
end
end SliceBounds
#print axioms SliceBounds.endpoints
#print axioms SliceBounds.focusLimit
#print axioms SliceBounds.focusWage
#print axioms SliceBounds.focusSize

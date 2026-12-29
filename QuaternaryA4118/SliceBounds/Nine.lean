import QuaternaryA4118.SliceBounds.Singles
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace SliceBounds
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}


variable {T X : List V} {B : Code}
def PayNine (A C : Code) (f : W → Int) (T : List V) :=
  ∀ x y, x ∈ C → y ∈ C → Far 8 x y → irr x y = 1 → radical x y ∈ T →
    18 ≤ token A f x + token A f y

theorem narrowNine {f : W → Int} (h : PayNine A C f T)
    (s : Sub B C) (l : ∀ v, v ∈ X → v ∈ T) : PayNine A B f X :=
  fun x y hx hy a e t => h x y (s _ hx) (s _ hy) a e (l _ t)

theorem nine {E : Code} (orig : Valid E) (base : Sub A E) (target : Sub C E) {f : W → Int} (s : Selection C T) (nn : ∀ z, z ∈ A → 0 ≤ f z)
    (h : PayNine A C f T) : 9*((T.length:Int)-1) ≤ transfer A C f := by
  induction s with
  | nil =>
    change 0 ≤ _
    exact lsum_nonneg (fun _ p => zmul_nonneg (nn _ p) (dn _ _))
  | skip sub a _ ih =>
    exact zle_trans (ih (fun _ a => target _ (sub _ a)) (narrowNine h sub (fun _ t => t))) (lsum_le (fun v p => zmul_le_mul_left (nn _ p) (a v)))
  | @pair C B T x y g e hx hy sub eq _ ih =>
    have b := ih (fun _ a => target _ (sub _ a)) (narrowNine h sub (fun _ t => .tail _ (.tail _ t)))
    have k := h _ _ hx hy g e (.head _)
    have m : transfer A C f = stream A f x + (stream A f y + transfer A B f) := by
      unfold transfer stream deg; rw [← lsum_add,← lsum_add]
      apply lsum_congr'; intro v; rw [eq]; ring
    rw [m]; change 9*((T.length:Int)+1+1-1) ≤ _
    zlin zadd_le_add b (zadd_le_add k (zadd_le_add (pairPay nn orig base (target _ hx) (target _ hy) e)
      (pairPay nn orig base (target _ hy) (target _ hx) ((iSym y x).trans e))))
  | @tri C B T x y w g l r e i j hx hy hw sub eq _ ih =>
    have b := ih (fun _ a => target _ (sub _ a)) (narrowNine h sub (fun _ t => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ t)))))))
    have k := h _ _ hx hy g e (.head _)
    have p := h _ _ hy hw l i (.tail _ (.tail _ (.head _)))
    have q := h _ _ hw hx r j (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    have m : transfer A C f = stream A f x + (stream A f y + (stream A f w + transfer A B f)) := by
      unfold transfer stream deg; rw [← lsum_add,← lsum_add,← lsum_add]
      apply lsum_congr'; intro v; rw [eq]; ring
    rw [m]; change 9*((T.length:Int)+1+1+1+1+1+1-1) ≤ _
    have ax := triPay nn orig base (target _ hy) (target _ hw) l ((iSym y x).trans e) j
    have ay := triPay nn orig base (target _ hw) (target _ hx) r ((iSym w y).trans i) e
    have aw := triPay nn orig base (target _ hx) (target _ hy) g ((iSym x w).trans j) i
    have u0 := zle_trans (zadd_le_add k (zadd_le_add p q)) (show _ ≤ stream A f x + (stream A f y + stream A f w) by zlin zadd_le_add ax (zadd_le_add ay aw))
    zlin zadd_le_add u0 b
end
end SliceBounds
#print axioms SliceBounds.narrowNine
#print axioms SliceBounds.nine

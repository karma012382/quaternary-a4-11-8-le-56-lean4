import QuaternaryA4118.SliceBounds.ThreeLetters
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace SliceBounds
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}


variable {T X : List V} {P : V} {a : Nat → Nat} {y : W}

def stream (A : Code) (f : W → Int) (x : W) := lsum A (fun z => f z*irr z x)
def transfer (A C : Code) (f : W → Int) := lsum A (fun z => f z*deg C z)
def token (A : Code) (f : W → Int) (x : W) := lsum A (fun z => f z*diag z x)
def Tariff (A C : Code) (f : W → Int) (u : V → Int) (T : List V) :=
  ∀ x y, x ∈ C → y ∈ C → Far 8 x y → irr x y = 1 → radical x y ∈ T →
    u (radical x y)+u (invV (radical x y)) ≤ token A f x + token A f y

theorem narrowing {B : Code} {f : W → Int} {u : V → Int} (h : Tariff A C f u T)
    (s : Sub B C) (l : ∀ v, v ∈ X → v ∈ T) : Tariff A B f u X :=
  fun x y hx hy a e t => h x y (s _ hx) (s _ hy) a e (l _ t)

theorem pairPay {f : W → Int} (nn : ∀ z, z ∈ A → 0 ≤ f z)
    (hc : Valid C) (sub : Sub A C) (hx : x ∈ C) (_hy : y ∈ C) (e : irr x y = 1) :
    token A f x ≤ stream A f y := by
  apply lsum_le
  intro v hv; apply zmul_le_mul_left (nn _ hv)
  rcases splitDrop hc hx (sub _ hv) with rfl|a
  · rw [e]; exact ind_le_one _
  have b := farRev (farDrop hc hx a)
  unfold diag; rw [nbeq_false (Nat.ne_of_gt b.2),ind_false]; exact iNN _ _

theorem triPay {f : W → Int} {w : W} (nn : ∀ z, z ∈ A → 0 ≤ f z)
    (hc : Valid C) (sub : Sub A C) (hx : x ∈ C) (hy : y ∈ C) (g : Far 8 x y)
    (e : irr x w = 1) (l : irr y w = 1) :
    token A f x + token A f y ≤ stream A f w := by
  unfold token; rw [← lsum_add]; apply lsum_le
  intro v hv; rw [← rmul_add]; apply zmul_le_mul_left (nn _ hv)
  rcases splitDrop hc hx (sub _ hv) with rfl|a
  · unfold diag; rw [e,nbeq_false (Nat.ne_of_gt g.2),ind_false]; zlin ind_le_one (Nat.beq (AqIV.hd v v) 0)
  have b := farRev (farDrop hc hx a)
  unfold diag; rw [nbeq_false (Nat.ne_of_gt b.2),ind_false,zzero_add]
  rcases splitDrop hc hy (sub _ hv) with rfl|u
  · rw [l]; exact ind_le_one _
  rw [nbeq_false (Nat.ne_of_gt (farRev (farDrop hc hy u)).2),ind_false]; exact iNN _ _

theorem flow {E : Code} (orig : Valid E) (base : Sub A E) (target : Sub C E) {f : W → Int} {u : V → Int} (s : Selection C T) (nn : ∀ z, z ∈ A → 0 ≤ f z)
    (h : Tariff A C f u T) (z : u nullV = 0) : lsum T u ≤ transfer A C f := by
  induction s with
  | nil =>
    rw [lsum_cons,lsum_nil,z,transfer,zzero_add]
    exact lsum_nonneg (fun _ p => zmul_nonneg (nn _ p) (dn _ _))
  | skip sub a _ ih =>
    exact zle_trans (ih (fun _ a => target _ (sub _ a)) (narrowing h sub (fun _ t => t))) (lsum_le (fun v p => zmul_le_mul_left (nn _ p) (a v)))
  | @pair C B T x y g e hx hy sub eq _ ih =>
    have b := ih (fun _ a => target _ (sub _ a)) (narrowing h sub (fun _ t => .tail _ (.tail _ t)))
    have k := h _ _ hx hy g e (.head _)
    have m : transfer A C f = stream A f x + (stream A f y + transfer A B f) := by
      unfold transfer stream deg; rw [← lsum_add,← lsum_add]
      apply lsum_congr'; intro v; rw [eq]; ring
    rw [m,GramSpace.both,lsum_cons,lsum_cons]
    zlin zadd_le_add b (zadd_le_add k (zadd_le_add (pairPay nn orig base (target _ hx) (target _ hy) e)
      (pairPay nn orig base (target _ hy) (target _ hx) ((iSym y x).trans e))))
  | @tri C B T x y w g l r e i j hx hy hw sub eq _ ih =>
    have b := ih (fun _ a => target _ (sub _ a)) (narrowing h sub (fun _ t => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ t)))))))
    have k := h _ _ hx hy g e (.head _)
    have p := h _ _ hy hw l i (.tail _ (.tail _ (.head _)))
    have q := h _ _ hw hx r j (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    have m : transfer A C f = stream A f x + (stream A f y + (stream A f w + transfer A B f)) := by
      unfold transfer stream deg; rw [← lsum_add,← lsum_add,← lsum_add]
      apply lsum_congr'; intro v; rw [eq]; ring
    rw [m,GramSpace.both,GramSpace.both,GramSpace.both,lsum_cons,lsum_cons,lsum_cons,lsum_cons,lsum_cons,lsum_cons]
    have ax := triPay nn orig base (target _ hy) (target _ hw) l ((iSym y x).trans e) j
    have ay := triPay nn orig base (target _ hw) (target _ hx) r ((iSym w y).trans i) e
    have aw := triPay nn orig base (target _ hx) (target _ hy) g ((iSym x w).trans j) i
    have u0 := zle_trans (zadd_le_add k (zadd_le_add p q)) (show _ ≤ stream A f x + (stream A f y + stream A f w) by zlin zadd_le_add ax (zadd_le_add ay aw))
    zlin zadd_le_add u0 b

end
end SliceBounds
#print axioms SliceBounds.narrowing
#print axioms SliceBounds.pairPay
#print axioms SliceBounds.triPay
#print axioms SliceBounds.flow

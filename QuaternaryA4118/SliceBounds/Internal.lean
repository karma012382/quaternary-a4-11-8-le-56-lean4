import QuaternaryA4118.SliceBounds.Mask
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace SliceBounds
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}


variable {B E : Code} {T : List V} {f : Mask} {y z : W}

theorem oneLoss (a : Far 8 x y) (e : irr x y = 1) : 1 ≤ loss x y := by
  unfold loss diag
  rw [nbeq_false (Nat.ne_of_gt a.2),ind_false]
  rcases values a e with u|u <;> rw [u] <;> decide


theorem focusLoss (hc : Valid C) (s : hitsAll T f) (o : Selection C T) (sm : Small C) :
    (T.length:Int)-1 ≤ 2*localLoss (focus C f) := by
  let A := focus C f
  have va : Valid A := isCode_lfilter _ hc
  have v : PayNine A C (fun x => 9*LargeCells.row A x) T := by
    intro x y hx hy a h r
    obtain ⟨l,b⟩ := endpoints s a h r
    have u : x ∈ A := mem_lfilter_of _ _ _ hx l
    have t : y ∈ A := mem_lfilter_of _ _ _ hy b
    have p : 1 ≤ LargeCells.row A x := zle_trans (oneLoss a h) (singleNN t (fun _ h => (pair_facts va u h).1))
    have q : 1 ≤ LargeCells.row A y := zle_trans (oneLoss (farRev a) ((iSym y x).trans h))
      (singleNN u (fun _ h => (pair_facts va t h).1))
    rw [tokenAt va u,tokenAt va t]
    zlin zmul_le_mul_left (by decide : (0:Int) ≤ 9) (zadd_le_add p q)
  have sub : Sub A C := fun _ h => (mem_lfilter _ _ _ h).1
  have nn : ∀ x, x ∈ A → 0 ≤ 9*LargeCells.row A x := fun _ h => zmul_nonneg (by decide) (rowNN va h)
  have k := nine hc sub (fun _ t => t) o nn v
  have g := lsum_le (L:=A) (fun x h => zmul_le_mul_left (nn _ h) (sm _ (sub _ h)))
  rw [lsum_mul_right,lsum_mul] at g
  apply zle_of_mul_le_mul_left (by decide : (0:Int)<9)
  change _ ≤ 9*(2*lsum A (LargeCells.row A))
  zlin zle_trans k g
end
end SliceBounds
#print axioms SliceBounds.oneLoss
#print axioms SliceBounds.focusLoss

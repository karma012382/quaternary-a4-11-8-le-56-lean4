import QuaternaryA4118.RankCuts.Long
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 200000
namespace RankCuts
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles SliceBounds SupportBounds
noncomputable section
variable {C A B : Code} {i b : Nat} {o x y : W} {m p n d t w q r z : Int}
variable {T X Y R : List V} {D U : List PV} {P v : V} {f : Mask} {g : TestV}
variable {e j b : Int}

variable {a : W → Int} {z' : W}

def cut (a : W → Int) (x y : W) := (1-a x)*(a y*irr x y)
def withinFee (a : W → Int) (x y : W) := irr x y - cut a x y - cut a y x

theorem feeNN (h : ∀ x, a x = 0 ∨ a x = 1) (x y : W) : 0 ≤ withinFee a x y := by
  unfold withinFee cut
  rw [iSym y x]
  rcases h x with u|u <;> rcases h y with v|v <;> rw [u,v] <;>
    first | exact zle_of_eq (by ring) | zlin iNN x y

theorem sameFee (h : ∀ x, a x = 0 ∨ a x = 1) (e : irr x y = 1)
    (r : a x = a y) : withinFee a x y = 1 := by
  unfold withinFee cut
  rw [iSym y x,e,r]
  rcases h y with v|v <;> rw [v] <;> rfl

theorem twoFee (hc : Valid C) (h : ∀ x, a x = 0 ∨ a x = 1) (hy : y ∈ C)
    (hz : z' ∈ C) (f : Far 8 y z') (u : withinFee a x y = 1) (r : withinFee a x z' = 1) :
    2 ≤ lsum C (withinFee a x) := by
  rcases splitDrop hc hy hz with p|p
  · rw [p] at f
    exact absurd f.2 (by rw [hd_self]; decide)
  rw [sumDrop hc hy,u]
  have w := singleNN p (f:=withinFee a x) (fun _ _ => feeNN h _ _)
  rw [r] at w; zlin w

theorem insideBill (hc : Valid C) (h : ∀ x, a x = 0 ∨ a x = 1)
    (sub : Sub B C) (vb : Valid B) (r : Realized B T t)
    (o : ∀ x y, Far 8 x y → irr x y = 1 → radical x y ∈ T → a x = a y) :
    (T.length:Int) ≤ 1+lsum B (fun x => lsum C (withinFee a x)) := by
  induction r with
  | nil => exact zle_refl _
  | skip s u _ ih =>
    zlin zadd_le_add (ih (fun _ l => sub _ (s _ l)) u o)
      (monoSum vb u s (u:=fun x => lsum C (withinFee a x)) (fun _ => lsum_nonneg (fun _ _ => feeNN h _ _)))
  | @pair E A T _ x y f e hx hy s l u _ ih =>
    have k := ih (fun _ g => sub _ (s _ g)) u (fun _ _ r j v => o _ _ r j (.tail _ (.tail _ v)))
    have eq := o _ _ f e (.head _)
    have b := singleNN (sub _ hy) (f:=withinFee a x) (fun _ _ => feeNN h _ _)
    have c := singleNN (sub _ hx) (f:=withinFee a y) (fun _ _ => feeNN h _ _)
    rw [sameFee h e eq] at b
    rw [sameFee h ((iSym _ _).trans e) eq.symm] at c
    rw [l,GramSpace.both,List.length_cons,List.length_cons,Int.natCast_succ,Int.natCast_succ]
    zlin zadd_le_add k (zadd_le_add b c)
  | @tri E A T _ x y z f g k e i j hx hy hz s q u _ ih =>
    have l := ih (fun _ d => sub _ (s _ d)) u
      (fun _ _ r j v => o _ _ r j (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ v)))))))
    have b := o _ _ f e (.head _)
    have c := o _ _ g i (.tail _ (.tail _ (.head _)))
    have d := o _ _ k j (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    have x1 := twoFee hc h (sub _ hy) (sub _ hz) g (sameFee h e b) (sameFee h ((iSym _ _).trans j) d.symm)
    have x2 := twoFee hc h (sub _ hz) (sub _ hx) k (sameFee h i c) (sameFee h ((iSym _ _).trans e) b.symm)
    have x3 := twoFee hc h (sub _ hx) (sub _ hy) f (sameFee h j d) (sameFee h ((iSym _ _).trans i) c.symm)
    rw [q]
    simp only [GramSpace.both,List.length_cons,Int.natCast_succ]
    zlin zadd_le_add l (zadd_le_add x1 (zadd_le_add x2 x3))

theorem branchCross {g h : W → Int} (hc : Valid C) (d : Demand C a g h) (sub : Sub B C)
    (s : SupportBounds.Pool B T t)
    (o : ∀ x y, Far 8 x y → irr x y = 1 → radical x y ∈ T → a x = a y) :
    (T.length:Int)+2*21 ≤ 1+count C := by
  have b := insideBill hc d.bit sub s.valid s.real o
  have c := monoSum hc s.valid sub (u:=fun x => lsum C (withinFee a x))
    (fun _ => lsum_nonneg (fun _ _ => feeNN d.bit _ _))
  have e := lsum_le (L:=C) (fun x hx => show g x ≤ lsum C (cut a x) by
    unfold cut; rw [lsum_mul]; change g x ≤ (1-a x)*hits a C x
    rcases d.bit x with r|r
    · rw [r]; zlin (d.upper x hx r).2
    rw [(d.lower _ hx r).2.2,r]; exact zle_of_eq (by ring))
  rw [d.sum] at e
  have z := zle_trans b (zadd_le_add (zle_refl _) c)
  unfold withinFee at z
  rw [lsum_congr' (f:=fun x => lsum C (fun y => irr x y - cut a x y - cut a y x)) (g:=fun x => lsum C (irr x) - lsum C (cut a x) - lsum C (fun y => cut a y x)) (fun x => by rw [lsum_sub,lsum_sub]),lsum_sub,lsum_sub] at z
  rw [lsum_swap C C (fun x y => cut a y x)] at z
  unfold count
  zlin zadd_le_add z (zmul_le_mul_left (by decide : (0:Int) ≤ 2) e)
end
end RankCuts
#print axioms RankCuts.feeNN
#print axioms RankCuts.sameFee
#print axioms RankCuts.twoFee
#print axioms RankCuts.insideBill
#print axioms RankCuts.branchCross

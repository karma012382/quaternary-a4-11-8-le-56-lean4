import QuaternaryA4118.SliceBounds.Five
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace SliceBounds
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}


variable {B E : Code} {e : Int}
def single (C : Code) (x : W) := ind (decide (deg C x = 1))
theorem oneCount (h : deg C x = 1) : single C x = 1 := by unfold single; rw [h]; rfl

theorem singleBlock (w : Piece C B p t m e r) (ha : Valid C) :
    2*p + lsum B (single B) ≤ lsum C (single C) := by
  cases w with
  | @tail n v j w _ _ _ _ =>
    obtain ⟨u,_,d⟩ := tailBound (fun x => 1-single C x) w ha (fun x _ => by
      zlin (show 0 ≤ single C x from ind_nonneg _))
    have g : mass C = 1+(n:Int)+mass B := by
      cases w with
      | path w => exact (w.stats ha).2.1
      | @cycle x _ _ n hx _ _ _ w _ =>
        have q := (w.stats (isDrop ha _)).2.1
        unfold mass at q ⊢
        have k := sumDrop ha hx (fun _ => 1)
        rw [lsum_one,lsum_one] at k
        rw [Int.natCast_succ,k,q]; ring
    rw [lsum_sub,lsum_one,lsum_sub,lsum_one,show (C.length:Int) = _ from g,
      lsum_congr (f:=single C) (g:=single B) (L:=B) (fun _ hv => by unfold single; rw [d _ hv])] at u
    unfold mass at u
    zlin u
  | @tri x y z a _ =>
    have d : ∀ v, v ∈ B → deg C v = deg B v := by
      intro v hv
      unfold deg
      rw [a.sum,iSym v x,iSym v y,iSym v z,perpZero a.ox hv (a.fx _ hv),
        perpZero a.oy hv (a.fy _ hv),perpZero a.oz hv (a.fz _ hv)]
      ring
    rw [a.sum,lsum_congr (f:=single C) (g:=single B) (L:=B) (fun _ hv => by unfold single; rw [d _ hv])]
    have l : ∀ x, 0 ≤ single C x := fun _ => ind_nonneg _
    zlin zadd_le_add (l x) (zadd_le_add (l y) (l z))
  | @pair x w =>
    have s := (w.stats ha).2.2.2
    obtain ⟨y,hx,d,hy,e,w'⟩ := Walk.next (n:=0) w
    generalize u : (0:Nat) = n at w'
    cases w' with
    | step => cases u
    | stop _ m =>
      have v : deg C y = 1 := by rw [deg_drop ha hx,e,m]; rfl
      rw [sumDrop ha hx,sumDrop (isDrop ha _) hy,oneCount v,oneCount d,
        lsum_congr (f:=single C) (g:=single (Drop (Drop C x) y)) (L:=Drop (Drop C x) y) (fun _ hv => by unfold single; rw [s _ hv])]
      exact zle_of_eq (by ring)

theorem singles (w : Forest C p t m e r) : 2*p ≤ lsum C (single C) := by
  induction w with
  | nil => exact zle_refl _
  | cons ha a _ ih => zlin zadd_le_add ih (singleBlock a.shape ha)
end
end SliceBounds
#print axioms SliceBounds.oneCount
#print axioms SliceBounds.singleBlock
#print axioms SliceBounds.singles

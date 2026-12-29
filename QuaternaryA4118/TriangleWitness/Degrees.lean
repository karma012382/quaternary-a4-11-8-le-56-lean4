import QuaternaryA4118.TriangleWitness.Calm
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 200000
namespace TriangleWitness
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles SliceBounds SupportBounds RankCuts Residual
noncomputable section
variable {C A B : Code} {i b : Nat} {o x y : W} {m p n d t w q r z : Int}
variable {T X Y R : List V} {D U : List PV} {P v : V} {f : Mask} {g : TestV}
variable {e j b : Int}



variable {k : Nat}
theorem edgeFar (hc : Valid B) (hx : x ∈ B) (hy : y ∈ B) (e : irr x y = 1) : Far 8 x y := by
  apply far_pair hc x hx y hy; intro h; rw [h,zeroSelf] at e; exact absurd e (by decide)

theorem degreeCost (v : Model C B d b p t m e j D U R T) (r : Rich B i) :
    cost B i = lsum (Group C B i) (deg B) := by
  rw [((boundBill v r.1).2.2 r).2.1]
  have hc := (v.trace.stats v.valid).1
  apply lsum_congr; intro x hx
  unfold Group cell deg; rw [filterSum]; apply lsum_congr; intro y hy
  rcases ir01 x y with u|u
  · cases n : Nat.beq (coord i y) (sg C i) with
    | false => rw [ind_false_mul,u]
    | true =>
      have b : y ∈ Group C B i := mem_lfilter_of _ _ _ hy n
      obtain ⟨l,h⟩ := sameLoss (isCell hc _ _) r.1 (fixed_cell _ _ _) hx b
      rw [ind_true_mul]
      exact zle_antisymm (by rw [u] at h ⊢; exact h) l
  have a := subcell _ _ _ _ hx
  have f := edgeFar hc a hy u
  obtain ⟨m,k⟩ := quietEdge r.1 (calm v r) a hy f u (fixed_cell _ _ _ _ hx)
  unfold loss diag; rw [m,nbeq_refl,ind_true_mul,k,nbeq_false (Nat.ne_of_gt f.2),u]; rfl

theorem hunt {F G : W → Int} (h : lsum B F < lsum B G) : ∃ x, x ∈ B ∧ F x < G x := by
  induction B with
  | nil => exact absurd h (zlt_irrefl _)
  | cons x B ih =>
    rcases zle_or_lt (G x) (F x) with u|u
    · rw [lsum_cons,lsum_cons] at h
      obtain ⟨y,hy,l⟩ := ih (zlt_of_add_one_le (by zlin zadd_le_add u (zadd_one_le_of_lt h)))
      exact ⟨y,.tail _ hy,l⟩
    exact ⟨x,.head _,u⟩

theorem exclusive (v : Model C B d b p t m e j D U R T) (r : Rich B i) (q : Rich B k) (n : i ≠ k) :
    ∃ x, x ∈ B ∧ 2 ≤ deg B x ∧ coord i x = sg C i ∧ coord k x ≠ sg C k := by
  obtain ⟨hc,s,dg,_⟩ := v.trace.stats v.valid
  have c := dl_nonneg v.valid v.mass57 v.no r.1 q.1 n ((boundBill v r.1).2.2 r).1
    ((boundBill v q.1).2.2 q).1
  have a := monoSum (isCell v.valid i (sg C i)) (isCell hc i _) (subsetCell s _ _)
    (u:=inside C k) (fun _ => ind_nonneg _)
  have u : lsum (SS C i) (inside C k) = ColumnLoss.X C i k := (size_occ _ _ _).symm
  have z : lsum (Group C B i) (inside C k) ≤ 3 := by
    unfold dl at c; rw [← u] at c; exact zle_trans (b:=lsum (SS C i) (inside C k)) a (by zlin c)
  have g : lsum (Group C B i) (fun x => 1+inside C k x) < lsum (Group C B i) (deg B) := by
    rw [lsum_add,lsum_one,← degreeCost v r]
    have m := massBound v r; unfold mass at m
    have l := zadd_one_le_of_lt r.2; unfold gain at l
    exact zlt_of_le_of_lt (zadd_le_add m z) (zlt_of_lt_of_le (by decide : (12:Int)+3 < 17) (by zlin l))
  obtain ⟨x,hx,w⟩ := hunt g
  have h := subcell _ _ _ _ hx
  refine ⟨x,h,zadd_one_le_of_lt (a:=1) (zlt_of_le_of_lt (by zlin (show 0 ≤ inside C k x from ind_nonneg _)) w),
    fixed_cell _ _ _ _ hx,?_⟩
  intro l; unfold inside at w; rw [l,nbeq_refl,ind_true] at w
  exact absurd w (znot_lt_of_le (by zlin zadd_one_le_of_lt (dg _ h)))

end
end TriangleWitness
#print axioms TriangleWitness.edgeFar
#print axioms TriangleWitness.degreeCost
#print axioms TriangleWitness.hunt
#print axioms TriangleWitness.exclusive

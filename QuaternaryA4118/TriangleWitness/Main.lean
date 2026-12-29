import QuaternaryA4118.TriangleWitness.Budget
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



theorem loadPair (v : Model C B d b p t m e j D U R T) (r : Rich B i)
    (hx : x ∈ Group C B i) (dg : deg B x = 1) : load C B x ≤ 2 := by
  have h := subcell _ _ _ _ hx
  obtain ⟨y,hy,a⟩ := (hasEdge B x).resolve_right (fun e => absurd (dg.symm.trans e) (by decide))
  have f := edgeFar (v.trace.stats v.valid).1 h hy a
  have l := (quietEdge r.1 (calm v r) h hy f a (fixed_cell _ _ _ _ hx)).2
  refine zle_trans (b:=S 11 (fun k => posEq k x y)) ?_ (zle_of_eq ((agS x y).trans l))
  apply S_le; intro k hk; unfold chi inside
  cases w : decide (0 < gain B k) with
  | false => rw [ind_false_mul]; exact ind_nonneg _
  | true =>
    rw [ind_true_mul]
    cases z : Nat.beq (coord k x) (sg C k) with
    | false => exact ind_nonneg _
    | true =>
      have u := nbeq_eq z
      have t := (quietEdge hk (calm v ⟨hk,of_decide_eq_true w⟩) h hy f a u).1
      unfold posEq; rw [u,t,nbeq_refl]; exact zle_refl _

theorem sharedPoint (v : Model C B d b p t m e j D U R T) (r : Rich B i)
    (hx : x ∈ Group C B i) (l : 6+width B*spare B x < 2*(load C B x+deg B x)) :
    2 ≤ deg B x ∧ 1 < load C B x := by
  have h := subcell _ _ _ _ hx
  have lo : 3 < load C B x+deg B x := zlt_of_not_le (fun w =>
    absurd l (znot_lt_of_le (by
      zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) w)
        (zmul_nonneg (widthNN B) (spareNN v h)))))
  have u : deg B x ≤ 2 := by zlin zadd_one_le_of_lt ((v.trace.stats v.valid).2.2.1 _ h)
  refine ⟨?_,zlt_of_add_one_le (by zlin zadd_le_add u (zadd_one_le_of_lt lo))⟩
  rcases zle_or_lt (deg B x) 1 with a|a
  case inr => exact zadd_one_le_of_lt a
  rcases zle_or_lt (deg B x) 0 with b|b
  · have e := zle_antisymm b (dn _ _)
    unfold spare SliceBounds.single at l; rw [e,show ind (decide ((0:Int) = 1)) = 0 from rfl] at l
    exact absurd l (znot_lt_of_le (by
      zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (loadLe C B x)) (by decide : (0:Int) ≤ 6)))
  exact absurd lo (znot_lt_of_le (zadd_le_add (loadPair v r hx (zle_antisymm a (zadd_one_le_of_lt b))) a))

theorem makeChain (v : Model C B d b p t m e j D U R T) : ∃ a i k, Chain B [a,i,k] := by
  obtain ⟨i,r,u⟩ := steep v
  obtain ⟨x,hx,l⟩ := overload v r u
  obtain ⟨dg,g⟩ := sharedPoint v r hx l
  have p : S 11 (fun k => ind (Nat.beq k i)*1) < S 11 (fun k => chi B k*inside C k x) := by
    rw [S_beq r.1]; exact g
  obtain ⟨k,hk,t⟩ := some_lt p
  unfold chi inside at t
  cases z : decide (0 < gain B k) with
  | false => rw [z,ind_false_mul] at t; exact absurd t (znot_lt_of_le (by zlin ind_nonneg (Nat.beq k i)))
  | true =>
    rw [z,ind_true_mul] at t
    cases w : Nat.beq (coord k x) (sg C k) with
    | false => rw [w,ind_false] at t; exact absurd t (znot_lt_of_le (by zlin ind_nonneg (Nat.beq k i)))
    | true =>
      rw [w,ind_true] at t
      have n : i ≠ k := by intro e; rw [e,nbeq_refl] at t; exact absurd t (by decide)
      exact fromShared v r ⟨hk,of_decide_eq_true z⟩ n (subcell _ _ _ _ hx) dg (fixed_cell _ _ _ _ hx) (nbeq_eq w)

theorem threeWitness : Residual.ThreeWitness := by
  intro C B d b p t m e j D U R T v _ _ _ _ _
  exact makeChain v

theorem a4_11_8_le_56 : AqIV.IsUB 4 11 8 56 := Residual.a4_11_8_le_56_of_three threeWitness

end
end TriangleWitness
#print axioms TriangleWitness.loadPair
#print axioms TriangleWitness.sharedPoint
#print axioms TriangleWitness.makeChain
#print axioms TriangleWitness.threeWitness
#print axioms TriangleWitness.a4_11_8_le_56

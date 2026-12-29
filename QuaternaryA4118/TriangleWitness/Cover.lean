import QuaternaryA4118.TriangleWitness.Bill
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



def fee (u : W → Int) (x y : W) := u x*irr x y + u y*irr y x - u x*(u y*irr x y)
theorem feeSum (C B : Code) (i : Nat) :
    tally B (fee (inside C i)) = 2*lsum (Group C B i) (deg B) - count (Group C B i) := by
  let u := inside C i
  have a : ∀ x, lsum B (fee u x) =
      u x*deg B x+lsum B (fun y => u y*irr y x)-u x*deg (Group C B i) x := by
    intro x; unfold fee deg Group cell
    rw [lsum_sub,lsum_add,lsum_mul,lsum_mul,filterSum]; rfl
  unfold tally
  rw [lsum_congr' a,lsum_sub,lsum_add,lsum_swap B B (fun x y => u y*irr y x),
    lsum_congr' (f:=fun y => lsum B (fun x => u y*irr y x)) (g:=fun y => u y*deg B y) (fun y => lsum_mul _ _ _)]
  unfold count
  rw [show ∀ F, lsum (Group C B i) F = lsum B (fun x => u x * F x) from fun F => filterSum _ F B,
    show ∀ F, lsum (Group C B i) F = lsum B (fun x => u x * F x) from fun F => filterSum _ F B]
  simp only [deg]; ring

theorem lowProbe (v : Model C B d b p t m e j D U R T) (s : SupportBounds.Pool B X t)
    (r : Rich B i) : lsum X (nz (probe i (sg C i))) ≤ 39 := by
  let u := inside C i
  have nn : ∀ x y, x ∈ B → y ∈ B → 0 ≤ fee u x y := by
    intro x y _ _; unfold fee u; rw [iSym y x]
    rcases in01 C i x with a|a <;> rcases in01 C i y with b|b <;> rw [a,b]
    all_goals first | exact zle_of_eq (by ring) | zlin iNN x y
  have sy : ∀ x y, fee u x y = fee u y x := by intro x y; unfold fee; rw [iSym y x]; ring
  have p := sumWeight (P:=probe i (sg C i)) s.valid s.rays s.sep nn sy (by
    intro x y _ _ _ e a
    unfold fee u; rw [iSym y x,e]
    rcases in01 C i x with l|l <;> rcases in01 C i y with h|h <;> rw [l,h] <;> try decide
    apply False.elim; apply a; unfold Orth radical
    rw [linear,probe_eq _ r.1 (sg_lt C i),probe_eq _ r.1 (sg_lt C i)]
    unfold inside at l h; rw [l,h]; exact ⟨0,by ring⟩)
  rw [feeSum] at p
  have a := lsum_le (L:=Group C B i) (f:=deg B) (g:=fun _ => 2) (by
    intro x hx; zlin zadd_one_le_of_lt ((v.trace.stats v.valid).2.2.1 _ (subcell _ _ _ _ hx)))
  rw [lsum_const] at a
  have y := ((boundBill v r.1).2.2 r).2.1
  have k : cost B i ≤ 2*count (Group C B i) := by
    rw [y]; unfold localLoss count; rw [← lsum_mul]
    apply lsum_le; intro x hx; rw [← lsum_mul]
    exact lsum_le (fun _ hy => (sameLoss (isCell s.valid _ _) r.1 (fixed_cell _ _ _) hx hy).2)
  have w := zadd_one_le_of_lt r.2; unfold gain at w
  have z : 9 ≤ count (Group C B i) := by
    rcases zle_or_lt (count (Group C B i)) 8 with l|l
    · exact False.elim (absurd (show (0+1+16:Int) ≤ 2*8 by
        zlin zadd_le_add (zadd_le_add w k) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) l)) (by decide))
    exact zadd_one_le_of_lt l
  have m := massBound v r; unfold mass at m
  zlin zadd_le_add (zadd_le_add p z) (zmul_le_mul_left (by decide : (0:Int) ≤ 2)
    (zadd_le_add a (zmul_le_mul_left (by decide : (0:Int) ≤ 2) m)))

end
end TriangleWitness
#print axioms TriangleWitness.feeSum
#print axioms TriangleWitness.lowProbe

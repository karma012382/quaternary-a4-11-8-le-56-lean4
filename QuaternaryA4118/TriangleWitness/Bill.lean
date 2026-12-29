import QuaternaryA4118.TriangleWitness.Rigid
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



def Group (C B : Code) (i : Nat) := cell B i (sg C i)
def gain (B : Code) (i : Nat) := cost B i - 16
def Rich (B : Code) (i : Nat) := i < 11 ∧ 0 < gain B i

theorem monoNN (hc : Valid C) (ha : Valid A) (s : Sub A C)
    {u : W → Int} (nn : ∀ x, x ∈ C → 0 ≤ u x) : lsum A u ≤ lsum C u := by
  let f := fun x => if 0 ≤ u x then u x else 0
  have m : ∀ x, x ∈ C → f x = u x := fun x h => ite_eq_left (nn _ h)
  rw [← lsum_congr m,← lsum_congr (L:=A) (fun _ h => m _ (s _ h))]
  exact monoSum hc ha s (by intro x; unfold f; split <;> first | assumption | exact zle_refl _)

theorem monoLoss (hc : Valid C) (ha : Valid A) (s : Sub A C) : localLoss A ≤ localLoss C := by
  refine zle_trans ?_ (monoNN hc ha s (fun x h => rowNN hc h))
  exact lsum_le (fun _ h => monoNN hc ha s (fun _ t => (pair_facts hc (s _ h) t).1))

theorem subsetCell (s : Sub B C) (i a : Nat) : Sub (cell B i a) (cell C i a) := by
  intro x hx
  obtain ⟨u,k⟩ := mem_lfilter _ _ _ hx
  exact mem_lfilter_of _ _ _ (s _ u) k

theorem boundBill (v : Model C B d b p t m e j D U R T) (hi : i < 11) :
    cost B i ≤ cost C i ∧ gain B i ≤ 8 ∧
    (Rich B i → isC C i = true ∧ cost B i = localLoss (Group C B i) ∧
      cost C i = localLoss (SS C i) ∧ cost C i + Bill C i = 24) := by
  obtain ⟨hc,sub,_⟩ := v.trace.stats v.valid
  have a := S_le (n:=4) (fun b _ => monoLoss (isCell v.valid i b) (isCell hc i b) (subsetCell sub i b))
  change cost B i ≤ cost C i at a
  have u := zle_trans a (cost_le v.valid v.mass57 v.no hi)
  refine ⟨a,by unfold gain; zlin zadd_le_add u (zmul_le_mul_left (by decide : (0:Int) ≤ 8) (cind_le_one C i)),?_⟩
  intro r
  have c : isC C i = true := by
    cases y : isC C i
    · unfold cind at u; rw [y,ind_false] at u
      exact absurd r.2 (znot_lt_of_le (by unfold gain; zlin u))
    rfl
  have z : ∀ a, a < 4 → a ≠ sg C i → localLoss (cell C i a) = 0 := fun a ha n =>
    (fifteen v.valid hi (isC_other v.mass57 (fun _ h => v.no i _ hi h) c ha n)).2
  have eq := S_single (sg_lt C i) (fun a => localLoss (cell C i a)) z
  refine ⟨c,S_single (sg_lt C i) _ (fun a ha n => zle_antisymm
    (zle_trans (monoLoss (isCell v.valid i a) (isCell hc i a) (subsetCell sub i a)) (zle_of_eq (z _ ha n)))
    (cell_loss_nn hc i a)),eq,?_⟩
  unfold cost Bill SS
  rw [eq,loss_exact (isCell v.valid _ _) hi (fixed_cell _ _ _),show mass (cell C i (sg C i)) = 12 from isC_sg c,
    show capPoly 12 = 12 from rfl]; ring

theorem massBound (v : Model C B d b p t m e j D U R T) (r : Rich B i) :
    mass (Group C B i) ≤ 12 := by
  obtain ⟨hc,sub,_⟩ := v.trace.stats v.valid
  have h := monoSum (isCell v.valid i (sg C i)) (isCell hc i _) (subsetCell sub _ _)
    (u:=fun _ => 1) (fun _ => zzero_le_one)
  rw [lsum_one,lsum_one] at h
  exact zle_trans h (zle_of_eq (isC_sg ((boundBill v r.1).2.2 r).1))

theorem cheap (v : Model C B d b p t m e j D U R T) (r : Rich B i) : Bill C i ≤ 7 := by
  obtain ⟨a,_,h⟩ := boundBill v r.1
  obtain ⟨_,_,_,k⟩ := h r
  have w := zadd_one_le_of_lt r.2; unfold gain at w
  zlin zadd_le_add (zadd_le_add w a) (zle_of_eq k)

theorem gainTotal (v : Model C B d b p t m e j D U R T) : 20 ≤ S 11 (gain B) := by
  unfold gain; rw [S_sub,total_cost (v.trace.stats v.valid).1,S11_const16,
    v.rank.parts.totals.edgeEq,tailZero v]
  zlin zmul_le_mul_left (by decide : (0:Int) ≤ 4) (fanLength v)

end
end TriangleWitness
#print axioms TriangleWitness.monoNN
#print axioms TriangleWitness.monoLoss
#print axioms TriangleWitness.subsetCell
#print axioms TriangleWitness.boundBill
#print axioms TriangleWitness.massBound
#print axioms TriangleWitness.cheap
#print axioms TriangleWitness.gainTotal

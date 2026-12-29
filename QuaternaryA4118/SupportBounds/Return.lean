import QuaternaryA4118.SupportBounds.Bulk
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace SupportBounds
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles SliceBounds
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}

variable {T X Y : List V} {D U : List PV} {P v : V} {y a : W} {B : Code}

variable {e j b : Int} {R : List V}
theorem bulkReturn (v : Model C B d b p t m e j D U R T)
    (h : 34+2*b ≤ p+3*t) (a : 23 ≤ (D.length:Int) ∨ ((D.length:Int) = 22 ∧ e = 0)) :
    Bulk C B t (p+3*t) := by
  apply bulk v h
  rcases a with y|⟨k,z⟩
  · exact .inl y
  right
  intro F X V f _ _ u
  rcases zle_or_lt (V.length:Int) 5 with i|i
  · exact i
  have r := f.rank v.rank.gramFrame u.good u.rows
  rw [k] at r
  have s : V.length = 6 := Int.ofNat.inj (zle_antisymm
    (zle_of_mul_le_mul_left (by decide : (0:Int)<2) (by change 2*(V.length:Int) ≤ 2*6; zlin r))
    (zadd_one_le_of_lt i))
  have o : ∀ q, q ∈ V → Perp q.1 B :=
    fun _ a _ b => u.rows _ a _ (fun _ h => f.properties.1 _ h _ b)
  have q : ∀ q, q ∈ V → ∀ l, l ∈ V → Orth q.1 l.1 :=
    fun _ a _ b => u.rows _ a _ (fun _ h => f.properties.2 _ h _ (o _ b))
  have d := diagonalQuotient u.good q (by rw [s]; decide)
  have b := boundQuotient u.good q
  rw [s] at d b
  have n := (v.rank.parts.negative z).mono (Q:=Left V)
    (fun _ a _ i => symO (a _ (o _ i)))
  have l := (zle_antisymm (v.rank.shortUpper (by rw [z]; decide)) v.rank.upper).trans k
  rw [l] at n
  exact False.elim (determinant (leftClosed V) n b d ⟨11,.inl ⟨rfl,rfl⟩⟩)

theorem flat22 (v : Model C B d b p t m e j D U R T) (g : count C = 106)
    (k : (D.length:Int) ≤ 22) : e = 0 := by
  rcases forest3 v.rank.parts with h|h
  · exact h
  have f := ledgerCeil v (w:=53) k (by rw [g]; decide)
  exact False.elim (absurd (show (2*57-53+3+3:Int) ≤ 3*22 by
    zlin zadd_le_add f (zadd_le_add (dbThree v g) h)) (by decide))

end
end SupportBounds
#print axioms SupportBounds.bulkReturn
#print axioms SupportBounds.flat22

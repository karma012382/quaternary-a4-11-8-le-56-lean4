import QuaternaryA4118.TriangleWitness.Slice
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



theorem flipMark (w : Forest B p t m e j) (h : e = 0)
    (a : ∀ x, x ∈ B → Tri (prodV P (liftW x)+1) ∨ Tri (prodV P (liftW x)-1)) :
    Negative (Marked (InSpace B) P) (p+t+m) := by
  induction w with
  | nil => exact .nil
  | @cons C B p t m e j u b c d l hc g r ih =>
    have i := g.nn.2.2.2.1
    have k := r.totals.nn.2.2.2.1
    obtain ⟨one,s,x,hx,o⟩ := oneRep hc g.shape (zle_antisymm (by zlin zadd_le_add k (zle_of_eq h)) i)
    have y := ih (zle_antisymm (by zlin zadd_le_add i (zle_of_eq h)) k) (fun _ h => a _ (s _ h))
    rw [show p+u+(t+b)+(m+c) = p+t+m+(u+b+c) by ring,one]
    rcases a _ hx with l|l
    · exact .cons ⟨fromWord hx,l⟩ (unitWord _) (y.mono (fun _ v => ⟨⟨incSpace s v.1,v.2⟩,symO (v.1 _ o)⟩))
    refine .cons (x:=invV (liftW x)) ⟨fun _ z => orth_side (.inr rfl) (fromWord hx _ z),?_⟩ ?_
      (y.mono (fun _ v => ⟨⟨incSpace s v.1,v.2⟩,orth_side (.inr rfl) (symO (v.1 _ o))⟩))
    · rw [symmetric,invV,diff_eq,null_left,symmetric]
      obtain ⟨n,t⟩ := tmul (-1) l
      exact ⟨n,by lin_eq t⟩
    unfold Norm invV
    rw [diff_eq,null_left,symmetric,diff_eq,null_left,wdot,ag,ag_self]
    exact ⟨15,rfl⟩

theorem noSwitch (v : Model C B d b p t m e j D U R T) (hi : i < 11)
    {a : Nat} (ha : a < 4) (l : Left U (mix (probe i a) 1 centerV)) : False := by
  let P := mix (probe i a) 1 centerV
  have o : Norm P (-1) := by
    have k : prodV (probe i a) (probe i a) = 11+3*11*11 := by
      unfold prodV probe; dsimp only
      rw [S_single hi _ (fun j _ hj => by rw [nbeq_false hj,ind_false]; unfold blk cp tot; dsimp only; simp only [rmul_zero,z0mul]; ring),nbeq_refl,ind_true]
      rcases tiny (Nat.le_of_lt_succ ha) with h|h|h|h <;> rw [h] <;> decide
    unfold Norm P
    rw [linear,symmetric (probe i a),linear,k,centerDot,centerDot]
    exact ⟨136,rfl⟩
  have w := flipMark (P:=P) v.rank.parts (tailZero v) (by
    intro x _; unfold P
    rw [linear,symmetric (probe i a),probe_eq _ hi ha,centerDot]
    cases Nat.beq (coord i x) a
    · exact .inl ⟨4,rfl⟩
    exact .inr ⟨18,rfl⟩)
  have x := (zle_antisymm (v.rank.shortUpper (by rw [tailZero v]; decide)) v.rank.upper).trans (rank21 v)
  rw [x] at w
  have q := insertCenter 21 (leftClosed U) l o (w.mono
    (fun _ d => ⟨fun _ i => symO (d.1 _ (v.rank.orth _ i)),d.2⟩)) rfl (zle_refl _)
  have s := Int.ofNat.inj (show (U.length:Int) = (↑(6:Nat):Int) from (fullSix v).1)
  have y := v.diag
  have h := v.ceilingQuot
  rw [s] at y h
  exact determinant (leftClosed U) q h y ⟨11,.inl ⟨rfl,rfl⟩⟩

end
end TriangleWitness
#print axioms TriangleWitness.flipMark
#print axioms TriangleWitness.noSwitch

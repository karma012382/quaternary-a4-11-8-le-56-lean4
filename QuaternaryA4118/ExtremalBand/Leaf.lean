import QuaternaryA4118.ExtremalBand.Debt
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace ExtremalBand
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace
noncomputable section

variable {C A B : Code} {i j k : Nat} {x y : W} {d b p t m e r : Int}

structure Leaf (C : Code) (i j : Nat) : Prop extends Top C where
  hi : i < 11
  hj : j < 11
  ci : isC C i = true
  cj : isC C j = true
  ne : i ≠ j
  one : debt C i = 1
  low : X C i j = 2

theorem Top.leaf (a : Top C) (hi : i < 11) (l : debt C i = 1) :
    ∃ j, Leaf C i j := by
  obtain ⟨j,hj,e⟩ := pickEdge (zle_of_eq l.symm)
  obtain ⟨n,ci,cj,_,u⟩ := a.ident hi hj e
  exact ⟨j,a,hi,hj,ci,cj,n,l,u⟩

theorem Top.leaf4 (a : Top C) (w : W2 C = 4) : ∃ i j, Leaf C i j := by
  have z : S 11 (debt C) = 4 := w
  obtain ⟨i,hi,di⟩ := some_lt (f:=fun _ => 0) (g:=debt C) (n:=11) (by rw [z]; decide)
  have aux : ∀ i, i < 11 → 0 < debt C i → debt C i = 1 ∨ 2 ≤ debt C i := by
    intro i _ l
    rcases zle_or_lt (debt C i) 1 with y|y
    · exact .inl (zle_antisymm y (zadd_one_le_of_lt l))
    exact .inr (zadd_one_le_of_lt y)
  rcases aux i hi di with v|v
  · exact ⟨i,a.leaf hi v⟩
  obtain ⟨j,hj,f⟩ := pickEdge (zadd_one_le_of_lt di)
  obtain ⟨ne,_,_,e,_⟩ := a.ident hi hj f
  have y : 1 ≤ debt C j := zle_trans (by rw [edgeSym,e]; decide : 1 ≤ edge C j i)
    (ssingle hi _ (fun k h => a.nn hj h))
  rcases aux j hj (zlt_of_add_one_le y) with t|t
  · exact ⟨j,a.leaf hj t⟩
  have r : ∀ k, k < 11 → 0 ≤ debt C k - ind (Nat.beq k i)*2 - ind (Nat.beq k j)*2 := by
    intro k hk
    cases l : Nat.beq k i with
    | true => rw [nbeq_eq l,nbeq_false ne,ind_true,ind_false]; zlin v
    | false =>
      rw [ind_false]
      cases m : Nat.beq k j with
      | true => rw [nbeq_eq m,ind_true]; zlin t
      | false => rw [ind_false]; zlin a.nonneg hk
  have zero : S 11 (fun k => debt C k-ind (Nat.beq k i)*2-ind (Nat.beq k j)*2) = 0 := by
    rw [S_sub,S_sub,S_beq hi (fun _ => 2),S_beq hj (fun _ => 2),z]; rfl
  have g : debt C i ≤ S 11 (fun k => ind (Nat.beq k j)*1) := by
    apply S_le; intro k hk
    change edge C i k ≤ _
    cases q : Nat.beq k j with
    | true => rw [nbeq_eq q,e]; exact zle_refl _
    | false =>
      rw [ind_false]
      cases m : Nat.beq k i with
      | true => rw [nbeq_eq m,edgeSelf]; exact zle_refl _
      | false =>
        have u := S_zero_each r zero hk
        rw [m,q,ind_false] at u
        rw [edgeSym]
        apply zle_trans (ssingle hi _ (fun l h => a.nn hk h))
        change debt C k ≤ 0
        zlin zle_of_eq u
  rw [S_beq hj (fun _ => 1)] at g
  exact absurd (zle_trans v g) (by decide)

theorem Leaf.uniform (a : Leaf C i j) (hk : k < 11) (nk : k ≠ i) (nj : k ≠ j)
    {u : Nat} (hu : u < 4) : size (SS C i) k u = 3 := by
  have l := a.tight a.hi
  rw [a.one] at l
  have z := twoTerms a.hj hk nj.symm (fun b _ => zmul_nonneg (off_nonneg i b) (colPP_nonneg (SS C i) b))
  rw [off_ne a.ne.symm,off_ne nk,zone_mul,zone_mul] at z
  have q : ColumnLoss.pp (X C i j) ≤ colPP (SS C i) j :=
    ssingle (sg_lt C j) (fun b => ColumnLoss.pp (size (SS C i) j b)) (fun _ _ => pp_nonneg _)
  rw [a.low,show ColumnLoss.pp 2 = 2 by rfl] at q
  have r : colPP (SS C i) k ≤ 0 := by zlin zadd_le_add q (zle_trans z l)
  have s := tangent12 (SS_mass a.ci) k hu
  have t : 2*(3-size (SS C i) k u) ≤ 0 := zle_trans (pp_ge _) (zle_trans
    (ssingle hu (fun b => ColumnLoss.pp (size (SS C i) k b)) (fun _ _ => pp_nonneg _)) r)
  exact zle_antisymm (zle_of_mul_le_mul_left (by decide : (0:Int) < 2) (by zlin zle_trans s r))
    (zle_of_mul_le_mul_left (by decide : (0:Int) < 2) (by zlin t))

theorem Leaf.high (a : Leaf C i j) : ∃ u, u < 4 ∧ u ≠ sg C j ∧ size (SS C i) j u = 4 := by
  have h : S 4 (fun _ => (0:Int)) < S 4 (fun u => (1-ind (Nat.beq u (sg C j)))*(Y C i j u-3)) := by
    rw [← dl_split j a.ci,dl,a.low]; decide
  obtain ⟨u,hu,z⟩ := some_lt h
  cases q : Nat.beq u (sg C j) with
  | true => rw [q,ind_true] at z; exact False.elim (absurd (show (1:Int) ≤ 0 by zlin zadd_one_le_of_lt z) (by decide))
  | false =>
    rw [q,ind_false] at z
    exact ⟨u,hu,nbeq_ne q,zle_antisymm (Y_bounds a.hc a.hm a.hn a.hi a.hj a.ne a.cj hu (nbeq_ne q)).2
      (show 4 ≤ Y C i j u by zlin zadd_one_le_of_lt z)⟩

end
end ExtremalBand
#print axioms ExtremalBand.Top.leaf
#print axioms ExtremalBand.Top.leaf4
#print axioms ExtremalBand.Leaf.uniform
#print axioms ExtremalBand.Leaf.high

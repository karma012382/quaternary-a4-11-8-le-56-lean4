import QuaternaryA4118.TriangleWitness.Signs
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



variable {k a : Nat}

theorem otherRich (v : Model C B d b p t m e j D U R T) (r : Rich B i) :
    ∃ k, Rich B k ∧ i ≠ k := by
  have w : S 11 (fun k => ind (Nat.beq k i)*8) < S 11 (gain B) := by
    rw [S_beq r.1]; exact zlt_of_lt_of_le (by decide : (8:Int) < 20) (gainTotal v)
  obtain ⟨k,hk,u⟩ := some_lt w
  cases n : Nat.beq k i with
  | true => rw [n,ind_true_mul] at u; exact absurd u (znot_lt_of_le (boundBill v hk).2.1)
  | false => rw [n,ind_false_mul] at u; exact ⟨k,⟨hk,u⟩,(nbeq_ne n).symm⟩

theorem uniform (c : isC C i = true) (z : Bill C i = 0) (hk : k < 11) (n : k ≠ i)
    (ha : a < 4) : size (SS C i) k a = 3 := by
  have l := S_zero_each (fun k _ => zmul_nonneg (off_nonneg i k) (colPP_nonneg (SS C i) k)) z hk
  rw [off_ne n,zone_mul] at l
  have u := zle_trans (tangent12 (SS_mass c) k ha) (zle_of_eq l)
  have w := zle_trans (pp_ge _) (zle_trans
    (ssingle ha (fun b => ColumnLoss.pp (size (SS C i) k b)) (fun _ _ => pp_nonneg _)) (zle_of_eq l))
  exact zle_antisymm (zle_of_mul_le_mul_left (by decide : (0:Int) < 2) (by zlin u))
    (zle_of_mul_le_mul_left (by decide : (0:Int) < 2) (by zlin w))

theorem flatRow (hc : Valid C) (hi : i < 11) (c : isC C i = true) (z : Bill C i = 0)
    (hx : x ∈ SS C i) : LargeCells.row (SS C i) x = 2 := by
  have s : S 11 (fun k => off i k*(3-size (SS C i) k (coord k x))) = 0 := by
    apply S_eq_zero; intro k hk
    cases n : Nat.beq k i with
    | true => rw [nbeq_eq n,off_self]; ring
    | false => rw [uniform c z hk (nbeq_ne n) (c_lt x)]; ring
  unfold SS at s hx ⊢
  rw [rowEq hc hi hx,isC_sg c,s]; rfl

theorem omitCell (v : Model C B d b p t m e j D U R T) (r : Rich B i) (hk : k < 11)
    (n : k ≠ i) (ha : Valid A) (sub : Sub A (SS C i)) (out : ∀ x, x ∈ A → coord k x ≠ sg C k)
    (l : 24 ≤ localLoss A) : False := by
  obtain ⟨c,_,w,h⟩ := (boundBill v r.1).2.2 r
  have g : Valid (SS C i) := isCell v.valid _ _
  rw [w] at h
  have z : Bill C i = 0 := zle_antisymm (by zlin zadd_le_add (zle_trans l (monoLoss g ha sub)) (zle_of_eq h)) (S_nonneg (fun _ _ => zmul_nonneg (off_nonneg _ _) (colPP_nonneg _ _)))
  have m := monoNN g ha sub (u:=fun x => 1-inside C k x) (fun _ _ => zsub_nonneg (ind_le_one _))
  have e : lsum (SS C i) (inside C k) = 3 := by
    have t := uniform c z hk n (sg_lt C k); rw [size_occ] at t; exact t
  rw [lsum_congr (g:=fun _ => 1) (fun x hx => by unfold inside; rw [nbeq_false (out _ hx)]; rfl),
    lsum_one,lsum_sub,lsum_one,e,show ((SS C i).length:Int) = 12 from SS_mass c] at m
  have y := lsum_le (L:=A) (f:=LargeCells.row A) (g:=fun _ => 2) (fun x hx =>
    zle_trans (monoNN g ha sub (fun _ t => (pair_facts g (sub _ hx) t).1))
      (zle_of_eq (flatRow v.valid r.1 c z (sub _ hx))))
  rw [lsum_const] at y
  exact absurd (show (24:Int) ≤ 18 by zlin zadd_le_add (zle_trans l y) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) m)) (by decide)

end
end TriangleWitness
#print axioms TriangleWitness.otherRich
#print axioms TriangleWitness.uniform
#print axioms TriangleWitness.flatRow
#print axioms TriangleWitness.omitCell

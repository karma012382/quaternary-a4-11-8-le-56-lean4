import QuaternaryA4118.ExtremalBand.Tips
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace ExtremalBand
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace
noncomputable section

variable {C A B : Code} {i j k : Nat} {x y : W} {d b p t m e r : Int}

theorem sparsePair {o : W} (hc : Valid C) (ho : o ∈ C) (f : tx C o = cc C)
    (hx : x ∈ C) (hy : y ∈ Drop C x) : tx C x ≤ 3 ∨ tx C y ≤ 3 := by
  cases z : Nat.beq (AqIV.hd x o) 0 with
  | false =>
    have v := tx_pair C x o (low (far_other hc hx ho (show diag x o = 0 by unfold diag; rw [z]; rfl)))
    rw [f] at v
    exact .inl (by zlin v)
  | true =>
    have h := singleNN ho (f:=fun u => diag x u*tx C u)
      (fun u _ => zmul_nonneg (ind_nonneg _) (tx_nonneg C u))
    unfold diag at h
    rw [lsum_diag hc x hx (tx C),z,ind_true,f] at h
    exact .inr (by zlin zadd_le_add h (tx_pair C x y (low (farDrop hc hx hy))))

theorem Top.missed (a : Top C) {o : W} (ho : o ∈ C) (f : tx C o = cc C)
    (q : 4 ≤ S 11 (tip C)) (pe : Peel 3 C B d b) (v : 2 ≤ d) :
    ∃ i j, Leaf C i j ∧ 1 ≤ absent C B (inside C i) := by
  cases pe with
  | stop => exact absurd v (by decide)
  | @step C B x d b hx _ _ pe =>
    cases pe with
    | stop => exact absurd v (by decide)
    | @step _ B y d b hy _ _ pe =>
      have s : ∃ i j, Leaf C i j ∧ (inside C i x = 0 ∨ inside C i y = 0) := by
        rcases sparsePair a.hc ho f hx hy with l|l
        · obtain ⟨i,j,t,u⟩ := a.avoid q l
          exact ⟨_,_,t,.inl u⟩
        obtain ⟨i,j,t,u⟩ := a.avoid q l
        exact ⟨_,_,t,.inr u⟩
      obtain ⟨i,j,t,u⟩ := s
      have g : ∀ z, inside C i z ≤ 1 := fun _ => ind_le_one _
      have h := absentNN (isDrop (isDrop a.hc x) y) pe g
      refine ⟨i,j,t,?_⟩
      unfold absent at h ⊢
      rw [sumDrop a.hc hx,sumDrop (isDrop a.hc x) hy]
      rcases u with k|k
      · rw [k]; zlin zadd_le_add h (g y)
      rw [k]; zlin zadd_le_add h (g x)

theorem Leaf.pressures (a : Leaf C i j) (pe : Peel 3 C B d b) (w : Forest B p t m e r) :
    42+4*absent C B (inside C i) ≤ 6*d+2*b+2*t+m ∧
    38+8*absent C B (inside C i) ≤ 10*d+2*b+m := by
  obtain ⟨_,_,f⟩ := a.build
  exact ⟨by zlin f.tightBound a.hc pe w (l:=0) (by decide) (by decide),
    by zlin f.tightBound a.hc pe w (l:=1) (by decide) (by decide)⟩

theorem top108 (hc : Valid C) (hm : mass C = 57) (hn : No16 C)
    (g : count C = 108) (u : Border108 C) : Top C := by
  refine ⟨hc,hm,hn,?_⟩
  rcases u.1 with ⟨c,w⟩|⟨c,w⟩ <;> rw [g,c,w] <;> rfl

theorem notSevenCols (hc : Valid C) (hm : mass C = 57) (hn : No16 C)
    (g : count C = 108) (u : Border108 C) (pe : Peel 3 C B d b) (w : Forest B p t m e r)
    (cap : ∀ y, y ∈ C → deg C y ≤ 3+b) (l : d+b+m ≤ 12) : cc C = 6 := by
  have z := top108 hc hm hn g u
  rcases u.1 with ⟨c,_⟩|⟨c,h⟩
  · exact c
  obtain ⟨o,ho,f,_,_,_,y⟩ := center108 hc hm hn g
  have b10 : 10 ≤ b := by
    rcases y with ⟨k,_⟩|⟨_,_,k⟩
    · exact absurd (k.symm.trans c) (by decide)
    zlin zle_trans k (cap _ ho)
  have n := w.totals.nn.2.2.1
  have a := z.tips7 c h ho f
  rcases zle_or_lt d 1 with v|v
  · obtain ⟨i,hi,t⟩ := some_lt (f:=fun _ => 0) (g:=tip C) (n:=11)
      (zlt_of_le_of_lt (by decide : S 11 (fun _ => 0) ≤ 3) (zlt_of_add_one_le a))
    have e : debt C i = 1 := by
      unfold tip at t
      cases y : decide (debt C i = 1) with
      | true => exact of_decide_eq_true y
      | false => rw [y,ind_false] at t; exact absurd t (zlt_irrefl _)
    obtain ⟨j,s⟩ := z.leaf hi e
    obtain ⟨_,_,f⟩ := s.build
    have q := f.bound hc pe w (l:=1) (by decide) (by decide)
    exact False.elim (absurd (show (38:Int) ≤ 32 by
      zlin zadd_le_add (zadd_le_add q n) (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) l)
        (zmul_le_mul_left (by decide : (0:Int) ≤ 8) v))) (by decide))
  obtain ⟨i,j,s,r⟩ := z.missed ho f a pe (zadd_one_le_of_lt v)
  have t := (s.pressures pe w).2
  have hd2 : d ≤ 2 := by zlin zadd_le_add l (zadd_le_add b10 n)
  exact False.elim (absurd (show (38+8:Int) ≤ 40 by
    zlin zadd_le_add (zadd_le_add t (zmul_le_mul_left (by decide : (0:Int) ≤ 8) r))
      (zadd_le_add (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) l) n)
        (zmul_le_mul_left (by decide : (0:Int) ≤ 8) hd2))) (by decide))

end
end ExtremalBand
#print axioms ExtremalBand.sparsePair
#print axioms ExtremalBand.Top.missed
#print axioms ExtremalBand.Leaf.pressures
#print axioms ExtremalBand.top108
#print axioms ExtremalBand.notSevenCols

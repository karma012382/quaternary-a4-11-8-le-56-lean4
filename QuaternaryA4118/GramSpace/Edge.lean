import QuaternaryA4118.GramSpace.Center
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace GramSpace
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling
noncomputable section

variable {C B : Code} {d b p t m e j k s : Int} {D U : List PV} {R T : List V}

theorem Piece.tailEdges (a : Piece C B p t m e j) : e ≤ m ∧ (e = 0 ∨ 2 ≤ e) := by
  cases a with
  | pair => decide
  | tri => decide
  | @tail n r j c ok _ _ _ =>
    cases c with
    | @path x B n w =>
      refine ⟨by zlin zzero_le_one,?_⟩
      cases n with
      | zero => exact .inl rfl
      | succ n =>
        cases n with
        | zero => exact False.elim (ok.2 rfl rfl)
        | succ n => exact .inr (by simp only [Int.natCast_succ]; zlin znn_ofNat n)
    | @cycle x y B n _ _ _ _ _ _ =>
      exact ⟨zle_of_eq (by ring),.inr (by simp only [Int.natCast_succ]; zlin zadd_le_add (znn_ofNat n) zzero_le_one)⟩

theorem Forest.tailEdges (a : Forest C p t m e j) : e ≤ m ∧ (e = 0 ∨ 2 ≤ e) := by
  induction a with
  | nil => decide
  | cons _ h r ih =>
    obtain ⟨a,i⟩ := h.shape.tailEdges
    refine ⟨zadd_le_add a ih.1,?_⟩
    rcases i with f|f
    · rw [f,zzero_add]; exact ih.2
    · exact .inr (by zlin zadd_le_add f r.totals.nn.2.2.2.1)

theorem peelPositive (pe : Peel 3 C B d b) (hc : Valid C) (g : 5 ≤ b) : 1 ≤ d := by
  obtain ⟨_,_,_,n,_,_,_,_⟩ := pe.stats hc
  have u := pe.cap hc (M:=3+b) (pe.stats hc).2.2.2.2.2.2.2
  rcases zle_or_lt d 0 with a|a
  · rw [zle_antisymm a n] at u
    exact absurd (show (5:Int) ≤ 0 by zlin zle_trans g u) (by decide)
  exact zadd_one_le_of_lt a

instance num54 (ρ : List Int) : Reify ρ (54 : Int) (.num 54) ρ := reifyNum ρ 54
instance num46 (ρ : List Int) : Reify ρ (46 : Int) (.num 46) ρ := reifyNum ρ 46

structure Border (C : Code) (d b p t m e j k s : Int) : Prop extends Census C d b p t m e j k s where
  d1 : 1 ≤ d
  b5 : 5 ≤ b
  total : 54 = 3*d+b+p+3*t+e
  cost : e ≤ m
  cost2 : e = 0 ∨ 2 ≤ e
  shortRank : e ≤ 3 → p+t+m+2*s ≤ 34
  kmax : k ≤ p+t+m

theorem makeBorder (hc : Valid C) (pe : Peel 3 C B d b) (g : count C = 108)
    (u : Center108 C) (h : Census C d b p t m e j D.length U.length)
    (a : RankData B p t m e j D U R T) :
    Border C d b p t m e j D.length U.length := by
  obtain ⟨o,ho,_,_,_,_,alt⟩ := u
  have v : 8 ≤ deg C o := by
    rcases alt with ⟨_,_,l⟩|⟨_,_,l⟩
    · exact l
    exact zle_trans (by decide) l
  have f : 5 ≤ b := by zlin zle_trans v (h.max _ ho)
  obtain ⟨y,z⟩ := a.parts.tailEdges
  refine ⟨h,peelPositive pe hc f,f,?_,y,z,a.flat,a.upper⟩
  have l := h.countEq; rw [g] at l
  exact zle_antisymm (zle_of_mul_le_mul_left (by decide : (0:Int) < 2) (zle_of_eq l))
    (zle_of_mul_le_mul_left (by decide : (0:Int) < 2) (zle_of_eq l.symm))

theorem Border.ineq (h : Border C d b p t m e j k s) :
    2*57+d+b+m ≤ 54+3*k ∧ 3*57+b ≤ 54+3*k+2*(p+3*t) := by
  have u := h.first
  have v := h.second
  rw [h.countEq,← h.total] at u v
  exact ⟨zle_of_mul_le_mul_left (by decide : (0:Int) < 2) (by zlin u),
    zle_of_mul_le_mul_left (by decide : (0:Int) < 2) (by
      zlin zadd_le_add v (zmul_le_mul_left (by decide : (0:Int) ≤ 6) h.nonneg.2.2.2.1))⟩

theorem Border.four (h : Border C d b p t m e j k s) : 4 ≤ s ∧ 22 ≤ p+3*t := by
  have q : ∀ K L : Int, k ≤ K → p+3*t ≤ L → 3*K+2*L+54 < 3*57+5 → False := by
    intro K L a b' g
    exact znot_lt_of_le (show 3*57+5 ≤ 3*K+2*L+54 by
      zlin zadd_le_add (zadd_le_add h.ineq.2 h.b5)
        (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 3) a)
          (zmul_le_mul_left (by decide : (0:Int) ≤ 2) b'))) g
  have z : ∀ S K : Int, S ≤ s → K+2*S=34 → k ≤ K := by
    intro S K f g
    have v := h.bound; rw [← g] at v
    zlin zadd_le_add v (zmul_le_mul_left (by decide : (0:Int) ≤ 2) f)
  have four : 4 ≤ s := by
    rcases zle_or_lt s 2 with l|l
    · have i : 2*(p+3*t)+1 ≤ 9 := h.cap 2 l
      exact False.elim (q _ 4 (z 0 34 h.nonneg.2.2.2.2.2.2.2 rfl)
        (zle_of_mul_le_mul_left (by decide : (0:Int) < 2) (by zlin i)) (by decide))
    rcases zle_or_lt s 3 with a|a
    · have i : 2*(p+3*t)+1 ≤ 27 := h.cap 3 a
      exact False.elim (q _ 13 (z 3 28 (zadd_one_le_of_lt l) rfl)
        (zle_of_mul_le_mul_left (by decide : (0:Int) < 2) (by zlin i)) (by decide))
    exact zadd_one_le_of_lt a
  refine ⟨four,?_⟩
  rcases zle_or_lt (p+3*t) 21 with a|a
  · exact False.elim (q _ _ (z _ 26 four rfl) a (by decide))
  exact zadd_one_le_of_lt a
end
end GramSpace
#print axioms GramSpace.Piece.tailEdges
#print axioms GramSpace.Forest.tailEdges
#print axioms GramSpace.peelPositive
#print axioms GramSpace.makeBorder
#print axioms GramSpace.Border.ineq
#print axioms GramSpace.Border.four

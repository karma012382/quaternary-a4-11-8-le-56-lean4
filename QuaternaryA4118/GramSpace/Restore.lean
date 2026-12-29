import QuaternaryA4118.GramSpace.Route
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace GramSpace
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling
noncomputable section

variable {C B : Code} {d b p t m e j k s : Int} {D U : List PV} {R T : List V}

theorem afterFirst (hc : Valid C) (pe : Peel 3 C B d b) (q : 4 ≤ d)
    (c : Center108 C) :
    ∃ A x, Valid A ∧ x ∈ A ∧ B = Drop A x ∧ Sub A C ∧ 3 ≤ deg A x ∧
      (d-1)*(deg A x-3) ≤ b-5 ∧ (∀ y, y ∈ A → deg A y ≤ deg A x) := by
  cases pe with
  | stop => exact absurd q (by decide)
  | @step C B x d b hx lo top next =>
    obtain ⟨o,ho,_,_,_,_,alt⟩ := c
    have v : 8 ≤ deg C o := by
      rcases alt with ⟨_,_,l⟩|⟨_,_,l⟩
      · exact l
      exact zle_trans (by decide) l
    have pos : 0 < d := by
      apply zlt_of_add_one_le
      zlin zle_trans (by decide : (2:Int) ≤ 4) q
    obtain ⟨A,y,a,hy,u,l,g,r,f,_⟩ := next.last (isDrop hc x) pos
    exact ⟨A,y,a,hy,u,fun _ h => subDrop (f _ h),l,by zlin zadd_le_add g (zle_trans v (top o ho)),r⟩

def FirstReturn (C B : Code) (d b L : Int) : Prop :=
  ∃ A x, Valid A ∧ x ∈ A ∧ B = Drop A x ∧ Sub A C ∧ 3 ≤ deg A x ∧
    (d-1)*(deg A x-3) ≤ b-5 ∧ deg A x ≤ 4 ∧ (5 ≤ d → deg A x = 3) ∧
    22 ≤ L-2*deg A x ∧ (∀ y, y ∈ A → deg A y ≤ deg A x)

theorem restore (hc : Valid C) (pe : Peel 3 C B d b) (c : Center108 C)
    (q : Seven d b p t m) : FirstReturn C B d b (p+3*t) := by
  obtain ⟨A,x,a,hx,u,f,l,g,r⟩ := afterFirst hc pe q.1 c
  obtain ⟨v,w,_,mn,bv,tv,pv⟩ := q
  have b8 : b ≤ 8 := by rw [bv]; zlin zadd_le_add v mn
  have z : 3*(deg A x-3) ≤ 3 := by
    have z0 : 0 ≤ deg A x-3 := by zlin l
    exact zle_trans (zmul_le_mul_right z0 (show 3 ≤ d-1 by zlin v))
      (zle_trans g (by zlin b8))
  have y : deg A x ≤ 4 := zle_of_mul_le_mul_left (by decide : (0:Int) < 3) (by zlin z)
  have eq : 5 ≤ d → deg A x = 3 := by
    intro o
    have i : b ≤ 7 := by rw [bv]; zlin zadd_le_add o mn
    rcases zle_or_lt (deg A x) 3 with j|j
    · exact zle_antisymm j l
    have h : 3 ≤ b-5 := zle_trans (by
      zlin zmul_le_mul_left (by decide : (0:Int) ≤ 3) (zadd_one_le_of_lt j))
        (zle_trans (zmul_le_mul_right (show 0 ≤ deg A x-3 by zlin l) (show 3 ≤ d-1 by zlin v)) g)
    exact False.elim (absurd (show (8:Int) ≤ 7 by zlin zadd_le_add h i) (by decide))
  refine ⟨A,x,a,hx,u,f,l,g,y,eq,?_,r⟩
  rw [pv,tv]
  rcases zle_or_lt d 4 with h|h
  · zlin zadd_le_add mn (zmul_le_mul_left (by decide : (0:Int) ≤ 2)
      (zadd_le_add (zle_trans h (by decide : (4:Int) ≤ 6)) y))
  rw [eq (zadd_one_le_of_lt h)]
  zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) w)
    (zmul_le_mul_left (by decide : (0:Int) ≤ 3) mn)

end
end GramSpace
#print axioms GramSpace.afterFirst
#print axioms GramSpace.restore

import QuaternaryA4118.GramSpace.Edge
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace GramSpace
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling
noncomputable section

variable {C B : Code} {d b p t m e j k s : Int} {D U : List PV} {R T : List V}

theorem Border.budget (h : Border C d b p t m e j k s) :
    3*(p+t+m-j) = 60+d+b+m+e-3*j ∧
    p+3*t = 2*57-2*d-3*(p+t+m-j)+m-3*j := by
  have a := h.massEq
  have u := h.total
  constructor
  · rw [show (60:Int) = 2*57-54 by rfl,a,u]; ring
  · rw [a]; ring

theorem Border.k22 (h : Border C d b p t m e j k s) :
    22 ≤ p+t+m-j := by
  apply zle_of_mul_le_mul_left (by decide : (0:Int) < 3)
  rw [h.budget.1]
  zlin zadd_le_add (zadd_le_add h.d1 h.b5) (zadd_le_add h.nonneg.2.2.2.2.1 h.edges)

theorem Border.six (h : Border C d b p t m e j k s) (a : 6 ≤ s) :
    s = 6 ∧ k = 22 ∧ d = 1 ∧ b = 5 ∧ m = 0 ∧ e = 0 ∧ p+3*t = 46 := by
  have v := zle_trans h.k22 h.lower
  have r := zle_antisymm (show k ≤ 22 by
    zlin zadd_le_add h.bound (zmul_le_mul_left (by decide : (0:Int) ≤ 2) a)) v
  have u : s ≤ 6 := zle_of_mul_le_mul_left (by decide : (0:Int) < 2)
    (by zlin zadd_le_add h.bound v)
  have z := h.ineq.1; rw [r] at z
  have g := h.nonneg.2.2.2.2.1
  have f := zle_antisymm (show d ≤ 1 by zlin zadd_le_add (zadd_le_add z h.b5) g) h.d1
  have b' := zle_antisymm (show b ≤ 5 by zlin zadd_le_add (zadd_le_add z h.d1) g) h.b5
  have n := zle_antisymm (show m ≤ 0 by zlin zadd_le_add (zadd_le_add z h.d1) h.b5) g
  have l := zle_antisymm (show e ≤ 0 by rw [← n]; exact h.cost) h.nonneg.2.2.2.2.2.1
  have t := h.total; rw [f,b',l] at t
  exact ⟨zle_antisymm u a,r,f,b',n,l,by lin_eq t.symm⟩



def Seven (d b p t m : Int) : Prop :=
  4 ≤ d ∧ d+m ≤ 7 ∧ 8+m ≤ 2*d ∧ 0 ≤ m ∧
  b = 12-d-m ∧ t = 9-d+m ∧ p = 15+d-2*m

theorem Border.seven (h : Border C d b p t m e j k s) (a : 5 ≤ s) (l : p+3*t ≤ 34) :
    k = 24 ∧ e = 0 ∧ j = 0 ∧ Seven d b p t m := by
  have v : k ≤ 24 := by
    zlin zadd_le_add h.bound (zmul_le_mul_left (by decide : (0:Int) ≤ 2) a)
  have u := zle_trans h.lower v
  have y := h.budget.2
  have i := zle_of_eq y.symm
  have q : 4 ≤ d := zle_of_mul_le_mul_left (by decide : (0:Int) < 2) (by
    zlin zadd_le_add (zadd_le_add i l) (zadd_le_add h.points (zmul_le_mul_left (by decide : (0:Int) ≤ 3) u)))
  have r : d+m ≤ 7 := by
    zlin zadd_le_add (zadd_le_add h.ineq.1 h.b5) (zmul_le_mul_left (by decide : (0:Int) ≤ 3) v)
  have m3 : m ≤ 3 := by zlin zadd_le_add q r
  have e0 : e = 0 := by
    rcases h.cost2 with g|g
    · exact g
    have f := h.shortRank (zle_trans h.cost m3)
    have z : p+t+m ≤ 24 := by zlin zadd_le_add f (zmul_le_mul_left (by decide : (0:Int) ≤ 2) a)
    have eq : 3*(p+t+m) = 60+d+b+m+e := by lin_eq h.budget.1
    have x := zmul_le_mul_left (by decide : (0:Int) ≤ 3) z
    rw [eq] at x
    exact False.elim (absurd (show (1:Int) ≤ 0 by
      zlin zadd_le_add (zadd_le_add x (zadd_le_add q h.b5)) (zadd_le_add g (zle_trans g h.cost))) (by decide))
  have j0 : j = 0 := by
    have z := h.edges; rw [e0] at z
    exact zle_antisymm (zle_of_mul_le_mul_left (by decide : (0:Int) < 3) z) h.nonneg.2.2.2.2.2.2.1
  have x := h.budget.1
  have mn := h.nonneg.2.2.2.2.1
  have eq : p+t+m-j = 24 := by
    rcases zle_or_lt (p+t+m-j) 23 with z|z
    · have f := zmul_le_mul_left (by decide : (0:Int) ≤ 3) z
      rw [x] at f
      have g : d ≤ 4 := by zlin zadd_le_add (zadd_le_add f h.b5) (zadd_le_add mn h.edges)
      exact False.elim (absurd (show (3:Int) ≤ 0 by
        zlin zadd_le_add (zadd_le_add (zadd_le_add i l) h.points)
          (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) g)
            (zmul_le_mul_left (by decide : (0:Int) ≤ 3) z))) (by decide))
    exact zle_antisymm u (zadd_one_le_of_lt z)
  have k' := zle_antisymm v (zle_trans (zle_of_eq eq.symm) h.lower)
  rw [eq,e0,j0] at x
  rw [eq,j0] at y
  rw [j0] at eq
  have f : p = 24-t-m := by lin_eq eq
  have c := h.massEq; rw [f] at c
  have t' : t = 9-d+m := by lin_eq c.symm
  exact ⟨k',e0,j0,q,r,by rw [y] at l; zlin l,mn,by lin_eq x.symm,t',by rw [f,t']; ring⟩
end
end GramSpace
#print axioms GramSpace.Border.budget
#print axioms GramSpace.Border.k22
#print axioms GramSpace.Border.six
#print axioms GramSpace.Border.seven

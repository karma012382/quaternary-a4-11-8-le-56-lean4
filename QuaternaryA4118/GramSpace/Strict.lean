import QuaternaryA4118.GramSpace.Flat
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace GramSpace
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling
noncomputable section

variable {C B : Code} {d b p t m e j k s : Int} {D U : List PV} {R T : List V}

theorem Census.five (h : Census C d b p t m e j k s) (q : 25 ≤ k) : 5 ≤ d+m := by
  have a : 2*p+3*t ≤ 52 := by
    rcases zle_or_lt (p+3*t) 26 with t'|t'
    · zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) t')
        (zmul_le_mul_left (by decide : (0:Int) ≤ 3) h.nonneg.2.2.2.1)
    exact h.limit q (zadd_one_le_of_lt t')
  zlin zadd_le_add a (zle_of_eq h.massEq)

theorem Census.middle (h : Census C d b p t m e j k s) (low : count C ≤ 82+2*b) :
    k = 26 ∧ s = 4 ∧ p+t+m-j = 26 ∧ d+m = 5 ∧ e = 3*j ∧ j ≤ 1 := by
  obtain ⟨v,_,_,u,w,_,_,_⟩ := h.nonneg
  have small : k ≤ 26 ∧ 4 ≤ s := by
    rcases h.split with a|⟨a,l⟩
    · exact a
    have z := zle_trans h.second low
    have r := zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 6) a)
      (zmul_le_mul_left (by decide : (0:Int) ≤ 4) l)
    exact False.elim (absurd (show (4:Int) ≤ 0 by
      zlin zadd_le_add (zadd_le_add r z) (zmul_le_mul_left (by decide : (0:Int) ≤ 6) u)) (by decide))
  have a : 2*57+d+m+(e-3*j) ≤ 41+3*(p+t+m-j) := by
    rw [h.countEq] at low
    rw [h.massEq]
    exact zle_of_mul_le_mul_left (by decide : (0:Int) < 2) (by zlin low)
  have l : 25 ≤ k := by
    rcases zle_or_lt k 24 with z|z
    · have g := zmul_le_mul_left (by decide : (0:Int) ≤ 3) (zle_trans h.lower z)
      exact False.elim (absurd (show (1:Int) ≤ 0 by
        zlin zadd_le_add (zadd_le_add g a) (zadd_le_add (zadd_le_add v w) h.edges)) (by decide))
    exact zadd_one_le_of_lt z
  have f := h.five l
  have q : 26 ≤ p+t+m-j :=
    zle_of_mul_le_mul_left (by decide : (0:Int) < 3) (by zlin zadd_le_add (zadd_le_add f a) h.edges)
  have y := zle_antisymm (zle_trans h.lower small.1) q
  have h26 := zle_antisymm small.1 (zle_trans q h.lower)
  rw [y] at a
  have n : d+m ≤ 5 := by zlin zadd_le_add a h.edges
  have g : s ≤ 4 := by
    have b := h.bound; rw [h26] at b
    exact zle_of_mul_le_mul_left (by decide : (0:Int) < 2) (by zlin b)
  refine ⟨h26,zle_antisymm g small.2,y,zle_antisymm n f,
    zle_antisymm (by zlin zadd_le_add a f) h.edges,?_⟩
  rcases zle_or_lt j 1 with z|z
  · exact z
  exact False.elim (absurd (show (6:Int) ≤ 5 by
    zlin zadd_le_add (zadd_le_add n v) (zle_trans (zmul_le_mul_left
      (by decide : (0:Int) ≤ 3) (zadd_one_le_of_lt z)) h.points)) (by decide))

theorem strict (h : Census C d b p t m e j D.length U.length)
    (a : RankData B p t m e j D U R T) : 84+2*b ≤ count C := by
  rcases zle_or_lt (count C) (82+2*b) with g|g
  case inr =>
    rw [h.countEq] at g ⊢
    rcases zle_or_lt (3*d+b+p+3*t+e) (41+b) with v|v
    · exact False.elim (absurd g (znot_lt_of_le (by zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) v)))
    zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt v)
  obtain ⟨_,s,k,_,r,t'⟩ := h.middle g
  have l : e ≤ 3 := by rw [r]; zlin zmul_le_mul_left (by decide : (0:Int) ≤ 3) t'
  have z := a.flat l
  rw [s] at z
  have j0 := zle_antisymm (show j ≤ 0 by zlin zadd_le_add z (zle_of_eq k.symm)) h.nonneg.2.2.2.2.2.2.1
  rw [j0] at r k
  have v : p+t+m = 26 := by lin_eq k
  have u := Int.ofNat.inj (show (U.length:Int) = (↑(4:Nat):Int) from s)
  apply False.elim
  apply a.det r (by rw [s]; decide) (by rw [s,v]; rfl)
  rw [v,u]; exact ⟨13,.inl ⟨rfl,rfl⟩⟩

theorem peel84 (hc : Valid C) (hm : mass C = 57) (pe : Peel 3 C B d b) :
    84+2*b ≤ count C := by
  obtain ⟨_,_,_,_,_,_,_,_,_,a,h⟩ := afterPeel hc hm (no16_of_gap hc hm gap16_closed) pe
  exact strict h a

theorem lower84 (hc : Valid C) (hm : mass C = 57) : 84 ≤ count C := by
  obtain ⟨B,d,b,h⟩ := Peeling.peel 3 C.length hc (zle_refl _)
  obtain ⟨_,_,_,_,v,_⟩ := h.stats hc
  zlin zadd_le_add (peel84 hc hm h) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) v)
end
end GramSpace
#print axioms GramSpace.Census.five
#print axioms GramSpace.Census.middle
#print axioms GramSpace.strict
#print axioms GramSpace.peel84
#print axioms GramSpace.lower84

import QuaternaryA4118.GramSpace.Limit
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace GramSpace
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling
noncomputable section

variable {C : Code} {d b p t m e j k s : Int}

theorem Census.first (h : Census C d b p t m e j k s) :
    2*(2*57+d+b+m-3*k) ≤ count C := by
  rw [h.countEq,h.massEq]
  exact zmul_le_mul_left (by decide : (0:Int) ≤ 2)
    (by zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 3) h.lower) h.edges)

theorem Census.second (h : Census C d b p t m e j k s) :
    2*(3*57+b+3*t-3*k-2*(p+3*t)) ≤ count C := by
  rw [h.countEq,h.massEq]
  exact zmul_le_mul_left (by decide : (0:Int) ≤ 2)
    (by zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 3) h.lower) h.edges)

theorem Census.split (h : Census C d b p t m e j k s) :
    (k ≤ 26 ∧ 4 ≤ s) ∨ (k ≤ 34 ∧ p+3*t ≤ 13) := by
  rcases zle_or_lt s 3 with a|a
  · have u : 2*(p+3*t)+1 ≤ 27 := h.cap 3 a
    have sn := h.nonneg.2.2.2.2.2.2.2
    exact .inr ⟨by zlin zadd_le_add h.bound (zmul_le_mul_left (by decide : (0:Int) ≤ 2) sn),
      zle_of_mul_le_mul_left (by decide : (0:Int) < 2) (by zlin u)⟩
  · have v : 4 ≤ s := zadd_one_le_of_lt a
    exact .inl ⟨by zlin zadd_le_add h.bound (zmul_le_mul_left (by decide : (0:Int) ≤ 2) v),v⟩

theorem Census.pressure (h : Census C d b p t m e j k s) : 82+2*b ≤ count C := by
  obtain ⟨v,_,_,u,w,_⟩ := h.nonneg
  have a : ∀ K L : Int, k ≤ K → p+3*t ≤ L → 41 ≤ 3*57-3*K-2*L → 82+2*b ≤ count C := by
    intro K L r l f
    apply zle_trans _ h.second
    have q := zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 3) r)
      (zmul_le_mul_left (by decide : (0:Int) ≤ 2) l)
    zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_le_add (zadd_le_add q f)
      (zmul_le_mul_left (by decide : (0:Int) ≤ 3) u))
  rcases h.split with ⟨r,_⟩|⟨r,l⟩
  case inr => exact a _ _ r l (by decide)
  rcases zle_or_lt (p+3*t) 26 with l|l
  · exact a _ _ r l (by decide)
  apply zle_trans _ h.first
  rcases zle_or_lt k 24 with z|z
  · zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 6) z)
      (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_le_add (zadd_le_add v w) (by decide : (0:Int) ≤ 1)))
  have y := h.limit (zadd_one_le_of_lt z) (zadd_one_le_of_lt l)
  have g : 5 ≤ d+m := by zlin zadd_le_add y (zle_of_eq h.massEq)
  zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 6) r)
    (zmul_le_mul_left (by decide : (0:Int) ≤ 2) g)

theorem afterPeel {B : Code} (hc : Valid C) (hm : mass C = 57) (no : No16 C)
    (pe : Peel 3 C B d b) : ∃ p t m e j D U R T, RankData B p t m e j D U R T ∧
      Census C d b p t m e j D.length U.length := by
  obtain ⟨hb,_,u,_⟩ := pe.stats hc
  obtain ⟨p,t,m,e,j,D,U,R,T,a⟩ := rankData hb (fun x hx => by zlin zadd_one_le_of_lt (u x hx))
  exact ⟨_,_,_,_,_,_,_,_,_,a,census hc hm no pe a⟩

theorem pressure {B : Code} (hc : Valid C) (hm : mass C = 57) (pe : Peel 3 C B d b) :
    82+2*b ≤ count C := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,c⟩ := afterPeel hc hm (no16_of_gap hc hm gap16_closed) pe
  exact c.pressure

theorem lower82 (hc : Valid C) (hm : mass C = 57) : 82 ≤ count C := by
  obtain ⟨B,d,b,h⟩ := Peeling.peel 3 C.length hc (zle_refl _)
  obtain ⟨_,_,_,_,v,_⟩ := h.stats hc
  zlin zadd_le_add (pressure hc hm h) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) v)
end
end GramSpace
#print axioms GramSpace.Census.first
#print axioms GramSpace.Census.second
#print axioms GramSpace.Census.split
#print axioms GramSpace.Census.pressure
#print axioms GramSpace.afterPeel
#print axioms GramSpace.pressure
#print axioms GramSpace.lower82

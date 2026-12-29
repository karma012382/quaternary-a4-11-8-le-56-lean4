import QuaternaryA4118.Peeling.CenterExact
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Peeling
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells
noncomputable section



structure Trace (C B A : Code) (d b q : Int) (D : List PV) (R T : List V) : Prop where
  high : Peel 3 C B d b
  low : Peel 2 B A q 0
  valid : IsCode 4 11 8 A
  pack : Pack A D R
  signed : Signed R T
  massEq : 57 = d+q+(D.length:Int)+((R.length:Int)-1)
  countEq : count C = 2*(3*d+b+2*q+((R.length:Int)-1))
  excessBound : exc C ≤ 4*d+2*b
  maxBound : ∀ y, y ∈ C → deg C y ≤ 3+b
  pressure : 72+2*(d+b) ≤ count C
  weight : 2*(D.length:Int)+(R.length:Int) ≤ 79

theorem trace_exists {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) :
    ∃ B A d b q D R T, Trace C B A d b q D R T := by
  obtain ⟨B,d,b,h⟩ := peel 3 C.length hc (zle_refl _)
  obtain ⟨hb,_,m,_,_,a,e,u⟩ := h.stats hc
  obtain ⟨A,q,r,l⟩ := peel 2 B.length hb (zle_refl _)
  have z := l.cap hb (M:=2) (fun x hx => by zlin zadd_one_le_of_lt (m x hx))
  obtain ⟨ha,_,y,_,rn,c,f,_⟩ := l.stats hb
  have r0 := zle_antisymm (show r ≤ 0 by zlin z) rn
  rw [r0] at l f
  obtain ⟨D,R,T,p,s,v,w⟩ := matching A.length ha (zle_refl _) y
  refine ⟨B,A,d,b,q,D,R,T,h,l,ha,p,s,?_,?_,h.excess_bound hc,u,h.lower hc hm,signed_weight s p⟩
  · rw [hm,c,v] at a; lin_eq a
  · rw [e,f,w]; ring

def Charges (C : Code) : Prop :=
  (∃ m : Int, count C = 2*m) ∧ (∃ w : Int, W2 C = 2*w) ∧
  72 ≤ count C ∧ 0 ≤ W2 C ∧ count C ≤ 88+4*cc C-W2 C ∧
  (∀ i b, i < 11 → b < 4 → size C i b = 12 → 40 ≤ count (omitCell C i b)) ∧
  ∃ B A d b q D R T, Trace C B A d b q D R T

theorem charges {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C) :
    Charges C :=
  ⟨count_even hc,W2_even C,lower72 hc hm,W2_nonneg hc hm hn,count_le hc hm hn,fun _ _ hi hb => outside12 hc hm hi hb,trace_exists hc hm⟩

def Low104 : Prop := ∀ C : Code, IsCode 4 11 8 C → mass C = 57 → No16 C →
  Charges C → count C ≤ 104 → False

def Edge106 : Prop := ∀ C : Code, IsCode 4 11 8 C → mass C = 57 → No16 C →
  Charges C → count C = 106 →
  (∃ o, o ∈ C ∧ (∀ x, x ∈ C → tx C x ≤ tx C o) ∧ Profile106 (cc C) (W2 C) (tx C o)) → False

def Edge108 : Prop := ∀ C : Code, IsCode 4 11 8 C → mass C = 57 → No16 C →
  Charges C → count C = 108 → Border108 C → Center108 C → False

def Remaining : Prop := Low104 ∧ Edge106 ∧ Edge108

instance n104 (ρ : List Int) : Reify ρ (104 : Int) (.num 104) ρ := reifyNum ρ 104

theorem split_count {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) :
    count C ≤ 104 ∨ count C = 106 ∨ count C = 108 := by
  obtain ⟨m,h⟩ := count_even hc
  have a := upper108 hc hm
  rw [h] at a ⊢
  rcases zle_or_lt m 52 with b|b
  · exact .inl (by zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) b)
  rcases zle_or_lt m 53 with c|c
  · exact .inr (.inl (by rw [zle_antisymm c (show 53 ≤ m from zadd_one_le_of_lt b)]; rfl))
  exact .inr (.inr (zle_antisymm a (by zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt c))))

theorem gapRank_of_remaining (h : Remaining) : ColumnLoss.GapRank := by
  intro C hc hm hn _
  have a := charges hc hm hn
  rcases split_count hc hm with g|g|g
  · exact h.1 C hc hm hn a g
  · exact h.2.1 C hc hm hn a g (profile106 hc hm hn g)
  · exact h.2.2 C hc hm hn a g (border108 hc hm hn g) (center108 hc hm hn g)

theorem a4_11_8_le_56_of_remaining (h : Remaining) : ColumnLoss.Target :=
  LargeCells.a4_11_8_le_56_of_gapRank (gapRank_of_remaining h)

theorem remaining_iff_gapRank : Remaining ↔ ColumnLoss.GapRank := by
  refine ⟨gapRank_of_remaining,fun h => ?_⟩
  have u := fun (C : Code) (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C) =>
    h C hc hm hn (.inl (zle_trans (upper108 hc hm) (by decide)))
  exact ⟨fun C hc hm hn _ _ => u C hc hm hn,
    fun C hc hm hn _ _ _ => u C hc hm hn,fun C hc hm hn _ _ _ _ => u C hc hm hn⟩

#check Peeling.upper108
#check Peeling.border108
#check Peeling.center108
#check Peeling.small_center108
#check Peeling.remaining_iff_gapRank
#check Peeling.a4_11_8_le_56_of_remaining

end
end Peeling
#print axioms Peeling.trace_exists
#print axioms Peeling.charges
#print axioms Peeling.split_count
#print axioms Peeling.gapRank_of_remaining
#print axioms Peeling.a4_11_8_le_56_of_remaining
#print axioms Peeling.remaining_iff_gapRank

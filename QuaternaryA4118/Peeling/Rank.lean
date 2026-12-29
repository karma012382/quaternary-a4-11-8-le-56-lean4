import QuaternaryA4118.LargeCells.Main
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Peeling
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells
noncomputable section

 
theorem count_even {C : Code} (hc : IsCode 4 11 8 C) : ∃ e : Int, count C = 2*e := by
  induction C with
  | nil => exact ⟨0,rfl⟩
  | cons x L ih =>
    obtain ⟨e,h⟩ := ih hc.2
    have d : count (x::L) = 2*deg L x + count L := by
      change irr x x + deg L x + lsum L (fun y => irr y x + deg L y) = _
      rw [zeroSelf,lsum_add,lsum_congr' (fun y => iSym y x)]
      unfold count deg; ring
    exact ⟨deg L x + e,by rw [d,h]; ring⟩

theorem round110 {C : Code} (hc : IsCode 4 11 8 C) (u : count C ≤ 111) :
    count C ≤ 110 := by
  obtain ⟨e,h⟩ := count_even hc
  rw [h] at u ⊢
  rcases zle_or_lt e (11*5) with v|v
  · zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) v
  · exact absurd (zle_trans (zmul_le_mul_left (by decide : (0:Int) ≤ 2)
      (zadd_one_le_of_lt v)) u) (by decide)

theorem doubleLadder {D U : List PV} (hd : Ladder prodV D) (hu : Ladder prodV U)
    (iso : ∀ p, p ∈ U → ∀ q, q ∈ U → Orth p.1 q.1)
    (orth : ∀ p, p ∈ U → ∀ q, q ∈ D → Orth p.1 q.1 ∧ Orth p.1 q.2) :
    ∃ L : List PV, Ladder prodV L ∧ (L.length:Int) = (D.length:Int) + 2*(U.length:Int) ∧
      (∀ z : V, (∀ q, q ∈ D → Orth z q.1 ∧ Orth z q.2) →
        (∀ p, p ∈ U → Orth z p.1 ∧ Orth z p.2) →
        ∀ q, q ∈ L → Orth z q.1 ∧ Orth z q.2) := by
  induction U with
  | nil => exact ⟨D,hd,by change (D.length:Int) = (D.length:Int) + 2*0; ring,fun _ h _ => h⟩
  | cons p U ih =>
    obtain ⟨L,l,len,ext⟩ := ih hu.2.2 (fun q hq w hw => iso q (.tail _ hq) w (.tail _ hw))
      (fun q hq => orth q (.tail _ hq))
    have a := ext p.1 (orth p (.head _)) (fun q hq => ⟨iso p (.head _) q (.tail _ hq),hu.2.1 q hq⟩)
    have e : ¬ Tri (prodV p.1 p.2) := hu.1
    refine ⟨p :: (L ++ [(p.2,p.1)]),⟨e,?_,snoc L (p.2,p.1) l
      (by change ¬ Tri (prodV p.2 p.1); rw [symmetric]; exact e)
      (fun q hq => symO (a _ hq).1)⟩,?_,?_⟩
    · intro q hq
      rcases last_mem L (p.2,p.1) q hq with b|b
      · exact (a _ b).2
      · rw [b]; exact iso _ (.head _) _ (.head _)
    · rw [List.length_cons,appendOne,Int.natCast_succ,Int.natCast_succ,len,
        List.length_cons,Int.natCast_succ]; ring
    · intro z hz w q hq
      cases hq with
      | head => exact w _ (.head _)
      | tail _ hq =>
        rcases last_mem L (p.2,p.1) q hq with b|b
        · exact ext _ hz (fun u h => w _ (.tail _ h)) q b
        · rw [b]; exact ⟨(w _ (.head _)).2,(w _ (.head _)).1⟩



theorem rank34 {D U : List PV} (hd : Ladder prodV D) (hu : Ladder prodV U)
    (iso : ∀ p, p ∈ U → ∀ q, q ∈ U → Orth p.1 q.1)
    (orth : ∀ p, p ∈ U → ∀ q, q ∈ D → Orth p.1 q.1 ∧ Orth p.1 q.2) :
    (D.length:Int) + 2*(U.length:Int) ≤ 34 := by
  obtain ⟨L,l,len,_⟩ := doubleLadder hd hu iso orth
  rw [← len]; exact ladder_bound L l

instance n83 (ρ : List Int) : Reify ρ (83 : Int) (.num 83) ρ := reifyNum ρ 83
instance n164 (ρ : List Int) : Reify ρ (164 : Int) (.num 164) ρ := reifyNum ρ 164

 
theorem base64 {C : Code} (hc : IsCode 4 11 8 C) :
    4*mass C ≤ count C + 164 := by
  obtain ⟨D,R,h,_⟩ := packingPlus C.length hc (zle_refl _)
  have ext := fun (n : Nat) => grow n R h.sep h.isot D h.diag (fun u hu v hv p hp =>
    ⟨difO (h.ortho u hu p hp).1 (h.ortho v hv p hp).1,
     difO (h.ortho u hu p hp).2 (h.ortho v hv p hp).2⟩)
  have u : 2*(D.length:Int)+(R.length:Int) ≤ 83 := by
    rcases zle_or_lt (R.length:Int) 15 with a|a
    · zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (ladder_bound _ h.diag)) a
    have b : (D.length:Int)+2*(2+1) ≤ 34 := ext 2 (zlt_of_le_of_lt (by decide) a)
    rcases zle_or_lt (R.length:Int) 27 with c|c
    · zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) b) c
    have d : (D.length:Int)+2*(3+1) ≤ 34 := ext 3 c
    zlin zadd_le_add (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 3) d) h.size) (by decide : (0:Int) ≤ 4)
  zlin zadd_le_add h.weight (zmul_le_mul_left (by decide : (0:Int) ≤ 2) u)

theorem lower64 {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) :
    64 ≤ count C := by
  have h := base64 hc
  rw [hm] at h; zlin h

end
end Peeling
#print axioms Peeling.count_even
#print axioms Peeling.round110
#print axioms Peeling.doubleLadder
#print axioms Peeling.rank34
#print axioms Peeling.base64
#print axioms Peeling.lower64

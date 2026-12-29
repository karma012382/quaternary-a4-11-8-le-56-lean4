import QuaternaryA4118.Peeling.Clean
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Peeling
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells
noncomputable section

theorem no_shared_six {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    (co : cc C = 6) (w : W2 C ≤ 2) {o : W} (ho : o ∈ C)
    (u : ∀ x, x ∈ C → diag o x = 0 → tx C x ≤ 2) {k b j e : Nat} (a : Clean C k b)
    (d : Light C j e) (ne : j ≠ k) : False := by
  have r := zadd_le_add (a.light.rem hc hm hn co w) (d.rem hc hm hn co w)
  have globalW : lsum C (remW C) ≤ 14 := by
    have v := lsum_le (L:=C) (fun x hx => (rem_bounds u co hx).2)
    have t : lsum C (diag o) = 1 := lsum_diag_one hc ho
    rw [lsum_sub,lsum_mul,t,show lsum C (fun x => tx C x*(tx C x-2)) = BB C from rfl,
      BB_eq,co] at v
    zlin zadd_le_add v w
  have add : lsum (cell C k b) (remW C) + lsum (cell C j e) (remW C) ≤
      lsum C (remW C) + size (cell C k b) j e + 5*lsum C (diag o) := by
    rw [size2]
    unfold cell
    rw [filterSum,filterSum,← lsum_add,← lsum_mul,← lsum_add,← lsum_add]
    apply lsum_le; intro x hx
    have t : 0 ≤ 5*diag o x := zmul_nonneg (by decide) (ind_nonneg _)
    cases Nat.beq (coord k x) b <;> cases Nat.beq (coord j x) e
    · rw [ind_false]; zlin zadd_le_add (rem_nonneg C x) t
    · rw [ind_false,ind_true]; zlin t
    · rw [ind_false,ind_true]; zlin t
    · rw [ind_true]; zlin (rem_bounds u co hx).1
  rw [show lsum C (diag o) = 1 from lsum_diag_one hc ho] at add
  have sz := (cell3 a.hk a.z d.hk ne d.hb).2
  exact absurd (show (24:Int) ≤ 23 by zlin zadd_le_add (zle_trans r add) (zadd_le_add globalW sz)) (by decide)

theorem no_six {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    (co : cc C = 6) (w : W2 C ≤ 2) (g : 110 ≤ count C) {o : W} (ho : o ∈ C)
    (u : ∀ x, x ∈ C → diag o x = 0 → tx C x ≤ 2) : False := by
  obtain ⟨k,b,j,e,a,d,ne⟩ := two_clean hc hm hn co g
  exact no_shared_six hc hm hn co w ho u a d.light ne

theorem no_shape112 {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    (s : Shape112 C) : False := by
  obtain ⟨g,co,w,o,ho,_,u⟩ := s
  exact no_six hc hm hn co (by rw [w]; decide) (by rw [g]; decide) ho u

theorem triple_weight {C : Code} {x : W} (h : tx C x ≤ 3) :
    tx C x*(tx C x-2) ≤ rich C 1 x := by
  rcases zle_or_lt (tx C x) 2 with v|v
  · exact zle_trans (zmul_nonpos_left (tx_nonneg C x) (by zlin v))
      (zmul_nonneg (ind_nonneg _) (tx_nonneg C x))
  · have e := zle_antisymm h (show 3 ≤ tx C x from zadd_one_le_of_lt v)
    rw [mark_hit (p:=1) e,e]; decide

instance n67 (ρ : List Int) : Reify ρ (67 : Int) (.num 67) ρ := reifyNum ρ 67

theorem no_eight {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    (co : cc C = 8) (w : W2 C ≤ 11) {o : W} (ho : o ∈ C) (to' : tx C o = 8) : False := by
  obtain ⟨k,hk,nk⟩ := notC_exists (show cc C < 11 by rw [co]; decide)
  have s := disjoint_sum hc hm hn hc (fun _ h => h) hk nk (p:=1) (fun _ _ _ _ => .inl rfl)
    (by rw [co]; exact zlt_of_le_of_lt w (by decide))
  have v : BB C ≤ lsum C (rich C 1) + 48*lsum C (diag o) := by
    unfold BB; rw [← lsum_mul,← lsum_add]
    apply lsum_le; intro x hx
    rcases ind_cases (Nat.beq (AqIV.hd o x) 0) with ⟨_,a⟩|⟨_,a⟩
    · have z : diag o x = 0 := a
      have f : Far 8 o x := by
        rcases code_two hc o ho x hx with e|e
        · unfold diag at z; rw [e,nbeq_refl,ind_true] at z; exact absurd z (by decide)
        · exact e
      have p := tx_pair C o x (low f)
      rw [co,to'] at p; rw [z]
      zlin triple_weight (show tx C x ≤ 3 by zlin p)
    · rw [show diag o x = 1 from a]
      have l := tx_le_cc C x
      rw [co] at l
      have r : 0 ≤ rich C 1 x := zmul_nonneg (ind_nonneg _) (tx_nonneg C x)
      zlin zadd_le_add r (zmul_nonneg (zsub_nonneg l)
        (show 0 ≤ tx C x+6 by zlin zadd_le_add (tx_nonneg C x) (by decide : (0:Int) ≤ 6)))
  rw [BB_eq,co,show lsum C (diag o) = 1 from lsum_diag_one hc ho] at v
  rw [co] at s
  exact absurd (show (72:Int) ≤ 67 by zlin zadd_le_add v (zadd_le_add s w)) (by decide)

end
end Peeling
#print axioms Peeling.no_shared_six
#print axioms Peeling.no_six
#print axioms Peeling.no_shape112
#print axioms Peeling.triple_weight
#print axioms Peeling.no_eight

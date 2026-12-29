import QuaternaryA4118.Peeling.Probe
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Peeling
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells
noncomputable section

def Bextra (C : Code) (o : W) (i : Nat) := (1-cind C i)*(size C i (coord i o)-13)
def Bpair (C : Code) (o : W) (i j : Nat) :=
  (1-cind C i)*(1-cind C j)*off i j*(4-size (cell C i (coord i o)) j (coord j o))

theorem tight_center {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    {o : W} (ho : o ∈ C) (to' : tx C o = cc C)
    (eq : count C = 88+4*cc C-W2 C) :
    0 ≤ S 11 (Bextra C o) ∧ 0 ≤ S 11 (fun i => S 11 (Bpair C o i)) ∧
    2*deg C o = 2*cc C+W2 C+(cc C-6)*(11-cc C)+2*S 11 (Bextra C o)+
      S 11 (fun i => S 11 (Bpair C o i)) := by
  have cl := fun {i} hi ni => (tight_col (k:=i) hc hm hn eq hi ni).2
  refine ⟨?_,?_,?_⟩
  · apply S_nonneg; intro i hi
    unfold Bextra
    cases ci : isC C i with
    | true => unfold cind; rw [ci,ind_true]; exact zle_of_eq (by ring)
    | false =>
      have u := ssingle (c_lt (i:=i) o) (fun b => 15-size C i b) (fun b hb => zsub_nonneg (hn i b hi hb))
      rw [S_sub,S_const,size_sum,hm] at u
      change _ ≤ 4*15-57 at u
      have a : 12 ≤ size C i (coord i o) := by zlin u
      have l := notC_no12 hm (fun b hb => hn i b hi hb) ci (c_lt (i:=i) o)
      have p : 12 < size C i (coord i o) := zlt_of_not_le (fun v => l (zle_antisymm v a))
      exact zmul_nonneg (zsub_nonneg (cind_le_one C i)) (zsub_nonneg (zadd_one_le_of_lt p))
  · apply S_nonneg; intro i hi; apply S_nonneg; intro j hj
    unfold Bpair
    cases ci : isC C i with
    | true => unfold cind; rw [ci,ind_true]; exact zle_of_eq (by ring)
    | false =>
      cases q : Nat.beq j i with
      | true => rw [nbeq_eq q,off_self]; exact zle_of_eq (by ring)
      | false =>
        exact zmul_nonneg (zmul_nonneg (zmul_nonneg (zsub_nonneg (cind_le_one C i))
          (zsub_nonneg (cind_le_one C j))) (off_nonneg i j))
          (zsub_nonneg (cell3 hi (cl hi ci _ (c_lt o)) hj (nbeq_ne q) (c_lt o)).2)
  have each : ∀ i, i < 11 → row (cell C i (coord i o)) o =
      2*cind C i + S 11 (fun j => cco C i j*dl C i j) + (cc C-6)*(1-cind C i) +
      2*Bextra C o i + S 11 (Bpair C o i) := by
    intro i hi
    have h : o ∈ cell C i (coord i o) := mem_lfilter_of _ _ _ ho (nbeq_refl _)
    rw [rowEq hc hi h]
    have pair : S 11 (fun j => off i j * (3-size (cell C i (coord i o)) j (coord j o))) =
        S 11 (fun j => cco C i j*dl C i j) + S 11 (Bpair C o i) -
        S 11 (fun j => (1-cind C i)*(1-cind C j)*off i j) := by
      rw [← S_add,← S_sub]; apply S_congr; intro j hj
      unfold Bpair cco cind
      cases ci : isC C i <;> cases cj : isC C j
      · rw [ind_false]; ring
      · rw [ind_false,ind_true,center_coord to' hj cj,size_symm]
        rw [show size (cell C j (sg C j)) i (coord i o) = 3 from tight_small hi ci (cl hi ci) hj cj (c_lt o)]
        ring
      · rw [ind_false,ind_true,center_coord to' hi ci]
        rw [show size (cell C i (sg C i)) j (coord j o) = 3 from tight_small hj cj (cl hj cj) hi ci (c_lt o)]
        ring
      · rw [ind_true,center_coord to' hi ci,center_coord to' hj cj]
        unfold dl X Y SS; ring
    have f : S 11 (fun j => (1-cind C i)*(1-cind C j)*off i j) = (1-cind C i)*(10-cc C) := by
      have e := S_beq hi (fun j => (1-cind C i)*(1-cind C j))
      rw [S_congr (fun j _ => show (1-cind C i)*(1-cind C j)*off i j =
        (1-cind C i)*(1-cind C j)-ind (Nat.beq j i)*((1-cind C i)*(1-cind C j)) by unfold off; ring),
        S_sub,e,S_mul,S_sub,S_const]
      rw [show (↑(11:Nat):Int) = 11 by rfl]
      unfold cc
      generalize S 11 (cind C) = c
      unfold cind
      cases isC C i <;> simp only [ind_false,ind_true] <;> ring
    rw [pair,f]; unfold Bextra
    cases ci : isC C i with
    | true => rw [center_coord to' hi ci,isC_sg ci,show cind C i = 1 by unfold cind; rw [ci]; rfl]; ring
    | false => rw [show cind C i = 0 by unfold cind; rw [ci]; rfl]; ring
  rw [← row_degree hc ho,S_congr each,S_add,S_add,S_add,S_add,S_mul,S_mul,S_mul,S_sub,S_const]
  rw [show (↑(11:Nat):Int) = 11 by rfl]
  unfold cc W2; ring

def Center108 (C : Code) : Prop :=
    ∃ o, o ∈ C ∧ tx C o = cc C ∧
      0 ≤ S 11 (Bextra C o) ∧ 0 ≤ S 11 (fun i => S 11 (Bpair C o i)) ∧
      2*deg C o = 2*cc C+W2 C+(cc C-6)*(11-cc C)+2*S 11 (Bextra C o)+
        S 11 (fun i => S 11 (Bpair C o i)) ∧
      ((cc C = 6 ∧ W2 C = 4 ∧ 8 ≤ deg C o) ∨ (cc C = 7 ∧ W2 C = 8 ∧ 13 ≤ deg C o))

theorem center108 {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    (g : count C = 108) : Center108 C := by
  obtain ⟨alt,⟨o,ho,t,_⟩,_⟩ := border108 hc hm hn g
  have eq : count C = 88+4*cc C-W2 C := by
    rcases alt with ⟨a,b⟩|⟨a,b⟩ <;> rw [g,a,b] <;> rfl
  obtain ⟨u,v,e⟩ := tight_center hc hm hn ho t eq
  refine ⟨o,ho,t,u,v,e,?_⟩
  have l := zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) u) v
  rcases alt with ⟨c,w⟩|⟨c,w⟩
  · refine .inl ⟨c,w,zle_of_mul_le_mul_left (by decide : (0:Int) < 2) ?_⟩
    rw [e,c,w]; zlin l
  · refine .inr ⟨c,w,zle_of_mul_le_mul_left (by decide : (0:Int) < 2) ?_⟩
    rw [e,c,w]; zlin l

theorem small_center108 {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    (g : count C = 108) (cap : ∀ x, x ∈ C → deg C x ≤ 11) :
    cc C = 6 ∧ W2 C = 4 ∧ ∃ o, o ∈ C ∧ tx C o = 6 ∧ 8 ≤ deg C o ∧
      2*S 11 (Bextra C o)+S 11 (fun i => S 11 (Bpair C o i)) ≤ 6 := by
  obtain ⟨o,ho,t,_,_,e,alt⟩ := center108 hc hm hn g
  rcases alt with ⟨c,w,a⟩|⟨_,_,a⟩
  · refine ⟨c,w,o,ho,t.trans c,a,?_⟩
    have l := zmul_le_mul_left (by decide : (0:Int) ≤ 2) (cap o ho)
    rw [e,c,w] at l; zlin l
  exact absurd (zle_trans a (cap o ho)) (by decide)

end
end Peeling
#print axioms Peeling.tight_center
#print axioms Peeling.center108
#print axioms Peeling.small_center108

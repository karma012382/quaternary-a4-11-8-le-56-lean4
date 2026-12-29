import QuaternaryA4118.Peeling.Triple
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Peeling
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells
noncomputable section



theorem star_hit {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    (co : cc C = 7) (w : W2 C = 8) {o : W} (ho : o ∈ C) (to' : tx C o = 6)
    {j : Nat} (hj : j < 11) (cj : isC C j = true) (mj : coord j o ≠ sg C j)
    {x : W} (hx : x ∈ C) (txe : tx C x = 3) : lab C x j = 1 := by
  have f := far_pair hc o ho x hx (by intro e; rw [e,txe] at to'; exact absurd to' (by decide))
  obtain ⟨k,hk,nk⟩ := notC_exists (show cc C < 11 by rw [co]; decide)
  cases q : Nat.beq (coord j x) (sg C j) with
  | true => unfold lab labB; rw [cj,q]; rfl
  | false =>
    have one : cind C j = 1 := by unfold cind; rw [cj]; rfl
    have zero : lab C o j = 0 := by unfold lab labB; rw [nbeq_false mj,cj]; rfl
    have ne : coord j o ≠ coord j x := by
      intro eq
      have l : S 11 (fun i => lab C o i+lab C x i-cind C i+ind (Nat.beq i j)*2)
          ≤ S 11 (fun i => posEq i o x) := by
        apply S_le; intro i hi
        cases a : Nat.beq i j with
        | true =>
          rw [nbeq_eq a,ind_true,one,zero,show lab C x j = 0 by unfold lab labB; rw [cj,q]; rfl]
          unfold posEq; rw [eq,nbeq_refl,ind_true]; decide
        | false =>
          rw [ind_false]
          rcases lab_cases C x i with b|⟨b,c,_,d⟩
          · rw [b]; zlin zadd_le_add (lab_le_cind C o i) (show 0 ≤ posEq i o x from ind_nonneg _)
          · rw [b,c]
            rcases lab_cases C o i with z|⟨z,_,_,v⟩
            · rw [z]; zlin (show 0 ≤ posEq i o x from ind_nonneg _)
            · unfold posEq; rw [z,d,v,nbeq_refl,ind_true]; decide
      have a : S 11 (fun i => ind (Nat.beq i j)*2) = 2 := S_beq hj (fun _ => 2)
      unfold cc at co; unfold tx at to' txe
      rw [S_add,S_sub,S_add,a,co,txe,to',show S 11 (fun i => posEq i o x) = (ag2 o x:Int) from agS o x] at l
      exact absurd (zle_trans l (zcast_le (low f))) (by decide)
    have v := fee_paid hc hm hn o x hj cj mj true (fun _ => ⟨nbeq_ne q,ne⟩)
    rw [ind_true] at v
    have p := zadd_le_add (basic_bill hc hm hn ho hj cj mj hk nk)
      (basic_bill hc hm hn hx hj cj (nbeq_ne q) hk nk)
    rw [to',txe] at p
    have a : 5 ≤ paid C o x j := by zlin zadd_le_add p v
    have z := ssingle hj (paid C o x) (fun _ he => S_nonneg (fun _ hi => toll_nn hc hm hn _ _ hi he))
    have r := cut_bound hc hm hn o x; rw [w] at r
    exact absurd (zle_trans (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zle_trans a z)) r) (by decide)

theorem star_bound {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    (g : count C = 108) (co : cc C = 7) (w : W2 C = 8)
    {o : W} (ho : o ∈ C) (to' : tx C o = 6) :
    lsum C (rich C 1) ≤ 9 := by
  have u : tx C o < cc C := by rw [to',co]; decide
  obtain ⟨j,hj,r⟩ := some_lt u
  have z : cind C j - lab C o j ≠ 0 := by
    intro eq; have l := zadd_one_le_of_lt r
    exact absurd (show (1:Int) ≤ 0 by zlin zadd_le_add l (zle_of_eq eq)) (by decide)
  obtain ⟨_,_,cj,mj⟩ := (clab_cases C o j).resolve_left z
  obtain ⟨k,hk,nk⟩ := notC_exists (show cc C < 11 by rw [co]; decide)
  have eq : count C = 88+4*cc C-W2 C := by rw [g,co,w]; rfl
  obtain ⟨_,clean⟩ := tight_col hc hm hn eq hk nk
  have v : S 4 (fun e => lsum (cell C k e) (rich C 1)) ≤ S 4 (fun e => 3*(15-size C k e)) := by
    apply S_le; intro e he
    let L := cell C k e
    let A := lfilter (mark C 1) L
    have sub : ∀ x, x ∈ A → x ∈ C ∧ coord k x = e ∧ tx C x = 3 := by
      intro x hx; obtain ⟨a,d⟩ := mem_lfilter (mark C 1) L x hx
      exact ⟨subcell _ _ _ _ a,fixed_cell _ _ _ _ a,of_decide_eq_true d⟩
    have mass1 := thin (isCode_lfilter (mark C 1) (isCell hc k e)) (fun _ => 1)
      (fun _ _ => .inr rfl) (by
        intro x hx y hy f _ _
        obtain ⟨a,d,v⟩ := sub x hx
        obtain ⟨a',d',v'⟩ := sub y hy
        have t := shared_triples hc hm hn a a' f hk nk (d.trans d'.symm) v v' hj
          (star_hit hc hm hn co w ho to' hj cj mj a v)
          (star_hit hc hm hn co w ho to' hj cj mj a' v')
        rw [co,w] at t; exact absurd t (by decide))
    have p : lsum L (rich C 1) = lsum A (tx C) := (filterSum _ _ _).symm
    change lsum L (rich C 1) ≤ _
    rw [p,lsum_congr (g:=fun _ => 3) (fun x hx => (sub x hx).2.2),lsum_const]
    rw [lsum_one] at mass1
    have l : mass A ≤ 15-size C k e := by
      cases v : A with
      | nil => exact zsub_nonneg (hn _ _ hk he)
      | cons x X =>
        obtain ⟨a,d,t⟩ := sub x (by rw [v]; exact .head _)
        have q := force_small hc hn hk nk clean a (zle_of_eq t.symm)
        rw [d] at q
        change mass A ≤ 1 at mass1
        rw [← v]; zlin zadd_le_add mass1 q
    unfold mass at l; zlin zmul_le_mul_left (by decide : (0:Int) ≤ 3) l
  rw [sumCell C k (fun _ => rich C 1),S_mul,S_sub,S_const,size_sum,hm] at v
  exact v

end
end Peeling
#print axioms Peeling.star_hit
#print axioms Peeling.star_bound

import QuaternaryA4118.Peeling.Tight
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Peeling
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells
noncomputable section

theorem shared_triples {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    {x y : W} (hx : x ∈ C) (hy : y ∈ C) (far : Far 8 x y)
    {k : Nat} (hk : k < 11) (nk : isC C k = false) (same : coord k x = coord k y)
    (txe : tx C x = 3) (tye : tx C y = 3)
    {i : Nat} (hi : i < 11) (lx : lab C x i = 1) (ly : lab C y i = 1) :
    4*cc C-18 ≤ W2 C := by
  have e : S 11 (fun j => 1*(cind C j-lab C x j)+cind C j-lab C x j-lab C y j+
      2*(lab C x j*lab C y j)+ind (Nat.beq j k)*1) ≤ S 11 (fun j => paid C x y j+posEq j x y) := by
    apply S_le; intro j hj
    cases a : Nat.beq j k with
    | false =>
      have r := rate hc hm hn hx hy hk nk (p:=1) (.inl rfl) txe tye hj
      rw [a,ind_false] at r; rw [ind_false]; zlin r
    | true =>
      rw [nbeq_eq a,ind_true]
      have z : 0 ≤ paid C x y k := S_nonneg (fun _ hu => toll_nn hc hm hn _ _ hu hk)
      unfold lab labB cind posEq; rw [nk,same,nbeq_refl,ind_true]
      change 1*(0-0)+0-0-0+2*(0*0)+1*1 ≤ paid C x y k+1
      zlin z
  have key : S 11 (fun j => ind (Nat.beq j k)*1) = 1 := S_beq hk (fun _ => 1)
  have a : S 11 (fun j => posEq j x y) = (ag2 x y:Int) := agS x y
  rw [S_add,S_add,S_sub,S_sub,S_add,S_mul,S_sub,S_mul,key,S_add,a] at e
  have t := ssingle hi (fun j => lab C x j * lab C y j)
    (fun j _ => zmul_nonneg (lab_nonneg C x j) (lab_nonneg C y j))
  rw [lx,ly] at t
  unfold tx at txe tye
  rw [txe,tye] at e
  have v : (ag2 x y:Int) ≤ 3 := zcast_le (low far)
  apply zle_trans _ (cut_bound hc hm hn x y)
  unfold cc
  zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2)
    (zadd_le_add (zadd_le_add e v) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) t))

theorem column_disjoint {C L : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    (hl : IsCode 4 11 8 L) (sub : ∀ x, x ∈ L → x ∈ C)
    {k : Nat} (hk : k < 11) (nk : isC C k = false)
    {e : Nat} (fixedL : fixed L k e) (w : W2 C ≤ 4*cc C-20) :
    lsum L (rich C 1) ≤ cc C := by
  let A := lfilter (mark C 1) L
  have r : lsum L (rich C 1) = lsum A (tx C) := (filterSum _ _ _).symm
  rw [r]; unfold tx cc; rw [lsum_S]
  apply S_le; intro i hi
  cases ci : isC C i with
  | false =>
    have z : ∀ x : W, lab C x i = 0 := by intro x; unfold lab labB; rw [ci]; rfl
    rw [lsum_congr' z,lsum_zero]; exact cind_nonneg _ _
  | true =>
    have c : cind C i = 1 := by unfold cind; rw [ci]; rfl
    rw [c]
    apply thin (isCode_lfilter (mark C 1) hl)
    · intro x _
      rcases lab_cases C x i with z|z
      · exact .inl z
      · exact .inr z.1
    · intro x hx y hy far lx ly
      obtain ⟨a,b⟩ := mem_lfilter (mark C 1) L x hx
      obtain ⟨d,e⟩ := mem_lfilter (mark C 1) L y hy
      have z := shared_triples hc hm hn (sub _ a) (sub _ d) far hk nk
        ((fixedL _ a).trans (fixedL _ d).symm) (of_decide_eq_true b) (of_decide_eq_true e) hi lx ly
      exact absurd (show (2:Int) ≤ 0 by zlin zle_trans z w) (by decide)



theorem tight_rich {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    (g : count C = 108) (w : W2 C = 4*cc C-20) {o : W} (ho : o ∈ C) (h3 : 3 ≤ tx C o)
    {k : Nat} (hk : k < 11) (nk : isC C k = false) {a : Int}
    (ac : a = 0 ∨ (a = 1 ∧ tx C o = cc C)) :
    lsum C (rich C 1) ≤ (2-a)*cc C := by
  have eq : count C = 88+4*cc C-W2 C := by rw [g,w]; ring
  obtain ⟨⟨b,h⟩,clean⟩ := tight_col hc hm hn eq hk nk
  let f := fun e => 15-size C k e-ind (Nat.beq e b)
  let v := fun e => f e-ind (Nat.beq e (coord k o))*a
  have f0 : ∀ e, e < 4 → 0 ≤ f e := by
    intro e he; unfold f
    cases p : Nat.beq e b with
    | true => rw [nbeq_eq p,h.sz,ind_true]; decide
    | false => rw [ind_false]; zlin hn k _ hk he
  have f1 : ∀ x, x ∈ C → 3 ≤ tx C x → 1 ≤ f (coord k x) := by
    intro x hx htx; unfold f
    cases p : Nat.beq (coord k x) b with
    | true => rw [nbeq_eq p,h.sz,ind_true]; decide
    | false => rw [ind_false]; zlin force_small hc hn hk nk clean hx htx
  have v0 : ∀ e, e < 4 → 0 ≤ v e := by
    intro e he; unfold v
    cases p : Nat.beq e (coord k o) with
    | false => rw [ind_false]; zlin f0 e he
    | true =>
      rw [nbeq_eq p,ind_true]
      rcases ac with r|⟨r,_⟩
      · rw [r]; zlin f0 _ (c_lt (i:=k) o)
      · rw [r]; zlin f1 o ho h3
  have v1 : ∀ x, x ∈ C → tx C x = 3 → 1 ≤ v (coord k x) := by
    intro x hx htx; unfold v
    have t := f1 x hx (zle_of_eq htx.symm)
    rcases ac with r|⟨r,full⟩
    · rw [r]; zlin t
    cases p : Nat.beq (coord k x) (coord k o) with
    | false => rw [ind_false]; zlin t
    | true =>
      have d : x ∈ Drop C o := by
        apply mem_lfilter_of _ C x hx
        cases z : Nat.beq (AqIV.hd o x) 0 with
        | false => rfl
        | true =>
          have t' := lsum_diag hc x hx (tx C)
          have z' := singleNN ho (f:=fun y => diag x y*tx C y)
            (fun y _ => zmul_nonneg (ind_nonneg _) (tx_nonneg C y))
          change _ ≤ lsum C (fun y => ind (Nat.beq (AqIV.hd x y) 0)*tx C y) at z'
          rw [t',htx,diag,hd_comm,z,ind_true,full] at z'
          have low := W2_nonneg hc hm hn
          rw [w] at low
          exact absurd (show (20:Int) ≤ 12 by zlin zadd_le_add low (zmul_le_mul_left (by decide : (0:Int) ≤ 4) z')) (by decide)
      have l := hit_le hc ho full d
      have z := ssingle hk (fun j => (1-cind C j)*posEq j o x) (fun j _ =>
        zmul_nonneg (zsub_nonneg (cind_le_one C j)) (ind_nonneg _))
      have z' : 1 ≤ outsideHits C o x := by
        unfold outsideHits
        have r' : posEq k o x = 1 := by unfold posEq; rw [nbeq_comm,p]; rfl
        rw [r',show cind C k = 0 by unfold cind; rw [nk]; rfl] at z
        exact z
      rw [htx] at l
      exact absurd (show (4:Int) ≤ 3 by zlin zadd_le_add z' l) (by decide)
  have m : S 4 (fun e => lsum (cell C k e) (rich C 1)) ≤ S 4 (fun e => v e*cc C) := by
    apply S_le; intro e he
    rcases zle_or_lt (v e) 0 with q|q
    · have z : ∀ x, x ∈ cell C k e → rich C 1 x = 0 := by
        intro x hx; unfold rich
        cases r : mark C 1 x with
        | false => rw [ind_false]; ring
        | true =>
          have h := v1 x (subcell _ _ _ x hx) (of_decide_eq_true r)
          rw [fixed_cell _ _ _ _ hx] at h
          exact absurd (zle_trans h q) (by decide)
      rw [lsum_congr z,lsum_zero]; exact zmul_nonneg (v0 e he) (cc_nonneg C)
    · apply zle_trans (column_disjoint hc hm hn (isCell hc k e) (subcell C k e)
        hk nk (fixed_cell C k e) (zle_of_eq w))
      zlin zmul_le_mul_right (cc_nonneg C) (zadd_one_le_of_lt q)
  have n : S 4 v = 2-a := by
    unfold v f
    have p : S 4 (fun e => ind (Nat.beq e b)) = 1 := by
      have h1 := S_beq h.hb (fun _ => 1)
      rw [S_congr (fun e _ => show ind (Nat.beq e b)*1 = ind (Nat.beq e b) by ring)] at h1
      exact h1
    have t : S 4 (fun e => ind (Nat.beq e (coord k o))*a) = a := S_beq (c_lt o) (fun _ => a)
    rw [S_sub,S_sub,S_sub,S_const,size_sum,hm,p,t]; change 4*15-57-1-a = 2-a; ring
  rw [S_mul_right,n,sumCell C k (fun _ => rich C 1)] at m
  exact m

end
end Peeling
#print axioms Peeling.shared_triples
#print axioms Peeling.column_disjoint
#print axioms Peeling.tight_rich

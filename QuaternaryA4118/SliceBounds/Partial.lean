import QuaternaryA4118.SliceBounds.Star
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace SliceBounds
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}


theorem missedDebt (hc : Valid C) (hm : mass C = 57) (hn : No16 C) (c : cc C < 11)
    (hx : x ∈ C) (hi : i < 11) (ci : isC C i = true) (nl : coord i x ≠ sg C i) :
    tx C x-2 ≤ debt C i := by
  obtain ⟨k,hk,nk⟩ := notC_exists c
  have y := basic_bill hc hm hn hx hi ci nl hk nk
  have w := fee_paid hc hm hn x x hi ci nl false (fun e => by cases e)
  refine zle_trans (show tx C x-2 ≤ paid C x x i by rw [ind_false] at w; zlin zadd_le_add y w) ?_
  apply S_le; intro j hj
  change ind _ * ExtremalBand.edge C j i ≤ ExtremalBand.edge C i j
  rw [edgeSym C j i]
  have h : 0 ≤ ExtremalBand.edge C i j := cco_dl_nonneg hc hm hn hi hj
  zlin zmul_le_mul_right h (ind_le_one (arrow C x x j i))

theorem nearCenter (hc : Valid C) (hm : mass C = 57) (hn : No16 C) (g : count C = 106)
    (a : Bare C) (hc6 : cc C ≤ 8) (ho : o ∈ C)
    (t : tx C o+1 = cc C) : False := by
  obtain ⟨j,hj,r⟩ := some_lt (show tx C o < cc C from zlt_of_add_one_le (zle_of_eq t))
  have z : cind C j - lab C o j ≠ 0 := by
    intro eq; have l := zadd_one_le_of_lt r
    exact absurd (show (1:Int) ≤ 0 by zlin zadd_le_add l (zle_of_eq eq)) (by decide)
  obtain ⟨_,_,cj,mj⟩ := (clab_cases C o j).resolve_left z
  have v := missedDebt hc hm hn (zlt_of_le_of_lt hc6 (by decide)) ho hj cj mj
  have u := branchCap hc hm hn a hj
  rw [g,← t] at u
  rw [← t] at hc6
  have h : (12:Int) ≤ 10 := by
    zlin zadd_le_add (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 6) v) u)
      (zmul_le_mul_left (by decide : (0:Int) ≤ 2) hc6)
  exact absurd h (by decide)

theorem sixTriple (h : Top C) (a : Bare C) (c : cc C = 6) (w : W2 C = 6)
    (hx : x ∈ C) (t : tx C x = 3) : False := by
  have l := zle_trans (lam_lb h.hc h.hm h.hn hx) (zle_trans (lam_le_gam h.hc h.hm h.hn x) (h.gam x))
  rw [c,t] at l
  have v : S 11 (fun i => 2*(cind C i-lab C x i)+lab C x i*debt C i) ≤
      S 11 (debt C) := by
    apply S_le; intro i hi
    rcases clab_cases C x i with u|⟨ci,nu,b,n⟩
    · rw [u]; zlin zmul_le_mul_right (h.nonneg hi) (lab_le_one C x i)
    rw [ci,nu]
    have q := missedDebt h.hc h.hm h.hn (by rw [c]; decide) hx hi b n
    rw [t] at q
    rcases zle_or_lt (debt C i) 1 with p|p
    · obtain ⟨j,s⟩ := h.leaf hi (zle_antisymm p q)
      have y := h.tight hi
      rw [s.one] at y
      exact False.elim (a _ _ ⟨h.hc,h.hm,h.hn,hi,s.hj,s.ci,s.cj,s.ne,s.low,zle_trans y (by decide)⟩)
    zlin zadd_one_le_of_lt p
  rw [S_add,S_mul,S_sub,show S 11 (debt C) = 6 from w,
    show S 11 (cind C) = 6 from c,show S 11 (lab C x) = 3 from t] at v
  exact absurd (show (9:Int) ≤ 6 by zlin zadd_le_add l v) (by decide)

theorem fiveSmall (hc : Valid C) (hm : mass C = 57) (hn : No16 C) (g : count C = 106)
    (a : Bare C) (co : cc C = 5) (ma : ∀ x, x ∈ C → tx C x ≤ 2) : False := by
  have w : W2 C = 0 := by
    apply zle_antisymm _ (W2_nonneg hc hm hn)
    unfold W2
    rw [← show S 11 (fun _ => (0:Int)) = 0 by decide]
    apply S_le; intro j hj
    change debt C j ≤ 0
    rcases zle_or_lt (debt C j) 0 with u|u
    · exact u
    have z := branchCap hc hm hn a hj; rw [co,g] at z
    exact absurd (zle_trans (zadd_le_add (zmul_le_mul_left (by decide) (zadd_one_le_of_lt u)) (zle_refl _)) z) (by decide)
  have b : S 11 (fun i => 14+10*cind C i) < S 11 (cost C) := by
    rw [S_add,S_const,S_mul,show S 11 (cind C) = 5 from co,total_cost hc,g]; decide
  obtain ⟨k,hk,l⟩ := some_lt b
  cases nk : isC C k with
  | true =>
    have r := cost_le hc hm hn hk
    unfold cind at r l; rw [nk,ind_true] at r l
    exact absurd l (znot_lt_of_le r)
  | false =>
    unfold cind at l; rw [nk,ind_false] at l
    obtain ⟨b,h⟩ := nearly_full hc hm hn hk nk l
    have r := zle_trans (h.five hc hm hn co w) (in_sub C (remW C) (fun _ _ => rem_nonneg _ _) k b)
    have s := lsum_le (L:=C) (fun x hx => (rem_small (ma x hx)).2)
    have p := BB_eq C; unfold BB at p; rw [co,w] at p
    rw [lsum_sub,lsum_zero,p] at s
    exact absurd (zle_trans r s) (by decide)
end
end SliceBounds
#print axioms SliceBounds.missedDebt
#print axioms SliceBounds.nearCenter
#print axioms SliceBounds.sixTriple
#print axioms SliceBounds.fiveSmall

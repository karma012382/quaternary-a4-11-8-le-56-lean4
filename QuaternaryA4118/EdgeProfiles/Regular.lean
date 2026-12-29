import QuaternaryA4118.EdgeProfiles.Graph
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace EdgeProfiles
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}

theorem regSix (a : Top C) (h : W2 C = 4) : Reg C := by
  intro i hi di
  obtain ⟨j,k,hj,hk,e,u,ne⟩ := twoArcs a hi.1 di
  have p := (full a).1
  have q := p.drop hi.one
  have r := q.drop (keep hj.one e.ne.symm)
  have s := r.drop (keep (keep hk.one u.ne.symm) ne.symm)
  have w := (full a).2.2.trans h
  rw [takeWt hi.1,takeWt hj.1,takeWt hk.1] at w
  have y : debt C i+debt C j+debt C k ≤ 4 := by zlin zadd_le_add (zle_of_eq w) s.sumN
  have l := arcDegree a hj.1 hi.1 e.flip
  have t := arcDegree a hk.1 hi.1 u.flip
  have g := zle_antisymm (by zlin zadd_le_add y (zadd_le_add l t) : debt C i ≤ 2) di
  refine ⟨g,?_⟩
  intro m hm f
  rcases both a hi.1 hj.1 hk.1 e u ne g hm.1 f with z|z
  · rw [z]; exact zle_antisymm (by zlin zadd_le_add y (zadd_le_add di t)) l
  rw [z]; exact zle_antisymm (by zlin zadd_le_add y (zadd_le_add di l)) t

theorem regPairs (a : Top C) (c : cc C = 7) (w : W2 C = 8)
    (ho : o ∈ C) (v : tx C o = cc C) (u : ∀ y, y ∈ Drop C o → tx C y ≤ 2) : Reg C := by
  intro i hi d
  have h : ∀ j, j < 11 → 0 ≤ debt C j-cind C j-ind (Nat.beq j i)*1 := by
    intro j hj
    cases f : Nat.beq j i with
    | true => rw [nbeq_eq f,hi.one,ind_true]; zlin d
    | false =>
      rw [ind_false]
      cases y : isC C j with
      | true => rw [Col.one (C:=C) (i:=j) ⟨hj,y⟩]; zlin a.pairs c ho v u hj y
      | false => unfold cind; rw [y,ind_false]; zlin a.nonneg hj
  have z : S 11 (fun j => debt C j-cind C j-ind (Nat.beq j i)*1) = 0 := by
    rw [S_sub,S_sub,S_beq hi.1 (fun _ => 1),show S 11 (debt C) = 8 from w,
      show S 11 (cind C) = 7 from c]; rfl
  have b := S_zero_each h z hi.1
  rw [nbeq_refl,ind_true,hi.one] at b
  refine ⟨by lin_eq b,?_⟩
  intro j hj e
  have f := S_zero_each h z hj.1
  rw [nbeq_false e.ne.symm,ind_false,hj.one] at f
  lin_eq f


def shift (C : Code) (i j : Nat) (x : W) := off i j*(3-Y C i j (coord j x))
theorem shiftBound (a : Top C) (ci : Col C i) (hj : j < 11) :
    -E C i j ≤ shift C i j x ∧ shift C i j x ≤ E C i j := by
  unfold shift
  cases ne : Nat.beq j i with
  | true => rw [nbeq_eq ne,off_self,show E C i i = 0 from edgeSelf _ _]; constructor <;> exact zle_of_eq (by ring)
  | false =>
    rw [off_ne (nbeq_ne ne),zone_mul]
    rcases edge01 a ci.1 hj with e|e
    · rw [a.flatCell ci.1 hj (nbeq_ne ne) ci.2 e (c_lt x),e]; decide
    obtain ⟨n,_,cj,_,q⟩ := a.ident ci.1 hj (zle_of_eq e.symm)
    rw [show E C i j = 1 from e]
    cases k : Nat.beq (coord j x) (sg C j) with
    | true => rw [nbeq_eq k,show Y C i j (sg C j) = 2 from q]; decide
    | false =>
      obtain ⟨l,t⟩ := Y_bounds a.hc a.hm a.hn ci.1 hj n cj (c_lt x) (nbeq_ne k)
      exact ⟨by zlin t,by zlin zadd_le_add l zzero_le_one⟩

theorem rise (a : Top C) (c : cc C = 7) (w : W2 C = 8) (hx : x ∈ C) (v : tx C x = 3) :
    (∀ i, Col C i → lab C x i = 0 → debt C i = 1) ∧
    (∀ i, Col C i → lab C x i = 1 → changeRow C i x + debt C i = 0) := by
  have lower := lam_lb a.hc a.hm a.hn hx
  rw [c,v] at lower
  have r : ∀ i, i < 11 → 0 ≤ debt C i-lab C x i*debt C i-(cind C i-lab C x i) := by
    intro i hi
    rcases clab_cases C x i with u|⟨ci,li,y,n⟩
    · rw [u]; zlin zmul_le_mul_right (a.nonneg hi) (lab_le_one C x i)
    rw [ci,li]; zlin a.outDegree c hx v hi y n
  have total : S 11 (fun i => debt C i-lab C x i*debt C i-(cind C i-lab C x i)) = 0 := by
    refine zle_antisymm ?_ (S_nonneg r)
    rw [S_sub,S_sub,S_sub,show S 11 (debt C) = 8 from w,show S 11 (cind C) = 7 from c,
      show S 11 (lab C x) = 3 from v]
    zlin zle_trans lower (zle_trans (lam_le_gam a.hc a.hm a.hn x) (a.gam x))
  constructor
  · intro i ci e
    have u := S_zero_each r total ci.1
    rw [e,ci.one] at u; lin_eq u
  let g := fun i j => lab C x i*(E C i j-(cind C j-lab C x j)*(Y C i j (coord j x)-3))
  have nn : ∀ i, i < 11 → ∀ j, j < 11 → 0 ≤ g i j := by
    intro i hi j hj; unfold g
    rcases lab_cases C x i with z|⟨l,_,ci,_⟩
    · rw [z]; exact zle_of_eq (by ring)
    rw [l,zone_mul]
    rcases clab_cases C x j with u|⟨cj,lj,_,_⟩
    · rw [u]; unfold E; zlin a.nn hi hj
    have n : j ≠ i := by intro e; rw [e,l] at lj; exact absurd lj (by decide)
    have q := (shiftBound (x:=x) a ⟨hi,ci⟩ hj).1
    unfold shift at q; rw [off_ne n] at q
    rw [cj,lj]; zlin q
  have s : S 11 (fun i => S 11 (g i)) = 0 := by
    have eq : S 11 (fun i => S 11 (g i)) =
        S 11 (fun i => lab C x i * debt C i) - Lam C x := by
      unfold Lam
      rw [S_congr (f:=fun j => (cind C j-lab C x j)*S 11 (fun i => lab C x i*(Y C i j (coord j x)-3)))
        (fun j _ => (S_mul 11 _ _).symm),S_swap 11 11 (fun j i =>
          (cind C j-lab C x j)*(lab C x i*(Y C i j (coord j x)-3))),← S_sub]
      apply S_congr; intro i _; unfold debt
      rw [← S_mul,← S_sub]; apply S_congr; intro j _; unfold g E ExtremalBand.edge; ring
    refine zle_antisymm ?_ (S_nonneg (fun i hi => S_nonneg (nn i hi)))
    rw [S_sub,S_sub,S_sub,show S 11 (debt C) = 8 from w,show S 11 (cind C) = 7 from c,
      show S 11 (lab C x) = 3 from v] at total
    rw [eq]; zlin zadd_le_add (zle_of_eq total.symm) lower
  intro i ci li
  have z := S_zero_each (fun j hj => S_nonneg (nn j hj)) s ci.1
  unfold changeRow debt; rw [← S_add]; apply S_eq_zero; intro j hj
  have u := S_zero_each (nn i ci.1) z hj
  unfold g E at u; rw [li] at u
  cases h : Nat.beq j i with
  | true => rw [nbeq_eq h,off_self]; unfold cco; rw [off_self]; ring
  | false =>
    rw [off_ne (nbeq_ne h)]
    rcases clab_cases C x j with v|⟨v,l,_,_⟩
    · rw [v] at u
      have e : E C i j = 0 := by unfold E; lin_eq u
      rw [show size (SS C i) j (coord j x) = 3 from a.flatCell ci.1 hj (nbeq_ne h) ci.2 e (c_lt x)]
      change 1*(3-3)+E C i j = 0; rw [e]; rfl
    rw [v,l] at u; unfold Y ExtremalBand.edge at u; lin_eq u

theorem regTriple (a : Top C) (c : cc C = 7) (w : W2 C = 8) (hx : x ∈ C) (v : tx C x = 3) :
    Reg C := by
  obtain ⟨out,inn⟩ := rise a c w hx v
  intro i ci d
  have li : lab C x i = 1 := by
    rcases lab_cases C x i with z|z
    · rw [out _ ci z] at d; exact absurd d (by decide)
    exact z.1
  have y := inn _ ci li
  have f : inside C i x = 1 := by rw [lab_eq,ci.one,zone_mul] at li; exact li
  have u := portInside a.hc ci.1 ci.2 hx f
  rw [portFull ci.2] at u
  have q : 0 ≤ lsum (SS C i) (amount x) := by
    apply lsum_nonneg; intro j _; unfold amount alone1 alone2
    cases Nat.beq (ag2 x j) 1 <;> cases Nat.beq (ag2 x j) 2 <;> decide
  rw [u] at q
  refine ⟨zle_antisymm (by zlin zadd_le_add (zle_of_eq y) q) d,?_⟩
  intro j cj e
  rcases lab_cases C x j with z|⟨_,_,_,z⟩
  · exact out _ cj z
  have nn : ∀ k, k < 11 → 0 ≤ shift C i k x+E C i k := by
    intro k hk; zlin (shiftBound (x:=x) a ci hk).1
  have u := S_zero_each nn (by rw [S_add]; exact y) cj.1
  unfold shift at u
  rw [off_ne e.ne.symm,z,show Y C i j (sg C j) = 2 from
    (a.ident ci.1 cj.1 (zle_of_eq e.symm)).2.2.2.2,show E C i j = 1 from e] at u
  exact absurd u (by decide)
end
end EdgeProfiles
#print axioms EdgeProfiles.regSix
#print axioms EdgeProfiles.regPairs
#print axioms EdgeProfiles.shiftBound
#print axioms EdgeProfiles.rise
#print axioms EdgeProfiles.regTriple

import QuaternaryA4118.Peeling.Matching
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Peeling
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells
noncomputable section

 
theorem all_clean {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    (eq : count C = 88+4*cc C) {k : Nat} (hk : k < 11) (nk : isC C k = false) :
    ∃ b, Clean C k b := by
  have a : S 11 (fun i => 16+8*cind C i-cost C i) = 0 := by
    rw [S_sub,S_add,S_mul,S11_const16,total_cost hc,eq]; unfold cc; ring
  have z := S_zero_each (fun _ hi => zsub_nonneg (cost_le hc hm hn hi)) a hk
  rw [show cind C k = 0 by unfold cind; rw [nk]; rfl,cost_column hc hk] at z
  have u := budget_le hm (fun b hb => hn k b hk hb)
  rw [show cind C k = 0 by unfold cind; rw [nk]; rfl] at u
  have t := S_nonneg (n:=4) (fun b _ => dd_nonneg (cell C k b) k)
  have v : S 4 (fun b => dd (cell C k b) k) = 0 := by
    apply zle_antisymm _ t
    zlin zadd_le_add (zle_of_eq z) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) u)
  rw [v] at z
  have e : 2*8 = 2*budget C k := by lin_eq z
  have f : 6 < budget C k := zlt_of_lt_of_le (by decide)
    (zle_of_mul_le_mul_left (by decide) (zle_of_eq e))
  obtain ⟨b,hb,m⟩ := group13 hm hn hk nk f
  exact ⟨b,hk,hb,nk,m,S_zero_each (fun _ _ => dd_nonneg _ _) v hb⟩

theorem Clean.five {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    (co : cc C = 5) (w : W2 C = 0) {k b : Nat} (h : Clean C k b) :
    11 ≤ lsum (cell C k b) (remW C) := by
  have a := disjoint_sum hc hm hn (isCell hc k b) (subcell C k b) h.hk h.nb (p:=0)
    (fun x hx y hy => .inr ⟨rfl,b,h.light,fixed_cell _ _ _ _ hx,fixed_cell _ _ _ _ hy⟩)
    (by rw [co,w]; decide)
  have t : S 11 (fun j => 3*cind C j) ≤ lsum (cell C k b) (tx C) := by
    unfold tx; rw [lsum_S]; apply S_le; intro j hj
    cases cj : isC C j with
    | false =>
      have z : cind C j = 0 := by unfold cind; rw [cj]; rfl
      rw [z]; exact lsum_nonneg (fun _ _ => lab_nonneg _ _ _)
    | true =>
      have e : cind C j = 1 := by unfold cind; rw [cj]; rfl
      rw [e,lsum_congr' (fun x => lab_eq C x j),e,lsum_mul,zone_mul]
      have v := (cell3 h.hk h.z hj (h.ne cj) (sg_lt C j)).1
      rw [size_occ] at v
      exact v
  rw [S_mul,show S 11 (cind C) = 5 from co] at t
  rw [co] at a
  let L := lfilter (mark C 0) (cell C k b)
  have z : lsum (cell C k b) (rich C 0) = 2*mass L := by
    have q : lsum (cell C k b) (rich C 0) = lsum L (tx C) := (filterSum _ _ _).symm
    rw [q,lsum_congr (g:=fun _ => 2) (fun x hx =>
      show tx C x = 2+0 from of_decide_eq_true (mem_lfilter (mark C 0) (cell C k b) x hx).2),
      lsum_const]; unfold mass; ring
  rw [z] at a
  rcases zle_or_lt (mass L) 2 with d|d
  · unfold remW; rw [lsum_sub,z]
    zlin zadd_le_add t (zmul_le_mul_left (by decide : (0:Int) ≤ 2) d)
  · exact absurd (zle_trans (zmul_le_mul_left (by decide : (0:Int) ≤ 2)
      (zadd_one_le_of_lt d)) a) (by decide)

def outsideHits (C : Code) (o x : W) :=
  S 11 (fun j => (1-cind C j)*posEq j o x)

theorem hit_le {C : Code} (hc : IsCode 4 11 8 C) {o : W} (ho : o ∈ C)
    (to' : tx C o = cc C) {x : W} (hx : x ∈ Drop C o) :
    outsideHits C o x + tx C x ≤ 3 := by
  have e : S 11 (fun i => cind C i-lab C o i) = 0 := by
    rw [S_sub]; unfold tx cc at to'; rw [to']; ring
  have a : outsideHits C o x + tx C x ≤ S 11 (fun i => posEq i o x) := by
    unfold outsideHits tx; rw [← S_add]
    apply S_le; intro i hi
    rcases lab_cases C x i with z|⟨z,c,_,v⟩
    · rw [z]; zlin zmul_nonneg (cind_nonneg C i) (show 0 ≤ posEq i o x from ind_nonneg _)
    · have h := S_zero_each (fun j _ => zsub_nonneg (lab_le_cind C o j)) e hi
      rw [c] at h
      rcases lab_cases C o i with r|⟨_,_,_,a⟩
      · rw [r] at h; exact absurd h (by decide)
      · unfold posEq; rw [z,c,v,a,nbeq_refl,ind_true]; decide
  rw [show S 11 (fun i => posEq i o x) = (ag2 o x:Int) from agS o x] at a
  exact zle_trans a (zcast_le (low (farDrop hc ho hx)))

theorem pay_le {C : Code} (hc : IsCode 4 11 8 C) {o : W} (ho : o ∈ C)
    (to' : tx C o = cc C) (f : W → Int) (nn : ∀ x, x ∈ Drop C o → 0 ≤ f x)
    (cap : ∀ x, x ∈ Drop C o → f x ≤ tx C x) :
    S 11 (fun j => (1-cind C j)*lsum (cell (Drop C o) j (coord j o)) f) ≤
      2*lsum (Drop C o) f := by
  have h : S 11 (fun j => (1-cind C j)*lsum (cell (Drop C o) j (coord j o)) f) =
      lsum (Drop C o) (fun x => outsideHits C o x * f x) := by
    unfold outsideHits
    rw [lsum_congr' (g:=fun x => S 11 (fun j => ((1-cind C j)*posEq j o x)*f x))
      (fun x => (S_mul_right 11 (f x) _).symm),lsum_S]
    apply S_congr; intro j _
    unfold cell
    rw [filterSum,← lsum_mul]
    exact lsum_congr' (fun x => by unfold posEq; rw [nbeq_comm]; ring)
  rw [h,← lsum_mul]; apply lsum_le
  intro x hx
  rcases zle_or_lt (tx C x) 0 with z|z
  · rw [zle_antisymm (zle_trans (cap _ hx) z) (nn _ hx)]; exact zle_of_eq (by ring)
  · have a : outsideHits C o x ≤ 2 := by zlin zadd_le_add (hit_le hc ho to' hx) (zadd_one_le_of_lt z)
    exact zmul_le_mul_right (nn _ hx) a

theorem cell_split {C : Code} (hc : IsCode 4 11 8 C) {o : W} (ho : o ∈ C)
    (f : W → Int) (k b : Nat) :
    lsum (cell C k b) f = ind (Nat.beq (coord k o) b)*f o + lsum (cell (Drop C o) k b) f := by
  unfold cell; rw [filterSum,filterSum,sumDrop hc ho]

theorem in_sub (L : Code) (f : W → Int) (n : ∀ x, x ∈ L → 0 ≤ f x) (j e : Nat) :
    lsum (cell L j e) f ≤ lsum L f := by
  unfold cell; rw [filterSum]
  apply lsum_le; intro x h
  zlin zmul_le_mul_right (n _ h) (ind_le_one (Nat.beq (coord j x) e))

theorem rem_le (C : Code) (x : W) : remW C x ≤ tx C x := by
  unfold remW rich; zlin zmul_nonneg (ind_nonneg (mark C 0 x)) (tx_nonneg C x)

theorem removed {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    (co : cc C = 5) (w : W2 C = 0) {o : W} (ho : o ∈ C) (t : tx C o = 5)
    (u : ∀ x, x ∈ Drop C o → tx C x ≤ 2)
    {k b : Nat} (a : Clean C k b) {j e : Nat} (d : Clean C j e) (ne : j ≠ k) :
    2 ≤ lsum (cell (Drop C o) j e) (fun x => remW C x - ind (Nat.beq (coord k x) b)*remW C x) ∧
    (coord j o ≠ e → 7 ≤ lsum (cell (Drop C o) j e)
      (fun x => remW C x - ind (Nat.beq (coord k x) b)*remW C x)) := by
  have z : lsum (cell (Drop C o) j e) (fun x => ind (Nat.beq (coord k x) b)*remW C x) ≤ 4 := by
    have h := (cell3 a.hk a.z d.hk ne d.hb).2
    rw [size_symm] at h
    let f := fun x : W => ind (Nat.beq (coord k x) b)
    have v : lsum (cell C j e) f ≤ 4 := by rw [size_occ] at h; exact h
    rw [cell_split hc ho] at v
    have r := lsum_le (L:=cell (Drop C o) j e) (f:=fun x => ind (Nat.beq (coord k x) b)*remW C x)
      (g:=f) (fun x hx => by
        unfold f
        zlin zmul_le_mul_left (ind_nonneg (Nat.beq (coord k x) b)) (rem_small (u x (subcell _ _ _ x hx))).1)
    zlin zadd_le_add (zadd_le_add r v)
      (zmul_nonneg (ind_nonneg (Nat.beq (coord j o) e)) (show 0 ≤ f o from ind_nonneg _))
  have q := d.five hc hm hn co w
  rw [cell_split hc ho] at q
  rw [lsum_sub]
  constructor
  · have v := rem_le C o; rw [t] at v
    zlin zadd_le_add (zadd_le_add q z) (zadd_le_add v
      (zmul_le_mul_right (rem_nonneg C o) (ind_le_one (Nat.beq (coord j o) e))))
  · intro a'
    rw [nbeq_false a',ind_false] at q
    zlin zadd_le_add q z

end
end Peeling
#print axioms Peeling.all_clean
#print axioms Peeling.Clean.five
#print axioms Peeling.hit_le
#print axioms Peeling.pay_le
#print axioms Peeling.cell_split
#print axioms Peeling.in_sub
#print axioms Peeling.rem_le
#print axioms Peeling.removed

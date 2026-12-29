import QuaternaryA4118.Peeling.Rank
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Peeling
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells
noncomputable section

 
theorem twoTerms {n a b : Nat} {f : Nat → Int} (ha : a < n) (hb : b < n) (ne : a ≠ b)
    (nn : ∀ i, i < n → 0 ≤ f i) : f a + f b ≤ S n f := by
  have p : S n (fun i => ind (Nat.beq i a)*f i + ind (Nat.beq i b)*f i) ≤ S n f := by
    apply S_le
    intro i hi
    cases u : Nat.beq i a <;> cases v : Nat.beq i b
    · rw [ind_false]; zlin nn i hi
    · rw [ind_false,ind_true]; exact zle_of_eq (by ring)
    · rw [ind_false,ind_true]; exact zle_of_eq (by ring)
    · exact absurd ((nbeq_eq u).symm.trans (nbeq_eq v)) ne
  rw [S_add,S_beq ha,S_beq hb] at p
  exact p

theorem cell3 {C : Code} {i b : Nat} (_hi : i < 11) (z : dd (cell C i b) i = 0)
    {j : Nat} (hj : j < 11) (ne : j ≠ i) {e : Nat} (he : e < 4) :
    3 ≤ size (cell C i b) j e ∧ size (cell C i b) j e ≤ 4 := by
  have h := S_zero_each (fun k _ => zmul_nonneg (off_nonneg i k) (colPP_nonneg _ k)) z hj
  rw [off_ne ne,zone_mul] at h
  exact pp_zero (S_zero_each (fun _ _ => pp_nonneg _) h he)

structure Clean (C : Code) (k b : Nat) : Prop where
  hk : k < 11
  hb : b < 4
  nb : isC C k = false
  sz : size C k b = 13
  z : dd (cell C k b) k = 0

structure Light (C : Code) (k b : Nat) : Prop where
  hk : k < 11
  hb : b < 4
  nb : isC C k = false
  sz : size C k b = 13
  lb : ∀ j, j < 11 → isC C j = true → ∀ e, e < 4 → 3 ≤ size (cell C k b) j e

theorem Clean.ne {C : Code} {k b j : Nat} (h : Clean C k b) (hj : isC C j = true) :
    j ≠ k := by
  intro w
  rw [w,h.nb] at hj; cases hj

theorem Clean.light {C : Code} {k b : Nat} (h : Clean C k b) : Light C k b :=
  ⟨h.hk,h.hb,h.nb,h.sz,fun _ hj cj _ he => (cell3 h.hk h.z hj (h.ne cj) he).1⟩

theorem Light.pair {C : Code} {k b j : Nat} (h : Light C k b)
    (hj : j < 11) (cj : isC C j = true) {a d : Nat} (ha : a < 4) (hd : d < 4) (ne : a ≠ d) :
    size (cell C k b) j a + size (cell C k b) j d ≤ 7 := by
  have p := twoTerms (f:=fun e => size (cell C k b) j e - 3) ha hd ne
    (fun _ he => zsub_nonneg (h.lb j hj cj _ he))
  rw [S_sub,size_sum,S4_const3,show mass (cell C k b) = 13 from h.sz] at p
  zlin p



def arrow (C : Code) (x y : W) (i j : Nat) : Bool :=
    (!labB C x j) && (labB C x i || (labB C y i && !labB C y j))
def toll (C : Code) (x y : W) (i j : Nat) :=
    ind (arrow C x y i j) * (cco C i j * dl C i j)
def paid (C : Code) (x y : W) (j : Nat) := S 11 (fun i => toll C x y i j)

theorem toll_nn {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    (x y : W) {i j : Nat} (hi : i < 11) (hj : j < 11) : 0 ≤ toll C x y i j :=
  zmul_nonneg (ind_nonneg _) (cco_dl_nonneg hc hm hn hi hj)

theorem cut_bound {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    (x y : W) : 2*S 11 (paid C x y) ≤ W2 C := by
  have rev : S 11 (paid C x y) = S 11 (fun i => S 11 (fun j => toll C x y i j)) :=
    S_swap 11 11 (fun j i => toll C x y i j)
  rw [show 2*S 11 (paid C x y) = S 11 (fun i => S 11 (fun j => toll C x y i j))
        + S 11 (paid C x y) by rw [← rev]; ring]
  unfold paid W2
  rw [← S_add]
  apply S_le; intro i hi
  rw [← S_add]; apply S_le; intro j hj
  have v : ind (arrow C x y i j) + ind (arrow C x y j i) ≤ 1 := by
    unfold arrow
    cases labB C x i <;> cases labB C y i <;> cases labB C x j <;> cases labB C y j <;> decide
  have sym : cco C j i = cco C i j := by
    unfold cco off; rw [nbeq_comm]; ring
  unfold toll; rw [sym,dl_symm C j i]
  zlin zmul_le_mul_right (cco_dl_nonneg hc hm hn hi hj) v

def claim (C : Code) (x : W) (i j : Nat) := lab C x i * (Y C i j (coord j x)-3)
def bill (C : Code) (x : W) (j : Nat) := S 11 (fun i => claim C x i j)

theorem row_bill {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    {x : W} (hx : x ∈ C) {j : Nat} (hj : j < 11) (cj : isC C j = true)
    (mx : coord j x ≠ sg C j) {k : Nat} (hk : k < 11) (nk : isC C k = false) :
    tx C x - 2 + (4-size (cell C k (coord k x)) j (coord j x)) ≤ bill C x j := by
  have h15 := isC_other hm (fun b hb => hn j b hj hb) cj (c_lt x) mx
  have hxG : x ∈ cell C j (coord j x) := mem_lfilter_of _ C x hx (nbeq_refl _)
  have row := row_two hc hj h15 hxG
  let f := fun i => 4-size (cell C j (coord j x)) i (coord i x)
  have p : S 11 (fun i => lab C x i - claim C x i j + ind (Nat.beq i k)*f i) ≤ 2 := by
    rw [← row]; apply S_le; intro i hi
    change _ ≤ off j i * f i
    cases u : Nat.beq i k with
    | true =>
      have e := nbeq_eq u
      have ne : i ≠ j := fun a => by rw [← a,e,nk] at cj; cases cj
      have z : lab C x i = 0 := by unfold lab labB; rw [e,nk]; rfl
      unfold claim; rw [ind_true,z,off_ne ne]; exact zle_of_eq (by ring)
    | false =>
      rw [ind_false]
      rcases lab_cases C x i with z|⟨z,_,_,e⟩
      · unfold claim; rw [z]
        cases t : Nat.beq i j with
        | true => rw [nbeq_eq t,off_self]; exact zle_of_eq (by ring)
        | false =>
          rw [off_ne (nbeq_ne t)]; unfold f
          zlin (fifteen_cells hc hj h15 hi (nbeq_ne t) (c_lt (i:=i) x)).2
      · have ne : i ≠ j := fun a => by rw [a] at e; exact mx e
        unfold claim Y SS f
        rw [z,off_ne ne,size_symm,← e]; exact zle_of_eq (by ring)
  rw [S_add,S_sub,S_beq hk] at p
  unfold bill tx; rw [size_symm]; unfold f at p
  zlin p

theorem basic_bill {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    {x : W} (hx : x ∈ C) {j : Nat} (hj : j < 11) (cj : isC C j = true)
    (mx : coord j x ≠ sg C j) {k : Nat} (hk : k < 11) (nk : isC C k = false) :
    tx C x - 2 ≤ bill C x j := by
  have ne : k ≠ j := by intro e; rw [e,cj] at nk; cases nk
  have h15 := isC_other hm (fun b hb => hn j b hj hb) cj (c_lt x) mx
  have p := row_bill hc hm hn hx hj cj mx hk nk
  rw [size_symm] at p
  zlin zadd_le_add p (fifteen_cells hc hj h15 hk ne (c_lt (i:=k) x)).2

theorem fee_paid {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) (hn : No16 C)
    (x y : W) {j : Nat} (hj : j < 11) (cj : isC C j = true)
    (mx : coord j x ≠ sg C j) (b : Bool)
    (my : b = true → coord j y ≠ sg C j ∧ coord j x ≠ coord j y) :
    bill C x j + ind b * bill C y j ≤ paid C x y j := by
  unfold bill paid
  rw [← S_mul,← S_add]
  apply S_le
  intro i hi
  have cx : labB C x j = false := by unfold labB; rw [nbeq_false mx,cj]; rfl
  have z : 0 ≤ toll C x y i j := toll_nn hc hm hn _ _ hi hj
  cases q : Nat.beq i j with
  | true =>
    have e := nbeq_eq q
    rw [e] at z ⊢
    unfold claim lab
    rw [cx,ind_false]
    cases b with
    | false => rw [ind_false]; zlin z
    | true =>
      have cy : labB C y j = false := by unfold labB; rw [nbeq_false (my rfl).1,cj]; rfl
      rw [cy,ind_false]; zlin z
  | false =>
    have ne := nbeq_ne q
    cases ci : isC C i with
    | false =>
      unfold claim lab labB
      rw [ci]; change 0*(_-3)+ind b*(0*(_-3)) ≤ _
      zlin z
    | true =>
      let f := fun e => (1-ind (Nat.beq e (sg C j)))*(Y C i j e-3)
      have nn : ∀ e, e < 4 → 0 ≤ f e := by
        intro e he; unfold f
        cases r : Nat.beq e (sg C j) with
        | true => rw [ind_true]; exact zle_of_eq (by ring)
        | false =>
          rw [ind_false]
          zlin (Y_bounds hc hm hn hi hj ne cj he (nbeq_ne r)).1
      have fx : f (coord j x) = Y C i j (coord j x)-3 := by
        unfold f; rw [nbeq_false mx,ind_false]; ring
      have active : arrow C x y i j = true → toll C x y i j = S 4 f := by
        intro a
        unfold toll cco cind
        rw [off_ne ne.symm,ci,cj,a,ind_true,dl_split j ci]
        unfold f; ring
      unfold claim lab
      cases b with
      | false =>
        rw [ind_false]
        cases ax : labB C x i with
        | false => rw [ind_false]; zlin z
        | true =>
          rw [ind_true,active (by unfold arrow; rw [cx,ax]; rfl),← fx]
          zlin ssingle (c_lt (i:=j) x) f nn
      | true =>
        obtain ⟨my',xy⟩ := my rfl
        have cy : labB C y j = false := by unfold labB; rw [nbeq_false my',cj]; rfl
        have fy : f (coord j y) = Y C i j (coord j y)-3 := by
          unfold f; rw [nbeq_false my',ind_false]; ring
        rw [ind_true,← fx,← fy]
        cases ax : labB C x i <;> cases ay : labB C y i
        · rw [ind_false]; zlin z
        · rw [ind_false,ind_true,active (by unfold arrow; rw [cx,cy,ax,ay]; rfl)]
          zlin ssingle (c_lt (i:=j) y) f nn
        · rw [ind_true,ind_false,active (by unfold arrow; rw [cx,ax]; rfl)]
          zlin ssingle (c_lt (i:=j) x) f nn
        · rw [ind_true,active (by unfold arrow; rw [cx,ax]; rfl)]
          zlin twoTerms (c_lt x) (c_lt y) xy nn

end
end Peeling
#print axioms Peeling.twoTerms
#print axioms Peeling.cell3
#print axioms Peeling.Clean.ne
#print axioms Peeling.Clean.light
#print axioms Peeling.Light.pair
#print axioms Peeling.toll_nn
#print axioms Peeling.cut_bound
#print axioms Peeling.row_bill
#print axioms Peeling.basic_bill
#print axioms Peeling.fee_paid

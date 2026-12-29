import QuaternaryA4118.ExtremalBand.Leaf
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace ExtremalBand
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace
noncomputable section

variable {C A B : Code} {i j k : Nat} {x y : W} {d b p t m e r : Int}

def inside (C : Code) (i : Nat) (x : W) := ind (Nat.beq (coord i x) (sg C i))

def hits (f : W → Int) (A : Code) (x : W) := lsum A (fun y => f y*irr x y)

theorem in01 (C : Code) (i : Nat) (x : W) : inside C i x = 0 ∨ inside C i x = 1 := by
  unfold inside; cases Nat.beq (coord i x) (sg C i) <;> decide

theorem inSS (hx : x ∈ C) (e : inside C i x = 1) : x ∈ SS C i := by
  apply mem_lfilter_of _ _ _ hx
  unfold inside at e
  cases q : Nat.beq (coord i x) (sg C i) with
  | true => rfl
  | false => rw [q] at e; exact absurd e (by decide)

theorem outSS (e : inside C i x = 0) : coord i x ≠ sg C i := by
  intro h; unfold inside at e; rw [h,nbeq_refl] at e; exact absurd e (by decide)

theorem hitsSS (C : Code) (i : Nat) (x : W) : hits (inside C i) C x = deg (SS C i) x :=
  (filterSum _ _ _).symm

theorem Leaf.row (a : Leaf C i j) (h : x ∈ SS C i) :
    LargeCells.row (SS C i) x = 5-size (SS C i) j (coord j x) := by
  have s : S 11 (fun k => off i k*(3-size (SS C i) k (coord k x))) =
      3-size (SS C i) j (coord j x) := by
    rw [S_single a.hj _ (fun k hk ne => by
      cases q : Nat.beq k i with
      | true => rw [nbeq_eq q,off_self]; ring
      | false => rw [a.uniform hk (nbeq_ne q) ne (c_lt x)]; ring),off_ne a.ne.symm,zone_mul]
  have z := rowEq a.hc a.hi h
  rw [isC_sg a.ci] at z
  unfold SS at s ⊢
  rw [z,s]; ring

theorem sameLoss {L : Code} (h : Valid L) (hi : i < 11) {v : Nat} (fx : fixed L i v)
    (hx : x ∈ L) (hy : y ∈ L) : irr x y ≤ loss x y ∧ loss x y ≤ 2*irr x y := by
  have q : posEq i x y ≤ ag x y := by
    rw [← show S 11 (fun j => posEq j x y) = ag x y from agS x y]
    exact ssingle hi _ (fun _ _ => ind_nonneg _)
  unfold posEq ag at q
  rw [fx x hx,fx y hy,nbeq_refl,ind_true] at q
  unfold loss diag ag irr
  rcases code_two h x hx y hy with e|e
  · have t := ag2_add_hd x y
    rw [e] at t
    rw [e,show ag2 x y = 11 from t]; decide
  rw [nbeq_false (Nat.ne_of_gt e.2)]
  rcases tiny (low e) with u|u|u|u
  · rw [u] at q; exact absurd q (by decide)
  all_goals rw [u]; decide

theorem Leaf.cap (a : Leaf C i j) (hx : x ∈ SS C i) :
    1 ≤ deg (SS C i) x ∧ deg (SS C i) x ≤ 2+inside C j x := by
  have v := fun y hy => sameLoss (isCell a.hc _ _) a.hi (fixed_cell C i (sg C i)) hx (y:=y) hy
  have z : deg (SS C i) x ≤ LargeCells.row (SS C i) x := lsum_le (fun y hy => (v _ hy).1)
  have q := lsum_le (L:=SS C i) (fun y hy => (v y hy).2)
  rw [lsum_mul] at q
  change LargeCells.row (SS C i) x ≤ 2*deg (SS C i) x at q
  rw [a.row hx] at q
  rw [a.row hx] at z
  have l : 1 ≤ 5-size (SS C i) j (coord j x) ∧
      5-size (SS C i) j (coord j x) ≤ 2+inside C j x := by
    unfold inside
    cases u : Nat.beq (coord j x) (sg C j) with
    | true => rw [nbeq_eq u,show size (SS C i) j (sg C j) = 2 from a.low]; decide
    | false =>
      obtain ⟨v,w⟩ := Y_bounds a.hc a.hm a.hn a.hi a.hj a.ne a.cj (c_lt x) (nbeq_ne u)
      unfold Y at v w
      rw [ind_false]; exact ⟨by zlin w,by zlin v⟩
  refine ⟨?_,zle_trans z l.2⟩
  rcases zle_or_lt (deg (SS C i) x) 0 with e|e
  · exact absurd (zle_trans l.1 (zle_trans q (zmul_le_mul_left (by decide) e))) (by decide)
  exact zadd_one_le_of_lt e

theorem Leaf.outer (a : Leaf C i j) (h : inside C i x = 0) :
    lsum (SS C i) (ag x) = 27+size (SS C i) j (coord j x) := by
  have f : ∀ k, k < 11 → lsum (SS C i) (fun y => posEq k x y) =
      off i k*3+ind (Nat.beq k j)*(size (SS C i) k (coord k x)-3) := by
    intro k hk
    cases n : Nat.beq k i with
    | true =>
      rw [nbeq_eq n,off_self,nbeq_false a.ne,ind_false,show (0:Int)*3+0*_ = 0 by ring,
        ← lsum_zero (SS C i)]
      apply lsum_congr; intro y hy
      unfold posEq; rw [fixed_cell _ _ _ _ hy,nbeq_false (outSS h)]; rfl
    | false =>
      have q : lsum (SS C i) (fun y => posEq k x y) = size (SS C i) k (coord k x) := by
        rw [size_occ]; exact lsum_congr' (fun _ => by unfold posEq; rw [nbeq_comm])
      rw [q,off_ne (nbeq_ne n)]
      cases e : Nat.beq k j with
      | true => rw [ind_true]; ring
      | false => rw [a.uniform hk (nbeq_ne n) (nbeq_ne e) (c_lt x)]; rfl
  rw [lsum_congr' (f:=ag x) (g:=fun y => S 11 (fun k => posEq k x y)) (fun y => (agS x y).symm),
    lsum_S,S_congr f,S_add,S_beq a.hj,S_mul_right,offsum a.hi]
  ring

def needed (C : Code) (i j u : Nat) (x : W) :=
  (1-inside C i x)*(inside C j x+ind (Nat.beq (coord j x) u))

theorem Leaf.demand (a : Leaf C i j) {u : Nat} (hu : u < 4) (n : u ≠ sg C j)
    (z : size (SS C i) j u = 4) : lsum C (needed C i j u) = 21 := by
  have l : size C j u = 15 := isC_other a.hm (fun b hb => a.hn j b a.hj hb) a.cj hu n
  have h : size C j (sg C j) = 12 := isC_sg a.cj
  have g : size (cell C i (sg C i)) j (sg C j) = 2 := a.low
  unfold SS at z
  rw [size2] at z g
  rw [size_occ] at h l
  unfold occB at h l
  unfold needed inside
  rw [lsum_congr' (g:=fun x => ind (Nat.beq (coord j x) (sg C j)) + ind (Nat.beq (coord j x) u)
        -ind (Nat.beq (coord i x) (sg C i))*ind (Nat.beq (coord j x) (sg C j))
        -ind (Nat.beq (coord i x) (sg C i))*ind (Nat.beq (coord j x) u)) (fun _ => by ring),
      lsum_sub,lsum_sub,lsum_add,z,g,h,l]; rfl

theorem Leaf.need (a : Leaf C i j) {u : Nat} (n : u ≠ sg C j)
    (z : size (SS C i) j u = 4) (x : W) :
    needed C i j u x = 0 ∨ (needed C i j u x = 1 ∧ inside C i x = 0 ∧ ¬ Tri (lsum (SS C i) (ag x))) := by
  unfold needed
  rcases in01 C i x with h|h
  case inr => exact .inl (by rw [h]; ring)
  rw [h,a.outer h]
  unfold inside
  cases m : Nat.beq (coord j x) (sg C j) with
  | true =>
    rw [nbeq_eq m,nbeq_false n.symm,show size (SS C i) j (sg C j) = 2 from a.low]
    exact .inr ⟨rfl,rfl,notTriGap 9 29 (by decide) (by decide)⟩
  | false =>
    cases q : Nat.beq (coord j x) u with
    | false => exact .inl rfl
    | true => rw [nbeq_eq q,z]; exact .inr ⟨rfl,rfl,notTriGap 10 31 (by decide) (by decide)⟩

end
end ExtremalBand
#print axioms ExtremalBand.in01
#print axioms ExtremalBand.inSS
#print axioms ExtremalBand.outSS
#print axioms ExtremalBand.hitsSS
#print axioms ExtremalBand.Leaf.row
#print axioms ExtremalBand.sameLoss
#print axioms ExtremalBand.Leaf.cap
#print axioms ExtremalBand.Leaf.outer
#print axioms ExtremalBand.Leaf.demand
#print axioms ExtremalBand.Leaf.need

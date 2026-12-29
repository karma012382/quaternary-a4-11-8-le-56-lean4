import QuaternaryA4118.GramSpace.Four
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace GramSpace
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling
noncomputable section

theorem threeGroups {C : Code} (no : No16 C) {i b : Nat} (hi : i < 11) (hb : b < 4) :
    lsum C (fun x => 1-ind (Nat.beq (coord i x) b)) ≤ 45 := by
  have k : ∀ j, j < 4 → size C i j - ind (Nat.beq j b)*size C i j ≤ 15-ind (Nat.beq j b)*15 := by
    intro j hj
    cases Nat.beq j b
    · rw [ind_false]; zlin no i j hi hj
    · rw [ind_true]; exact zle_of_eq (by ring)
  have h := S_le k
  rw [S_sub,S_sub,S_beq hb,S_beq hb,S_const,size_sum,show (↑(4:Nat):Int)=4 by rfl] at h
  rw [lsum_sub,lsum_one]
  change mass C - occB C (coord i) b ≤ _
  rw [← size_occ]; zlin h

theorem outLimit {C : Code} (no : No16 C) {b : Nat → Nat} (hb : ∀ i, i < 11 → b i < 4) :
    lsum C (outside b) ≤ 11*45 := by
  unfold outside
  rw [lsum_S]
  have k := S_le (fun i hi => threeGroups no hi (hb i hi))
  rw [S_const] at k; exact k

theorem peelOut {C B : Code} {d r : Int} (p : Peel 3 C B d r)
    (hc : Valid C) (b : Nat → Nat) : lsum B (credit b) ≤ lsum C (credit b) := by
  induction p with
  | stop => exact zle_refl _
  | @step _ _ x _ _ hx _ _ _ ih =>
    rw [sumDrop hc hx]; zlin zadd_le_add (outNN b x) (ih (isDrop hc x))

instance n55 (ρ : List Int) : Reify ρ (55 : Int) (.num 55) ρ := reifyNum ρ 55

theorem collisionOne (A : Code) (i : Nat) {b : Nat} (hb : b < 4) :
    mass A+4*size A i b-6 ≤ collision A i := by
  have k := ssingle hb (fun j => size A i j*size A i j-size A i j)
    (fun j _ => by zlin consec_nonneg (size A i j))
  rw [S_sub,size_sq,size_sum] at k
  zlin zadd_le_add k (consec_nonneg (size A i b-2))

theorem distanceSum {A : Code} (h : Valid A) {b : Nat → Nat} (hb : ∀ i, i < 11 → b i < 4) :
    11*mass A+4*(11*mass A-lsum A (outside b))-66 ≤ 3*mass A*mass A+8*mass A := by
  have k := S_le (fun i hi => collisionOne A i (hb i hi))
  rw [S_sub,S_add,S_const,S_const,S_mul,show (↑(11:Nat):Int)=11 by rfl] at k
  have e : lsum A (outside b) = 11*mass A-S 11 (fun i => size A i (b i)) := by
    unfold outside
    rw [lsum_S,S_congr (f:=fun i => lsum A (fun x => 1-ind (Nat.beq (coord i x) (b i))))
      (g:=fun i => mass A-size A i (b i)) (fun i _ => by rw [lsum_sub,lsum_one,size_occ]; rfl),
      S_sub,S_const,show (↑(11:Nat):Int)=11 by rfl]
  have o := loss_nn h
  rw [loss_eq h] at o
  rw [e]; zlin zadd_le_add k o

theorem fiveHeavy {C : Code} (hc : Valid C) (hm : mass C = 57) (no : No16 C)
    {b : Nat → Nat} (hb : ∀ i, i < 11 → b i < 4) : 5 ≤ mass (lfilter (heavy b) C) := by
  let A := lfilter (heavy b) C
  have l : lsum C (fun x => 9-9*ind (heavy b x)+ind (heavy b x)*outside b x) ≤
      lsum C (outside b) := by
    apply lsum_le
    intro x _
    cases e : heavy b x
    · rw [ind_false]
      have q : 9 ≤ outside b x := zle_of_not_lt (fun h => absurd (decide_eq_true h) (by
        change decide (outside b x < 9) ≠ true; unfold heavy at e; rw [e]; decide))
      zlin q
    · rw [ind_true]; exact zle_of_eq (by ring)
  rw [lsum_add,lsum_sub,lsum_const,lsum_mul,← lfilter_length,← filterSum] at l
  change mass C*9-9*mass A+lsum A (outside b) ≤ _ at l
  rw [hm] at l
  have v := zle_trans l (outLimit no hb)
  have q := distanceSum (A:=A) (isCode_lfilter _ hc) hb
  rcases zle_or_lt (mass A) 4 with k|k
  · have a := zmul_le_mul_left (by decide : (0:Int) ≤ 3)
      (zmul_le_mul_left (show 0 ≤ mass A from znn_ofNat _) k)
    exact absurd (show (6:Int) ≤ 4 by
      zlin zadd_le_add (zadd_le_add (zadd_le_add a q) k)
        (zmul_le_mul_left (by decide : (0:Int) ≤ 4) v)) (by decide)
  exact zadd_one_le_of_lt k

theorem missingDim {C B : Code} {d r p t m e j : Int} {D U : List PV} {R T : List V}
    (hc : Valid C) (hm : mass C = 57) (no : No16 C) (pe : Peel 3 C B d r) (a : RankData B p t m e j D U R T)
    (k : (U.length:Int) ≤ 4) (l : 27 ≤ p+3*t) : 2*p+3*t ≤ 52 := by
  have n : 55 ≤ (T.length:Int) := by
    rw [a.signedEq]
    zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) l
  obtain ⟨b,hb,u⟩ := missing a.fan a.isoBasis k n
  have q := zle_trans (a.cover b hb u).2 (peelOut pe hc b)
  unfold credit at q
  rw [lsum_nil,lsum_sub,lsum_const,lsum_mul,← lfilter_length] at q
  change 9*(2*p+3*t)+0 ≤ mass C*9-9*mass (lfilter (heavy b) C) at q
  rw [hm] at q
  apply zle_of_mul_le_mul_left (by decide : (0:Int) < 9)
  zlin zadd_le_add q (zmul_le_mul_left (by decide : (0:Int) ≤ 9) (fiveHeavy hc hm no hb))

theorem missingLimit {C B : Code} {d r p t m e j : Int} {D U : List PV} {R T : List V}
    (hc : Valid C) (hm : mass C = 57) (no : No16 C) (pe : Peel 3 C B d r) (a : RankData B p t m e j D U R T)
    (k : 25 ≤ (D.length:Int)) (l : 27 ≤ p+3*t) : 2*p+3*t ≤ 52 := by
  apply missingDim hc hm no pe a _ l
  rcases zle_or_lt (U.length:Int) 4 with h|h
  · exact h
  exact False.elim (absurd (show (35:Int) ≤ 34 by
    zlin zadd_le_add (zadd_le_add k a.bound) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt h))) (by decide))

structure Census (C : Code) (d b p t m e j k s : Int) : Prop where
  nonneg : 0 ≤ d ∧ 0 ≤ b ∧ 0 ≤ p ∧ 0 ≤ t ∧ 0 ≤ m ∧ 0 ≤ e ∧ 0 ≤ j ∧ 0 ≤ s
  massEq : 57 = d+2*p+3*t+m
  countEq : count C = 2*(3*d+b+p+3*t+e)
  points : 3*j ≤ m
  edges : 3*j ≤ e
  lower : p+t+m-j ≤ k
  bound : k+2*s ≤ 34
  cap : ∀ n : Nat, s ≤ (n:Int) → 2*(p+3*t)+1 ≤ pow3 n
  limit : 25 ≤ k → 27 ≤ p+3*t → 2*p+3*t ≤ 52
  max : ∀ y, y ∈ C → deg C y ≤ 3+b
  excess : exc C ≤ 4*d+2*b

theorem census {C B : Code} {d b p t m e j : Int} {D U : List PV} {R T : List V}
    (hc : Valid C) (hm : mass C = 57) (no : No16 C) (pe : Peel 3 C B d b)
    (a : RankData B p t m e j D U R T) : Census C d b p t m e j D.length U.length := by
  obtain ⟨_,_,_,dn',bn,g,r,u⟩ := pe.stats hc
  have h := a.parts.totals
  obtain ⟨pn,tn,mn,en,jn⟩ := h.nn
  rw [hm,h.massEq] at g
  exact ⟨⟨dn',bn,pn,tn,mn,en,jn,znn_ofNat _⟩,by lin_eq g,by rw [r,h.edgeEq]; ring,
    h.points,h.edges,a.lower,a.bound,fun n hn => by rw [← a.signedEq]; exact zle_trans a.cap (pow_mono hn),
    missingLimit hc hm no pe a,u,pe.excess_bound hc⟩
end
end GramSpace
#print axioms GramSpace.threeGroups
#print axioms GramSpace.outLimit
#print axioms GramSpace.peelOut
#print axioms GramSpace.collisionOne
#print axioms GramSpace.distanceSum
#print axioms GramSpace.fiveHeavy
#print axioms GramSpace.missingDim
#print axioms GramSpace.missingLimit
#print axioms GramSpace.census

import QuaternaryA4118.EdgeProfiles.Money
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace EdgeProfiles
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}

variable {f g : Dye} {r s u v : Nat} {h y tau : Int}
def Row (C : Code) (i : Nat) (x : W) (h y : Int) :=
  changeRow C i x = h ∧ (inside C i x = 0 → bill C x i = y)

def Support (C : Code) (i : Nat) (F : (Nat → Int) → Int) :=
  ∀ g : Nat → Int, (∀ j, j < 11 → E C i j = 0 → g j = 0) → S 11 g = F g

theorem noneS (a : Top C) (ci : Col C i) (d : debt C i = 0) : Support C i (fun _ => 0) := by
  intro g h; exact S_eq_zero (fun _ hj => h _ hj (S_zero_each (fun _ hk => a.nn ci.1 hk) d hj))

theorem oneS (a : Top C) (ci : Col C i) (cj : Col C j) (d : debt C i = 1) (e : Arc C i j) :
    Support C i (fun g => g j) := by
  intro g h; apply S_single cj.1; intro k hk ne
  rcases edge01 a ci.1 hk with z|z
  · exact h _ hk z
  exact absurd (lone a ci.1 cj.1 hk e d z) ne

theorem twoS (a : Top C) (s : Fork C i j k) : Support C i (fun g => g j+g k) := by
  intro g h
  have e : S 11 (fun m => ind (Nat.beq m j)*g m+ind (Nat.beq m k)*g m) = g j+g k := by
    rw [S_add,S_beq s.cj.1,S_beq s.ck.1]
  dsimp only; rw [← e]; apply S_congr; intro m hm
  cases b : Nat.beq m j with
  | true => rw [nbeq_eq b,nbeq_false s.ne,ind_true,ind_false]; ring
  | false =>
    cases c : Nat.beq m k with
    | true => rw [ind_true,ind_false]; ring
    | false =>
      rcases edge01 a s.ci.1 hm with z|z
      · rw [h _ hm z,ind_false]; ring
      exact False.elim ((both a s.ci.1 s.cj.1 s.ck.1 s.e s.u s.ne s.di hm z).elim (nbeq_ne b) (nbeq_ne c))

theorem rowAt (a : Top C) (ci : Col C i) {F : (Nat → Int) → Int} (s : Support C i F)
    (e : F (fun j => shift C i j x) = h)
    (l : F (fun j => claim C x j i) = y) : Row C i x h y := by
  constructor
  · refine Eq.trans (s (fun j => shift C i j x) ?_) e
    intro j hj u
    obtain ⟨b,c⟩ := shiftBound (x:=x) a ci hj
    rw [u] at b c; exact zle_antisymm c b
  intro v
  refine Eq.trans (s (fun j => claim C x j i) ?_) l
  intro j hj u; unfold claim
  cases z : Nat.beq j i with
  | true =>
    rw [nbeq_eq z,lab_eq,ci.one,show ind (Nat.beq (coord i x) (sg C i)) = 0 from v]; ring
  | false =>
    rcases lab_cases C x j with b|⟨_,_,cj,_⟩
    · rw [b]; ring
    rw [a.flatCell hj ci.1 (nbeq_ne z).symm cj ((edgeSym _ _ _).trans u) (c_lt x)]; ring

theorem stepH (e : Arc C i j) (l : Link C j i g u) (a : u ≠ 0) (x : W) :
    shift C i j x = bit (readAt j g x) 1-bit (readAt j g x) u := by
  unfold shift readAt; rw [off_ne e.ne.symm,l _ (c_lt x),delta,ite_eq_right a]; ring

theorem stepY (cj : MapOK C j s g) (l : Link C i j f v) (a : v ≠ 0) (x : W) :
    claim C x j i = bit (readAt j g x) 1*(bit (readAt i f x) v-bit (readAt i f x) 1) := by
  unfold claim; rw [cj.labEq,l _ (c_lt x),delta,ite_eq_right a]; unfold readAt; ring

theorem rowBound (a : Top C) (ci : Col C i) (d : debt C i ≤ 2) :
    -2 ≤ changeRow C i x ∧ changeRow C i x ≤ 2 := by
  have l := S_le (n:=11) (fun _ hj => (shiftBound (x:=x) a ci hj).2)
  have q := S_nonneg (n:=11) (f:=fun j => shift C i j x + E C i j)
    (fun _ hj => by zlin (shiftBound (x:=x) a ci hj).1)
  rw [S_add] at q
  change 0 ≤ changeRow C i x+debt C i at q
  exact ⟨by zlin zadd_le_add q d,zle_trans l d⟩

def P (C A : Code) (x : W) (i : Nat) := ports C A alone1 i x
def N (C A : Code) (x : W) (i : Nat) := ports C A alone2 i x
def useAt (C : Code) (i : Nat) (d : Int) (x : W) := d*lab C x i
def One (C A : Code) (x : W) (i : Nat) (a : Stat) (u : W → Int) :=
    a.used = u x ∧ a.labels = lab C x i ∧
    Paid a (P C A x i) (N C A x i) (lab C x i*P C A x i) (lab C x i*N C A x i) (hits u A x)

theorem Base.line (a : Base C o tau) (hx : x ∈ Drop C o) (ci : MapOK C i r f)
    (bound : debt C i ≤ 2) (e : Row C i x h y) (d : Int) (j : d = 0 ∨ d = 1) (eq : t = tx C x) :
    One C (Drop C o) x i (item (bit (readAt i f x) 1) h y (amount x o) d t) (useAt C i d) := by
  rw [ci.labEq,eq,← e.1]
  let A := Drop C o
  have q : hits (useAt C i d) A x = d*(P C A x i+N C A x i) := by
    unfold hits useAt P N ports; rw [← lsum_add,← lsum_mul]; apply lsum_congr'
    intro y; rw [← edgeParts]; ring
  refine ⟨rfl,rfl,?_⟩
  change Paid _ _ _ _ _ (hits _ A x)
  rw [q]
  obtain ⟨l,b⟩ := rowBound (x:=x) a.toTop ci.c bound
  have u : lab C x i = inside C i x := by rw [lab_eq,ci.c.one,zone_mul]; rfl
  obtain ⟨v,r⟩ := centeredPorts a.hc a.ho a.full ci.c.1 ci.c.2 (subDrop hx)
  have m := (centerLoss a.hc a.ho a.full hx).2.1
  have mn : 0 ≤ amount x o := by rcases m with h|h|h <;> rw [h] <;> decide
  have mu : amount x o ≤ 2 := by rcases m with h|h|h <;> rw [h] <;> decide
  rw [u]
  refine payItem (lsum_nonneg (fun y _ => zmul_nonneg (lab_nonneg _ _ _) (ind_nonneg _)))
    (lsum_nonneg (fun y _ => zmul_nonneg (lab_nonneg _ _ _) (ind_nonneg _))) (in01 C i x) j
    (by zlin zadd_le_add l mu) (by zlin zadd_le_add b mn) v r ?_
  intro z; rw [← e.2 z]
  obtain ⟨k,hk,nk⟩ := notC_exists a.low
  exact basic_bill a.hc a.hm a.hn (subDrop hx) ci.c.1 ci.c.2 (outSS z) hk nk
end
end EdgeProfiles
#print axioms EdgeProfiles.noneS
#print axioms EdgeProfiles.oneS
#print axioms EdgeProfiles.twoS
#print axioms EdgeProfiles.rowAt
#print axioms EdgeProfiles.stepH
#print axioms EdgeProfiles.stepY
#print axioms EdgeProfiles.rowBound
#print axioms EdgeProfiles.Base.line

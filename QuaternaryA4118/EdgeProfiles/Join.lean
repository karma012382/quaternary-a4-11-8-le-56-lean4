import QuaternaryA4118.EdgeProfiles.Rows
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace EdgeProfiles
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}

variable {L : List Nat} {u v : W → Int} {a b : Stat} {tau : Int}

def Roster (C : Code) (L : List Nat) := ∀ g, wt (cind C) g = lsum L g
def Dist (L : List Nat) := ∀ i, i < 11 → lsum L (fun j => bit j i) ≤ 1

theorem Roster.dist (r : Roster C L) : Dist L := by
  intro i hi; rw [← r]; unfold wt bit
  rw [S_congr (fun j _ => zmul_comm (cind C j) (ind (Nat.beq j i))),S_beq hi]; exact cind_le_one _ _

theorem Dist.tail (d : Dist (i::L)) : Dist L := by
  intro j hj; have v := d j hj; rw [lsum_cons] at v
  unfold bit at v ⊢; zlin zadd_le_add v (ind_nonneg (Nat.beq i j))

theorem Dist.ne (d : Dist (i::L)) (hi : i < 11) (e : j ∈ L) : i ≠ j := by
  intro u
  have v := d i hi; rw [lsum_cons] at v
  have r := singleNN e (f:=fun j => bit j i) (fun _ _ => ind_nonneg _)
  rw [← u] at r
  unfold bit at r v; rw [nbeq_refl,ind_true] at r v
  exact absurd (zle_trans (zadd_le_add (zle_refl _) r) v) (by decide)

theorem Roster.sum (r : Roster C L) (g : Nat → Int)
    (z : ∀ i, i < 11 → isC C i = false → g i = 0) : lsum L g = S 11 g := by
  rw [← r]; apply S_congr; intro i hi
  unfold cind; cases h : isC C i with
  | true => rw [ind_true,zone_mul]
  | false => rw [z i hi h]; ring

theorem Roster.txEq (r : Roster C L) (x : W) : lsum L (lab C x) = tx C x :=
  r.sum _ (fun _ _ h => by unfold lab labB; rw [h]; rfl)

theorem Roster.port (r : Roster C L) (A : Code) (x : W) (f : W → W → Int) :
    lsum L (fun i => ports C A f i x) = S 11 (fun i => ports C A f i x) := by
  refine r.sum _ ?_; intro i _ e; unfold ports
  rw [lsum_congr' (g:=fun _ => 0) (fun y => by
    rw [show lab C y i = 0 by unfold lab labB; rw [e]; rfl,rzero_mul]),lsum_zero]

theorem Roster.mark (r : Roster C L) (A : Code) (x : W) (f : W → W → Int) :
    lsum L (fun i => lab C x i*ports C A f i x) = S 11 (fun i => lab C x i*ports C A f i x) := by
  refine r.sum _ ?_; intro i _ e
  rw [show lab C x i = 0 by unfold lab labB; rw [e]; rfl,rzero_mul]

def All (C A : Code) (x : W) (L : List Nat) (a : Stat) (u : W → Int) :=
  a.used = u x ∧ a.labels = lsum L (lab C x) ∧
  Paid a (lsum L (P C A x)) (lsum L (N C A x))
    (lsum L (fun i => lab C x i*P C A x i)) (lsum L (fun i => lab C x i*N C A x i)) (hits u A x)

theorem lastOne (h : One C A x i a u) : All C A x [i] a u := by
  unfold All; simp only [lsum,Int.add_zero]; exact h

theorem attach (h : One C A x i a u) (e : All C A x L b v) :
    All C A x (i::L) (join a b) (fun y => u y + v y) := by
  refine ⟨?_,?_,?_⟩
  · change a.used+b.used = _; rw [h.1,e.1]
  · change a.labels+b.labels = _; rw [h.2.1,e.2.1]; rfl
  have l : hits (fun y => u y+v y) A x = hits u A x + hits v A x := by
    unfold hits; rw [← lsum_add]; apply lsum_congr'; intro y; ring
  rw [l]; exact merge h.2.2 e.2.2

theorem Base.localCost (h : Base C o tau) (hx : x ∈ Drop C o) (r : Roster C L)
    (e : All C (Drop C o) x L a u)
    (hw : 0 ≤ w) (z : check a tau (amount x o) w q = true) :
    q ≤ w*value (Drop C o) o u x := by
  let A := Drop C o
  have labe := e.2.1.trans (r.txEq x)
  have y := atWord (by rw [labe]; exact h.cap _ hx) (by rw [labe]; exact (centerLoss h.hc h.ho h.full hx).1) z
  have v := e.2.2
  unfold P N at v
  rw [r.port,r.port,r.mark,r.mark] at v
  have eq : lsum A (alone1 x)+lsum A (alone2 x) = deg A x := by
    rw [← lsum_add]; exact lsum_congr' (edgeParts x)
  have l := lossSlots C A x
  rw [S_congr (fun i _ => show lab C x i*ports C A amount i x =
    2*(lab C x i*ports C A alone1 i x)+lab C x i*ports C A alone2 i x by rw [ExtremalBand.signs]; ring),
    S_add,S_mul] at l
  have sn := slots C A x alone2 (fun _ => ind_nonneg _) h.cap
  have k : 2*S 11 (fun i => lab C x i*ports C A alone1 i x) + S 11 (fun i => ports C A alone2 i x) ≤
      2*deg A x ∨ tau ≠ 2 := by
    cases f : decide (tau = 2) with
    | false => exact .inr (of_decide_eq_false f)
    | true =>
      rw [of_decide_eq_true f] at sn
      left; rw [← eq]; zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (positiveSlots C A x)) sn
  have u := sound v (slots C A x alone1 (fun _ => ind_nonneg _) h.cap) sn eq h.ht l k hw y
  rw [e.1,h.ir hx] at u; exact u

theorem Base.finish (h : Base C o tau) (u : W → Int) (w n : Int) (q : W → Int)
    (e : Earn (Drop C o) q n) (v : w*216 < n)
    (z : ∀ x, x ∈ Drop C o → q x ≤ w*value (Drop C o) o u x) : False := by
  have a := lsum_le z
  rw [lsum_mul,twoCount h.hc h.ho,h.g] at a
  exact znot_lt_of_le (zle_trans e a) v

theorem noE (top : Top C) (ci : Col C i) (cj : Col C j) (none : Arc C i j → False) : E C i j = 0 :=
  (edge01 top ci.1 cj.1).resolve_right none
theorem addEq {a b c d : Int} (h : a = b) (l : c = d) : a+c = b+d := by rw [h,l]
end
end EdgeProfiles
#print axioms EdgeProfiles.Roster.dist
#print axioms EdgeProfiles.Dist.tail
#print axioms EdgeProfiles.Dist.ne
#print axioms EdgeProfiles.Roster.sum
#print axioms EdgeProfiles.Roster.txEq
#print axioms EdgeProfiles.Roster.port
#print axioms EdgeProfiles.Roster.mark
#print axioms EdgeProfiles.lastOne
#print axioms EdgeProfiles.attach
#print axioms EdgeProfiles.Base.localCost
#print axioms EdgeProfiles.Base.finish
#print axioms EdgeProfiles.noE
#print axioms EdgeProfiles.addEq

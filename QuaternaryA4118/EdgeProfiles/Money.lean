import QuaternaryA4118.EdgeProfiles.Names
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace EdgeProfiles
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}

structure Base (C : Code) (o : W) (tau : Int) : Prop extends Top C where
  ho : o ∈ C
  full : tx C o = cc C
  g : count C = 108
  low : cc C < 11
  ht : 0 ≤ tau
  cap : ∀ x, x ∈ Drop C o → tx C x ≤ tau

variable {tau : Int} {a l u v r s : Nat} {f g : Dye}

def chip (i : Nat) (f : Dye) (a : Nat) (x : W) := bit (readAt i f x) a

def Exact (A : Code) (h : W → Int) (n : Int) := lsum A h = n
def Earn (A : Code) (h : W → Int) (n : Int) := n ≤ lsum A h

theorem cash {h : W → Int} {n : Int} (w : Int) (e : Exact A h n) :
    Earn A (fun x => w*h x) (w*n) := by
  unfold Earn; rw [lsum_mul,show lsum A h = n from e]; exact zle_refl _

theorem plus {h g : W → Int} {n m : Int} (a : Earn A h n) (b : Earn A g m) :
    Earn A (fun x => h x+g x) (n+m) := by
  unfold Earn; rw [lsum_add]; exact zadd_le_add a b

theorem Base.ir (h : Base C o tau) (hx : x ∈ Drop C o) :
    ind (decide (amount x o ≠ 0)) = irr o x := by
  have e := (centerLoss h.hc h.ho h.full hx).2.2
  rcases ir01 o x with z|z
  · rw [e.mpr z,z]; rfl
  have y : amount x o ≠ 0 := fun u => absurd ((e.mp u).symm.trans z) (by decide)
  rw [decide_eq_true y,z]; rfl

theorem Base.reward (h : Base C o tau) (l : 13 ≤ deg C o) (w : Int) (hw : 0 ≤ w) :
    Earn (Drop C o) (fun x => w*ind (decide (amount x o ≠ 0))) (w*13) := by
  unfold Earn
  rw [lsum_mul,lsum_congr (fun _ hx => h.ir hx),← show deg C o = lsum (Drop C o) (irr o) from rem h.hc h.ho]
  exact zmul_le_mul_left hw l

theorem Base.origin (h : Base C o tau) (ci : MapOK C i r f) (de : debt C i = d) :
    Exact (Drop C o) (fun x => chip i f 1 x*amount x o) (2+d) := by
  unfold Exact chip; rw [← de,← h.toTop.centerTotal h.ho h.full ci.c.1 ci.c.2]
  exact lsum_congr' (fun x => by rw [ci.labEq])

theorem baseInfo (ci : MapOK C i r f) (a : Nat) (lo : 0 < a) (hi : a < r) :
    ∃ u, u < 4 ∧ f u = a ∧ (∀ x, chip i f a x = letter i u x) ∧
      ((a = 1 ∧ u = sg C i) ∨ (a ≠ 1 ∧ u ≠ sg C i)) := by
  rcases Nat.eq_or_lt_of_le (show 1 ≤ a from lo) with z|z
  · rw [← z]; exact ⟨_,sg_lt C i,ci.zero,fun x => ci.small _,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨u,hu,n,l,d⟩ := ci.find a z hi
  exact ⟨u,hu,l,fun x => d _,.inr ⟨Nat.ne_of_gt z,n⟩⟩

def initial (a : Nat) : Int := if a = 1 then 11 else 15

theorem Base.first (h : Base C o tau) (ci : MapOK C i r f) (a : Nat) (lo : 0 < a) (hi : a < r) :
    Exact (Drop C o) (chip i f a) (initial a) := by
  obtain ⟨u,hu,_,d,e⟩ := baseInfo ci a lo hi
  unfold Exact initial; rw [lsum_congr' d,firstMoment h.hc h.ho]; unfold letter
  rw [center_coord h.full ci.c.1 ci.c.2]
  rcases e with ⟨z,y⟩|⟨z,y⟩
  · rw [z,y,isC_sg ci.c.2,nbeq_refl]; rfl
  rw [ite_eq_right z,isC_other h.hm (fun b hb => h.hn i b ci.c.1 hb) ci.c.2 hu y,nbeq_false y.symm]; rfl

def cellCost (a b u v : Nat) : Int :=
  if a = 1 then 3+delta b v-bit b 1
  else if b = 1 then 3+delta a u else 4-delta a u*delta b v

theorem Base.second (h : Base C o tau) (ci : MapOK C i r f) (cj : MapOK C j s g) (ne : i ≠ j)
    (e : Link C i j f u) (z : Link C j i g v)
    (a b : Nat) (la : 0 < a) (ha : a < r) (lb : 0 < b) (hb : b < s) :
    Exact (Drop C o) (fun x => chip i f a x*chip j g b x) (cellCost a b u v) := by
  obtain ⟨i',hi,ri,ai,di⟩ := baseInfo ci a la ha
  obtain ⟨j',hj,rj,aj,dj⟩ := baseInfo cj b lb hb
  have l := e i' hi; have t := z j' hj; rw [ri] at l; rw [rj] at t
  unfold Exact cellCost
  rw [lsum_congr' (fun x => show chip i f a x*chip j g b x = letter i i' x*letter j j' x by rw [ai,aj]),
    secondMoment h.hc h.ho]
  have bo : letter j j' o = bit b 1 := by
    unfold letter bit; rw [center_coord h.full cj.c.1 cj.c.2]
    rcases dj with ⟨d,r⟩|⟨d,r⟩
    · rw [d,r,nbeq_refl]; rfl
    rw [nbeq_false d,nbeq_false r.symm]
  rw [bo]; unfold letter; rw [center_coord h.full ci.c.1 ci.c.2]
  rcases di with ⟨d,r⟩|⟨d,r⟩
  · rw [ite_eq_left d,r,nbeq_refl,ind_true,zone_mul,show size (cell C i (sg C i)) j j' = _ from t]
  rw [ite_eq_right d,nbeq_false r.symm,ind_false,rzero_mul,show ∀ a : Int, a-0 = a by intro; ring]
  rcases dj with ⟨y,w⟩|⟨y,w⟩
  · rw [ite_eq_left y,w,size_symm]; exact l
  rw [ite_eq_right y]
  have q := h.toTop.rectangle ci.c.1 cj.c.1 ne ci.c.2 cj.c.2 hi r hj w
  rw [l,t] at q; lin_eq q.symm

theorem flat (top : Top C) (ci : Col C i) (cj : Col C j) (ne : i ≠ j)
    (z : E C i j = 0) (f : Dye) : Link C i j f 0 := by
  intro v hv
  rw [top.flatCell cj.1 ci.1 ne cj.2 ((edgeSym C j i).trans z) hv]; rfl
end
end EdgeProfiles
#print axioms EdgeProfiles.cash
#print axioms EdgeProfiles.plus
#print axioms EdgeProfiles.Base.ir
#print axioms EdgeProfiles.Base.reward
#print axioms EdgeProfiles.Base.origin
#print axioms EdgeProfiles.baseInfo
#print axioms EdgeProfiles.Base.first
#print axioms EdgeProfiles.Base.second
#print axioms EdgeProfiles.flat

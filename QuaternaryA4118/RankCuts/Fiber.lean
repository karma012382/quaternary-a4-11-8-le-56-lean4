import QuaternaryA4118.RankCuts.Twin
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 200000
namespace RankCuts
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles SliceBounds SupportBounds
noncomputable section
variable {C A B : Code} {i b : Nat} {o x y : W} {m p n d t w q r z : Int}
variable {T X Y R : List V} {D U : List PV} {P v : V} {f : Mask} {g : TestV}
variable {e j b : Int}

variable {a c h : Nat} {Q : V}

structure Fiber (B : Code) (T Y : List V) (t : Int) (U : List PV) : Prop where
  pool : SupportBounds.Pool B T t
  sm : Small B
  neg : ∀ v, v ∈ T → Orth v centerV
  bas : Basis T U
  dim : (U.length:Int) ≤ 5
  long : 77 ≤ (T.length:Int)
  sub : ∀ v, v ∈ Y → v ∈ T
  sep : Y.Pairwise Sep
  wide : 39 ≤ (Y.length:Int)

theorem rigidity (s : Fiber B T Y t U) (z : ∀ v, v ∈ Y → Orth v P) (r : ∀ v, v ∈ Y → Orth v Q)
    (hv : v ∈ T) (d : Orth v P) (l : ¬ Orth v Q) : ∀ w, w ∈ T → Orth w P := by
  rcases silentOr T P with a|a
  · exact a
  obtain ⟨D,b⟩ := basis Y
  have e := twoRanks s.bas b s.sub (fun _ h => ⟨z _ h,r _ h⟩) ⟨a,v,hv,d,l⟩
  have m := level3 s.pool.valid (fun _ h => s.pool.rays _ (s.sub _ h)) s.sep b (by
    zlin zle_trans e s.dim)
  exact absurd (zle_trans s.wide m) (by decide)

def dropBit (T Y : List V) (i c : Nat) := active T i c && !(active Y i c)

theorem fell (hi : i < 11) (hc : c < 4) (w : dropBit T Y i c = true) :
    Lit T (probe i c) ∧ ∀ v, v ∈ Y → Orth v (probe i c) := by
  have l : active T i c = true ∧ active Y i c = false := by
    unfold dropBit at w
    cases r : active T i c <;> cases p : active Y i c <;> rw [r,p] at w <;>
      first | exact absurd w (by decide) | exact ⟨rfl,rfl⟩
  refine ⟨?_,fun _ h => allActive _ _ h _ _ hi hc l.2⟩
  rcases silentOr T (probe i c) with u|u
  · have q := of_decide_eq_true l.1
    rw [lsum_congr (g:=fun _ => 0) (fun _ h => nzO (u _ h)),lsum_zero] at q
    exact absurd q (zlt_irrefl _)
  exact u

theorem singleSide (s : Fiber B T Y t U) (hv : v ∈ T) (p : ¬ Orth v Q)
    (z : ∀ v, v ∈ Y → Orth v Q) (r : Same v (radical x y)) (k : ag x y = 2)
    (hi : i < 11) (ha : a < 11)
    (d : dropBit T Y i (coord i x) = true) (w : dropBit T Y a (coord a x) = true) :
    i = a := by
  obtain ⟨l,o⟩ := fell hi (c_lt x) d
  obtain ⟨u,b⟩ := fell ha (c_lt x) w
  have ne : ∀ j, j < 11 → dropBit T Y j (coord j x) = true →
      coord j y ≠ coord j x := by
    intro j hj q e
    obtain ⟨⟨g,hg,t⟩,m⟩ := fell hj (c_lt x) q
    apply t
    apply rigidity s m z hv _ p _ hg
    apply (r _).mpr
    unfold Orth radical
    rw [linear,k,probe_eq _ hj (c_lt x),probe_eq _ hj (c_lt x),e,nbeq_refl]
    exact ⟨44,rfl⟩
  have f : Orth v (diff (probe i (coord i x)) (probe a (coord a x))) := by
    apply (r _).mpr
    apply symO
    unfold Orth radical
    rw [diff_eq,symmetric (probe i _),symmetric (probe a _),linear,linear,k,
      probe_eq _ hi (c_lt x),probe_eq _ hi (c_lt x),probe_eq _ ha (c_lt x),probe_eq _ ha (c_lt x),
      nbeq_refl,nbeq_refl,nbeq_false (ne i hi d),nbeq_false (ne a ha w)]
    exact ⟨0,rfl⟩
  have y := rigidity s (fun _ h => symO (difO (symO (o _ h)) (symO (b _ h)))) z hv f p
  cases h : Nat.beq i a with
  | true => exact nbeq_eq h
  | false =>
    have c := twinCap s.pool s.sm s.neg hi (c_lt x) ha (c_lt x) (nbeq_ne h) y
    have q := litCost s.pool.rays s.pool.sep s.bas s.dim (level4 s.pool.valid) l
    exact absurd (show (7*11:Int) ≤ 20+55 by
      zlin zadd_le_add (zle_trans q c) (show 7*11 ≤ (T.length:Int) from s.long)) (by decide)
end
end RankCuts
#print axioms RankCuts.rigidity
#print axioms RankCuts.fell
#print axioms RankCuts.singleSide

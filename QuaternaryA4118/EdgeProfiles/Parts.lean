import QuaternaryA4118.EdgeProfiles.Regular
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace EdgeProfiles
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}

variable {f : Nat → Int}
structure Island (C : Code) (i : Nat) : Prop where
  ci : Col C i
  di : debt C i = 0
structure Pair (C : Code) (i j : Nat) : Prop where
  ci : Col C i
  cj : Col C j
  e : Arc C i j
  di : debt C i = 1
  dj : debt C j = 1
structure Fork (C : Code) (i j k : Nat) : Prop where
  ci : Col C i
  cj : Col C j
  ck : Col C k
  e : Arc C i j
  u : Arc C i k
  ne : j ≠ k
  di : debt C i = 2
  dj : debt C j = 1
  dk : debt C k = 1

theorem Pool.single (a : Pool C f) (h : 0 < S 11 f) (z : wt f (debt C) = 0) :
    ∃ i g, Island C i ∧ Pool C g ∧ S 11 g = S 11 f-1 ∧ wt g (debt C) = 0 ∧
      ∀ v, wt f v = v i + wt g v := by
  obtain ⟨i,ci,e⟩ := a.some h
  have b := a.drop e
  rw [takeWt ci.1] at z
  have l := a.top.nonneg ci.1
  exact ⟨i,_,⟨ci,zle_antisymm (by zlin zadd_le_add (zle_of_eq z) b.sumN) l⟩,b,
    by lin_eq (eraseSum ci.1 e).symm,zle_antisymm (by zlin zadd_le_add (zle_of_eq z) l) b.sumN,
    takeWt ci.1⟩

theorem Pool.empty (a : Pool C f) (h : S 11 f = 0) (g : Nat → Int) : wt f g = 0 := by
  have u : ∀ i, i < 11 → 0 ≤ f i := by
    intro i hi; rcases a.ok i hi with z|⟨z,_⟩ <;> rw [z] <;> decide
  apply S_eq_zero; intro i hi; rw [S_zero_each u h hi,rzero_mul]

def LightPool (f : Nat → Int) (C : Code) := ∀ i, Col C i → f i = 1 → debt C i ≤ 1

theorem Pool.choose (a : Pool C f) :
    LightPool f C ∨ ∃ i, Col C i ∧ f i = 1 ∧ 2 ≤ debt C i := by
  let g := fun i => f i*ind (decide (2 ≤ debt C i))
  rcases zle_or_lt (S 11 g) 0 with e|e
  · have nn : ∀ i, i < 11 → 0 ≤ g i := by
      intro i hi; unfold g
      rcases a.ok _ hi with z|⟨z,_⟩ <;> rw [z]
      · exact zle_of_eq (by ring)
      rw [zone_mul]; exact ind_nonneg _
    left; intro i ci y
    have r := S_zero_each nn (zle_antisymm e (S_nonneg nn)) ci.1
    unfold g at r; rw [y,zone_mul] at r
    rcases zle_or_lt (debt C i) 1 with b|b
    · exact b
    rw [decide_eq_true (show 2 ≤ debt C i from b)] at r; exact absurd r (by decide)
  obtain ⟨i,hi,z⟩ := some_lt (n:=11) (g:=g) (f:=fun _ => 0) (by rw [S_const]; exact e)
  unfold g at z
  rcases a.ok _ hi with h|⟨h,ci⟩
  · rw [h,rzero_mul] at z; exact absurd z (by decide)
  cases b : decide (2 ≤ debt C i) with
  | true => exact .inr ⟨i,ci,h,of_decide_eq_true b⟩
  | false => rw [b,ind_false,h] at z; exact absurd z (by decide)

theorem Pool.pair (a : Pool C f) (cl : Closed C f) (v : LightPool f C) (h : 0 < wt f (debt C)) :
    ∃ i j g, Pair C i j ∧ Pool C g ∧ Closed C g ∧ LightPool g C ∧
      S 11 g = S 11 f-2 ∧ wt g (debt C) = wt f (debt C)-2 ∧
      ∀ u, wt f u = u i + (u j + wt g u) := by
  obtain ⟨i,ci,y,e⟩ := a.find (t:=0) (by rw [rzero_mul]; exact h)
  obtain ⟨j,hj,r⟩ := pickEdge (zadd_one_le_of_lt e)
  have q : Arc C i j := (a.top.ident ci.1 hj r).2.2.2.1
  have l := cl i j ci.1 hj y q
  have cj := a.col hj l
  have d := zle_antisymm (v i ci y) (zadd_one_le_of_lt e)
  have b := zle_antisymm (v j cj l) (arcDegree a.top hj ci.1 q.flip)
  have t := keep l q.ne.symm
  have p := a.drop y
  have s := p.drop t
  refine ⟨i,j,_,⟨ci,cj,q,d,b⟩,s,?_,?_,?_,?_,?_⟩
  · intro k m hk hm f1 w
    obtain ⟨f2,nj⟩ := p.back hk f1
    obtain ⟨f3,ni⟩ := a.back hk f2
    refine keep (keep (cl k m hk hm f3 w) ?_) ?_
    · intro z; rw [z] at w; exact nj (lone a.top ci.1 hj hk q d w.flip)
    intro z; rw [z] at w; exact ni (lone a.top hj ci.1 hk q.flip b w.flip)
  · intro k ck z; exact v k ck (a.back ck.1 (p.back ck.1 z).1).1
  · rw [eraseSum ci.1 y,eraseSum hj t]; ring
  · rw [takeWt (f:=f) ci.1,takeWt (f:=cut f i) hj,d,b]; ring
  intro u; rw [takeWt ci.1,takeWt hj]

theorem Pool.fork (a : Pool C f) (cl : Closed C f) (reg : Reg C)
    (ci : Col C i) (y : f i = 1) (d : 2 ≤ debt C i) :
    ∃ j k g, Fork C i j k ∧ Pool C g ∧ Closed C g ∧
      S 11 g = S 11 f-3 ∧ wt g (debt C) = wt f (debt C)-4 ∧
      ∀ u, wt f u = u i + (u j + (u k + wt g u)) := by
  obtain ⟨j,k,cj,ck,e,u,n⟩ := twoArcs a.top ci.1 d
  obtain ⟨di,adj⟩ := reg i ci d
  have dj := adj j cj e
  have dk := adj k ck u
  have l := keep (cl i j ci.1 cj.1 y e) e.ne.symm
  have t := keep (keep (cl i k ci.1 ck.1 y u) u.ne.symm) n.symm
  have p := a.drop y
  have q := p.drop l
  have s := q.drop t
  refine ⟨j,k,_,⟨ci,cj,ck,e,u,n,di,dj,dk⟩,s,?_,?_,?_,?_⟩
  · intro r m hr hm f1 w
    obtain ⟨f2,nk⟩ := q.back hr f1
    obtain ⟨f3,nj⟩ := p.back hr f2
    obtain ⟨f4,ni⟩ := a.back hr f3
    refine keep (keep (keep (cl r m hr hm f4 w) ?_) ?_) ?_
    · intro z; rw [z] at w; exact (both a.top ci.1 cj.1 ck.1 e u n di hr w.flip).elim nj nk
    · intro z; rw [z] at w; exact ni (lone a.top cj.1 ci.1 hr e.flip dj w.flip)
    intro z; rw [z] at w; exact ni (lone a.top ck.1 ci.1 hr u.flip dk w.flip)
  · rw [eraseSum ci.1 y,eraseSum cj.1 l,eraseSum ck.1 t]; ring
  · rw [takeWt (f:=f) ci.1,takeWt (f:=cut f i) cj.1,takeWt (f:=cut (cut f i) j) ck.1,di,dj,dk]; ring
  intro g; rw [takeWt ci.1,takeWt cj.1,takeWt ck.1]
end
end EdgeProfiles
#print axioms EdgeProfiles.Pool.single
#print axioms EdgeProfiles.Pool.empty
#print axioms EdgeProfiles.Pool.choose
#print axioms EdgeProfiles.Pool.pair
#print axioms EdgeProfiles.Pool.fork

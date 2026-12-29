import QuaternaryA4118.Peeling.Peel
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Peeling
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells
noncomputable section

def invV (u : V) := diff nullV u
def side (u v : V) : Prop := v = u ∨ v = invV u

theorem orth_side {u v z : V} (a : side u v) (h : Orth u z) : Orth v z := by
  rcases a with rfl|rfl
  · exact h
  · exact difO (by unfold Orth; rw [null_left]; exact ⟨0,rfl⟩) h

theorem opposite {x y : W} (h : Far 8 x y) : Sep (radical x y) (invV (radical x y)) := by
  obtain ⟨i,hi,a,_⟩ := spare h h h
  have e : prodV (radical x y) (probe i (coord i x)) = 44 := by
    rw [radical,linear,probe_eq _ hi (c_lt x),probe_eq _ hi (c_lt x),
      nbeq_refl,nbeq_false a,ind_false,ind_true]; ring
  refine ⟨probe i (coord i x),?_⟩
  rw [diff_eq,invV,diff_eq,null_left,e]
  exact notTriGap 29 88 (by decide) (by decide)

theorem fresh {C : Code} {u v : V} (desc : InRad C u) (a : side u v)
    {x y : W} (h : Far 8 x y) (f : ∀ z, z ∈ C → Far 8 x z) :
    Sep (radical x y) v ∧ Sep (invV (radical x y)) v := by
  have w : ∃ i, i < 11 ∧ coord i y ≠ coord i x ∧ prodV u (probe i (coord i x)) = 0 := by
    rcases desc with e|⟨z,b,hz,hb,rfl⟩
    · obtain ⟨i,hi,t,_⟩ := spare h h h
      exact ⟨i,hi,t,by rw [e,null_left]⟩
    · obtain ⟨i,hi,t,g,k⟩ := spare h (f _ hz) (f _ hb)
      refine ⟨i,hi,t,?_⟩
      rw [radical,linear,probe_eq _ hi (c_lt x),probe_eq _ hi (c_lt x),
        nbeq_false g,nbeq_false k,ind_false]; ring
  obtain ⟨i,hi,t,b⟩ := w
  let p := probe i (coord i x)
  have z : prodV v p = 0 := by
    rcases a with rfl|rfl
    · exact b
    · unfold p; rw [invV,diff_eq,null_left,b]; rfl
  have e : prodV (radical x y) p = 44 := by
    unfold p
    rw [radical,linear,probe_eq _ hi (c_lt x),probe_eq _ hi (c_lt x),
      nbeq_refl,nbeq_false t,ind_false,ind_true]; ring
  refine ⟨⟨p,?_⟩,⟨p,?_⟩⟩
  · rw [diff_eq,z,e]; exact notTriGap 14 44 (by decide) (by decide)
  · rw [diff_eq,z,invV,diff_eq,null_left,e]
    intro bad
    have r := tmul (-1) bad
    rw [show (-1:Int)*(0-44-0) = 44 by ring] at r
    exact notTriGap 14 44 (by decide) (by decide) r

structure Signed (R T : List V) : Prop where
  sep : T.Pairwise Sep
  src : ∀ v, v ∈ T → ∃ u, u ∈ R ∧ side u v
  n : (T.length:Int) = 2*(R.length:Int)-1

theorem Signed.add {C : Code} {D : List PV} {R T : List V} (s : Signed R T)
    (h : Pack C D R) {x y : W} (g : Far 8 x y) (f : ∀ z, z ∈ C → Far 8 x z) :
    Signed (radical x y::R) (radical x y::invV (radical x y)::T) := by
  have e : ∀ v, v ∈ T → Sep (radical x y) v ∧ Sep (invV (radical x y)) v := by
    intro v hv; obtain ⟨u,hu,a⟩ := s.src v hv
    exact fresh (h.desc _ hu) a g f
  refine ⟨.cons ?_ (.cons (fun v hv => (e _ hv).2) s.sep),?_,?_⟩
  · intro v hv
    cases hv with
    | head => exact opposite g
    | tail _ a => exact (e _ a).1
  · intro v hv
    cases hv with
    | head => exact ⟨_,.head _,.inl rfl⟩
    | tail _ hv =>
      cases hv with
      | head => exact ⟨_,.head _,.inr rfl⟩
      | tail _ hv =>
        obtain ⟨u,hu,b⟩ := s.src v hv
        exact ⟨u,.tail _ hu,b⟩
  · change (T.length:Int)+1+1 = 2*((R.length:Int)+1)-1
    rw [s.n]; ring

theorem Signed.rank {C : Code} {D : List PV} {R T : List V} (s : Signed R T)
    (h : Pack C D R) (n : Nat) (u : pow3 n < 2*(R.length:Int)-1) :
    (D.length:Int)+2*((n:Int)+1) ≤ 34 := by
  have iso : ∀ v, v ∈ T → ∀ w, w ∈ T → Orth v w := by
    intro v hv w hw
    obtain ⟨x,hx,a⟩ := s.src v hv
    obtain ⟨y,hy,b⟩ := s.src w hw
    exact orth_side a (symO (orth_side b (h.isot y hy x hx)))
  have orth : ∀ v, v ∈ T → ∀ p, p ∈ D → Orth v p.1 ∧ Orth v p.2 := by
    intro v hv p hp
    obtain ⟨x,hx,a⟩ := s.src v hv
    exact ⟨orth_side a (h.ortho x hx p hp).1,orth_side a (h.ortho x hx p hp).2⟩
  exact grow n T s.sep iso D h.diag (fun v hv w hw p hp =>
    ⟨difO (orth v hv p hp).1 (orth w hw p hp).1,
      difO (orth v hv p hp).2 (orth w hw p hp).2⟩) (by rw [s.n]; exact u)

end
end Peeling
#print axioms Peeling.orth_side
#print axioms Peeling.opposite
#print axioms Peeling.fresh
#print axioms Peeling.Signed.add
#print axioms Peeling.Signed.rank

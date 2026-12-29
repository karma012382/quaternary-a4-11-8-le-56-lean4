import QuaternaryA4118.GramSpace.Walk
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace GramSpace
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling
noncomputable section

def InSpace (C : Code) (u : V) := ∀ v, Perp v C → Orth u v

theorem fromWord {C : Code} {x : W} (hx : x ∈ C) : InSpace C (liftW x) :=
  fun _ h => symO (h x hx)
theorem fromEdge {C : Code} {x y : W} (hx : x ∈ C) (hy : y ∈ C) : InSpace C (radical x y) :=
  fun v h => oMix _ (fromWord hx v h) (fromWord hy v h)

structure Frame (C E : Code) (D : List PV) : Prop where
  ladder : Ladder prodV D
  rows : ∀ q, q ∈ D → InSpace C q.1
  cols : ∀ q, q ∈ D → InSpace E q.2

theorem Frame.up {A B C E : Code} {D : List PV} (f : Frame A B D) (h : Sub A C) (g : Sub B E) :
    Frame C E D :=
  ⟨f.ladder,fun q hq v hv => f.rows q hq v (fun _ hz => hv _ (h _ hz)),
    fun q hq v hv => f.cols q hq v (fun _ hz => hv _ (g _ hz))⟩

theorem Frame.push {C E : Code} {D : List PV} (f : Frame C E D)
    {u : V} {y : W} (a : InSpace C u) (b : y ∈ E)
    (p : ¬ Orth u (liftW y)) (o : ∀ q, q ∈ D → Orth u q.2) :
    Frame C E ((u,liftW y)::D) := by
  refine ⟨⟨p,o,f.ladder⟩,?_,?_⟩
  · intro q hq; cases hq with
    | head => exact a
    | tail _ h => exact f.rows _ h
  · intro q hq; cases hq with
    | head => exact fromWord b
    | tail _ h => exact f.cols _ h

theorem Frame.cross {C E : Code} {D : List PV} (f : Frame C E D) {v : V} (h : Perp v E) :
    ∀ q, q ∈ D → Orth v q.2 := fun q hq => symO (f.cols q hq v h)

theorem norm (x : W) : ¬ Orth (liftW x) (liftW x) := by
  unfold Orth; rw [wdot,ag,ag_self]
  exact notTriGap 14 44 (by decide) (by decide)

theorem values {x y : W} (f : Far 8 x y) (e : irr x y = 1) : ag x y = 1 ∨ ag x y = 2 := by
  unfold irr at e
  unfold ag
  rcases tiny (low f) with a|a|a|a <;> rw [a] at e ⊢
  · exact absurd e (by decide)
  · exact .inl rfl
  · exact .inr rfl
  · exact absurd e (by decide)

theorem edge {x y : W} (f : Far 8 x y) (e : irr x y = 1) :
    ¬ Orth (liftW x) (liftW y) := by
  unfold Orth; rw [wdot]
  rcases values f e with h|h <;> rw [h]
  · exact notTriGap 1 4 (by decide) (by decide)
  · exact notTriGap 2 8 (by decide) (by decide)

theorem across {x y z : W} (f : Far 8 x y) (e : irr x y = 1)
    (g : Far 8 y z) (a : irr y z = 1) (b : Orth (liftW x) (liftW z)) :
    ¬ Orth (radical x y) (liftW z) := by
  intro h
  unfold Orth radical at h
  rw [linear,wdot y z] at h
  have r := tsub h b
  rw [show prodV (liftW x) (liftW z)+ag x y*(4*ag y z)-prodV (liftW x) (liftW z) =
    ag x y*(4*ag y z) by ring] at r
  rcases values f e with u|u <;> rcases values g a with v|v <;> rw [u,v] at r
  · exact notTriGap 1 4 (by decide) (by decide) r
  · exact notTriGap 2 8 (by decide) (by decide) r
  · exact notTriGap 2 8 (by decide) (by decide) r
  · exact notTriGap 5 16 (by decide) (by decide) r

theorem out2 {C : Code} (hc : Valid C) {x y : W} (hx : x ∈ C)
    (hy : y ∈ Drop C x) (d : deg C x = 1) (e : irr x y = 1) :
    Perp (liftW x) (Drop (Drop C x) y) :=
  noEdge (fun _ hz => farDrop hc hx (subDrop hz)) (zle_of_eq (quiet hc hx hy d e))

theorem Walk.shift {C B : Code} {x : W} {n : Nat} (w : Walk C x B n) (hc : Valid C)
    {D : List PV} (f : Frame B B D) :
    ∃ L, Frame C (Drop C x) L ∧ (L.length:Int) = (D.length:Int)+(n:Int) := by
  induction w with
  | stop hx _ =>
    exact ⟨D,f.up (fun _ h => subDrop h) (fun _ h => h),by change _ = _+0; ring⟩
  | @step C x y B n hx d hy e w ih =>
    obtain ⟨L,l,t⟩ := ih (isDrop hc x) f
    have a : Frame C (Drop C x) L := l.up (fun _ h => subDrop h) (fun _ h => subDrop h)
    refine ⟨_,a.push (fromWord hx) hy (edge (farDrop hc hx hy) e) (l.cross (out2 hc hx hy d e)),?_⟩
    rw [List.length_cons,Int.natCast_succ,t,Int.natCast_succ]; ring

def Gain (C B : Code) (k : Int) := ∀ {D}, Frame B B D →
    ∃ L, Frame C C L ∧ (L.length:Int) = (D.length:Int)+k

theorem Walk.gain {C B : Code} {x : W} {n : Nat} (w : Walk C x B n) (hc : Valid C) :
    Gain C B (n:Int) := by
  intro D f
  obtain ⟨L,l,t⟩ := w.shift hc f
  exact ⟨L,l.up (fun _ h => h) (fun _ h => subDrop h),t⟩

theorem Gain.up {C B A : Code} {k : Int} (g : Gain C B k) (s : Sub C A) : Gain A B k := by
  intro D f
  obtain ⟨L,l,e⟩ := g f
  exact ⟨L,l.up s s,e⟩

theorem one {C B : Code} {x : W} (s : Sub B C) (hx : x ∈ C)
    (o : Perp (liftW x) B) : Gain C B 1 := by
  intro D f
  exact ⟨_,(f.up s s).push (fromWord hx) hx (norm x) (f.cross o),rfl⟩

theorem consO {x u v : V} {D : List PV} (h : Orth x v) (k : ∀ q, q ∈ D → Orth x q.2) :
    ∀ q, q ∈ (u,v)::D → Orth x q.2 := by
  intro q hq
  cases hq with
  | head => exact h
  | tail _ t => exact k _ t

theorem Walk.next {C B : Code} {x : W} {n : Nat} (w : Walk C x B (n+1)) :
    ∃ y, x ∈ C ∧ deg C x = 1 ∧ y ∈ Drop C x ∧ irr x y = 1 ∧ Walk (Drop C x) y B n := by
  generalize he : n+1 = m at w
  cases w with
  | stop => cases he
  | step hx d hy e a =>
    have h := Nat.succ.inj he
    rw [h]; exact ⟨_,hx,d,hy,e,a⟩

theorem short3 {C B : Code} {x : W} (w : Walk C x B 2) (hc : Valid C) : Gain C B 3 := by
  obtain ⟨y,hx,d,hy,e,a⟩ := w.next
  ·
    have u := a.out (isDrop hc x)
    have o := out2 hc hx hy d e
    have t : Perp (liftW x) B := fun _ h => o _ (a.sub _ h)
    have s : Sub B C := fun _ h => subDrop (subDrop (a.sub _ h))
    obtain ⟨z,_,_,hz,g,b⟩ := a.next
    ·
      have v := b.out (isDrop (isDrop hc x) y)
      have xy := farDrop hc hx hy
      have yz := farDrop (isDrop hc x) hy hz
      have h := subDrop hy
      have j := subDrop (subDrop hz)
      have i := oPair xy e
      intro D f
      have a₁ := (f.up s s).push (fromWord hx) hx (norm x) (f.cross t)
      have a₂ := a₁.push (fromWord j) h (fun h => edge yz g (symO h)) (consO (symO (o _ hz)) (f.cross v))
      refine ⟨_,a₂.push (fromEdge hx h) j (across xy e yz g (o _ hz))
        (consO i.2 (consO i.1 (f.cross (fun _ h => oMix _ (t _ h) (u _ h))))),?_⟩
      change (D.length:Int)+1+1+1 = _; ring

theorem short4 {C B : Code} {x : W} (w : Walk C x B 3) (hc : Valid C) : Gain C B 4 := by
  obtain ⟨y,hx,d,hy,e,a⟩ := w.next
  ·
    have u := a.out (isDrop hc x)
    have o := out2 hc hx hy d e
    have t : Perp (liftW x) B := fun _ h => o _ (a.sub _ h)
    have s : Sub B C := fun _ h => subDrop (subDrop (a.sub _ h))
    obtain ⟨z,_,d',hz,g,b⟩ := a.next
    ·
      have v := b.out (isDrop (isDrop hc x) y)
      have o' := out2 (isDrop hc x) hy hz d' g
      have xy := farDrop hc hx hy
      have yz := farDrop (isDrop hc x) hy hz
      have h := subDrop hy
      have j := subDrop (subDrop hz)
      have i := oPair xy e
      obtain ⟨r,_,_,hr,_,c⟩ := b.next
      ·
        have vr := c.out (isDrop (isDrop (isDrop hc x) y) z)
        have l := subDrop (subDrop (subDrop hr))
        have xr := o _ (subDrop hr)
        have yr := o' _ hr
        intro D f
        have a₁ := (f.up s s).push (fromWord hx) hx (norm x) (f.cross t)
        have a₂ := a₁.push (fromWord j) h (fun h => edge yz g (symO h)) (consO (symO (o _ hz)) (f.cross v))
        have a₃ := a₂.push (fromWord l) l (norm r) (consO (symO yr) (consO (symO xr) (f.cross vr)))
        refine ⟨_,a₃.push (fromEdge hx h) j (across xy e yz g (o _ hz))
          (consO (oMix _ xr yr) (consO i.2 (consO i.1 (f.cross (fun _ h => oMix _ (t _ h) (u _ h)))))),?_⟩
        change (D.length:Int)+1+1+1+1 = _; ring
end
end GramSpace
#print axioms GramSpace.fromWord
#print axioms GramSpace.fromEdge
#print axioms GramSpace.Frame.up
#print axioms GramSpace.Frame.push
#print axioms GramSpace.Frame.cross
#print axioms GramSpace.norm
#print axioms GramSpace.values
#print axioms GramSpace.edge
#print axioms GramSpace.across
#print axioms GramSpace.out2
#print axioms GramSpace.Walk.shift
#print axioms GramSpace.Walk.gain
#print axioms GramSpace.Gain.up
#print axioms GramSpace.one
#print axioms GramSpace.consO
#print axioms GramSpace.Walk.next
#print axioms GramSpace.short3
#print axioms GramSpace.short4

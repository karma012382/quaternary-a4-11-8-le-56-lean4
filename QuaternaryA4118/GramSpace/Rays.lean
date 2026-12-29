import QuaternaryA4118.GramSpace.Cover
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace GramSpace
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling
noncomputable section

structure Fan (C : Code) (R T : List V) : Prop where
  desc : ∀ u, u ∈ R → InRad C u
  signed : Signed R T
  perp : ∀ u, u ∈ R → Perp u C

def both (x y : W) (T : List V) := radical x y::invV (radical x y)::T

 
inductive Selection : Code → List V → Prop where
  | nil : Selection [] [nullV]
  | skip {C B T} (s : Sub B C) (u : ∀ v, deg B v ≤ deg C v) (l : Selection B T) : Selection C T
  | pair {C B T x y} (f : Far 8 x y) (e : irr x y = 1)
      (hx : x ∈ C) (hy : y ∈ C) (s : Sub B C) (a : ∀ g, lsum C g = g x+(g y+lsum B g))
      (l : Selection B T) : Selection C (both x y T)
  | tri {C B T x y z} (f : Far 8 x y) (g : Far 8 y z) (h : Far 8 z x)
      (e : irr x y = 1) (i : irr y z = 1) (j : irr z x = 1)
      (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) (s : Sub B C)
      (a : ∀ w, lsum C w = w x+(w y+(w z+lsum B w)))
      (l : Selection B T) : Selection C (both x y (both y z (both z x T)))

def Extend (C B : Code) (l n : Int) := ∀ {R T}, Fan B R T →
    ∃ R' T', Fan C R' T' ∧ (R'.length:Int) = (R.length:Int)+l ∧ Cover C B T T' n ∧ (Selection B T → Selection C T')

theorem keep {C B : Code} (s : Sub B C)
    (o : ∀ z, z ∈ C → z ∈ B ∨ Perp (liftW z) B)
    {R T : List V} (f : Fan B R T) : Fan C R T := by
  refine ⟨fun _ h => subRad s (f.desc _ h),f.signed,?_⟩
  intro u hu z hz
  rcases o z hz with b|b
  · exact f.perp u hu _ b
  · exact symO (cross_rad (f.desc _ hu) b)

theorem Fan.freshBoth {C : Code} {R T : List V} (f : Fan C R T)
    {x y : W} (h : Far 8 x y) (u : ∀ z, z ∈ C → Far 8 x z) :
    ∀ v, v ∈ T → Sep (radical x y) v ∧ Sep (invV (radical x y)) v := by
  intro v hv
  obtain ⟨w,hw,a⟩ := f.signed.src _ hv
  exact fresh (f.desc _ hw) a h u

theorem Fan.push {C : Code} {R T : List V} (f : Fan C R T) {x y : W}
    (hx : x ∈ C) (hy : y ∈ C) (h : Far 8 x y) (o : Perp (radical x y) C)
    (k : ∀ v, v ∈ T → Sep (radical x y) v ∧ Sep (invV (radical x y)) v) :
    Fan C (radical x y::R) (radical x y::invV (radical x y)::T) := by
  refine ⟨?_,⟨.cons ?_ (.cons (fun v hv => (k _ hv).2) f.signed.sep),?_,?_⟩,?_⟩
  · intro u hu; cases hu with
    | head => exact .inr ⟨_,_,hx,hy,rfl⟩
    | tail _ a => exact f.desc _ a
  · intro v hv; cases hv with
    | head => exact opposite h
    | tail _ a => exact (k _ a).1
  · intro v hv; cases hv with
    | head => exact ⟨_,.head _,.inl rfl⟩
    | tail _ hv =>
      cases hv with
      | head => exact ⟨_,.head _,.inr rfl⟩
      | tail _ hv =>
        obtain ⟨u,hu,b⟩ := f.signed.src v hv
        exact ⟨u,.tail _ hu,b⟩
  · change (T.length:Int)+1+1 = 2*((R.length:Int)+1)-1
    rw [f.signed.n]; ring
  · intro u hu; cases hu with
    | head => exact o
    | tail _ a => exact f.perp _ a

theorem farRev {x y : W} (f : Far 8 x y) : Far 8 y x := by
  unfold Far; rw [hd_comm]; exact f

def Distinct (u v : V) := ∀ w, side v w → Sep u w ∧ Sep (invV u) w

theorem sepRev {x y : V} (h : Sep x y) : Sep y x := by
  obtain ⟨p,h⟩ := h
  refine ⟨p,fun t => h ?_⟩
  rw [diff_eq] at t ⊢
  rw [show prodV x p-prodV y p = -1*(prodV y p-prodV x p) by ring]
  exact tmul _ t

theorem Distinct.rev {u v : V} (d : Distinct u v) : Distinct v u := by
  intro w h
  rcases h with rfl|rfl
  · exact ⟨sepRev (d _ (.inl rfl)).1,sepRev (d _ (.inr rfl)).1⟩
  · exact ⟨sepRev (d _ (.inl rfl)).2,sepRev (d _ (.inr rfl)).2⟩

theorem fork {x y z : W} (h : Far 8 x y) (g : Far 8 x z) :
    Distinct (radical x y) (radical y z) := by
  intro w a
  apply fresh (C:=[y,z]) (.inr ⟨y,z,.head _,.tail _ (.head _),rfl⟩) a h
  intro b hb
  cases hb with
  | head => exact h
  | tail _ k =>
    cases k with
    | head => exact g
    | tail _ k => nomatch k

theorem prepend {T : List V} {u v : V} (d : Distinct u v)
    (f : ∀ w, w ∈ T → Sep u w ∧ Sep (invV u) w) :
    ∀ w, w ∈ v::invV v::T → Sep u w ∧ Sep (invV u) w := by
  intro w hw
  cases hw with
  | head => exact d _ (.inl rfl)
  | tail _ k =>
    cases k with
    | head => exact d _ (.inr rfl)
    | tail _ k => exact f _ k

theorem pathPair {C B : Code} {x : W} (w : Walk C x B 1) (hc : Valid C) :
    Extend C B 1 2 := by
  have o := w.out hc
  obtain ⟨y,hx,_,hy,e,v⟩ := w.next
  have p := v.out (isDrop hc x)
  have s : Sub B (Drop C x) := fun _ h => subDrop (v.sub _ h)
  have xy := farDrop hc hx hy
  have t := oPair xy e
  cases v with
  | stop =>
    have a : ∀ z, z ∈ C → z = x ∨ z = y ∨ z ∈ Drop (Drop C x) y := by
      intro z hz
      exact (splitDrop hc hx hz).imp_right (splitDrop (isDrop hc x) hy)
    intro R T f
    have j := keep (C:=C) (fun _ h => subDrop (s _ h)) (by
      intro z hz
      rcases a z hz with rfl|rfl|b
      · exact .inr o
      · exact .inr p
      · exact .inl b) f
    have b : Perp (radical x y) C := by
      intro z hz
      rcases a z hz with rfl|rfl|b
      · exact t.1
      · exact t.2
      · exact oMix _ (o _ b) (p _ b)
    refine ⟨_,_,j.push hx (subDrop hy) xy b (f.freshBoth xy (fun _ h => farDrop hc hx (s _ h))),rfl,?_,
      fun l => .pair xy e hx (subDrop hy) (fun _ h => subDrop (s _ h))
        (fun g => by rw [sumDrop hc hx,sumDrop (isDrop hc x) hy]) l⟩
    intro b hb m
    obtain ⟨a,k⟩ := outEdge hb xy e (fun i hi => m i hi _ (.head _))
    refine ⟨fun i hi u hu => m i hi _ (.tail _ (.tail _ hu)),?_⟩
    rw [sumDrop hc hx,sumDrop (isDrop hc x) hy]; zlin zadd_le_add a k
end
end GramSpace
#print axioms GramSpace.keep
#print axioms GramSpace.Fan.freshBoth
#print axioms GramSpace.Fan.push
#print axioms GramSpace.farRev
#print axioms GramSpace.sepRev
#print axioms GramSpace.Distinct.rev
#print axioms GramSpace.fork
#print axioms GramSpace.prepend
#print axioms GramSpace.pathPair

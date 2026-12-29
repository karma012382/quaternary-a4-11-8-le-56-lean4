import QuaternaryA4118.GramSpace.Rays
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace GramSpace
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling
noncomputable section

def Minus (x y z : W) := ag x y*ag y z*ag z x = 2 ∨ ag x y*ag y z*ag z x = 8

theorem trichotomy {x y z : W} (f : Far 8 x y) (g : Far 8 y z) (h : Far 8 z x)
    (e : irr x y = 1) (a : irr y z = 1) (b : irr z x = 1) :
    (Minus x y z ∧ Orth (radical x y) (liftW z) ∧ Orth (radical y z) (liftW x) ∧
      Orth (radical z x) (liftW y)) ∨
    (¬ Orth (radical x y) (liftW z)) ∧ (¬ Orth (radical y z) (liftW x)) ∧
      (¬ Orth (radical z x) (liftW y)) := by
  unfold Minus Orth radical
  rw [linear,linear,linear,wdot,wdot,wdot,wdot,wdot,wdot,
    show ag x z = ag z x from congrArg Int.ofNat (ag_comm x z),
    show ag y x = ag x y from congrArg Int.ofNat (ag_comm y x),
    show ag z y = ag y z from congrArg Int.ofNat (ag_comm z y)]
  rcases values f e with i|i <;> rcases values g a with j|j <;>
    rcases values h b with k|k <;> rw [i,j,k]
  · exact .inr ⟨notTriGap 2 8 (by decide) (by decide),notTriGap 2 8 (by decide) (by decide),notTriGap 2 8 (by decide) (by decide)⟩
  · exact .inl ⟨.inl rfl,⟨4,rfl⟩,⟨4,rfl⟩,⟨4,rfl⟩⟩
  · exact .inl ⟨.inl rfl,⟨4,rfl⟩,⟨4,rfl⟩,⟨4,rfl⟩⟩
  · exact .inr ⟨notTriGap 5 16 (by decide) (by decide),notTriGap 6 20 (by decide) (by decide),notTriGap 5 16 (by decide) (by decide)⟩
  · exact .inl ⟨.inl rfl,⟨4,rfl⟩,⟨4,rfl⟩,⟨4,rfl⟩⟩
  · exact .inr ⟨notTriGap 5 16 (by decide) (by decide),notTriGap 5 16 (by decide) (by decide),notTriGap 6 20 (by decide) (by decide)⟩
  · exact .inr ⟨notTriGap 6 20 (by decide) (by decide),notTriGap 5 16 (by decide) (by decide),notTriGap 5 16 (by decide) (by decide)⟩
  · exact .inl ⟨.inr rfl,⟨8,rfl⟩,⟨8,rfl⟩,⟨8,rfl⟩⟩

structure Triple (C B : Code) (x y z : W) : Prop where
  xC : x ∈ C
  yC : y ∈ C
  zC : z ∈ C
  sub : Sub B C
  sum : ∀ g, lsum C g = g x + (g y + (g z + lsum B g))
  cases4 : ∀ v, v ∈ C → v = x ∨ v = y ∨ v = z ∨ v ∈ B
  fx : ∀ v, v ∈ B → Far 8 x v
  fy : ∀ v, v ∈ B → Far 8 y v
  fz : ∀ v, v ∈ B → Far 8 z v
  ox : Perp (liftW x) B
  oy : Perp (liftW y) B
  oz : Perp (liftW z) B
  xy : Far 8 x y
  yz : Far 8 y z
  zx : Far 8 z x
  e : irr x y = 1
  a : irr y z = 1
  b : irr z x = 1

theorem triple {C B : Code} (hc : Valid C) {x y : W} (hx : x ∈ C) (d : deg C x = 2)
    (hy : y ∈ Drop C x) (e : irr x y = 1) (w : Walk (Drop C x) y B 1)
    (closed : deg B x = 0) : ∃ z, Triple C B x y z := by
  have h := isDrop hc x
  have p := w.out h
  obtain ⟨z,_,_,hz,a,v⟩ := w.next
  have k := isDrop h y
  have q := v.out k
  cases v with
  | stop =>
    have fx := fun r (hr : r ∈ Drop (Drop (Drop C x) y) z) => farDrop hc hx (subDrop (subDrop hr))
    rw [rem hc hx,deg_drop h hy,iSym y x,e,deg_drop k hz,closed] at d
    refine ⟨z,hx,subDrop hy,subDrop (subDrop hz),fun _ hv => subDrop (subDrop (subDrop hv)),
      fun g => by rw [sumDrop hc hx,sumDrop h hy,sumDrop k hz],?_,
      fx,fun _ hv => farDrop h hy (subDrop hv),fun _ hv => farDrop k hz hv,
      noEdge fx (zle_of_eq closed),p,q,farDrop hc hx hy,farDrop h hy hz,
      farRev (farDrop hc hx (subDrop hz)),e,a,by lin_eq d⟩
    intro r hr
    exact (splitDrop hc hx hr).imp_right (fun t => (splitDrop h hy t).imp_right (splitDrop k hz))

theorem Triple.dichotomy {C B : Code} {x y z : W} (t : Triple C B x y z) :
    (Minus x y z ∧ Extend C B 3 3) ∨ (¬ Minus x y z ∧ Gain C B 3) := by
  have i := oPair t.xy t.e
  have j := oPair t.yz t.a
  have k := oPair t.zx t.b
  have r : Perp (radical x y) B := fun _ h => oMix _ (t.ox _ h) (t.oy _ h)
  have s : Perp (radical y z) B := fun _ h => oMix _ (t.oy _ h) (t.oz _ h)
  have u : Perp (radical z x) B := fun _ h => oMix _ (t.oz _ h) (t.ox _ h)
  rcases trichotomy t.xy t.yz t.zx t.e t.a t.b with ⟨m,a,b,c⟩|⟨a,_,c⟩
  · refine .inl ⟨m,?_⟩
    intro R T f
    have base := keep t.sub (by
      intro v hv
      rcases t.cases4 _ hv with rfl|rfl|rfl|l
      · exact .inr t.ox
      · exact .inr t.oy
      · exact .inr t.oz
      · exact .inl l) f
    have o : ∀ w : V, Orth w (liftW x) → Orth w (liftW y) → Orth w (liftW z) → Perp w B → Perp w C := by
      intro w g h l v p hp
      rcases t.cases4 _ hp with rfl|rfl|rfl|d
      · exact g
      · exact h
      · exact l
      · exact v _ d
    have h₁ := base.push t.zC t.xC t.zx (o _ k.2 c k.1 u) (f.freshBoth t.zx t.fz)
    have h₂ := h₁.push t.yC t.zC t.yz (o _ b j.1 j.2 s)
      (prepend (fork t.yz (farRev t.xy)) (f.freshBoth t.yz t.fy))
    have h₃ := h₂.push t.xC t.yC t.xy (o _ i.1 i.2 a r)
      (prepend (fork t.xy (farRev t.zx)) (prepend (fork t.zx (farRev t.yz)).rev (f.freshBoth t.xy t.fx)))
    refine ⟨_,_,h₃,?_,?_,fun l => .tri t.xy t.yz t.zx t.e t.a t.b t.xC t.yC t.zC t.sub t.sum l⟩
    · change (R.length:Int)+1+1+1 = _; ring
    intro d hd g
    obtain ⟨l₁,l₂⟩ := outEdge hd t.xy t.e (fun i hi => g i hi _ (.head _))
    have l₃ := (outEdge hd t.yz t.a (fun i hi => g i hi _ (.tail _ (.tail _ (.head _))))).2
    refine ⟨fun i hi v hv => g i hi _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hv)))))),?_⟩
    rw [t.sum]; zlin zadd_le_add (zadd_le_add l₁ l₂) l₃
  · right
    constructor
    · intro m
      apply a
      unfold Orth radical
      rw [linear,wdot,wdot,show ag x z = ag z x from congrArg Int.ofNat (ag_comm x z)]
      unfold Minus at m
      rcases values t.xy t.e with l|l <;> rcases values t.yz t.a with p|p <;>
        rcases values t.zx t.b with q|q <;> rw [l,p,q] at m ⊢
      all_goals first | exact absurd m (by decide) | exact ⟨4,rfl⟩ | exact ⟨8,rfl⟩
    intro D f
    have h₁ := (f.up t.sub t.sub).push (fromWord t.xC) t.xC (norm x) (f.cross t.ox)
    have h₂ := h₁.push (fromEdge t.zC t.xC) t.yC c (consO k.2 (f.cross u))
    refine ⟨_,h₂.push (fromEdge t.xC t.yC) t.zC a (consO i.2 (consO i.1 (f.cross r))),?_⟩
    change (D.length:Int)+1+1+1 = _; ring
end
end GramSpace
#print axioms GramSpace.trichotomy
#print axioms GramSpace.triple
#print axioms GramSpace.Triple.dichotomy

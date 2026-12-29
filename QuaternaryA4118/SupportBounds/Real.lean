import QuaternaryA4118.SupportBounds.Collect
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace SupportBounds
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles SliceBounds
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}

variable {T X Y : List V} {D U : List PV} {P v : V} {y a : W} {B : Code}

def Adding (C B : Code) (l v : Int) := ∀ {R T n}, Fan B R T → Valid B → Realized B T n → Selection B T →
    ∃ R' T', Fan C R' T' ∧ (R'.length:Int) = (R.length:Int)+l ∧ Realized C T' (v+n) ∧ Selection C T'

theorem addPair {C B : Code} {x : W} (w : Walk C x B 1) (hc : Valid C) :
    Adding C B 1 0 := by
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
    intro R T n f vb u q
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

    rw [zzero_add]
    exact ⟨_,_,j.push hx (subDrop hy) xy b (f.freshBoth xy (fun _ h => farDrop hc hx (s _ h))),rfl,
      .pair xy e hx (subDrop hy) (fun _ h => subDrop (s _ h))
        (fun g => by rw [sumDrop hc hx,sumDrop (isDrop hc x) hy]) vb u,
      .pair xy e hx (subDrop hy) (fun _ h => subDrop (s _ h))
        (fun g => by rw [sumDrop hc hx,sumDrop (isDrop hc x) hy]) q⟩

theorem addTri {C B : Code} {x y z : W} (t : Triple C B x y z) :
    (Minus x y z ∧ Adding C B 3 1) ∨ (¬ Minus x y z ∧ Gain C B 3) := by
  have i := oPair t.xy t.e
  have j := oPair t.yz t.a
  have k := oPair t.zx t.b
  have r : Perp (radical x y) B := fun _ h => oMix _ (t.ox _ h) (t.oy _ h)
  have s : Perp (radical y z) B := fun _ h => oMix _ (t.oy _ h) (t.oz _ h)
  have u : Perp (radical z x) B := fun _ h => oMix _ (t.oz _ h) (t.ox _ h)
  rcases trichotomy t.xy t.yz t.zx t.e t.a t.b with ⟨m,a,b,c⟩|⟨a,_,_⟩
  · refine .inl ⟨m,?_⟩
    intro R T n f vb er sel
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

    refine ⟨_,_,h₃,?_,.tri t.xy t.yz t.zx t.e t.a t.b t.xC t.yC t.zC t.sub t.sum vb er,
      .tri t.xy t.yz t.zx t.e t.a t.b t.xC t.yC t.zC t.sub t.sum sel⟩
    change (R.length:Int)+1+1+1 = _; ring
  · have n : ¬ Minus x y z := by
      intro m
      apply a
      unfold Orth radical
      rw [linear,wdot,wdot,show ag x z = ag z x from congrArg Int.ofNat (ag_comm x z)]
      unfold Minus at m
      rcases values t.xy t.e with l|l <;> rcases values t.yz t.a with p|p <;>
        rcases values t.zx t.b with q|q <;> rw [l,p,q] at m ⊢
      all_goals first | exact absurd m (by decide) | exact ⟨4,rfl⟩ | exact ⟨8,rfl⟩
    exact .inr (t.dichotomy.resolve_left (fun h => n h.1))


theorem addPiece {e j : Int} (w : Piece C B p t m e j) (h : Valid C) :
    Adding C B (p+3*t) t := by
  cases w with
  | pair w => exact addPair w h
  | tri x m => exact ((addTri x).resolve_right (fun q => q.1 m)).2
  | tail c _ _ _ _ =>
    intro R T n f vb er sel
    have eq : Sub B C ∧ (∀ z, z ∈ C → z ∈ B ∨ Perp (liftW z) B) ∧ (∀ v, deg B v ≤ deg C v) := by
      cases c with
      | path w => exact ⟨fun _ t => subDrop (w.sub _ t),w.separated h,w.degrees h⟩
      | @cycle x _ _ _ hx _ _ _ w cl =>
        have q := isDrop h x
        refine ⟨fun _ t => subDrop (subDrop (w.sub _ t)),?_,fun v => zle_trans (w.degrees q v) (deg_mono h hx v)⟩
        intro z hz
        rcases splitDrop h hx hz with rfl|d
        · exact .inr (noEdge (fun _ t => farDrop h hx (subDrop (w.sub _ t))) (zle_of_eq cl))
        exact w.separated q _ d
    rw [zzero_add,zzero_add]
    exact ⟨_,_,keep eq.1 eq.2.1 f,by ring,.skip eq.1 vb er,.skip eq.1 eq.2.2 sel⟩

theorem makeFan {e j : Int} (w : Forest C p t m e j) :
    Valid C ∧ ∃ R T, Fan C R T ∧ (T.length:Int) = 2*(p+3*t)+1 ∧ Realized C T t ∧ Selection C T := by
  induction w with
  | nil => exact ⟨True.intro,_,_,emptyFan,rfl,.nil,.nil⟩
  | cons h l _ ih =>
    obtain ⟨vb,R,T,f,len,er,sel⟩ := ih
    obtain ⟨R',T',u,g,k,a⟩ := addPiece l.shape h f vb er sel
    refine ⟨h,_,_,u,?_,k,a⟩
    rw [u.signed.n,g]
    rw [f.signed.n] at len
    lin_eq len
end
end SupportBounds
#print axioms SupportBounds.addPair
#print axioms SupportBounds.addTri
#print axioms SupportBounds.addPiece
#print axioms SupportBounds.makeFan

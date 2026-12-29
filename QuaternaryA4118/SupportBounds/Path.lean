import QuaternaryA4118.SupportBounds.Flip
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

variable {u : W}
def crest (x y u : W) := mix (radical y x) (ag y u) (liftW u)

theorem crestNorm (f : Far 8 x y) (e : irr x y = 1) (g : Far 8 y u) (j : irr y u = 1)
    (h : Orth (liftW x) (liftW u)) :
    Orth (liftW x) (crest x y u) ∧ Orth (liftW u) (crest x y u) ∧ Norm (crest x y u) 1 := by
  have k := (oPair (farRev f) (by rw [iSym]; exact e)).2
  have a : Orth (crest x y u) (liftW x) := oMix (ag y u) k (symO h)
  have b : Orth (crest x y u) (liftW u) := by
    have q := oMix (ag y x) (oPair g j).2 h
    unfold crest radical Orth at q ⊢
    rw [linear,linear] at q ⊢
    obtain ⟨m,p⟩ := q; exact ⟨m,by lin_eq p⟩
  refine ⟨symO a,symO b,?_⟩
  have c : Tri (prodV (liftW y) (crest x y u)-1) := by
    rw [symmetric,crest,radical,linear,linear,wdot,wdot,wdot]
    have d : ag y y = 11 := by unfold ag; rw [ag_self]; rfl
    have l : ag u y = ag y u := by unfold ag; rw [ag_comm]
    have i : ag x y = ag y x := by unfold ag; rw [ag_comm]
    rw [d,l,i]
    rcases values (farRev f) (by rw [iSym]; exact e) with z|z <;> rcases values g j with w|w <;> rw [z,w]
    · exact ⟨17,rfl⟩
    · exact ⟨21,rfl⟩
    · exact ⟨21,rfl⟩
    exact ⟨25,rfl⟩
  obtain ⟨n,q⟩ := tadd (tadd c (tmul (ag y x) (symO a))) (tmul (ag y u) (symO b))
  unfold Norm
  change Tri (prodV (mix (mix (liftW y) (ag y x) (liftW x)) (ag y u) (liftW u)) (crest x y u)-1)
  rw [linear,linear]; exact ⟨n,by lin_eq q⟩

theorem unitWord (x : W) : Norm (liftW x) (-1) := by
  unfold Norm; rw [wdot,ag,ag_self]; exact ⟨15,rfl⟩

theorem pathPlus (w : Walk C x B 2) (hc : Valid C) (l : Negative (InSpace B) n) :
    Flip (InSpace C) (2+n) := by
  obtain ⟨y,hx,d,hy,e,a⟩ := w.next
  have u := a.out (isDrop hc x)
  have o := out2 hc hx hy d e
  have t : Perp (liftW x) B := fun _ h => o _ (a.sub _ h)
  have s : Sub B C := fun _ h => subDrop (subDrop (a.sub _ h))
  obtain ⟨z,_,_,hz,g,b⟩ := a.next
  have v := b.out (isDrop (isDrop hc x) y)
  have j := subDrop (subDrop hz)
  obtain ⟨r,q,m⟩ := crestNorm (farDrop hc hx hy) e (farDrop (isDrop hc x) hy hz) g (o _ hz)
  rw [show 2+n=1+(1+n) by ring]
  refine .step (fromWord hx) (unitWord x) (.step ⟨fromWord j,o _ hz⟩ (unitWord z)
    (bolt l ⟨⟨?_,r⟩,q⟩ m ?_))
  · exact fun _ h => oMix _ (fromEdge (subDrop hy) hx _ h) (fromWord j _ h)
  intro w h
  exact ⟨⟨⟨incSpace s h,symO (h _ t)⟩,symO (h _ v)⟩,
    h _ (fun _ l => oMix _ (oMix _ (u _ l) (t _ l)) (v _ l))⟩

end
end SupportBounds
#print axioms SupportBounds.crestNorm
#print axioms SupportBounds.unitWord
#print axioms SupportBounds.pathPlus

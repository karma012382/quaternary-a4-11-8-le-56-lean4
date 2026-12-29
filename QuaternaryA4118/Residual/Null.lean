import QuaternaryA4118.Residual.Flat
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 200000
namespace Residual
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles SliceBounds SupportBounds RankCuts
noncomputable section
variable {C A B : Code} {i b : Nat} {o x y : W} {m p n d t w q r z : Int}
variable {T X Y R : List V} {D U : List PV} {P v : V} {f : Mask} {g : TestV}
variable {e j b : Int}



variable {H : V → Prop} {a u : V}

theorem hyper (h : Orth a a) (k : Orth u u) (e : ¬ Orth a u) :
    ∃ r, Norm (mix a r u) (-1) ∧ Norm (mix a (-r) u) 1 ∧
      Orth (mix a r u) (mix a (-r) u) := by
  obtain ⟨r,v⟩ := (triOr (prodV a u)).resolve_left e
  obtain ⟨i,p⟩ := h
  obtain ⟨j,q⟩ := k
  obtain ⟨l,w⟩ := v
  have t : ∀ b c, prodV (mix a b u) (mix a c u) =
      3*i + b*c*(3*j)+(b+c)*prodV a u := by
    intro b c
    rw [linear,symmetric a (mix a c u),symmetric u (mix a c u),linear,linear,symmetric u a,p,q]; ring
  refine ⟨r,?_,?_,?_⟩
  · unfold Norm; rw [t]; exact ⟨i+r*r*j+2*l+1,by lin_eq (congrArg (fun v => 2*v) w)⟩
  · unfold Norm; rw [t]; exact ⟨i+r*r*j-2*l-1,by lin_eq (congrArg (fun v => -2*v) w)⟩
  · unfold Orth; rw [t]; exact ⟨i-r*r*j,by ring⟩

theorem twoNull (c : GramSpace.Closed H) (aH : H a) (uH : H u)
    (h : Orth a a) (k : Orth u u) (e : ¬ Orth a u)
    (l : Negative (InSpace B) n) (i : ∀ w, InSpace B w → H w)
    (g : Perp a B) (f : Perp u B) : Flip H (1+n) := by
  obtain ⟨r,b,d,o⟩ := hyper h k e
  exact .step (c aH uH r) b (bolt l ⟨c aH uH (-r),o⟩ d
    (fun w v => ⟨⟨i w v,oMix _ (symO (v _ g)) (symO (v _ f))⟩,
      symO (oMix _ (symO (v _ g)) (symO (v _ f)))⟩))

theorem nullRay (f : Far 8 x y) (e : irr x y = 1) : Orth (radical x y) (radical x y) :=
  symO (oMix _ (symO (oPair f e).1) (symO (oPair f e).2))

theorem trianglePlus {a : W} (h : Triple C B x y a) (m : ¬ Minus x y a)
    (l : Negative (InSpace B) n) : Flip (InSpace C) (2+n) := by
  have i := (trichotomy h.xy h.yz h.zx h.e h.a h.b).resolve_left (fun g => m g.1)
  have r := (oPair h.xy h.e).1
  have f := farRev h.zx
  have b : irr x a = 1 := by rw [iSym]; exact h.b
  rw [show 2+n=1+(1+n) by ring]
  apply Flip.step (fromWord h.xC) (unitWord x)
  apply twoNull (cutClosed (spaceClosed C) _) ⟨fromEdge h.xC h.yC,symO r⟩
    ⟨fromEdge h.zC h.xC,symO (oPair h.zx h.b).2⟩ (nullRay h.xy h.e) (nullRay h.zx h.b)
    _ l (fun _ v => ⟨incSpace h.sub v,symO (v _ h.ox)⟩)
    (fun _ t => oMix _ (h.ox _ t) (h.oy _ t)) (fun _ t => oMix _ (h.oz _ t) (h.ox _ t))
  exact fun w => i.1 (symO (unmix (symO w) (symO r)))

end
end Residual
#print axioms Residual.hyper
#print axioms Residual.twoNull
#print axioms Residual.nullRay
#print axioms Residual.trianglePlus

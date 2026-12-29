import QuaternaryA4118.Residual.Null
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



theorem fourPlus (w : Walk C x B 3) (hc : Valid C) (l : Negative (InSpace B) n) :
    Flip (InSpace C) (3+n) := by
  obtain ⟨y,hx,d,hy,e,a⟩ := w.next
  have u := a.out (isDrop hc x)
  have o := out2 hc hx hy d e
  have t : Perp (liftW x) B := fun _ h => o _ (a.sub _ h)
  have s : Sub B C := fun _ h => subDrop (subDrop (a.sub _ h))
  obtain ⟨z,_,d',hz,g,b⟩ := a.next
  have v := b.out (isDrop (isDrop hc x) y)
  have o' := out2 (isDrop hc x) hy hz d' g
  have xy := farDrop hc hx hy
  have yz := farDrop (isDrop hc x) hy hz
  have h := subDrop hy
  have j := subDrop (subDrop hz)
  obtain ⟨r,_,_,hr,k,c⟩ := b.next
  have vr := c.out (isDrop (isDrop (isDrop hc x) y) z)
  have zr := farDrop (isDrop (isDrop hc x) y) hz hr
  have q := subDrop (subDrop (subDrop hr))
  have xr := o _ (subDrop hr)
  have yr := o' _ hr
  have fr := oMix (ag x y) xr yr
  rw [show 3+n=1+(1+(1+n)) by ring]
  apply Flip.step (fromWord hx) (unitWord x)
  apply Flip.step ⟨fromWord q,xr⟩ (unitWord r)
  exact twoNull (cutClosed (cutClosed (spaceClosed C) _) _)
    ⟨⟨fromEdge hx h,symO (oPair xy e).1⟩,symO fr⟩
    ⟨⟨fromEdge j q,symO (oMix _ (symO (o _ hz)) (symO xr))⟩,symO (oPair zr k).2⟩
    (nullRay xy e) (nullRay zr k) (fun w => across xy e yz g (o _ hz) (symO (unmix (symO w) (symO fr)))) l
    (fun _ v => ⟨⟨incSpace s v,symO (v _ t)⟩,symO (v _ vr)⟩)
    (fun _ h => oMix _ (t _ h) (u _ h)) (fun _ h => oMix _ (v _ h) (vr _ h))

theorem sixGain (w : Walk C x B 5) (hc : Valid C) : Gain C B 6 := by
  obtain ⟨y,hx,d,hy,e,a⟩ := w.next
  have o := out2 hc hx hy d e
  obtain ⟨z,_,d',hz,g,b⟩ := a.next
  have o' := out2 (isDrop hc x) hy hz d' g
  have xy := farDrop hc hx hy
  have yz := farDrop (isDrop hc x) hy hz
  have h := subDrop hy
  have j := subDrop (subDrop hz)
  obtain ⟨r,_,_,hr,k,c⟩ := b.next
  intro D f
  obtain ⟨L,b0,h0⟩ := short3 c (isDrop (isDrop (isDrop hc x) y) z) f
  have s : Sub (Drop (Drop (Drop C x) y) z) C := fun _ q => subDrop (subDrop (subDrop q))
  have i : Perp (liftW x) (Drop (Drop (Drop C x) y) z) := fun _ q => o _ (subDrop q)
  have p : Perp (radical x y) (Drop (Drop (Drop C x) y) z) := fun _ q => oMix _ (i _ q) (o' _ q)
  have b1 := (b0.up s s).push (fromWord hx) hx (norm x) (b0.cross i)
  have b2 := b1.push (fromEdge hx h) j (across xy e yz g (o _ hz))
    (consO (oPair xy e).1 (b0.cross p))
  obtain ⟨v,pv,rv,keep⟩ := reduceRow (spaceClosed C) ⟨b2.ladder,b2.rows,b2.cols⟩ (fromWord j)
  have a0 : Left ((radical x y,liftW z)::(liftW x,liftW x)::L) (radical x y) := by
    intro q hq
    cases hq with
    | head => exact nullRay xy e
    | tail _ hq =>
      cases hq with
      | head => exact symO (oPair xy e).1
      | tail _ hq => exact b0.rows _ hq _ p
  have ne : ¬ Orth v (radical x y) := fun q => across xy e yz g (o _ hz) (symO (keep _ a0 q))
  refine ⟨(v,radical x y)::(radical x y,liftW z)::(liftW x,liftW x)::L,⟨⟨ne,rv,b2.ladder⟩,?_,?_⟩,?_⟩
  · intro q hq; cases hq with
    | head => exact pv
    | tail _ hq => exact b2.rows _ hq
  · intro q hq; cases hq with
    | head => exact fromEdge hx h
    | tail _ hq => exact b2.cols _ hq
  change (L.length:Int)+1+1+1 = _
  rw [h0]; ring

end
end Residual
#print axioms Residual.fourPlus
#print axioms Residual.sixGain

import QuaternaryA4118.Residual.Six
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



def Silent (C : Code) (o : W) :=
  ∀ x y, x ∈ C → y ∈ C → Far 8 x y → irr x y = 1 → Orth (radical x y) (liftW o)

theorem allSilent (v : Model C B d b p t m e j D U R T) (h : o ∈ C) : Silent B o := by
  intro x y hx hy f e
  have r : Rays B [radical x y] := by
    intro w hw
    cases hw with
    | head => exact .inr ⟨_,_,hx,hy,f,e,fun _ => Iff.rfl⟩
    | tail _ i => nomatch i
  exact exhaustive (v.trace.stats v.valid).1 (raySelection v.rank.origins).1
    v.rank.fan.signed.sep (complete v) (fun _ t => (fullSix v).2.1 _ t _ h) r _ (.head _)

theorem together (h : Away o C) (s : Silent C o) (hx : x ∈ C) (hy : y ∈ C)
    (f : Far 8 x y) (e : irr x y = 1) : irr o x = irr o y := by
  have a := s x y hx hy f e
  have b := (revSame f e _).mp a
  rcases ir01 o x with i|i <;> rcases ir01 o y with j|j
  · exact i.trans j.symm
  · exact False.elim (edge (h _ hy) j (symO (unmix b (symO (zeroO (h _ hx) i)))))
  · exact False.elim (edge (h _ hx) i (symO (unmix a (symO (zeroO (h _ hy) j)))))
  exact i.trans j.symm

def FourClique (C : Code) (o : W) :=
    ∃ x y z, x ∈ C ∧ y ∈ C ∧ z ∈ C ∧
      Far 8 x y ∧ Far 8 y z ∧ Far 8 z x ∧
      irr x y = 1 ∧ irr y z = 1 ∧ irr z x = 1 ∧
      irr o x = 1 ∧ irr o y = 1 ∧ irr o z = 1 ∧
      Minus x y z ∧ Minus x y o ∧ Minus y z o ∧ Minus z x o

theorem cliqueUp (s : Sub B C) (h : FourClique B o) : FourClique C o := by
  obtain ⟨x,y,z,a,b,c,w⟩ := h
  exact ⟨x,y,z,s _ a,s _ b,s _ c,w⟩

theorem triangleOr (h : Forest C p t m e j) (mzero : m = 0)
    (f : Away o C) (w : Silent C o) :
    deg C o = 0 ∨ 2 ≤ deg C o ∧ (deg C o = 3 → FourClique C o) := by
  induction h with
  | nil => exact .inl rfl
  | @cons C B p t m e j a b c d u hc g h ih =>
    have m0 := zle_antisymm (show m ≤ 0 by zlin zadd_le_add (zle_of_eq mzero) h.totals.nn.2.2.1) g.nn.2.2.1
    have c0 := zle_antisymm (show c ≤ 0 by zlin zadd_le_add (zle_of_eq mzero) g.nn.2.2.1) h.totals.nn.2.2.1
    have e0 := zle_antisymm (zle_trans g.shape.tailEdges.1 (zle_of_eq m0)) g.nn.2.2.2.1
    have sub := (oneRep hc g.shape e0).2.1
    have r := ih c0 (fun _ t => f _ (sub _ t)) (fun _ _ a b => w _ _ (sub _ a) (sub _ b))
    have eq : deg C o = deg B o → deg C o = 0 ∨ 2 ≤ deg C o ∧ (deg C o = 3 → FourClique C o) := by
      intro i; rw [i]
      exact r.imp_right (fun k => ⟨k.1,fun y => cliqueUp sub (k.2 y)⟩)
    cases g.shape with
    | @pair x v =>
      obtain ⟨y,hx,_,hy,e,u⟩ := v.next
      have a := together f w hx (subDrop hy) (farDrop hc hx hy) e
      cases u with
      | stop =>
        have i : deg C o = irr o y+(irr o y+deg (Drop (Drop C x) y) o) := by
          unfold deg; rw [sumDrop hc hx,sumDrop (isDrop hc _) hy,a]
        rcases ir01 o y with r0|r0
        · exact eq (by rw [i,r0]; ring)
        rw [r0] at i
        right
        refine ⟨by rw [i]; zlin dn (Drop (Drop C x) y) o,?_⟩
        intro j
        have q : deg (Drop (Drop C x) y) o = 1 := by rw [i] at j; lin_eq j
        rcases r with l|l
        · exact False.elim (absurd (l.symm.trans q) (by decide))
        exact False.elim (absurd (zle_trans l.1 (zle_of_eq q)) (by decide))
    | @tri x y z v m =>
      have a := together f w v.xC v.yC v.xy v.e
      have b := together f w v.yC v.zC v.yz v.a
      have i : deg C o = irr o z+(irr o z+(irr o z+deg B o)) := by unfold deg; rw [v.sum,a,b]
      rcases ir01 o z with r0|r0
      · exact eq (by rw [i,r0]; ring)
      have q : ∀ x y, x ∈ C → y ∈ C → Far 8 x y → irr x y = 1 →
          irr o x = 1 → irr o y = 1 → Minus x y o := by
        intro x y hx hy l e ox oy
        exact ((trichotomy l (farRev (f _ hy)) (f _ hx) e ((iSym _ _).trans oy) ox).resolve_right
          (fun r => r.1 (w _ _ hx hy l e))).1
      rw [r0] at i b; rw [b] at a
      right
      exact ⟨by rw [i]; zlin zadd_le_add zzero_le_one (dn B o),fun _ =>
        ⟨x,y,z,v.xC,v.yC,v.zC,v.xy,v.yz,v.zx,v.e,v.a,v.b,a,b,r0,m,
          q _ _ v.xC v.yC v.xy v.e a b,q _ _ v.yC v.zC v.yz v.a b r0,q _ _ v.zC v.xC v.zx v.b r0 a⟩⟩
    | @tail n _ _ _ _ _ _ _ =>
      exact False.elim (absurd (show (1:Int) ≤ 0 by zlin zadd_le_add (znn_ofNat n) (zle_of_eq m0)) (by decide))

end
end Residual
#print axioms Residual.allSilent
#print axioms Residual.together
#print axioms Residual.cliqueUp
#print axioms Residual.triangleOr

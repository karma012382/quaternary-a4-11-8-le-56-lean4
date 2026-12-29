import QuaternaryA4118.TriangleWitness.Degrees
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 200000
namespace TriangleWitness
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles SliceBounds SupportBounds RankCuts Residual
noncomputable section
variable {C A B : Code} {i b : Nat} {o x y : W} {m p n d t w q r z : Int}
variable {T X Y R : List V} {D U : List PV} {P v : V} {f : Mask} {g : TestV}
variable {e j b : Int}



variable {k a : Nat} {z : W}

theorem triangle (v : Model C B d b p t m e j D U R T) (r : Rich B i)
    (hx : x ∈ B) (dg : 2 ≤ deg B x) (mi : coord i x = sg C i) :
    ∃ y z, y ∈ B ∧ z ∈ B ∧ Far 8 y x ∧ Far 8 z x ∧ Far 8 y z ∧
      ag y x = 2 ∧ ag z x = 2 ∧ ag y z = 2 ∧ coord i y = sg C i ∧ coord i z = sg C i := by
  obtain ⟨hc,sub,_⟩ := v.trace.stats v.valid
  obtain ⟨y,hy,e⟩ := (hasEdge B x).resolve_right (fun h => absurd (zle_trans dg (zle_of_eq h)) (by decide))
  rw [deg_drop hc hy x,iSym y x,e] at dg
  obtain ⟨z,hz,w⟩ := (hasEdge (Drop B y) x).resolve_right (fun h => by rw [h] at dg; exact absurd dg (by decide))
  have yz := farDrop hc hy hz
  have hz' := subDrop hz
  have xy := edgeFar hc hx hy e
  have xz := edgeFar hc hx hz' w
  obtain ⟨my,u⟩ := quietEdge r.1 (calm v r) hx hy xy e mi
  obtain ⟨mz,l⟩ := quietEdge r.1 (calm v r) hx hz' xz w mi
  refine ⟨_,_,hy,hz',farRev xy,farRev xz,yz,(congrArg Int.ofNat (ag_comm _ _)).trans u,
    (congrArg Int.ofNat (ag_comm _ _)).trans l,?_,my,mz⟩
  have q := allSilent v (sub _ hz') _ _ hx hy xy e
  unfold Orth radical at q; rw [linear,wdot,wdot,u,l] at q
  unfold ag at q ⊢
  rcases tiny (low yz) with h|h|h|h <;> rw [h] at q ⊢
  · exact absurd q (notTriGap 2 8 (by decide) (by decide))
  · exact absurd q (notTriGap 5 16 (by decide) (by decide))
  · rfl
  exact absurd q (notTriGap 10 32 (by decide) (by decide))

theorem distinctOut (v : Model C B d b p t m e j D U R T) (q : Rich B k)
    (hx : x ∈ B) (hy : y ∈ B) (h : Far 8 x y) (u : ag x y = 2) (n : coord k x ≠ sg C k) :
    coord k x ≠ coord k y := by
  intro eq
  have sub := (v.trace.stats v.valid).2.1
  have m := isC_other v.mass57 (fun _ hb => v.no k _ q.1 hb) ((boundBill v q.1).2.2 q).1 (c_lt x) n
  have f := (fifteen v.valid q.1 m).2
  have g := isCell v.valid k (coord k x)
  have xp : x ∈ cell C k (coord k x) := mem_lfilter_of _ _ _ (sub _ hx) (nbeq_refl _)
  have yp : y ∈ cell C k (coord k x) := mem_lfilter_of _ _ _ (sub _ hy) (by rw [eq,nbeq_refl])
  have a := lsum_zero_each (fun s hs => lsum_nonneg (fun _ ht => (pair_facts g hs ht).1)) f _ xp
  have l := lsum_zero_each (fun _ ht => (pair_facts g xp ht).1) a _ yp
  unfold loss diag at l; rw [u,nbeq_false (Nat.ne_of_gt h.2)] at l
  exact absurd l (by decide)

theorem sideFork (v : Model C B d b p t m e j D U R T) (r : Rich B i) (q : Rich B k)
    (n : i ≠ k) : Fork B k [i] := by
  obtain ⟨x,hx,dg,m,t⟩ := exclusive v r q n
  obtain ⟨y,z,hy,hz,f,g,h,u,l,w,a,b⟩ := triangle v r hx dg m
  have ny : coord k y ≠ sg C k := fun e => t (quietEdge q.1 (calm v q) hy hx f (twoIrr u) e).1
  have nz : coord k z ≠ sg C k := fun e => t (quietEdge q.1 (calm v q) hz hx g (twoIrr l) e).1
  refine ⟨q.1,_,_,_,hy,hz,hx,f,g,u,l,distinctOut v q hy hz h w ny,distinctOut v q hy hx f u ny,
    distinctOut v q hz hx g l nz,?_⟩
  intro j hj; cases hj with
  | head => exact ⟨a.trans m.symm,b.trans m.symm⟩
  | tail _ h => nomatch h

end
end TriangleWitness
#print axioms TriangleWitness.triangle
#print axioms TriangleWitness.distinctOut
#print axioms TriangleWitness.sideFork

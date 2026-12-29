import QuaternaryA4118.TriangleWitness.Flat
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



def pos (x y : W) := ind (Nat.beq (ag2 x y) 1)

theorem posEqOne (h : ag x y = 1) : pos x y = 1 := by
  unfold pos; rw [Int.ofNat.inj (show (ag2 x y:Int) = (↑(1:Nat):Int) from h)]; rfl

theorem posCost (hc : Valid A) : 2*tally A pos ≤ localLoss A := by
  unfold tally localLoss; rw [← lsum_mul]; apply lsum_le; intro x hx
  rw [← lsum_mul]; apply lsum_le; intro y hy
  unfold pos
  cases h : Nat.beq (ag2 x y) 1 with
  | false => exact (pair_facts hc hx hy).1
  | true =>
    unfold loss ag; rw [nbeq_eq h,ind_true]
    change (2:Int)*1 ≤ 3-1+8*diag x y
    zlin zmul_le_mul_left (by decide : (0:Int) ≤ 8) (show 0 ≤ diag x y from ind_nonneg _)

theorem positiveBudget (hc : Valid A) (s : SupportBounds.Pool B X t)
    (h : ∀ x y, x ∈ B → y ∈ B → Far 8 x y → irr x y = 1 → ag x y = 1 → x ∈ A)
    (p : 12 ≤ lsum X (nz centerV)) : 24 ≤ localLoss A := by
  let g := fun v => !(divisible (prodV v centerV))
  have l : lsum X (nz centerV) = ((lfilter g X).length:Int) := by
    rw [lfilter_length]; apply lsum_congr'; intro v
    unfold g nz; cases divisible (prodV v centerV) <;> rfl
  rw [l] at p
  have u : ((lfilter g X).length:Int) ≤ tally A pos := by
    apply capacity (F:=pos) (H:=fun v => ¬ Orth v centerV) hc (fun _ _ _ _ => ind_nonneg _)
      (fun x y => by unfold pos; rw [ag_comm]) (by
        intro x y _ _ f e _ m w
        exact zle_of_eq (posEqOne ((values f e).resolve_right (fun a => w ((m _).mpr (centerZero a))))).symm)
      (sepFilter _ s.sep)
    intro v hv
    obtain ⟨a,w⟩ := mem_lfilter _ _ _ hv
    have z : ¬ Orth v centerV := by intro o; unfold g at w; rw [divYes o] at w; cases w
    obtain ⟨x,y,hx,hy,f,e,m⟩ := (s.rays _ a).resolve_left (fun q => z (q _))
    have t := (values f e).resolve_right (fun a => z ((m _).mpr (centerZero a)))
    exact ⟨z,_,_,h _ _ hx hy f e t,h _ _ hy hx (farRev f) ((iSym _ _).trans e)
      ((congrArg Int.ofNat (ag_comm _ _)).trans t),f,e,m⟩
  exact zle_trans (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zle_trans p u)) (posCost hc)

theorem calm (v : Model C B d b p t m e j D U R T) (r : Rich B i) : Calm C B i := by
  rcases classified v r with g|g
  · exact g
  obtain ⟨k,q,n⟩ := otherRich v r
  obtain ⟨X,s,_,p,_⟩ := minSupport v
  let a := fun (x : W) => !(Nat.beq (coord k x) (sg C k))
  have ha : Valid (lfilter a (Group C B i)) := isCode_lfilter a (isCell s.valid _ _)
  apply False.elim; apply omitCell v r q.1 n.symm ha
  · exact fun _ hx => subsetCell (v.trace.stats v.valid).2.1 _ _ _ (mem_lfilter _ _ _ hx).1
  · exact fun _ hx => nbeq_ne (not_true (mem_lfilter _ _ _ hx).2)
  refine positiveBudget ha s ?_ p
  intro x y hx hy f e l
  obtain ⟨u,w⟩ := stuck v r q n g hx hy f e l
  exact mem_lfilter_of _ _ _ (mem_lfilter_of _ _ _ hx (by rw [u,nbeq_refl])) (by unfold a; rw [nbeq_false w]; rfl)

end
end TriangleWitness
#print axioms TriangleWitness.posEqOne
#print axioms TriangleWitness.posCost
#print axioms TriangleWitness.positiveBudget
#print axioms TriangleWitness.calm

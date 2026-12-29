import QuaternaryA4118.TriangleWitness.Cover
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



variable {a k : Nat}
def Holds (B : Code) (P : V) := ∀ x y, x ∈ B → y ∈ B → Far 8 x y → irr x y = 1 → Orth (radical x y) P
def Calm (C B : Code) (i : Nat) := Holds B (probe i (sg C i))

theorem killsEdges (s : SupportBounds.Pool B X t) (h : (X.length:Int) = count B+1) (o : Kills X P) :
    Holds B P := by
  intro x y hx hy f e
  exact exhaustive s.valid s.rays s.sep h o (X:=[radical x y]) (by
    intro v hv; cases hv with
    | head => exact .inr ⟨_,_,hx,hy,f,e,fun _ => Iff.rfl⟩
    | tail _ h => nomatch h) _ (.head _)

theorem quietEdge (hi : i < 11) (h : Calm C B i) (hx : x ∈ B) (hy : y ∈ B) (f : Far 8 x y)
    (e : irr x y = 1) (m : coord i x = sg C i) : coord i y = sg C i ∧ ag x y = 2 := by
  have p := h _ _ hx hy f e
  unfold Orth radical at p
  rw [linear,probe_eq _ hi (sg_lt C i),probe_eq _ hi (sg_lt C i),m,nbeq_refl] at p
  cases z : Nat.beq (coord i y) (sg C i)
  · rw [z] at p; exact absurd p (notTriGap 14 44 (by decide) (by decide))
  rw [z] at p
  refine ⟨nbeq_eq z,?_⟩
  rcases values f e with a|a
  · rw [a] at p; exact absurd p (notTriGap 29 88 (by decide) (by decide))
  exact a

theorem allIn (hi : i < 11) (h : Holds B (diff (probe i (sg C i)) centerV))
    (hx : x ∈ B) (hy : y ∈ B) (f : Far 8 x y) (e : irr x y = 1) (l : ag x y = 1) :
    coord i x = sg C i := by
  have p := symO (h _ _ hx hy f e)
  unfold Orth radical at p
  rw [diff_eq,symmetric (probe i _),linear,probe_eq _ hi (sg_lt C i),probe_eq _ hi (sg_lt C i),centerDot,l] at p
  cases u : Nat.beq (coord i x) (sg C i)
  case true => exact nbeq_eq u
  rw [u] at p
  cases y : Nat.beq (coord i y) (sg C i) <;> rw [y] at p
  · exact absurd p (notTriGap (-8) (0-22) (by decide) (by decide))
  exact absurd p (notTriGap 7 22 (by decide) (by decide))

theorem twice (hi : i < 11) (hk : k < 11) (n : i ≠ k)
    (a : coord i x = coord i y) (b : coord k x = coord k y) : 2 ≤ ag x y := by
  have r := twoTerms (f:=fun j => posEq j x y) hi hk n (fun _ _ => ind_nonneg _)
  rw [show S 11 (fun j => posEq j x y) = ag x y from agS x y] at r
  unfold posEq at r; rw [a,b,nbeq_refl,nbeq_refl] at r; exact r

theorem classified (v : Model C B d b p t m e j D U R T) (r : Rich B i) :
    Calm C B i ∨ Holds B (diff (probe i (sg C i)) centerV) := by
  obtain ⟨X,s,l,_⟩ := minSupport v
  exact (rigid v s l r.1 (sg_lt C i) (lowProbe v s r)).imp
    (killsEdges s (l.trans (v.rank.signedEq.symm.trans (complete v))))
    (killsEdges s (l.trans (v.rank.signedEq.symm.trans (complete v))))

theorem stuck (v : Model C B d b p t m e j D U R T) (r : Rich B i) (q : Rich B k)
    (n : i ≠ k) (h : Holds B (diff (probe i (sg C i)) centerV))
    (hx : x ∈ B) (hy : y ∈ B) (f : Far 8 x y) (e : irr x y = 1) (l : ag x y = 1) :
    coord i x = sg C i ∧ coord k x ≠ sg C k := by
  have u := allIn r.1 h hx hy f e l
  have ey := (iSym y x).trans e
  have ly : ag y x = 1 := (congrArg Int.ofNat (ag_comm _ _)).trans l
  refine ⟨u,fun a => ?_⟩
  rcases classified v q with g|g
  · exact absurd (l.symm.trans (quietEdge q.1 g hx hy f e a).2) (by decide)
  have m := twice r.1 q.1 n (u.trans (allIn r.1 h hy hx (farRev f) ey ly).symm)
    (a.trans (allIn q.1 g hy hx (farRev f) ey ly).symm)
  exact absurd (zle_trans m (zle_of_eq l)) (by decide)

end
end TriangleWitness
#print axioms TriangleWitness.killsEdges
#print axioms TriangleWitness.quietEdge
#print axioms TriangleWitness.allIn
#print axioms TriangleWitness.twice
#print axioms TriangleWitness.classified
#print axioms TriangleWitness.stuck

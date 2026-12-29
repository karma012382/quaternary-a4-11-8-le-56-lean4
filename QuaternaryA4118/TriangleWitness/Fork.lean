import QuaternaryA4118.TriangleWitness.Triangle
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



variable {k a : Nat}
theorem extra (hi : i < 11) (hk : k < 11) : ∃ a, a < 11 ∧ i ≠ a ∧ k ≠ a := by
  have h : S 11 (fun a => ind (Nat.beq a i)*1+ind (Nat.beq a k)*1) < S 11 (fun _ => 1) := by
    rw [S_add,S_beq hi,S_beq hk]; decide
  obtain ⟨a,ha,w⟩ := some_lt h
  refine ⟨a,ha,?_,?_⟩
  · intro e; rw [e,nbeq_refl,ind_true] at w; exact absurd w (znot_lt_of_le (by zlin ind_nonneg (Nat.beq a k)))
  intro e; rw [e,nbeq_refl,ind_true] at w; exact absurd w (znot_lt_of_le (by zlin ind_nonneg (Nat.beq a i)))

theorem saturated (hi : i < 11) (hk : k < 11) (n : i ≠ k) (ha : a < 11) (s : i ≠ a) (t : k ≠ a)
    (u : ag x y = 2) (p : coord i x = coord i y) (q : coord k x = coord k y) : coord a x ≠ coord a y := by
  intro e
  have l := twoTerms hi hk n (f:=fun j => posEq j x y-ind (Nat.beq j a)*1) (by
    intro j _
    cases h : Nat.beq j a with
    | false => rw [ind_false_mul]; zlin (show 0 ≤ posEq j x y from ind_nonneg _)
    | true => unfold posEq; rw [nbeq_eq h,e,nbeq_refl]; decide)
  rw [S_sub,S_beq ha,show S 11 (fun j => posEq j x y) = ag x y from agS x y,u,nbeq_false s,nbeq_false t] at l
  unfold posEq at l; rw [p,q,nbeq_refl,nbeq_refl] at l
  exact absurd l (by decide)

theorem fromShared (v : Model C B d b p t m e j D U R T) (r : Rich B i) (q : Rich B k)
    (n : i ≠ k) (hx : x ∈ B) (dg : 2 ≤ deg B x) (mi : coord i x = sg C i) (mk : coord k x = sg C k) :
    ∃ a i k, Chain B [a,i,k] := by
  obtain ⟨a,ha,s,t⟩ := extra r.1 q.1
  obtain ⟨y,z,hy,hz,f,g,h,u,l,w,b,c⟩ := triangle v r hx dg mi
  have byk := (quietEdge q.1 (calm v q) hx hy (farRev f) ((iSym _ _).trans (twoIrr u)) mk).1
  have czk := (quietEdge q.1 (calm v q) hx hz (farRev g) ((iSym _ _).trans (twoIrr l)) mk).1
  obtain ⟨hk,ox,oy,oz,rest⟩ := sideFork v r q n
  have last : Fork B k [] := by
    obtain ⟨d,e,f,g,h,j,l,m,o,p,_⟩ := rest
    exact ⟨hk,ox,oy,oz,d,e,f,g,h,j,l,m,o,p,fun _ h => nomatch h⟩
  refine ⟨a,i,k,⟨ha,y,z,x,hy,hz,hx,f,g,u,l,
    saturated r.1 q.1 n ha s t w (b.trans c.symm) (byk.trans czk.symm),
    saturated r.1 q.1 n ha s t u (b.trans mi.symm) (byk.trans mk.symm),
    saturated r.1 q.1 n ha s t l (c.trans mi.symm) (czk.trans mk.symm),?_⟩,
    sideFork v q r n.symm,last,True.intro⟩
  intro j hj; cases hj with
  | head => exact ⟨b.trans mi.symm,c.trans mi.symm⟩
  | tail _ h =>
    cases h with
    | head => exact ⟨byk.trans mk.symm,czk.trans mk.symm⟩
    | tail _ h => nomatch h

end
end TriangleWitness
#print axioms TriangleWitness.extra
#print axioms TriangleWitness.saturated
#print axioms TriangleWitness.fromShared

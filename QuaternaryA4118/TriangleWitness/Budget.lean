import QuaternaryA4118.TriangleWitness.Load
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 200000
namespace TriangleWitness
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles SliceBounds SupportBounds RankCuts Residual
noncomputable section
variable {C A B : Code} {i b : Nat} {o x y : W} {m p n d t w q r z : Int}
variable {T X Y R : List V} {D U : List PV} {P v : V} {f : Mask} {g : TestV}
variable {e j b : Int}



def spare (B : Code) (x : W) := 2-deg B x-SliceBounds.single B x

theorem spareNN (v : Model C B d b p t m e j D U R T) (hx : x ∈ B) : 0 ≤ spare B x := by
  have a : deg B x ≤ 2 := by zlin zadd_one_le_of_lt ((v.trace.stats v.valid).2.2.1 _ hx)
  unfold spare SliceBounds.single
  cases u : decide (deg B x = 1) with
  | true => rw [of_decide_eq_true u,ind_true]; decide
  | false => rw [ind_false]; zlin a

theorem spareTotal (v : Model C B d b p t m e j D U R T) (i : Nat) :
    lsum (Group C B i) (spare B) ≤ 2*m := by
  have hc := (v.trace.stats v.valid).1
  refine zle_trans (monoNN hc (isCell hc _ _) (subcell _ _ _) (fun _ h => spareNN v h)) ?_
  unfold spare; rw [lsum_sub,lsum_sub,lsum_const]
  change mass B*2-count B-lsum B (SliceBounds.single B) ≤ 2*m
  rw [v.rank.parts.totals.massEq,v.rank.parts.totals.edgeEq,tailZero v]
  zlin singles v.rank.parts

theorem loadDrop (v : Model C B d b p t m e j D U R T) (i : Nat) :
    lsum (SS C i) (load C B) ≤ lsum (Group C B i) (load C B)+width B*d := by
  rcases finalCases v with ⟨u,h,_⟩|⟨u,_,_,_,_,o,ho,h,_⟩
  · rw [u,h]; unfold SS Group; exact zle_of_eq (by ring)
  unfold SS Group cell; rw [filterSum,filterSum,sumDrop v.valid ho,u,h]
  cases Nat.beq (coord i o) (sg C i) with
  | false => rw [ind_false_mul]; zlin widthNN (Drop C o)
  | true => rw [ind_true_mul]; zlin loadLe C (Drop C o) o

theorem budgetInt {h a b c l x y w : Int}
    (floor : 6*h+18 ≤ b+2*x) (sub : l ≤ c) (eq : c+b = 24) (big : 30+1 ≤ 4*h+3*(l-16))
    (drop : x ≤ y+h*d) (nn : 0 ≤ h) (sp : a ≤ 2*m) (one : d+m ≤ 1) (cap : w ≤ 12) :
    w*6+h*a+1 ≤ 2*(y+l) := by
  have u : 6*h+18+l ≤ 24+2*x := by zlin zadd_le_add floor (zadd_le_add sub (zle_of_eq eq))
  have v : 2*h+1 ≤ 2*y+2*l+2*h*d-6*12 := by
    zlin zadd_le_add (zadd_le_add u big) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) drop)
  have q : h*a+2*h*d ≤ 2*h := by
    zlin zmul_le_mul_left nn (zadd_le_add sp (zmul_le_mul_left (by decide : (0:Int) ≤ 2) one))
  zlin zadd_le_add (zadd_le_add v q) (zmul_le_mul_left (by decide : (0:Int) ≤ 6) cap)

theorem overload (v : Model C B d b p t m e j D U R T) (r : Rich B i)
    (l : 30 < 4*width B+3*gain B i) :
    ∃ x, x ∈ Group C B i ∧ 6+width B*spare B x < 2*(load C B x+deg B x) := by
  have a := loadFloor v r
  have u := loadDrop v i
  have k := spareTotal v i
  obtain ⟨s,_,q⟩ := boundBill v r.1
  obtain ⟨_,_,_,y⟩ := q r
  have w := (profile v).2.2.2.1
  have g := massBound v r; unfold mass at g
  have t := zadd_one_le_of_lt l; unfold gain at t
  apply hunt (F:=fun x => 6+width B*spare B x) (G:=fun x => 2*(load C B x+deg B x))
  rw [lsum_add,lsum_const,lsum_mul,lsum_mul,lsum_add,← degreeCost v r]
  apply zlt_of_add_one_le
  exact budgetInt a s y t u (widthNN B) k w g
end
end TriangleWitness
#print axioms TriangleWitness.spareNN
#print axioms TriangleWitness.spareTotal
#print axioms TriangleWitness.loadDrop
#print axioms TriangleWitness.budgetInt
#print axioms TriangleWitness.overload

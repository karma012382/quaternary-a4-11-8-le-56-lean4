import QuaternaryA4118.ExtremalBand.Outside
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace ExtremalBand
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace
noncomputable section

variable {C A B : Code} {i j k : Nat} {x y : W} {d b p t m e r : Int}

variable {D U : List PV} {R T : List V}

def Lifted (C B : Code) (d b : Int) (T : List V) : Prop :=
  ∃ A x, Valid A ∧ x ∈ A ∧ B = Drop A x ∧ Sub A C ∧ 3 ≤ deg A x ∧
    (d-1)*(deg A x-3) ≤ b-5 ∧ (∀ y, y ∈ A → deg A y ≤ deg A x) ∧
    ∀ v, v ∈ T → Orth v (liftW x)

theorem wholeSlice (a : RankData B p t m e r D U R T) (s : (U.length:Int) ≤ 4)
    (ha : Valid A) (hx : x ∈ A) (f : B = Drop A x) (l : 14+2*deg A x ≤ p+3*t) :
    ∀ v, v ∈ T → Orth v (liftW x) := by
  obtain ⟨X,z,k,y⟩ := a.slice 28 A x ha hx f (by
    rw [a.signedEq]; zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) l) zzero_le_one)
  exact a.isoBasis.spanFrom (n:=3) s z (fun _ i => (k _ i).1) (fun _ i => (k _ i).2) (zlt_of_add_one_le y)

theorem liftFour (v : Model C B d b p t m e r D U R T)
    (u : Center108 C) (h : Border C d b p t m e r D.length U.length)
    (s : (U.length:Int) = 4) (q : 4 ≤ d) : Lifted C B d b T := by
  obtain ⟨A,x,ha,hx,f,g,l,i,z⟩ := afterFirst v.valid v.trace q u
  refine ⟨A,x,ha,hx,f,g,l,i,z,wholeSlice v.rank (zle_of_eq s) ha hx f ?_⟩
  have k : 3*(deg A x-3) ≤ b-5 :=
    zle_trans (zmul_le_mul_right (zsub_nonneg l) (show 3 ≤ d-1 by zlin q)) i
  have ub : b ≤ 17 := by
    apply zle_of_mul_le_mul_left (by decide : (0:Int) < 2)
    zlin zadd_le_add (zle_trans v.pressure v.ceiling) (by decide : (24:Int) ≤ 34)
  have y : 34+5+b ≤ 2*(p+3*t) := by
    zlin zadd_le_add h.ineq.2 (zmul_le_mul_left (by decide : (0:Int) ≤ 3) v.dimensions.2.2.2.1)
  apply zle_of_mul_le_mul_left (by decide : (0:Int) < 6)
  zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 3) y)
    (zadd_le_add ub (zmul_le_mul_left (by decide : (0:Int) ≤ 4) k))

end
end ExtremalBand
#print axioms ExtremalBand.wholeSlice
#print axioms ExtremalBand.liftFour

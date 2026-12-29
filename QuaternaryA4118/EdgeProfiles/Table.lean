import QuaternaryA4118.EdgeProfiles.Bound
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace EdgeProfiles
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}

def bit (x a : Nat) := ind (Nat.beq x a)
def check (a : Stat) (tau m w q : Int) : Bool :=
  !(decide (a.labels ≤ tau ∧ a.labels+m ≤ 3)) || test a tau m w q

theorem atWord {a : Stat} {tau : Int} (l : a.labels ≤ tau) (u : a.labels+m ≤ 3)
    (ok : check a tau m w q = true) : test a tau m w q = true :=
  or_r ok (by rw [decide_eq_true (And.intro l u)]; rfl)
end
end EdgeProfiles
#print axioms EdgeProfiles.atWord

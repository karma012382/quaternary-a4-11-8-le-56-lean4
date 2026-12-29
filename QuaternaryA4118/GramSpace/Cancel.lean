import QuaternaryA4118.GramSpace.Quotient
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace GramSpace
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling
noncomputable section

theorem tilt {x v : V} (a : Norm x (-1)) (b : Norm v (-1)) :
    ∃ r, ¬ Orth (mix x r v) x ∧ Tri (prodV (mix x r v) (mix x r v)-2*prodV (mix x r v) x) := by
  have pivot : ∃ r : Int, r*r=1 ∧ ¬ Orth (mix x r v) x := by
    rcases orthoOr (mix x 1 v) x with h|h
    case inr => exact ⟨1,rfl,h⟩
    refine ⟨-1,rfl,?_⟩
    intro g
    have k := tadd h g
    rw [linear,linear,show prodV x x+1*prodV v x+(prodV x x + -1*prodV v x) =
         2*prodV x x by ring] at k
    have m := tsub (show Tri (3*prodV x x) from ⟨_,rfl⟩) k
    rw [show 3*prodV x x-2*prodV x x=prodV x x by ring] at m
    exact a.nonzero (.inr rfl) m
  obtain ⟨r,i,h⟩ := pivot
  refine ⟨r,h,?_⟩
  rw [linear,linear,symmetric x (mix x r v),symmetric v (mix x r v),linear,linear,symmetric v x]
  have y := tsub b a
  unfold Norm at a b
  rw [show prodV v v- -1-(prodV x x- -1)=prodV v v-prodV x x by ring] at y
  rw [show prodV x x+r*prodV x v+r*(prodV x v+r*prodV v v)-2*(prodV x x+r*prodV x v) =
    r*r*prodV v v-prodV x x by ring,i,zone_mul]
  exact y

theorem tiltedDot {x v y z : V} {r a b : Int} (t : Tri (prodV (mix x r v) (mix x r v)-2*prodV (mix x r v) x))
    (hy : Orth v y) (hz : Orth v z) (fy : Orth (mix y a (mix x r v)) x)
    (fz : Orth (mix z b (mix x r v)) x) :
    Tri (prodV (mix y a (mix x r v)) (mix z b (mix x r v))-prodV y z) := by
  let w := mix x r v
  have add : ∀ u c, Orth v u → Orth (mix u c w) x → Tri (prodV w u+c*prodV w x) := by
    intro u c j k
    have g := tadd k (tmul r j)
    rw [linear,symmetric u x] at g
    rw [show prodV w u=prodV x u+r*prodV v u from linear _ _ _ _]
    obtain ⟨l,e⟩ := g
    exact ⟨l,by lin_eq e⟩
  have f := tadd (tadd (tmul a (add z b hz fz)) (tmul b (add y a hy fy))) (tmul (a*b) t)
  change Tri (prodV (mix y a w) (mix z b w)-prodV y z)
  rw [linear,symmetric y (mix z b w),symmetric w (mix z b w),linear z w y b,linear z w w b,symmetric z y,symmetric z w]
  change Tri (a*(prodV w z+b*prodV w x)+b*(prodV w y+a*prodV w x)+a*b*(prodV w w-2*prodV w x)) at f
  obtain ⟨l,e⟩ := f
  exact ⟨l,by lin_eq e⟩

theorem cancelNegative {P : V → Prop} (c : Closed P) {n d : Int}
    (l : Diag P n d) (h : 2 ≤ n) {x : V} (p : P x) (a : Norm x (-1)) :
    Diag (Cut P x) (n-1) (-d) := by
  obtain ⟨v,m,e,q,b,k,i,j⟩ := oppositeUnit c (q:=1) (.inl rfl) l h
  obtain ⟨r,s,t⟩ := tilt a b
  let w := mix x r v
  rcases triOr (prodV w x) with g|⟨u,g⟩
  · exact absurd g s
  let coef := fun y => -prodV y x*u
  let F := fun y => mix y (coef y) w
  have o : ∀ y, Orth (F y) x := by
    intro y
    unfold F Orth coef; rw [linear]
    rw [show prodV y x + -prodV y x*u*prodV w x = -prodV y x*(u*prodV w x-1) by ring]
    exact tmul _ g
  rw [i,j,show 1+m-1=m by ring,show -(-1*e)=e by ring]
  apply k.map F
  · exact fun y hy => ⟨c hy.1 (c p q r) _,symO (o y)⟩
  · intro y z hy g'
    obtain ⟨l,m'⟩ := tadd (tiltedDot t hy.2 hy.2 (o y) (o y)) g'
    exact ⟨l,by unfold F w; lin_eq m'⟩
  · exact fun y z hy hz => tmove (tiltedDot t hy.2 hz.2 (o y) (o z))

theorem noSquare (a : Int) : ¬ Tri (1+a*a) := by
  intro h
  rcases residues a with i|i|i
  · have g := tsub h (tmul a i)
    rw [show 1+a*a-a*a=1 by ring] at g
    exact notTriGap 0 1 (by decide) (by decide) g
  · have g := tsub h (tmul (a+1) i)
    rw [show 1+a*a-(a+1)*(a-1)=2 by ring] at g
    exact notTriGap 0 2 (by decide) (by decide) g
  · have g := tsub h (tmul (a-1) i)
    rw [show 1+a*a-(a-1)*(a+1)=2 by ring] at g
    exact notTriGap 0 2 (by decide) (by decide) g

theorem oppositeLine {P : V → Prop} (c : Closed P) {x y : V}
    (p : P x) (q : P y) (a : Norm x (-1)) (b : Norm y 1) :
    ∃ z, P z ∧ Orth x z ∧ ¬ Orth z z := by
  let r := prodV y x
  let z := mix y r x
  have o : Orth z x := by
    unfold Orth z
    rw [linear]
    obtain ⟨m,h⟩ := tmul r a
    exact ⟨m,by unfold r at *; lin_eq h⟩
  refine ⟨z,c q p r,symO o,?_⟩
  intro f
  have d := tsub (unmix f (symO o)) b
  apply noSquare r
  unfold z at d
  rw [symmetric y (mix y r x),linear,symmetric x y,show prodV y y+r*prodV y x-(prodV y y-1)=1+r*r by unfold r; ring] at d
  exact d
end
end GramSpace
#print axioms GramSpace.tilt
#print axioms GramSpace.tiltedDot
#print axioms GramSpace.cancelNegative
#print axioms GramSpace.noSquare
#print axioms GramSpace.oppositeLine

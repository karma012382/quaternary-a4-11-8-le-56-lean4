import QuaternaryA4118.GramSpace.Ambient
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace GramSpace
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling
noncomputable section

theorem nullChoice {x y u : V} {q : Int} (a : Norm x q) (b : Norm y (-q)) (e : Orth x y)
    (h : ¬ Orth u x) : ∃ r, Orth (mix x r y) (mix x r y) ∧ ¬ Orth (mix x r y) u := by
  have iso : ∀ r : Int, r*r = 1 → Orth (mix x r y) (mix x r y) := by
    intro r t
    have n := normMix a b e r
    unfold Norm at n
    rw [t,show q+1*(-q)=0 by ring,show prodV (mix x r y) (mix x r y)-0 =
      prodV (mix x r y) (mix x r y) by ring] at n
    exact n
  rcases orthoOr (mix x 1 y) u with g|g
  case inr => exact ⟨1,iso _ rfl,g⟩
  refine ⟨-1,iso _ rfl,?_⟩
  intro j
  have t := tadd g j
  rw [linear,linear,show prodV x u+1*prodV y u+(prodV x u + -1*prodV y u) =
      2*prodV x u by ring] at t
  have v := tsub (show Tri (3*prodV x u) from ⟨_,rfl⟩) t
  rw [show 3*prodV x u-2*prodV x u=prodV x u by ring] at v
  exact h (symO v)

theorem transport {P : V → Prop} (c : Closed P) {n d : Int} {x u : V}
    (l : Diag (Cut P x) n d) (p : P x) (a : Orth x x) (b : ¬ Orth x u) :
    Diag (Cut P u) n d := by
  rcases triOr (prodV x u) with h|⟨k,h⟩
  · exact absurd h b
  let r := fun v => -prodV v u*k
  apply l.map (fun v => mix v (r v) x)
  · intro v hv
    refine ⟨c hv.1 p _,symO ?_⟩
    unfold Orth r; rw [linear]
    rw [show prodV v u + -prodV v u*k*prodV x u = -prodV v u*(k*prodV x u-1) by ring]
    exact tmul _ h
  · intro v q hv n
    have z : Norm x 0 := by unfold Norm; rw [show prodV x x-0=prodV x x by ring]; exact a
    have t := normMix n z (symO hv.2) (r v)
    rw [show q+r v*r v*0=q by ring] at t
    exact t
  · intro v w hv hw e
    exact oMix _ (symO (oMix _ (symO e) hv.2)) (symO (oMix _ (symO hw.2) a))

theorem diagonalStep {P : V → Prop} (c : Closed P) {n d : Int} (l : Diag P n d)
    (h : 3 ≤ n) (u : V) (bad : Diag (Cut P u) n d → False) :
    Diag (Cut P u) (n-2) (-d) := by
  rcases l.pick u with k|⟨x,q,m,f,p,s,a,hx,t,i,j⟩
  · exact False.elim (bad k)
  rw [i] at h
  obtain ⟨y,r,v,b,g,w,z,k⟩ := oppositeUnit (cutClosed c x) s t (by zlin h)
  obtain ⟨l,iso,e⟩ := nullChoice a g b.2 hx
  have o := transport (u:=u) c (n:=r) (d:=v)
    (w.mono (fun _ m => ⟨m.1.1,oMix l m.1.2 m.2⟩)) (c p b.1 l) iso e
  rw [i,z,j,k,show 1+(1+r)-2=r by ring]
  rcases s with rfl|rfl
  · rw [show -(1*(-1*v))=v by ring]; exact o
  · rw [show -(-1*(- -1*v))=v by ring]; exact o

def disc : Nat → Int
  | 0 => -1
  | n+1 => -disc n

theorem leftClosed (U : List PV) : Closed (Left U) :=
  fun {_ _} p q a _ h => symO (oMix a (symO (p _ h)) (symO (q _ h)))



theorem diagonalQuotient {U : List PV} (l : Ladder prodV U)
    (iso : ∀ x, x ∈ U → ∀ y, y ∈ U → Orth x.1 y.1) (h : (U.length:Int) ≤ 16) :
    Diag (Left U) (34-2*(U.length:Int)) (disc U.length) := by
  induction U with
  | nil => exact ambient.mono (fun _ _ _ v => nomatch v)
  | cons a U ih =>
    rw [List.length_cons,Int.natCast_succ] at h
    have t := ih l.2.2 (fun _ p _ q => iso _ (.tail _ p) _ (.tail _ q))
      (by zlin zadd_le_add h zzero_le_one)
    have q : 3 ≤ 34-2*(U.length:Int) := by
      zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) h) zzero_le_one
    have v := diagonalStep (leftClosed U) t q a.1 (by
      intro k
      obtain ⟨D,r,b,p⟩ := k.ladder
      have j := rank34 r l iso (by
        intro x hx y hy
        obtain ⟨g,f⟩ := p _ hy
        cases hx with
        | head => exact ⟨g.2,f.2⟩
        | tail _ w => exact ⟨g.1 _ w,f.1 _ w⟩)
      rw [List.length_cons,Int.natCast_succ,b] at j
      exact absurd (show (36:Int) ≤ 34 by zlin j) (by decide))
    rw [List.length_cons,Int.natCast_succ,disc,show 34-2*((U.length:Int)+1)=34-2*(U.length:Int)-2 by ring]
    exact v.mono (by
      intro y hy x hx
      cases hx with
      | head => exact hy.2
      | tail _ w => exact hy.1 _ w)
end
end GramSpace
#print axioms GramSpace.nullChoice
#print axioms GramSpace.transport
#print axioms GramSpace.diagonalStep
#print axioms GramSpace.leftClosed
#print axioms GramSpace.diagonalQuotient

import QuaternaryA4118.GramSpace.Compress
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace GramSpace
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling
noncomputable section

def centerV : V := (1,fun _ _ => 0)

theorem centerDot (v : V) : prodV centerV v = 11*v.1 := by
  unfold prodV centerV; dsimp only
  rw [S_eq_zero (fun _ _ => by unfold blk cp tot; ring)]; ring

def Marked (P : V → Prop) (z : V) := fun v => P v ∧ Tri (prodV z v+1)

theorem marked_reps {C : Code} {p t m e j : Int} (h : Forest C p t m e j) (z : e = 0) :
    Negative (Marked (InSpace C) centerV) (p+t+m) := by
  induction h with
  | nil => exact .nil
  | @cons C B p t m e j a b c d u hc h r ih =>
    have i := h.nn.2.2.2.1
    have l := r.totals.nn.2.2.2.1
    have e0 := zle_antisymm (show e ≤ 0 by zlin zadd_le_add l (zle_of_eq z)) i
    obtain ⟨one,s,x,hx,o⟩ := oneRep hc h.shape e0
    have k := ih (zle_antisymm (by zlin zadd_le_add i (zle_of_eq z)) l)
    rw [show p+a+(t+b)+(m+c) = p+t+m+(a+b+c) by ring,one]
    refine .cons ⟨fromWord hx,?_⟩ ?_ (k.mono (fun _ v => ⟨⟨incSpace s v.1,v.2⟩,symO (v.1 _ o)⟩))
    · rw [centerDot]; exact ⟨4,rfl⟩
    · unfold Norm; rw [wdot,ag,ag_self]; exact ⟨15,rfl⟩

theorem project {P : V → Prop} (c : Closed P) {z x : V} {n q : Int}
    (p : P z) (a : Norm z q) (b : Marked P z x) (h : Norm x (-1))
    (l : Negative (Cut (Marked P z) x) n) :
    Cut P x (diff z x) ∧ Norm (diff z x) (q+1) ∧
      Negative (Marked (Cut P x) (diff z x)) n := by
  refine ⟨⟨c p b.1 _,symO ?_⟩,?_,l.mono ?_⟩
  · unfold Orth; rw [diff_eq]
    obtain ⟨m,g⟩ := tsub b.2 h
    exact ⟨m,by lin_eq g⟩
  · unfold Norm
    rw [diff_eq,symmetric z (diff z x),symmetric x (diff z x),diff_eq,diff_eq,symmetric x z]
    obtain ⟨m,g⟩ := tsub (tadd a h) (tmul 2 b.2)
    exact ⟨m,by lin_eq g⟩
  · intro y hy
    obtain ⟨m,g⟩ := tsub hy.1.2 hy.2
    exact ⟨⟨hy.1.1,hy.2⟩,m,by rw [diff_eq]; lin_eq g⟩

theorem boundedUnit {P : V → Prop} {x : V} (p : P x) (h : ¬ Orth x x) (b : Bounded P 0) : False := by
  have k := b [(x,x)] ⟨h,(fun _ i => nomatch i),True.intro⟩ (by
    intro q hq; cases hq with
    | head => exact ⟨p,p⟩
    | tail _ j => nomatch j)
  exact absurd k (by decide : ¬ (1:Int) ≤ 0)

theorem centerFull (j : Nat) {P : V → Prop} (c : Closed P) {z : V} {n q : Int}
    (p : P z) (a : Norm z q) (l : Negative (Marked P z) n)
    (b : Bounded P n) (e : n+q=23) (sz : n ≤ (j:Int)) : False := by
  induction j generalizing P z n q with
  | zero =>
    change n ≤ 0 at sz
    have h := zle_antisymm sz l.nn
    rw [h] at e b
    have f : q = 23 := by lin_eq e
    rw [f] at a
    apply boundedUnit p _ b
    intro g
    have r := tsub g a
    rw [show prodV z z-(prodV z z-23)=23 by ring] at r
    exact notTriGap 7 23 (by decide) (by decide) r
  | succ j ih =>
    cases l with
    | nil => exact ih c p a .nil b e (znn_ofNat _)
    | @cons _ x n u h r =>
      obtain ⟨v,w,y⟩ := project c p a u h r
      rw [Int.natCast_succ] at sz
      exact ih (cutClosed c _) v w y (b.cut u.1 h) (by lin_eq e) (by zlin sz)

theorem centerLine (j : Nat) {P : V → Prop} (c : Closed P) {z : V} {n q d : Int}
    (p : P z) (a : Norm z q) (l : Negative (Marked P z) n)
    (b : Bounded P (n+1)) (f : Diag P (n+1) d) (w : Wrong n d)
    (e : n+q=22) (sz : n ≤ (j:Int)) : False := by
  induction j generalizing P z n q d with
  | zero =>
    change n ≤ 0 at sz
    have h := zle_antisymm sz l.nn
    rw [h] at e b f w
    have q1 : Norm z 1 := by
      have k : q = 22 := by lin_eq e
      rw [k] at a
      obtain ⟨r,g⟩ := a
      exact ⟨r+7,by lin_eq g⟩
    obtain ⟨r,⟨_,k⟩|⟨y,_⟩⟩ := w
    case inr => exact parity0 y
    rw [k] at f
    obtain ⟨x,i,m,t,px,_,v,g,u,o⟩ := f.uncons (by decide)
    have y : m = 0 := by lin_eq u.symm
    rw [y] at g
    rw [g.zero,show i*1=i by ring] at o
    rw [← o] at v
    obtain ⟨w,pw,ow,nw⟩ := oppositeLine c px p v q1
    exact boundedUnit (P:=Cut P x) ⟨pw,ow⟩ nw (Bounded.cut (n:=0) b px v)
  | succ j ih =>
    cases l with
    | nil => exact ih c p a .nil b f w e (znn_ofNat _)
    | @cons _ x n u h r =>
      obtain ⟨v,g,y⟩ := project c p a u h r
      rw [Int.natCast_succ] at sz
      have nn := r.nn
      have k := cancelNegative c f (by zlin nn) u.1 h
      rw [show 1+n+1-1=n+1 by ring] at k
      rw [show 1+n+1=1+(n+1) by ring] at b
      apply ih (cutClosed c x) v g y (b.cut u.1 h) k _ (by lin_eq e) (by zlin sz)
      obtain ⟨z,⟨i,j⟩|⟨i,j⟩⟩ := w
      · exact ⟨z-1,.inr ⟨by lin_eq i,by rw [j]; rfl⟩⟩
      exact ⟨z,.inl ⟨by lin_eq i,by rw [j]⟩⟩
theorem centerObstruction {C : Code} {p t m e j : Int} {D U : List PV} {R T : List V}
    (a : RankData C p t m e j D U R T) (h : e = 0) (s : U.length = 5)
    (k : p+t+m = 24 ∨ p+t+m = 23) (g : ∀ v, v ∈ T → Orth v centerV) : False := by
  have l := a.isoBasis.good
  have b := boundQuotient l a.iso
  have y := diagonalQuotient l a.iso (by rw [s]; decide)
  rw [s] at b y
  have z : Left U centerV := fun _ h => a.isoBasis.rows _ h _ g
  have o : Norm centerV (-1) := by unfold Norm; rw [centerDot]; exact ⟨4,rfl⟩
  have w : Negative (Marked (Left U) centerV) (p+t+m) :=
    (marked_reps a.parts h).mono (fun _ d => ⟨fun _ i => symO (d.1 _ (a.orth _ i)),d.2⟩)
  rcases k with q|q
  · rw [q] at w
    exact centerFull 24 (leftClosed U) z o w b rfl (zle_refl _)
  rw [q] at w
  exact centerLine 23 (leftClosed U) z o w b y ⟨11,.inr ⟨rfl,rfl⟩⟩ rfl (zle_refl _)

theorem centerActive {C : Code} {p t m e j : Int} {D U : List PV} {R T : List V}
    (a : RankData C p t m e j D U R T) (h : e = 0) (s : U.length = 5)
    (k : p+t+m = 24 ∨ p+t+m = 23) :
    ∃ v, v ∈ T ∧ ¬ Orth v centerV := by
  have sel : ∀ L : List V, (∀ v, v ∈ L → Orth v centerV) ∨ ∃ v, v ∈ L ∧ ¬ Orth v centerV := by
    intro L
    induction L with
    | nil => exact .inl (fun _ g => nomatch g)
    | cons v L ih =>
      rcases orthoOr v centerV with g|g
      case inr => exact .inr ⟨_,.head _,g⟩
      rcases ih with o|⟨w,x,y⟩
      · left; intro i hi; cases hi with
        | head => exact g
        | tail _ j => exact o _ j
      exact .inr ⟨_,.tail _ x,y⟩
  exact (sel T).resolve_left (centerObstruction a h s k)

end
end GramSpace
#print axioms GramSpace.centerDot
#print axioms GramSpace.marked_reps
#print axioms GramSpace.project
#print axioms GramSpace.boundedUnit
#print axioms GramSpace.centerFull
#print axioms GramSpace.centerLine
#print axioms GramSpace.centerObstruction
#print axioms GramSpace.centerActive

import QuaternaryA4118.GramSpace.Pressure
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace GramSpace
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling
noncomputable section

def UnitSign (q : Int) := q = 1 ∨ q = -1
def Norm (x : V) (q : Int) := Tri (prodV x x-q)
def Cut (P : V → Prop) (x : V) := fun y => P y ∧ Orth x y

 
inductive Diag : (V → Prop) → Int → Int → Prop where
  | nil {P} : Diag P 0 1
  | cons {P x q n d} (px : P x) (sg : UnitSign q) (hx : Norm x q)
      (t : Diag (Cut P x) n d) : Diag P (1+n) (q*d)

theorem cutClosed {P : V → Prop} (c : Closed P) (x : V) : Closed (Cut P x) :=
  fun {_ _} a b t => ⟨c a.1 b.1 t,symO (oMix t (symO a.2) (symO b.2))⟩

theorem Diag.mono {P Q : V → Prop} {n d : Int} (l : Diag P n d) (h : ∀ x, P x → Q x) :
    Diag Q n d := by
  induction l generalizing Q with
  | nil => exact .nil
  | cons a b c _ ih => exact .cons (h _ a) b c (ih (fun _ g => ⟨h _ g.1,g.2⟩))

theorem Diag.map {P Q : V → Prop} {n d : Int} (l : Diag P n d) (f : V → V)
    (h : ∀ x, P x → Q (f x)) (a : ∀ x q, P x → Norm x q → Norm (f x) q)
    (b : ∀ x y, P x → P y → Orth x y → Orth (f x) (f y)) : Diag Q n d := by
  induction l generalizing Q with
  | nil => exact .nil
  | cons p s v _ ih =>
    exact .cons (h _ p) s (a _ _ p v) (ih (fun _ g => ⟨h _ g.1,b _ _ p g.1 g.2⟩)
      (fun _ _ g => a _ _ g.1) (fun _ _ g k => b _ _ g.1 k.1))

theorem Diag.nn {P : V → Prop} {n d : Int} (l : Diag P n d) : 0 ≤ n := by
  induction l with
  | nil => exact zle_refl _
  | cons _ _ _ _ ih => zlin zadd_le_add zzero_le_one ih

theorem Diag.uncons {P : V → Prop} {n d : Int} (l : Diag P n d) (h : 1 ≤ n) :
    ∃ x q m a, P x ∧ UnitSign q ∧ Norm x q ∧ Diag (Cut P x) m a ∧ n = 1+m ∧ d = q*a := by
  cases l with
  | nil => exact absurd h (by decide)
  | cons p s v r => exact ⟨_,_,_,_,p,s,v,r,rfl,rfl⟩

theorem Norm.nonzero {x : V} {q : Int} (h : Norm x q) (s : UnitSign q) : ¬ Orth x x := by
  intro e
  have a := tsub e h
  rw [show prodV x x-(prodV x x-q) = q by ring] at a
  rcases s with rfl|rfl
  · exact notTriGap 0 1 (by decide) (by decide) a
  · exact notTriGap (-1) (-1) (by decide) (by decide) a

theorem Diag.ladder {P : V → Prop} {n d : Int} (l : Diag P n d) :
    ∃ D, Ladder prodV D ∧ (D.length:Int) = n ∧ ∀ q, q ∈ D → P q.1 ∧ P q.2 := by
  induction l with
  | nil => exact ⟨[],True.intro,rfl,fun _ h => nomatch h⟩
  | @cons P x q n d p s a _ ih =>
    obtain ⟨D,g,v,k⟩ := ih
    refine ⟨(x,x)::D,⟨a.nonzero s,fun _ h => (k _ h).2.2,g⟩,?_,?_⟩
    · rw [List.length_cons,Int.natCast_succ,v]; ring
    intro r hr; cases hr with
    | head => exact ⟨p,p⟩
    | tail _ t => exact ⟨(k _ t).1.1,(k _ t).2.1⟩

theorem Diag.pick {P : V → Prop} {n d : Int} (l : Diag P n d) (u : V) :
    Diag (Cut P u) n d ∨ ∃ x q m a, P x ∧ UnitSign q ∧ Norm x q ∧ ¬ Orth u x ∧
      Diag (Cut P x) m a ∧ n = 1+m ∧ d = q*a := by
  induction l with
  | nil => exact .inl .nil
  | @cons P x q n d p s h t ih =>
    rcases orthoOr u x with e|e
    case inr => exact .inr ⟨_,_,_,_,p,s,h,e,t,rfl,rfl⟩
    rcases ih with v|⟨y,r,m,a,g,b,c,f,k,j,i⟩
    · exact .inl (.cons ⟨p,e⟩ s h (v.mono (fun _ z => ⟨⟨z.1.1,z.2⟩,z.1.2⟩)))
    refine .inr ⟨_,_,_,_,g.1,b,c,f,.cons ⟨p,symO g.2⟩ s h
      (k.mono (fun _ z => ⟨⟨z.1.1,z.2⟩,z.1.2⟩)),?_,?_⟩
    · rw [j]
    · rw [i]; ring

theorem normMix {x y : V} {a b : Int} (h : Norm x a) (k : Norm y b)
    (o : Orth x y) (r : Int) : Norm (mix x r y) (a+r*r*b) := by
  unfold Norm
  rw [linear,symmetric x (mix x r y),symmetric y (mix x r y),linear,linear,symmetric y x]
  obtain ⟨i,p⟩ := h
  obtain ⟨j,q⟩ := k
  obtain ⟨l,g⟩ := o
  have v : prodV x x = a+3*i := by lin_eq p
  have w : prodV y y = b+3*j := by lin_eq q
  refine ⟨i+r*r*j+2*r*l,?_⟩
  rw [v,w,g]; ring

theorem rotate {x y : V} {q : Int} (h : Norm x q) (k : Norm y q) (o : Orth x y) :
    Norm (mix x 1 y) (-q) ∧ Norm (mix x (-1) y) (-q) ∧ Orth (mix x 1 y) (mix x (-1) y) := by
  have a : ∀ r : Int, r*r = 1 → Norm (mix x r y) (-q) := by
    intro r e
    obtain ⟨m,t⟩ := normMix h k o r
    rw [e] at t
    exact ⟨m+q,by lin_eq t⟩
  refine ⟨a 1 rfl,a (-1) rfl,?_⟩
  obtain ⟨i,p⟩ := h
  obtain ⟨j,r⟩ := k
  refine ⟨i-j,?_⟩
  rw [linear,symmetric x (mix x (-1) y),symmetric y (mix x (-1) y),linear,linear,symmetric y x]
  have v : prodV x x = q+3*i := by lin_eq p
  have w : prodV y y = q+3*j := by lin_eq r
  rw [v,w]; ring

theorem signs {q r : Int} (a : UnitSign q) (b : UnitSign r) : r = -q ∨ r = q := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> decide

theorem oppositeUnit {P : V → Prop} {n d q : Int} (c : Closed P) (s : UnitSign q)
    (l : Diag P n d) (h : 2 ≤ n) :
    ∃ v m a, P v ∧ Norm v (-q) ∧ Diag (Cut P v) m a ∧ n = 1+m ∧ d = -q*a := by
  obtain ⟨x,r,b,e,p,t,f,g,u,v⟩ := l.uncons (by zlin zadd_le_add h zzero_le_one)
  rcases signs s t with rfl'|rfl'
  · rw [rfl'] at f v; exact ⟨_,_,_,p,f,g,u,v⟩
  rw [rfl'] at f v
  rw [u] at h
  obtain ⟨y,r',m,a,k,t',f',g',i,j⟩ := g.uncons (by zlin h)
  rw [i] at u; rw [j] at v
  rcases signs s t' with w|w
  · rw [w] at f' v
    exact ⟨_,_,_,k.1,f',.cons ⟨p,symO k.2⟩ s f (g'.mono (fun _ z => ⟨⟨z.1.1,z.2⟩,z.1.2⟩)),
      u,by rw [v]; ring⟩
  rw [w] at f' v
  obtain ⟨a₁,a₂,a₃⟩ := rotate f f' k.2
  have s' : UnitSign (-q) := by rcases s with rfl|rfl <;> first | exact .inl rfl | exact .inr rfl
  exact ⟨_,_,_,c p k.1 1,a₁,.cons ⟨c p k.1 (-1),a₃⟩ s' a₂
    (g'.mono (fun _ z => ⟨⟨z.1.1,oMix _ z.1.2 z.2⟩,oMix _ z.1.2 z.2⟩)),u,by rw [v]; ring⟩
end
end GramSpace
#print axioms GramSpace.cutClosed
#print axioms GramSpace.Diag.mono
#print axioms GramSpace.Diag.map
#print axioms GramSpace.Diag.nn
#print axioms GramSpace.Diag.uncons
#print axioms GramSpace.Norm.nonzero
#print axioms GramSpace.Diag.ladder
#print axioms GramSpace.Diag.pick
#print axioms GramSpace.normMix
#print axioms GramSpace.rotate
#print axioms GramSpace.signs
#print axioms GramSpace.oppositeUnit

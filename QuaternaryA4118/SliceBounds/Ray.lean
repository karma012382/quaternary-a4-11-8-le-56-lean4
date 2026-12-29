import QuaternaryA4118.EdgeProfiles.Main
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace SliceBounds
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}


variable {T X R : List V} {v u P : V} {y a c : W}
def Zero (v : V) := ∀ p, Orth v p
def Same (v u : V) := ∀ p, Orth v p ↔ Orth u p
def Line (C : Code) (v : V) := ∃ x y, x ∈ C ∧ y ∈ C ∧ Far 8 x y ∧ irr x y = 1 ∧ Same v (radical x y)
def Rays (C : Code) (T : List V) := ∀ v, v ∈ T → Zero v ∨ Line C v

theorem zero : Zero nullV := fun p => ⟨0,null_left p⟩
theorem sameInv (u : V) : Same (invV u) u := by
  intro p; refine ⟨fun h => ?_,orth_side (.inr rfl)⟩
  unfold Orth invV at h; rw [diff_eq,null_left] at h
  exact tmove (x:=prodV u p) (y:=0-prodV u p+prodV u p) (by
    rw [show prodV u p-(0-prodV u p+prodV u p) = -1*(0-prodV u p) by ring]; exact tmul _ h)
    (by rw [show 0-prodV u p+prodV u p=0 by ring]; exact ⟨0,rfl⟩)

theorem rayPush (s : Rays C T) (hx : x ∈ C) (hy : y ∈ C) (f : Far 8 x y) (e : irr x y = 1) :
    Rays C (both x y T) := by
  intro v h
  cases h with
  | head => exact .inr ⟨x,y,hx,hy,f,e,fun _ => Iff.rfl⟩
  | tail _ h =>
    cases h with
    | head => exact .inr ⟨x,y,hx,hy,f,e,sameInv _⟩
    | tail _ h => exact s _ h

theorem rayUp (s : Rays A T) (g : Sub A C) : Rays C T := by
  intro v h
  rcases s _ h with z|⟨x,y,hx,hy,f,e,r⟩
  · exact .inl z
  exact .inr ⟨_,_,g _ hx,g _ hy,f,e,r⟩

theorem raySelection (s : Selection C T) : Rays C T ∧ nullV ∈ T := by
  induction s with
  | nil =>
    refine ⟨?_,.head _⟩
    intro v h
    cases h with
    | head => exact .inl zero
    | tail _ h => nomatch h
  | skip g _ _ ih => exact ⟨rayUp ih.1 g,ih.2⟩
  | pair f e hx hy g _ _ ih =>
    exact ⟨rayPush (rayUp ih.1 g) hx hy f e,.tail _ (.tail _ ih.2)⟩
  | tri f h r e i j hx hy hz g _ _ ih =>
    exact ⟨rayPush (rayPush (rayPush (rayUp ih.1 g) hz hx r j) hy hz h i) hx hy f e,
      .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ ih.2)))))⟩

theorem revSame (f : Far 8 x y) (e : irr x y = 1) : Same (radical x y) (radical y x) := by
  have step : ∀ {a b : W}, Far 8 a b → irr a b = 1 → ∀ p, Orth (radical a b) p → Orth (radical b a) p := by
    intro a b h j p o
    unfold Orth radical at o ⊢
    rw [linear] at o; rw [linear,show ag b a = ag a b by unfold ag; rw [ag_comm]]
    obtain ⟨k,t⟩ := o
    rcases values h j with v|v <;> rw [v] at t ⊢
    · exact ⟨k,by lin_eq t⟩
    exact ⟨prodV (liftW a) p+prodV (liftW b) p-k,by lin_eq t.symm⟩
  exact fun p => ⟨step f e p,step (farRev f) ((iSym y x).trans e) p⟩

theorem shines (f : Far 8 x y) (e : irr x y = 1) (hi : i < 11) (n : coord i x ≠ coord i y) :
    ¬ Orth (radical x y) (probe i (coord i x)) := by
  unfold Orth radical
  rw [linear,probe_eq x hi (c_lt x),probe_eq y hi (c_lt x),nbeq_refl,nbeq_false n.symm,ind_false,ind_true]
  rcases values f e with w|w <;> rw [w] <;> exact notTriGap 14 44 (by decide) (by decide)

def Lit (T : List V) (P : V) := ∃ v, v ∈ T ∧ ¬ Orth v P
def Three (T : List V) := ∃ i b c d, i < 11 ∧ b < 4 ∧ c < 4 ∧ d < 4 ∧
  b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ Lit T (probe i b) ∧ Lit T (probe i c) ∧ Lit T (probe i d)

theorem threeAt (hv : v ∈ T) (hu : u ∈ T) (s : Same v (radical x y)) (r : Same u (radical a c))
    (f : Far 8 x y) (e : irr x y = 1) (g : Far 8 a c) (l : irr a c = 1)
    (h : Far 8 x a) (k : Far 8 x c) : Three T := by
  have b : S 11 (fun i => posEq i x y+posEq i x a+posEq i x c+posEq i a c) < S 11 (fun _ => 1) := by
    unfold posEq; rw [S_add,S_add,S_add,agS,agS,agS,agS,S_const]
    have p : ag x y ≤ 2 := by rcases values f e with p|p <;> rw [p] <;> decide
    have q : ag a c ≤ 2 := by rcases values g l with q|q <;> rw [q] <;> decide
    apply zlt_of_add_one_le
    change ag x y + (ag2 x a:Int) + (ag2 x c:Int) + ag a c + 1 ≤ 11*1
    zlin zadd_le_add (zadd_le_add p q) (zadd_le_add (show (ag2 x a:Int) ≤ 3 from zcast_le (low h)) (show (ag2 x c:Int) ≤ 3 from zcast_le (low k)))
  obtain ⟨i,hi,z⟩ := some_lt b
  have n : coord i x ≠ coord i y ∧ coord i x ≠ coord i a ∧ coord i x ≠ coord i c ∧ coord i a ≠ coord i c := by
    unfold posEq at z
    cases u : Nat.beq (coord i x) (coord i y) <;> cases v : Nat.beq (coord i x) (coord i a) <;>
      cases w : Nat.beq (coord i x) (coord i c) <;> cases b : Nat.beq (coord i a) (coord i c) <;> rw [u,v,w,b] at z
    · exact ⟨nbeq_ne u,nbeq_ne v,nbeq_ne w,nbeq_ne b⟩
    all_goals exact False.elim (absurd z (by decide))
  obtain ⟨d,p,q,w⟩ := n
  exact ⟨i,_,_,_,hi,c_lt x,c_lt a,c_lt c,p,q,w,⟨_,hv,fun t => shines f e hi d ((s _).mp t)⟩,
    ⟨_,hu,fun t => shines g l hi w ((r _).mp t)⟩,
    ⟨_,hu,fun t => shines (farRev g) ((iSym c a).trans l) hi w.symm ((revSame g l _).mp ((r _).mp t))⟩⟩
end
end SliceBounds
#print axioms SliceBounds.zero
#print axioms SliceBounds.sameInv
#print axioms SliceBounds.rayPush
#print axioms SliceBounds.rayUp
#print axioms SliceBounds.raySelection
#print axioms SliceBounds.revSame
#print axioms SliceBounds.shines
#print axioms SliceBounds.threeAt

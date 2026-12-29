import QuaternaryA4118.ExtremalBand.Cliques
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace ExtremalBand
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace
noncomputable section

variable {C A B : Code} {i j k : Nat} {x y : W} {d b p t m e r : Int}

variable {f g h : W → Int} {l : Int} {E : Code} {n : Nat}

theorem walkBound (s : W → Int) (w : Walk A x E n) (ha : Valid A) (q : ∀ x, x ∈ A → s x ≤ 1) :
    lsum A s ≤ 1+(n:Int)+lsum E s := by
  induction w with
  | @stop A x hx _ =>
    rw [sumDrop ha hx]; change _ ≤ 1+0+_; zlin q _ hx
  | @step A x y E n hx _ _ _ _ ih =>
    rw [sumDrop ha hx,Int.natCast_succ]
    zlin zadd_le_add (q _ hx) (ih (isDrop ha _) (fun _ h => q _ (subDrop h)))

theorem tailBound (s : W → Int) (w : Component A E n e) (ha : Valid A) (q : ∀ x, x ∈ A → s x ≤ 1) :
    lsum A s ≤ 1+(n:Int)+lsum E s ∧ Sub E A ∧ ∀ x, x ∈ E → deg A x = deg E x := by
  cases w with
  | path w =>
    exact ⟨walkBound s w ha q,fun _ h => subDrop (w.sub _ h),(w.stats ha).2.2.2⟩
  | @cycle x y B n hx _ _ _ w z =>
    refine ⟨?_,fun _ h => subDrop (subDrop (w.sub _ h)),?_⟩
    · rw [sumDrop ha hx]
      have k := walkBound s w (isDrop ha _) (fun _ h => q _ (subDrop h))
      simp only [Int.natCast_succ] at k ⊢
      zlin zadd_le_add (q _ hx) k
    intro v hv
    have l : irr x v ≤ deg E x := singleNN hv (fun _ _ => iNN _ _)
    rw [deg_drop ha hx,zle_antisymm (zle_trans l (zle_of_eq z)) (iNN x v),zzero_add]
    exact (w.stats (isDrop ha _)).2.2.2 _ hv

theorem perpZero {E : Code} (p : Perp (liftW x) E) (v : y ∈ E) (q : Far 8 x y) :
    irr x y = 0 := by
  rcases ir01 x y with u|u
  · exact u
  exact absurd (p _ v) (GramSpace.edge q u)

theorem Run.piece (a : Run C B f g h l) (w : Piece A E p t m e r) (ha : Valid A)
    (sub : Sub A B) (eq : ∀ x, x ∈ A → deg B x = deg A x) :
    lsum A (score C B f g l) ≤ 2*(1-l)*t+m+lsum E (score C B f g l) ∧
      Sub E B ∧ ∀ x, x ∈ E → deg B x = deg E x := by
  cases w with
  | @tail n v j w _ _ _ _ =>
    obtain ⟨u,s,d⟩ := tailBound (score C B f g l) w ha (fun x hx => a.dm.point a.nn
      (a.sub x (sub _ hx)) (a.small x (sub _ hx)) (a.le x))
    exact ⟨by zlin u,fun _ h => sub _ (s _ h),fun _ h => (eq _ (s _ h)).trans (d _ h)⟩
  | @tri x y z t m =>
    have s : Sub E B := fun _ h => sub _ (t.sub _ h)
    refine ⟨?_,s,?_⟩
    · rw [t.sum]
      zlin a.tri (sub _ t.xC) (sub _ t.yC) (sub _ t.zC) t.xy t.yz t.zx t.e t.a t.b m
    intro v hv
    rw [eq _ (t.sub _ hv)]
    unfold deg
    rw [t.sum,iSym v x,iSym v y,iSym v z,perpZero t.ox hv (t.fx _ hv),
      perpZero t.oy hv (t.fy _ hv),perpZero t.oz hv (t.fz _ hv)]
    ring
  | @pair x w =>
    have s := w.stats ha
    refine ⟨?_,fun _ h => sub _ (subDrop (w.sub _ h)),fun _ h =>
      (eq _ (subDrop (w.sub _ h))).trans (s.2.2.2 _ h)⟩
    obtain ⟨y,hx,d,hy,e,w'⟩ := Walk.next (n:=0) w
    generalize u : (0:Nat) = n at w'
    cases w' with
    | step => cases u
    | stop _ m =>
      have v : deg B y = 1 := by rw [eq y (subDrop hy),deg_drop ha hx,e,m]; rfl
      rw [sumDrop ha hx,sumDrop (isDrop ha _) hy]
      zlin a.pair (sub _ hx) (sub _ (subDrop hy)) e ((eq _ hx).trans d) v

theorem Run.bound (a : Run C B f g h l) (w : Forest B p t m e r) :
    2*lsum B (charge C B f g l) ≤ 2*(1-l)*t+m := by
  rw [← scoreSum]
  suffices ∀ {A p t m e r}, Forest A p t m e r → Sub A B →
      (∀ x, x ∈ A → deg B x = deg A x) → lsum A (score C B f g l) ≤ 2*(1-l)*t+m from
    this w (fun _ h => h) (fun _ _ => rfl)
  intro A p t m e r forest
  induction forest with
  | nil => intro _ _; rw [lsum_nil]; exact zle_of_eq (by ring)
  | cons ha v _ ih =>
    intro s d
    obtain ⟨k,u,q⟩ := a.piece v.shape ha s d
    zlin zadd_le_add k (ih u q)

theorem absentNN {f : W → Int} (hc : Valid C) (pe : Peel 3 C B d b)
    (l : ∀ x, f x ≤ 1) : 0 ≤ absent C B f := by
  induction pe with
  | stop => unfold absent; exact zle_of_eq (by ring)
  | @step C B x d b hx _ _ _ ih =>
    have u := ih (isDrop hc x)
    unfold absent at u ⊢; rw [sumDrop hc hx]; zlin zadd_le_add u (l x)

theorem Demand.tightBound (a : Demand C f g h) (hc : Valid C) (pe : Peel 3 C B d b)
    (w : Forest B p t m e r) (nn : 0 ≤ l) (up : l ≤ 1) :
    42+2*(2+2*l)*absent C B f ≤ 2*(3*d+b+l*(2*d+2))+2*(1-l)*t+m := by
  obtain ⟨ha,sub,k,_⟩ := pe.stats hc
  have z : Run C B f g h l := ⟨a,nn,up,ha,fun x hx => by zlin zadd_one_le_of_lt (k _ hx),
    sub,a.peelHits hc pe⟩
  zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (a.peeling nn hc pe)) (z.bound w)

theorem Demand.bound (a : Demand C f g h) (hc : Valid C) (pe : Peel 3 C B d b)
    (w : Forest B p t m e r) (nn : 0 ≤ l) (up : l ≤ 1) :
    42 ≤ 2*(3*d+b+l*(2*d+2))+2*(1-l)*t+m := by
  have v := absentNN (f:=f) hc pe (fun x => by rcases a.bit x with z|z <;> rw [z] <;> decide)
  have k : 0 ≤ 2+2*l := by zlin zadd_le_add (by decide : (0:Int) ≤ 2) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) nn)
  zlin zadd_le_add (a.tightBound hc pe w nn up) (zmul_nonneg (zmul_nonneg (by decide : (0:Int) ≤ 2) k) v)

theorem Top.pressure4 (a : Top C) (v : W2 C = 4) (pe : Peel 3 C B d b)
    (w : Forest B p t m e r) :
    42 ≤ 6*d+2*b+2*t+m ∧ 38 ≤ 10*d+2*b+m := by
  obtain ⟨_,_,u⟩ := a.leaf4 v
  obtain ⟨_,_,f⟩ := u.build
  exact ⟨by zlin f.bound a.hc pe w (l:=0) (by decide) (by decide),
    by zlin f.bound a.hc pe w (l:=1) (by decide) (by decide)⟩

end
end ExtremalBand
#print axioms ExtremalBand.walkBound
#print axioms ExtremalBand.tailBound
#print axioms ExtremalBand.perpZero
#print axioms ExtremalBand.Run.piece
#print axioms ExtremalBand.Run.bound
#print axioms ExtremalBand.absentNN
#print axioms ExtremalBand.Demand.tightBound
#print axioms ExtremalBand.Demand.bound
#print axioms ExtremalBand.Top.pressure4

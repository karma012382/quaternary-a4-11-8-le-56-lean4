import QuaternaryA4118.SliceBounds.Ray
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace SliceBounds
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}


variable {T X : List V} {v u P : V} {y a c : W}

theorem few (s : T.Pairwise Sep) (m : 3 < (T.length:Int)) (r : V)
    (g : ∀ z, Orth r z → ∀ v, v ∈ T → Orth v z) (h : ¬ Orth r P) : False := by
  have l : (T.length:Int) ≤ pow3 [(r,P)].length := by
    apply capacity s [(r,P)]
    intro x hx y hy k sep
    obtain ⟨z,n⟩ := sep
    obtain ⟨a,e⟩ := scalePivot (u:=P) (v:=r) (fun f => h (symO f)) z
    have t := g _ (symO e)
    exact n (symO (unmix (symO (difO (t _ hx) (t _ hy))) (symO (k _ (.head _)))))
  exact znot_lt_of_le l m

theorem findRay (r : Rays C T) (s : T.Pairwise Sep) (m : 3 < (T.length:Int)) :
    ∃ v, v ∈ T ∧ Line C v := by
  cases T with
  | nil => exact absurd m (by decide)
  | cons a T =>
    cases T with
    | nil => exact absurd m (by change ¬ (3:Int) < 1; decide)
    | cons b T =>
      cases s with
      | cons f _ =>
        rcases r a (.head _) with h|h
        · rcases r b (.tail _ (.head _)) with k|k
          · obtain ⟨z,l⟩ := f b (.head _)
            exact False.elim (l (difO (h z) (k z)))
          exact ⟨_,.tail _ (.head _),k⟩
        exact ⟨_,.head _,h⟩

theorem endpoint (hc : Valid C) (hx : x ∈ C) (ha : a ∈ C) (hb : c ∈ C) :
    x = a ∨ x = c ∨ (Far 8 x a ∧ Far 8 x c) := by
  rcases splitDrop hc ha hx with d|d
  · exact .inl d
  rcases splitDrop hc hb hx with k|k
  · exact .inr (.inl k)
  exact .inr (.inr ⟨farRev (farDrop hc ha d),farRev (farDrop hc hb k)⟩)

theorem compareRays (hc : Valid C) (hv : v ∈ T) (hu : u ∈ T)
    (hx : x ∈ C) (hy : y ∈ C) (f : Far 8 x y) (e : irr x y = 1) (s : Same v (radical x y))
    (l : Line C u) : Three T ∨ Same u (radical x y) := by
  obtain ⟨a,b,ha,hb,g,k,r⟩ := l
  have q : Same v (radical y x) := fun p => (s p).trans (revSame f e p)
  rcases endpoint hc hx ha hb with i|i|⟨i,j⟩ <;> rcases endpoint hc hy ha hb with h|h|⟨h,d⟩
  all_goals first
    | exact .inl (threeAt hv hu s r f e g k i j)
    | exact .inl (threeAt hv hu q r (farRev f) ((iSym y x).trans e) g k h d)
    | (have ff := f.2; rw [i,h,hd_self] at ff; exact False.elim (absurd ff (by decide)))
    | (rw [i,h]; exact .inr r)
    | (rw [i,h]; exact .inr (fun z => (r z).trans (revSame g k z)))

theorem three (hc : Valid C) (r : Rays C T) (s : T.Pairwise Sep) (m : 3 < (T.length:Int)) : Three T := by
  obtain ⟨v,hv,x,y,hx,hy,f,e,a⟩ := findRay r s m
  have l : ∀ X : List V, (∀ u, u ∈ X → u ∈ T) → Three T ∨
      (∀ z, Orth (radical x y) z → ∀ u, u ∈ X → Orth u z) := by
    intro X; induction X with
    | nil => exact fun _ => .inr (fun _ _ _ h => nomatch h)
    | cons u X ih =>
      intro sub
      rcases ih (fun _ h => sub _ (.tail _ h)) with t|t
      · exact .inl t
      have b : Three T ∨ (∀ z, Orth (radical x y) z → Orth u z) := by
        rcases r _ (sub _ (.head _)) with k|k
        · exact .inr (fun _ _ => k _)
        rcases compareRays hc hv (sub _ (.head _)) hx hy f e a k with p|p
        · exact .inl p
        exact .inr (fun z h => (p z).mpr h)
      rcases b with w|w
      · exact .inl w
      right; intro z h v hv
      cases hv with
      | head => exact w _ h
      | tail _ d => exact t z h _ d
  rcases l T (fun _ h => h) with p|p
  · exact p
  obtain ⟨i,hi,n,_⟩ := spare f f f
  exact False.elim (few s m _ p (shines f e hi n.symm))

theorem thinBlock (r : Rays C T) (h : v ∈ T) (hi : i < 11) :
    ∃ a b, ∀ c, c < 4 → c ≠ a → c ≠ b → Orth v (probe i c) := by
  rcases r _ h with z|⟨x,y,_,_,_,_,f⟩
  · exact ⟨0,0,fun _ _ _ _ => z _⟩
  refine ⟨coord i x,coord i y,?_⟩
  intro c hc n m
  apply (f _).mpr
  unfold Orth radical
  rw [linear,probe_eq _ hi hc,probe_eq _ hi hc,nbeq_false n.symm,nbeq_false m.symm,ind_false]
  exact ⟨0,by ring⟩
end
end SliceBounds
#print axioms SliceBounds.few
#print axioms SliceBounds.findRay
#print axioms SliceBounds.endpoint
#print axioms SliceBounds.compareRays
#print axioms SliceBounds.three
#print axioms SliceBounds.thinBlock

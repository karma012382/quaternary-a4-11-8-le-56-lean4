import QuaternaryA4118.GramSpace.Strict
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace GramSpace
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling
noncomputable section

def Compatible (C : Code) (v : V) := ∀ u, InSpace C u → Perp u C → Orth u v
def Tests (C : Code) (n : Int) := ∃ X : List V, (X.length:Int) = n ∧
  ∀ z, Compatible C z → Silent X z → Perp z C

theorem incSpace {B C : Code} (s : Sub B C) {v : V} (p : InSpace B v) : InSpace C v :=
  fun _ h => p _ (fun _ k => h _ (s _ k))

theorem compatSub {B C : Code} (s : Sub B C)
    (o : ∀ z, z ∈ C → z ∈ B ∨ Perp (liftW z) B)
    {v : V} (p : Compatible C v) : Compatible B v := by
  intro w h k
  apply p _ (incSpace s h)
  intro x hx
  rcases o x hx with b|b
  · exact k _ b
  · exact h _ b

theorem pushTest {B C : Code} (s : Sub B C)
    (o : ∀ z, z ∈ C → z ∈ B ∨ Perp (liftW z) B)
    (x : W) (k : ∀ z, Compatible C z → Orth z (liftW x) → Perp z B → Perp z C)
    {n : Int} (h : Tests B n) : Tests C (1+n) := by
  obtain ⟨X,g,t⟩ := h
  refine ⟨liftW x::X,by rw [List.length_cons,Int.natCast_succ,g]; ring,?_⟩
  exact fun _ p a => k _ p (a _ (.head _)) (t _ (compatSub s o p) (fun _ i => a _ (.tail _ i)))

theorem Walk.extendTests (X : List V) : ∀ {L A : Code} {z : W} {l : Nat}, Walk L z A l → Valid L →
    ∃ E : List V, (E.length:Int) = 1+(l:Int)+(X.length:Int) ∧
      ∀ v, Silent E v → Silent X v ∧ (Perp v A → Perp v L) := by
  intro L A z l ww
  induction ww with
  | @stop L z h _ =>
    intro valid
    refine ⟨liftW z::X,by change (X.length:Int)+1 = 1+0+_; ring,?_⟩
    intro r hr
    refine ⟨fun _ q => hr _ (.tail _ q),?_⟩
    intro p y hy
    rcases splitDrop valid h hy with rfl|i
    · exact hr _ (.head _)
    · exact p _ i
  | @step L z _ _ _ h _ _ _ _ ih =>
    intro valid
    obtain ⟨E,l,r⟩ := ih (isDrop valid _)
    refine ⟨liftW z::E,by rw [List.length_cons,Int.natCast_succ,l,Int.natCast_succ]; ring,?_⟩
    intro v hv
    obtain ⟨p,q⟩ := r v (fun _ i => hv _ (.tail _ i))
    refine ⟨p,?_⟩
    intro b y hy
    rcases splitDrop valid h hy with rfl|i
    · exact hv _ (.head _)
    · exact q b _ i

theorem Walk.tests {C B : Code} {x : W} {n : Nat} (w : Walk C x B n) (hc : Valid C)
    {r : Int} (t : Tests B r) : Tests C (1+(n:Int)+r) := by
  have h : ∀ {v}, Compatible C v → Compatible B v :=
    fun {_} g => compatSub (fun _ u => subDrop (w.sub _ u)) (w.separated hc) g
  obtain ⟨X,e,a⟩ := t
  obtain ⟨Y,g,f⟩ := Walk.extendTests X w hc
  exact ⟨Y,by rw [g,e],fun z p k => (f z k).2 (a _ (h p) (f z k).1)⟩

theorem Component.tests {C B : Code} {n : Nat} {r : Int} (c : Component C B n r)
    (hc : Valid C) {m : Int} (t : Tests B m) : Tests C (1+(n:Int)+m) := by
  cases c with
  | path w => exact w.tests hc t
  | @cycle x y B n hx d hy e w cl =>
    have s : Sub B (Drop C x) := fun _ h => subDrop (w.sub _ h)
    have o : Perp (liftW x) B := noEdge (fun _ k => farDrop hc hx (s _ k)) (zle_of_eq cl)
    obtain ⟨X,g,a⟩ := t
    have v : ∀ z, Compatible C z → Compatible B z := by
      apply compatSub (fun _ k => subDrop (s _ k))
      intro z hz
      rcases splitDrop hc hx hz with rfl|i
      · exact .inr o
      · exact w.separated (isDrop hc _) _ i
    obtain ⟨E,k,r⟩ := Walk.extendTests X w (isDrop hc x)
    refine ⟨liftW x::E,by rw [List.length_cons,Int.natCast_succ,k,g]; simp only [Int.natCast_succ]; ring,?_⟩
    intro z p q y h
    rcases splitDrop hc hx h with rfl|i
    · exact q _ (.head _)
    obtain ⟨l,b⟩ := r z (fun _ t => q _ (.tail _ t))
    exact b (a _ (v z p) l) _ i
theorem Piece.tests {C B : Code} {p t m e j n : Int} (h : Piece C B p t m e j)
    (hc : Valid C) (test : Tests B n) : Tests C (p+t+m+n) := by
  cases h with
  | tail c _ _ _ _ =>
    rw [show (0:Int)+0=0 by rfl,zzero_add]
    exact c.tests hc test
  | @pair x w =>
    have sep := w.separated hc
    have s : Sub B C := fun _ h => subDrop (w.sub _ h)
    have o := w.out hc
    obtain ⟨y,hx,_,hy,e,a⟩ := w.next
    have k := a.out (isDrop hc x)
    have i := oPair (farDrop hc hx hy) e
    apply pushTest s sep y _ test
    cases a with
    | stop =>
      have v : Perp (radical x y) C := by
        intro z hz
        rcases splitDrop hc hx hz with rfl|l
        · exact i.1
        rcases splitDrop (isDrop hc x) hy l with rfl|g
        · exact i.2
        exact oMix _ (o _ g) (k _ g)
      intro z hz u r l hl
      have j := unmix (hz _ (fromEdge hx (subDrop hy)) v) (symO u)
      rcases splitDrop hc hx hl with rfl|f
      · exact symO j
      rcases splitDrop (isDrop hc x) hy f with rfl|f
      · exact u
      exact r _ f
  | @tri x y z t m =>
    have o : ∀ v, v ∈ C → v ∈ B ∨ Perp (liftW v) B := by
      intro v hv
      rcases t.cases4 _ hv with rfl|rfl|rfl|h
      · exact .inr t.ox
      · exact .inr t.oy
      · exact .inr t.oz
      · exact .inl h
    apply pushTest t.sub o z _ test
    rcases trichotomy t.xy t.yz t.zx t.e t.a t.b with ⟨_,i,v,_⟩|g
    case inr =>
      have q : Orth (radical x y) (liftW z) := by
        unfold Orth radical
        rw [linear,wdot,wdot,show ag x z = ag z x from congrArg Int.ofNat (ag_comm x z)]
        unfold Minus at m
        rcases values t.xy t.e with l|l <;> rcases values t.yz t.a with p|p <;>
          rcases values t.zx t.b with q|q <;> rw [l,p,q] at m ⊢
        all_goals first | exact absurd m (by decide) | exact ⟨4,rfl⟩ | exact ⟨8,rfl⟩
      exact False.elim (g.1 q)
    have l := oPair t.xy t.e
    have u := oPair t.yz t.a
    have a : Perp (radical x y) C := by
      intro w hw
      rcases t.cases4 _ hw with rfl|rfl|rfl|f
      · exact l.1
      · exact l.2
      · exact i
      · exact oMix _ (t.ox _ f) (t.oy _ f)
    have b : Perp (radical y z) C := by
      intro w hw
      rcases t.cases4 _ hw with rfl|rfl|rfl|f
      · exact v
      · exact u.1
      · exact u.2
      · exact oMix _ (t.oy _ f) (t.oz _ f)
    intro r hr rz g w hw
    have ry := unmix (hr _ (fromEdge t.yC t.zC) b) (symO rz)
    have rx := unmix (hr _ (fromEdge t.xC t.yC) a) ry
    rcases t.cases4 _ hw with rfl|rfl|rfl|f
    · exact symO rx
    · exact symO ry
    · exact rz
    · exact g _ f

theorem Forest.tests {C : Code} {p t m e j : Int} (f : Forest C p t m e j) :
    Tests C (p+t+m) := by
  induction f with
  | nil => exact ⟨[],rfl,fun _ _ _ _ h => nomatch h⟩
  | @cons _ _ p t m _ _ a b c _ _ hc h _ ih =>
    rw [show p+a+(t+b)+(m+c) = p+t+m+(a+b+c) by ring]
    exact h.shape.tests hc ih

theorem RankData.upper {C : Code} {p t m e j : Int} {D U : List PV} {R T : List V}
    (a : RankData C p t m e j D U R T) : (D.length:Int) ≤ p+t+m := by
  obtain ⟨X,e,g⟩ := a.parts.tests
  rw [← e]
  exact testBound (spaceClosed C) a.gramFrame.ladder a.gramFrame.rows X (fun _ p h q hq =>
    symO (a.gramFrame.cols q hq _ (g _ (fun _ _ o => symO (p _ o)) h)))

end
end GramSpace
#print axioms GramSpace.incSpace
#print axioms GramSpace.compatSub
#print axioms GramSpace.pushTest
#print axioms GramSpace.Walk.extendTests
#print axioms GramSpace.Walk.tests
#print axioms GramSpace.Component.tests
#print axioms GramSpace.Piece.tests
#print axioms GramSpace.Forest.tests
#print axioms GramSpace.RankData.upper

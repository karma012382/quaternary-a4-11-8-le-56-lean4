import QuaternaryA4118.GramSpace.Triangle
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace GramSpace
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling
noncomputable section

theorem Walk.separated {C B : Code} {x : W} {n : Nat} (w : Walk C x B n) (hc : Valid C) :
    ∀ z, z ∈ C → z ∈ B ∨ Perp (liftW z) B := by
  induction w with
  | stop hx d =>
    intro z hz
    rcases splitDrop hc hx hz with rfl|a
    · exact .inr ((Walk.stop hx d).out hc)
    · exact .inl a
  | step hx d hy e w ih =>
    intro z hz
    rcases splitDrop hc hx hz with rfl|a
    · exact .inr ((Walk.step hx d hy e w).out hc)
    · exact ih (isDrop hc _) _ a

theorem Walk.degrees {C B : Code} {x : W} {n : Nat} (w : Walk C x B n) (hc : Valid C)
    (v : W) : deg B v ≤ deg C v := by
  induction w with
  | stop hx _ => exact deg_mono hc hx _
  | step hx _ _ _ _ ih => exact zle_trans (ih (isDrop hc _)) (deg_mono hc hx _)

theorem Component.stats {C B : Code} {n : Nat} {r : Int} (c : Component C B n r)
    (hc : Valid C) (sm : Small C) :
    Valid B ∧ Small B ∧ Sub B C ∧ mass C = 1+(n:Int)+mass B ∧
    count C = 2*((n:Int)+r)+count B ∧ Extend C B 0 0 := by
  have mono := c.mono hc
  have degSub : ∀ v, deg B v ≤ deg C v := by
    intro v
    cases c with
    | path w => exact w.degrees hc _
    | cycle hx _ _ _ w _ => exact zle_trans (w.degrees (isDrop hc _) _) (deg_mono hc hx _)
  suffices Valid B ∧ Small B ∧ Sub B C ∧ mass C = 1+(n:Int)+mass B ∧
      count C = 2*((n:Int)+r)+count B ∧ (∀ z, z ∈ C → z ∈ B ∨ Perp (liftW z) B) by
    obtain ⟨a,b,d,e,f,g⟩ := this
    exact ⟨a,b,d,e,f,fun {_ _} h => ⟨_,_,keep d g h,by ring,(fun b _ t => ⟨t,by zlin mono b⟩),fun l => .skip d degSub l⟩⟩
  cases c with
  | path w =>
    obtain ⟨a,b,d,e⟩ := w.stats hc
    have s : Sub B C := fun _ h => subDrop (w.sub _ h)
    exact ⟨a,fun z h => by rw [← e z h]; exact sm z (s _ h),s,b,by rw [d]; ring,w.separated hc⟩
  | @cycle x y B k hx d hy _ w closed =>
    have h := isDrop hc x
    obtain ⟨a,b,u,v⟩ := w.stats h
    have s : Sub B (Drop C x) := fun _ t => subDrop (w.sub _ t)
    refine ⟨a,fun z hz => by rw [← v z hz]; exact subSmall hc sm hx _ (s _ hz),
      fun _ t => subDrop (s _ t),?_,?_,?_⟩
    · rw [massDrop hc hx,b]; simp only [Int.natCast_succ]; ring
    · rw [countDrop hc hx,d,u]; simp only [Int.natCast_succ]; ring
    intro z hz
    rcases splitDrop hc hx hz with rfl|g
    · exact .inr (noEdge (fun _ t => farDrop hc hx (s _ t)) (zle_of_eq closed))
    · exact w.separated h _ g

 
inductive Piece (C B : Code) : Int → Int → Int → Int → Int → Prop where
  | pair {x} (w : Walk C x B 1) : Piece C B 1 0 0 0 0
  | tri {x y z} (t : Triple C B x y z) (m : Minus x y z) : Piece C B 0 1 0 0 0
  | tail {n r j} (c : Component C B n r)
      (ok : (n = 2 → r = 1 → ∃ x y z, Triple C B x y z ∧ ¬ Minus x y z) ∧
        (n = 1 → r ≠ 0))
      (lo : 0 ≤ j) (pt : 3*j ≤ 1+(n:Int)) (ed : 3*j ≤ (n:Int)+r) :
      Piece C B 0 0 (1+(n:Int)) ((n:Int)+r) j

structure Block (C B : Code) (p t m e j : Int) : Prop where
  shape : Piece C B p t m e j
  massEq : mass C = 2*p+3*t+m+mass B
  edgeEq : count C = 2*(p+3*t+e)+count B
  nn : 0 ≤ p ∧ 0 ≤ t ∧ 0 ≤ m ∧ 0 ≤ e ∧ 0 ≤ j
  points : 3*j ≤ m
  edges : 3*j ≤ e
  pivots : Gain C B (p+t+m-j)
  rays : Extend C B (p+3*t) (2*p+3*t)

theorem tailBlock {C B : Code} {n : Nat} {r j k : Int} (c : Component C B n r)
    (hc : Valid C) (sm : Small C)
    (ok : (n = 2 → r = 1 → ∃ x y z, Triple C B x y z ∧ ¬ Minus x y z) ∧
      (n = 1 → r ≠ 0)) (lo : 0 ≤ j) (pt : 3*j ≤ 1+(n:Int)) (ed : 3*j ≤ (n:Int)+r)
    (g : Gain C B k) (eq : k = 1+(n:Int)-j) :
    Block C B 0 0 (1+(n:Int)) ((n:Int)+r) j := by
  obtain ⟨_,_,_,a,b,u⟩ := c.stats hc sm
  have z := zmul_le_mul_left (by decide : (0:Int) ≤ 3) lo
  refine ⟨.tail c ok lo pt ed,by rw [a]; ring,by rw [b]; ring,
    ⟨zle_refl _,zle_refl _,by zlin zadd_le_add z pt,by zlin zadd_le_add z ed,lo⟩,pt,ed,?_,?_⟩
  · rw [eq] at g; rw [show (0:Int)+0+(1+n)-j = 1+n-j by ring]; exact g
  · exact u

theorem block {C B : Code} {n : Nat} {r : Int} (c : Component C B n r)
    (hc : Valid C) (sm : Small C) : ∃ p t m e j, Block C B p t m e j := by
  obtain ⟨_,_,s,a,b,_⟩ := c.stats hc sm
  cases c with
  | @path x B n w =>
    have ok : (n = 2 → (0:Int) = 1 → ∃ x y z, Triple C B x y z ∧ ¬ Minus x y z) :=
      fun _ z => absurd z (by decide)
    cases n with
    | zero =>
      have o := w.out hc
      have hx : x ∈ C := by cases w with | stop h _ => exact h
      exact ⟨_,_,_,_,_,tailBlock (.path w) hc sm ⟨ok,fun h => by cases h⟩
        (j:=0) (by decide) (by decide) (by decide) (one s hx o) rfl⟩
    | succ n =>
      cases n with
      | zero =>
        have hx := w.next
        obtain ⟨_,hx,_⟩ := hx
        exact ⟨_,_,_,_,_,.pair w,by rw [a]; change 1+1+_ = _; ring,
          by rw [b]; change 2*(1+0)+_ = _; ring,by decide,by decide,by decide,
          one s hx (w.out hc),pathPair w hc⟩
      | succ n =>
        have u : n+2 = 1 → (0:Int) ≠ 0 := by intro h; have q := Nat.succ.inj h; cases q
        cases n with
        | zero => exact ⟨_,_,_,_,_,tailBlock (.path w) hc sm ⟨ok,u⟩
            (j:=0) (by decide) (by decide) (by decide) (short3 w hc) rfl⟩
        | succ n =>
          have l := znn_ofNat n
          exact ⟨_,_,_,_,_,tailBlock (.path w) hc sm ⟨ok,u⟩ (j:=1) (by decide)
            (by simp only [Int.natCast_succ];  zlin zadd_le_add l zzero_le_one)
            (by simp only [Int.natCast_succ];  zlin l) (w.gain hc) (by ring)⟩
  | @cycle x y B n hx d hy e w z =>
    have h := isDrop hc x
    have sub : Sub (Drop C x) C := fun _ t => subDrop t
    have o : Perp (liftW x) B := noEdge (fun _ t => farDrop hc hx (subDrop (w.sub _ t))) (zle_of_eq z)
    have c := Component.cycle hx d hy e w z
    cases n with
    | zero =>
      obtain ⟨v,t⟩ := triple hc hx d hy e w z
      rcases t.dichotomy with ⟨m,r⟩|⟨m,g⟩
      · exact ⟨_,_,_,_,_,.tri t m,by rw [a]; change 1+2+_ = _; ring,
          by rw [b]; change 2*(2+1)+_ = _; ring,by decide,by decide,by decide,one s hx o,r⟩
      exact ⟨_,_,_,_,_,tailBlock c hc sm ⟨fun _ _ => ⟨_,_,_,t,m⟩,fun _ => by decide⟩
        (j:=0) (by decide) (by decide) (by decide) g rfl⟩
    | succ n =>
      have ok : (n+3 = 2 → (1:Int) = 1 → ∃ x y z, Triple C B x y z ∧ ¬ Minus x y z) ∧
          (n+3 = 1 → (1:Int) ≠ 0) := by
        refine ⟨fun l => ?_,fun _ => by decide⟩
        have q := Nat.succ.inj (Nat.succ.inj l); cases q
      cases n with
      | zero => exact ⟨_,_,_,_,_,tailBlock c hc sm ok (j:=1) (by decide) (by decide)
          (by decide) (Gain.up (short3 w h) sub) rfl⟩
      | succ n =>
        cases n with
        | zero => exact ⟨_,_,_,_,_,tailBlock c hc sm ok (j:=1) (by decide) (by decide)
            (by decide) (Gain.up (short4 w h) sub) rfl⟩
        | succ n =>
          have l := znn_ofNat n
          exact ⟨_,_,_,_,_,tailBlock c hc sm ok (j:=2) (by decide)
            (by simp only [Int.natCast_succ];  zlin l)
            (by simp only [Int.natCast_succ];  zlin l)
            (Gain.up (w.gain h) sub) (by simp only [Int.natCast_succ];  ring)⟩
end
end GramSpace
#print axioms GramSpace.Walk.separated
#print axioms GramSpace.Walk.degrees
#print axioms GramSpace.Component.stats
#print axioms GramSpace.tailBlock
#print axioms GramSpace.block

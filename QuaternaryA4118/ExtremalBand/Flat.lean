import QuaternaryA4118.ExtremalBand.Restore
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace ExtremalBand
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace
noncomputable section

variable {C A B : Code} {i j k : Nat} {x y : W} {d b p t m e r : Int}

variable {E : Code} {f g h : W → Int} {l : Int}

theorem Run.isolate (a : Run C B f g h l) (hx : x ∈ B) (k : deg B x = 0) :
    score C B f g l x ≤ 0 := by
  have z := zle_antisymm (zle_trans (a.dm.hitsLe B x) (zle_of_eq k)) (a.dm.hitsNN B x)
  unfold score; rw [k,z]
  rcases a.dm.bit x with r|r
  · zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zle_trans (a.zero hx r).2 (zle_of_eq z))
  zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) (a.one hx r).1

theorem Run.flatPiece (a : Run C B f g h l) (w : Piece A E p t m e r) (ha : Valid A)
    (sub : Sub A B) (eq : ∀ x, x ∈ A → deg B x = deg A x) (z : e = 0) :
    lsum A (score C B f g l) ≤ 2*(1-l)*t+lsum E (score C B f g l) := by
  have u := (a.piece w ha sub eq).1
  cases w with
  | pair => zlin u
  | tri => zlin u
  | @tail n r j c v _ _ _ =>
    cases c with
    | @cycle _ _ _ n _ _ _ _ _ _ =>
      simp only [Int.natCast_succ] at z
      exact absurd (show (3:Int) ≤ 0 by zlin zadd_le_add (znn_ofNat n) (zle_of_eq z)) (by decide)
    | path w =>
      cases w with
      | @stop A x hx k =>
        rw [sumDrop ha hx]; zlin a.isolate (sub _ hx) ((eq _ hx).trans k)
      | @step _ _ _ _ n _ _ _ _ _ =>
        rw [Int.natCast_succ] at z
        exact absurd (show (1:Int) ≤ 0 by zlin zadd_le_add (znn_ofNat n) (zle_of_eq z)) (by decide)

theorem Run.flat (a : Run C B f g h l) (w : Forest B p t m e r) (z : e = 0) :
    2*lsum B (charge C B f g l) ≤ 2*(1-l)*t := by
  rw [← scoreSum]
  suffices ∀ {A p t m e r}, Forest A p t m e r → Sub A B → (∀ x, x ∈ A → deg B x = deg A x) →
      e = 0 → lsum A (score C B f g l) ≤ 2*(1-l)*t from this w (fun _ h => h) (fun _ _ => rfl) z
  intro A p t m e r forest
  induction forest with
  | nil => intro _ _ _; rw [lsum_nil]; exact zle_of_eq (by ring)
  | cons ha v q ih =>
    intro s d j
    obtain ⟨u,k⟩ := (a.piece v.shape ha s d).2
    have m := v.nn.2.2.2.1
    have n := q.totals.nn.2.2.2.1
    have x := a.flatPiece v.shape ha s d (zle_antisymm (by zlin zadd_le_add (zle_of_eq j) n) m)
    zlin zadd_le_add x (ih u k (zle_antisymm (by zlin zadd_le_add (zle_of_eq j) m) n))

theorem Demand.boundFlat (a : Demand C f g h) (hc : Valid C) (pe : Peel 3 C B d b)
    (w : Forest B p t m e r) (z : e = 0) (nn : 0 ≤ l) (up : l ≤ 1) :
    42+2*(2+2*l)*absent C B f ≤ 2*(3*d+b+l*(2*d+2))+2*(1-l)*t := by
  obtain ⟨ha,sub,k,_⟩ := pe.stats hc
  have u : Run C B f g h l := ⟨a,nn,up,ha,fun x hx => by zlin zadd_one_le_of_lt (k _ hx),
    sub,a.peelHits hc pe⟩
  zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (a.peeling nn hc pe)) (u.flat w z)

theorem Leaf.flat (a : Leaf C i j) (pe : Peel 3 C B d b) (w : Forest B p t m e r) (z : e = 0) :
    21+2*absent C B (inside C i) ≤ 3*d+b+t ∧ 19+4*absent C B (inside C i) ≤ 5*d+b := by
  obtain ⟨_,_,f⟩ := a.build
  constructor <;> apply zle_of_mul_le_mul_left (by decide : (0:Int) < 2)
  · zlin f.boundFlat a.hc pe w z (l:=0) (by decide) (by decide)
  zlin f.boundFlat a.hc pe w z (l:=1) (by decide) (by decide)

end
end ExtremalBand
#print axioms ExtremalBand.Run.isolate
#print axioms ExtremalBand.Run.flatPiece
#print axioms ExtremalBand.Run.flat
#print axioms ExtremalBand.Demand.boundFlat
#print axioms ExtremalBand.Leaf.flat

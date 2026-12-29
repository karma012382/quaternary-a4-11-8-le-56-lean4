import QuaternaryA4118.GramSpace.Restore
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace GramSpace
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling
noncomputable section

variable {C B : Code} {d b p t m e j k s : Int} {D U : List PV} {R T : List V}

def QuietPart (T : List V) (z : V) (n : Int) :=
  T.Pairwise Sep → ∃ X : List V, X.Pairwise Sep ∧ (∀ v, v ∈ X → v ∈ T ∧ Orth v z) ∧
      (T.length:Int) ≤ (X.length:Int)+n

theorem QuietPart.up {z : V} {n m : Int} (h : QuietPart T z n) (a : n ≤ m) :
    QuietPart T z m := by
  intro s
  obtain ⟨X,q,f,k⟩ := h s
  exact ⟨X,q,f,by zlin zadd_le_add k a⟩

theorem QuietPart.push {z v : V} {n i : Int} (h : QuietPart T z n)
    (a : (i = 0 ∧ Orth v z) ∨ 1 ≤ i) : QuietPart (v::T) z (i+n) := by
  intro s
  cases s with
  | cons u l =>
    obtain ⟨X,q,f,k⟩ := h l
    rcases a with ⟨a,b⟩|a
    · refine ⟨v::X,.cons (fun x hx => u x (f x hx).1) q,?_,?_⟩
      · intro x hx
        cases hx with
        | head => exact ⟨.head _,b⟩
        | tail _ g => exact ⟨.tail _ (f x g).1,(f x g).2⟩
      · rw [a,List.length_cons,List.length_cons,Int.natCast_succ,Int.natCast_succ]; zlin k
    exact ⟨X,q,fun x hx => ⟨.tail _ (f x hx).1,(f x hx).2⟩,by
      rw [List.length_cons,Int.natCast_succ]; zlin zadd_le_add k a⟩

theorem QuietPart.addBoth {w x y : W} {n : Int} (h : QuietPart T (liftW w) n)
    (a : Far 8 w x) (b : Far 8 w y) :
    QuietPart (both x y T) (liftW w) (2*(irr w x+irr w y)+n) := by
  have f : ∀ u, side (radical x y) u →
      (irr w x+irr w y = 0 ∧ Orth u (liftW w)) ∨ 1 ≤ irr w x+irr w y := by
    intro u g
    rcases ir01 w x with i|i
    · rcases ir01 w y with j|j
      · exact .inl ⟨by rw [i,j]; rfl,orth_side g (oMix _ (symO (zeroO a i)) (symO (zeroO b j)))⟩
      exact .inr (by rw [i,j]; decide)
    exact .inr (by rw [i]; zlin iNN w y)
  exact ((h.push (f _ (.inr rfl))).push (f _ (.inl rfl))).up (zle_of_eq (by ring))

theorem Selection.quiet {w : W} (g : Selection C T) (u : ∀ v, v ∈ C → Far 8 w v) :
    QuietPart T (liftW w) (4*deg C w) := by
  induction g with
  | nil =>
    intro l
    refine ⟨[nullV],l,?_,by zlin zmul_le_mul_left (by decide : (0:Int) ≤ 4) (dn [] w)⟩
    intro v hv
    cases hv with
    | head => exact ⟨.head _,by unfold Orth; rw [null_left]; exact ⟨0,rfl⟩⟩
    | tail _ h => nomatch h
  | skip s a _ ih =>
    exact (ih (fun _ h => u _ (s _ h))).up (zmul_le_mul_left (by decide : (0:Int) ≤ 4) (a w))
  | @pair C B T x y _ _ hx hy s a _ ih =>
    apply ((ih (fun _ h => u _ (s _ h))).addBoth (u _ hx) (u _ hy)).up
    unfold deg; rw [a]
    zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_le_add (iNN w x) (iNN w y))
  | tri _ _ _ _ _ _ hx hy hz s a _ ih =>
    apply ((((ih (fun _ h => u _ (s _ h))).addBoth (u _ hz) (u _ hx)).addBoth
      (u _ hy) (u _ hz)).addBoth (u _ hx) (u _ hy)).up
    unfold deg; rw [a]; exact zle_of_eq (by ring)

def Slice (B : Code) (T : List V) (n : Int) :=
  ∀ A x, Valid A → x ∈ A → B = Drop A x → n ≤ (T.length:Int)-4*deg A x →
    ∃ X : List V, X.Pairwise Sep ∧ (∀ v, v ∈ X → v ∈ T ∧ Orth v (liftW x)) ∧ n ≤ (X.length:Int)

theorem RankData.slice (a : RankData B p t m e j D U R T) (n : Int) : Slice B T n := by
  intro A x hc hx eq h
  obtain ⟨X,q,f,k⟩ := a.origins.quiet (w:=x) (fun _ hv => farDrop hc hx (eq ▸ hv)) a.fan.signed.sep
  rw [eq,← rem hc hx] at k
  exact ⟨X,q,f,by zlin zadd_le_add h k⟩

end
end GramSpace
#print axioms GramSpace.QuietPart.up
#print axioms GramSpace.QuietPart.push
#print axioms GramSpace.QuietPart.addBoth
#print axioms GramSpace.Selection.quiet
#print axioms GramSpace.RankData.slice

import QuaternaryA4118.SupportBounds.Path
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace SupportBounds
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles SliceBounds
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}

variable {T X Y : List V} {D U : List PV} {P v : V} {y a : W} {B : Code}

variable {e j b : Int} {R : List V}
theorem piece3 (h : Piece C B p t m e j) : e = 0 ∨ 3 ≤ m := by
  cases h with
  | pair => exact .inl rfl
  | tri => exact .inl rfl
  | @tail n r j c ok _ _ _ =>
    cases c with
    | @path x B n w =>
      cases n with
      | zero => exact .inl rfl
      | succ n =>
        cases n with
        | zero => exact False.elim (ok.2 rfl rfl)
        | succ n => exact .inr (by simp only [Int.natCast_succ]; zlin znn_ofNat n)
    | @cycle x y B n _ _ _ _ _ _ =>
      exact .inr (by simp only [Int.natCast_succ]; zlin znn_ofNat n)

theorem forest3 (h : Forest C p t m e j) : e = 0 ∨ 3 ≤ m := by
  induction h with
  | nil => exact .inl rfl
  | cons _ k r ih =>
    rcases piece3 k.shape with a|a
    · rcases ih with u|u
      · exact .inl (by rw [a,u]; rfl)
      exact .inr (by zlin zadd_le_add k.nn.2.2.1 u)
    exact .inr (by zlin zadd_le_add a r.totals.nn.2.2.1)

def Short (m e w : Int) := (e = 2 ∧ w = 1) ∨ (e = 4 ∧ m ≤ 4 ∧ w = 2)

theorem pieceFlip (hc : Valid C) (h : Piece C B p t m e j) (y : Short m e w)
    (l : Negative (InSpace B) n) : Flip (InSpace C) (p+t+m+n-w) := by
  cases h with
  | pair => rcases y with ⟨a,_⟩|⟨a,_⟩ <;> exact absurd a (by decide)
  | tri => rcases y with ⟨a,_⟩|⟨a,_⟩ <;> exact absurd a (by decide)
  | @tail k r j c _ _ _ _ =>
    cases c with
    | @path x B k v =>
      rcases y with ⟨a,b⟩|⟨a,b,_⟩
      · have f := Int.ofNat.inj (show (k:Int) = (↑(2:Nat):Int) by change (k:Int) = 2; lin_eq a)
        rw [f] at v ⊢
        rw [b,show (0:Int)+0+(1+(↑(2:Nat):Int))+n-1=2+n by change 0+0+(1+(2:Int))+n-1=2+n; ring]
        exact pathPlus v hc l
      exact absurd (show (5:Int) ≤ 4 by zlin zadd_le_add b (zle_of_eq a.symm)) (by decide)
    | @cycle x u B k _ _ _ _ v _ =>
      rcases y with ⟨a,_⟩|⟨a,_,b⟩
      · simp only [Int.natCast_succ] at a
        exact absurd (show (3:Int) ≤ 2 by zlin zadd_le_add (znn_ofNat k) (zle_of_eq a)) (by decide)
      simp only [Int.natCast_succ] at a
      have f := Int.ofNat.inj (show (k:Int) = (↑(1:Nat):Int) by change (k:Int) = 1; lin_eq a)
      rw [f] at v ⊢
      rw [b]
      change Flip _ (0+0+(1+3)+n-2)
      rw [show 0+0+(1+3)+n-2=2+n by ring]
      exact grow (pathPlus v (isDrop hc x) l) (fun _ h => incSpace (fun _ q => subDrop q) h)

end
end SupportBounds
#print axioms SupportBounds.piece3
#print axioms SupportBounds.forest3
#print axioms SupportBounds.pieceFlip

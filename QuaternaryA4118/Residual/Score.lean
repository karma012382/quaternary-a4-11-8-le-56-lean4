import QuaternaryA4118.Residual.Chain
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 200000
namespace Residual
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles SliceBounds SupportBounds RankCuts
noncomputable section
variable {C A B : Code} {i b : Nat} {o x y : W} {m p n d t w q r z : Int}
variable {T X Y R : List V} {D U : List PV} {P v : V} {f : Mask} {g : TestV}
variable {e j b : Int}



def fee (p t m e k : Int) := 3*(k-p-t)-2*m+e

def Score (p t m e k : Int) (h : Prop) :=
    5 ≤ fee p t m e k ∧
    (fee p t m e k ≤ 5 → e ≤ 2 ∨ (e = 4 ∧ m = 4)) ∧
    m ≤ fee p t m e k ∧ (fee p t m e k ≤ 10 → e ≤ 8) ∧
    (fee p t m e k ≤ 9 → h)

def Earn (C B : Code) (m e k : Int) := Gain C B k ∧
    Score 0 0 m e k (∀ {n}, Negative (InSpace B) n → Flip (InSpace C) (k-1+n))

theorem rich (h : Gain C B q) (u : 10 ≤ fee 0 0 m e q)
    (a : m ≤ fee 0 0 m e q) (b : 2*e ≤ fee 0 0 m e q+6) : Earn C B m e q :=
  ⟨h,zle_trans (by decide) u,fun a => False.elim (absurd (zle_trans u a) (by decide)),
    a,fun t => zle_of_mul_le_mul_left (by decide : (0:Int)<2) (by change 2*e ≤ 2*8; zlin zadd_le_add t b),
    fun a => False.elim (absurd (zle_trans u a) (by decide))⟩

theorem paidThree (w : Walk A x B 2) (hc : Valid A) (s : Sub A C)
    (u : Score 0 0 m e 3 True) : Earn C B m e 3 :=
  ⟨Gain.up (short3 w hc) s,u.1,u.2.1,u.2.2.1,u.2.2.2.1,fun _ {_} l => grow (pathPlus w hc l) (fun _ h => incSpace s h)⟩

theorem paidFour (w : Walk A x B 3) (hc : Valid A) (s : Sub A C)
    (u : Score 0 0 m e 4 True) : Earn C B m e 4 :=
  ⟨Gain.up (short4 w hc) s,u.1,u.2.1,u.2.2.1,u.2.2.2.1,fun _ {_} l => grow (fourPlus w hc l) (fun _ h => incSpace s h)⟩

theorem paidFive (w : Walk A x B 4) (hc : Valid A) (s : Sub A C)
    (u : Score 0 0 m e 4 True) : Earn C B m e 4 := by
  obtain ⟨_,_,_,_,_,a⟩ := w.next
  exact paidFour a (isDrop hc _) (fun _ h => s _ (subDrop h)) u

theorem tailScore (hc : Valid C) (h : Piece C B p t m e j) (ee : 2 ≤ e) :
    p = 0 ∧ t = 0 ∧ ∃ k, Earn C B m e k := by
  cases h with
  | pair => exact absurd ee (by decide)
  | tri => exact absurd ee (by decide)
  | @tail k r j c ok _ _ _ =>
    refine ⟨rfl,rfl,?_⟩
    cases c with
    | @path x B k w =>
      match k with
      | 0 => exact absurd ee (by decide)
      | 1 => exact absurd ee (by decide)
      | 2 => exact ⟨3,paidThree w hc (fun _ h => h) (by unfold Score fee; decide)⟩
      | 3 => exact ⟨4,paidFour w hc (fun _ h => h) (by unfold Score fee; decide)⟩
      | 4 => exact ⟨4,paidFive w hc (fun _ h => h) (by unfold Score fee; decide)⟩
      | 5 => exact ⟨6,rich (sixGain w hc) (by decide) (by decide) (by decide)⟩
      | k+6 =>
        refine ⟨_,rich (w.gain hc) ?_ ?_ ?_⟩
        all_goals unfold fee; simp only [Int.natCast_succ]
        · zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) (znn_ofNat k)
        · zlin zadd_le_add (znn_ofNat k) (by decide : (7:Int) ≤ 10)
        zlin (by decide : (12:Int) ≤ 16)
    | @cycle x y B k _ _ _ _ w _ =>
      have h := isDrop hc x
      have s : Sub (Drop C x) C := fun _ h => subDrop h
      match k with
      | 0 =>
        obtain ⟨_,_,_,v,a⟩ := ok.1 rfl rfl
        have y : Gain C B 3 := (v.dichotomy.resolve_left (fun b => a b.1)).2
        exact ⟨3,y,by decide,by decide,by decide,by decide,fun _ {_} l => trianglePlus v a l⟩
      | 1 => exact ⟨3,paidThree w h s (by unfold Score fee; decide)⟩
      | 2 => exact ⟨4,paidFour w h s (by unfold Score fee; decide)⟩
      | 3 => exact ⟨4,paidFive w h s (by unfold Score fee; decide)⟩
      | 4 => exact ⟨6,rich (Gain.up (sixGain w h) s) (by decide) (by decide) (by decide)⟩
      | k+5 =>
        refine ⟨_,rich (Gain.up (w.gain h) s) ?_ ?_ ?_⟩
        all_goals unfold fee; simp only [Int.natCast_succ]
        · zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) (znn_ofNat k)
        · zlin zadd_le_add (znn_ofNat k) (by decide : (8:Int) ≤ 10)
        zlin (zle_refl (0:Int))

end
end Residual
#print axioms Residual.rich
#print axioms Residual.paidThree
#print axioms Residual.paidFour
#print axioms Residual.paidFive
#print axioms Residual.tailScore

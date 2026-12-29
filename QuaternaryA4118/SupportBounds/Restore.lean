import QuaternaryA4118.SupportBounds.Band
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
theorem afterPeel (h : Peel 3 C B d b) (hc : Valid C) :
    (∀ x, deg B x ≤ deg C x) ∧ (∀ x, x ∈ C → x ∈ B ∨ ∀ y, y ∈ B → Far 8 x y) := by
  induction h with
  | stop => exact ⟨fun _ => zle_refl _,fun _ t => .inl t⟩
  | @step C B x d b hx _ _ r ih =>
    obtain ⟨m,a⟩ := ih (isDrop hc x)
    refine ⟨fun y => zle_trans (m y) (deg_mono hc hx y),?_⟩
    intro y hy
    rcases splitDrop hc hx hy with u|u
    · rw [u]; exact .inr (fun _ t => farDrop hc hx ((r.stats (isDrop hc x)).2.1 _ t))
    exact a _ u

theorem restoreAll {U₀ : List PV} {R₀ T₀ : List V} (v : Model C B d b p t m e j D U₀ R₀ T₀) (f : Fan B R T)
    (a : Selection B T) (l : (T.length:Int) = 2*(p+3*t)+1)
    (u : Basis T U) (k : (U.length:Int) ≤ n+1) (q : Level B n w)
    (h : w+4*(3+b) < 2*(p+3*t)+1) : ∀ z, z ∈ T → Perp z C := by
  intro z hz x hx
  obtain ⟨mon,s⟩ := afterPeel v.trace v.valid
  rcases s _ hx with m|m
  · exact f.properties.1 _ hz _ m
  obtain ⟨X,g,t,y⟩ := a.quiet m f.signed.sep
  have c := zle_trans y (zadd_le_add (zle_refl _) (zmul_le_mul_left (by decide)
    (zle_trans (mon x) (v.ledger.max _ hx))))
  rw [l] at c
  exact spanCut (raySelection a).1 u k q g (fun _ b => (t _ b).1) (fun _ b => (t _ b).2)
    (by apply zlt_of_add_one_le; zlin zadd_le_add (zadd_one_le_of_lt h) c) _ hz

def Restoration (C : Code) (U : List PV) (T : List V) :=
  (∀ z, z ∈ T → Perp z C) ∧ (∀ q, q ∈ U → Perp q.1 C) ∧
  (∀ F, Frame C C F → (F.length:Int)+2*(U.length:Int) ≤ 34)

theorem restored (v : Model C B d b p t m e j D U R T)
    (h : ((U.length:Int) ≤ 5 ∧ 34+2*b ≤ p+3*t) ∨
      ((U.length:Int) ≤ 4 ∧ 16+2*b ≤ p+3*t)) : Restoration C U T := by
  have a := v.rank
  have hc := (v.trace.stats v.valid).1
  have i : ∀ z, z ∈ T → Perp z C := by
    rcases h with ⟨k,z⟩|⟨k,z⟩
    · apply restoreAll v a.fan a.origins a.signedEq a.isoBasis k (level4 hc)
      apply zlt_of_add_one_le
      zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) z) zzero_le_one
    apply restoreAll v a.fan a.origins a.signedEq a.isoBasis k (level3 hc)
    apply zlt_of_add_one_le
    zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) z) zzero_le_one
  have o : ∀ q, q ∈ U → Perp q.1 C :=
    fun _ h _ y => a.isoBasis.rows _ h _ (fun _ m => i _ m _ y)
  exact ⟨i,o,fun _ f => rank34 f.ladder a.isoBasis.good a.iso
    (fun _ h _ l => ⟨symO (f.rows _ l _ (o _ h)),symO (f.cols _ l _ (o _ h))⟩)⟩

end
end SupportBounds
#print axioms SupportBounds.afterPeel
#print axioms SupportBounds.restoreAll
#print axioms SupportBounds.restored

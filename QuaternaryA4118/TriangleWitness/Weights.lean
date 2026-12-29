import QuaternaryA4118.Residual.Main
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 200000
namespace TriangleWitness
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles SliceBounds SupportBounds RankCuts Residual
noncomputable section
variable {C A B : Code} {i b : Nat} {o x y : W} {m p n d t w q r z : Int}
variable {T X Y R : List V} {D U : List PV} {P v : V} {f : Mask} {g : TestV}
variable {e j b : Int}



variable {F : W → W → Int} {H : V → Prop}
def tally (C : Code) (F : W → W → Int) := lsum C (fun x => lsum C (F x))

theorem starWeight (h : Away x C) (nn : ∀ y, y ∈ C → 0 ≤ F x y)
    (q : ∀ y, y ∈ C → irr x y = 1 → ∀ v, Same v (radical x y) → H v → 1 ≤ F x y) :
    Room (fun v => H v ∧ StarLine x C v) (2*lsum C (F x)) := by
  induction C with
  | nil =>
    intro T s w
    cases T with
    | nil => exact zle_refl _
    | cons v T => obtain ⟨_,y,a,_⟩ := w _ (.head _); nomatch a
  | cons y C ih =>
    have k : Room (fun v => H v ∧ StarLine x C v) (2*lsum C (F x)) := ih (fun _ t => h _ (.tail _ t)) (fun _ t => nn _ (.tail _ t))
      (fun _ t => q _ (.tail _ t))
    rw [lsum_cons,rmul_add]
    apply unionRoom (H:=fun v => H v ∧ irr x y = 1 ∧ Same v (radical x y)) _ k
    · rintro v ⟨a,z,hz,g,e,r⟩
      cases hz with
      | head => exact .inl ⟨a,e,r⟩
      | tail _ hz => exact .inr ⟨a,_,hz,g,e,r⟩
    intro T s w
    cases T with
    | nil => exact zmul_nonneg (by decide) (nn _ (.head _))
    | cons v T =>
      obtain ⟨a,e,r⟩ := w _ (.head _)
      exact zle_trans (rayRoom (h _ (.head _)) e s (fun _ t => (w _ t).2.2))
        (by zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) (q _ (.head _) e _ r a))

theorem capacity (hc : Valid C) (nn : ∀ x y, x ∈ C → y ∈ C → 0 ≤ F x y)
    (sy : ∀ x y, F x y = F y x)
    (q : ∀ x y, x ∈ C → y ∈ C → Far 8 x y → irr x y = 1 →
      ∀ v, Same v (radical x y) → H v → 1 ≤ F x y) :
    Room (fun v => H v ∧ Line C v) (tally C F) := by
  induction C with
  | nil =>
    intro T s w
    cases T with
    | nil => exact zle_refl _
    | cons v T => obtain ⟨_,_,_,a,_⟩ := w _ (.head _); nomatch a
  | cons x C ih =>
    have a : Away x C := fun _ t => allFar_mem hc.1 _ t
    have k : Room (fun v => H v ∧ Line C v) (tally C F) := ih hc.2 (fun _ _ u v => nn _ _ (.tail _ u) (.tail _ v))
      (fun _ _ u v => q _ _ (.tail _ u) (.tail _ v))
    have l : Room (fun v => H v ∧ StarLine x C v) (2*lsum C (F x)) := starWeight (H:=H) (F:=F) a (fun _ t => nn _ _ (.head _) (.tail _ t))
      (fun _ t => q _ _ (.head _) (.tail _ t) (a _ t))
    have b : 2*lsum C (F x)+tally C F ≤ tally (x::C) F := by
      unfold tally
      simp only [lsum_cons]
      rw [lsum_add,lsum_congr' (fun y => sy y x)]
      zlin nn _ _ (.head _) (.head _)
    intro T s w; refine zle_trans (unionRoom l k ?_ s w) b
    rintro v ⟨p,y,z,hy,hz,g,e,r⟩
    cases hy with
    | head =>
      cases hz with
      | head => exact False.elim (absurd ((zeroSelf _).symm.trans e) (by decide))
      | tail _ hz => exact .inl ⟨p,_,hz,g,e,r⟩
    | tail _ hy =>
      cases hz with
      | head => exact .inl ⟨p,_,hy,farRev g,(iSym _ _).trans e,fun w => Iff.trans (r w) (revSame g e w)⟩
      | tail _ hz => exact .inr ⟨p,_,_,hy,hz,g,e,r⟩

theorem sumWeight (hc : Valid C) (r : Rays C T) (s : T.Pairwise Sep)
    (nn : ∀ x y, x ∈ C → y ∈ C → 0 ≤ F x y) (sy : ∀ x y, F x y = F y x)
    (q : ∀ x y, x ∈ C → y ∈ C → Far 8 x y → irr x y = 1 → ¬ Orth (radical x y) P → 1 ≤ F x y) :
    lsum T (nz P) ≤ tally C F := by
  let g := fun v => !(divisible (prodV v P))
  have l : lsum T (nz P) = ((lfilter g T).length:Int) := by
    rw [lfilter_length]; apply lsum_congr'; intro v
    unfold g nz; cases divisible (prodV v P) <;> rfl
  rw [l]
  apply capacity (H:=fun v => ¬ Orth v P) hc nn sy
    (fun _ _ a b f e _ m u => q _ _ a b f e (fun o => u ((m _).mpr o))) (sepFilter _ s)
  intro v hv
  obtain ⟨h,w⟩ := mem_lfilter _ _ _ hv
  have u : ¬ Orth v P := by intro o; unfold g at w; rw [divYes o] at w; cases w
  exact ⟨u,(r _ h).resolve_left (fun a => u (a _))⟩

end
end TriangleWitness
#print axioms TriangleWitness.starWeight
#print axioms TriangleWitness.capacity
#print axioms TriangleWitness.sumWeight

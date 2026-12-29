import QuaternaryA4118.Residual.Room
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



def StarLine (x : W) (C : Code) (v : V) :=
  ∃ y, y ∈ C ∧ Far 8 x y ∧ irr x y = 1 ∧ Same v (radical x y)

theorem starRoom (h : Away x C) : Room (StarLine x C) (2*deg C x) := by
  induction C with
  | nil =>
    intro T s w
    cases T with
    | nil => exact zle_refl _
    | cons v T =>
      obtain ⟨_,y,_⟩ := w _ (.head _); nomatch y
  | cons y C ih =>
    have k : Room (StarLine x C) (2*deg C x) := ih (fun _ t => h _ (.tail _ t))
    rw [show 2*deg (y::C) x=2*irr x y+2*deg C x by unfold deg; rw [lsum_cons]; ring]
    rcases ir01 x y with a|a
    · rw [a,show (2:Int)*0=0 by rfl,zzero_add]
      intro T s w; apply k s; intro v hv
      obtain ⟨z,hz,g,e,r⟩ := w _ hv
      cases hz with
      | head => exact False.elim (absurd (a.symm.trans e) (by decide))
      | tail _ hz => exact ⟨_,hz,g,e,r⟩
    rw [a,rmul_one]
    apply unionRoom (rayRoom (h _ (.head _)) a) k
    rintro v ⟨z,hz,g,e,r⟩
    cases hz with
    | head => exact .inl r
    | tail _ hz => exact .inr ⟨_,hz,g,e,r⟩

theorem rayCapacity (hc : Valid C) : Room (fun v => Zero v ∨ Line C v) (count C+1) := by
  induction C with
  | nil =>
    intro T s w
    cases T with
    | nil => exact zzero_le_one
    | cons v T =>
      cases T with
      | nil => exact zle_refl _
      | cons u T =>
        rcases w _ (.head _) with a|⟨_,_,l,_⟩
        case inr => nomatch l
        rcases w _ (.tail _ (.head _)) with b|⟨_,_,l,_⟩
        case inr => nomatch l
        cases s with | cons i _ =>
          obtain ⟨z,k⟩ := i _ (.head _)
          exact False.elim (k (difO (a z) (b z)))
  | cons x C ih =>
    have a : count (x::C)+1 = 2*deg C x+(count C+1) := by
      unfold count deg
      simp only [lsum_cons,zeroSelf]
      rw [lsum_add,lsum_congr' (f:=fun y => irr y x) (g:=irr x) (fun y => iSym _ _)]
      ring
    rw [a]
    apply unionRoom (starRoom (x:=x) (C:=C) (fun _ t => allFar_mem hc.1 _ t)) (ih hc.2)
    intro v hv
    rcases hv with g|⟨y,z,hy,hz,g,e,r⟩
    · exact .inr (.inl g)
    cases hy with
    | head =>
      cases hz with
      | head => exact False.elim (absurd ((zeroSelf _).symm.trans e) (by decide))
      | tail _ hz => exact .inl ⟨_,hz,g,e,r⟩
    | tail _ hy =>
      cases hz with
      | head => exact .inl ⟨_,hy,farRev g,(iSym _ _).trans e,fun w => Iff.trans (r w) (revSame g e w)⟩
      | tail _ hz => exact .inr (.inr ⟨_,_,hy,hz,g,e,r⟩)

theorem exhaustive (hc : Valid C) (r : Rays C T) (s : T.Pairwise Sep)
    (l : (T.length:Int) = count C+1) (q : ∀ v, v ∈ T → Orth v P)
    (a : Rays C X) : ∀ v, v ∈ X → Orth v P := by
  intro v hv
  rcases orthoOr v P with g|g
  · exact g
  have b : (v::T).Pairwise Sep := by
    refine .cons ?_ s
    intro w hw
    refine ⟨P,fun u => g ?_⟩
    rw [diff_eq] at u
    obtain ⟨n,h⟩ := tadd u (q _ hw)
    exact ⟨n,by lin_eq h⟩
  have w := rayCapacity hc b (by
    intro z hz; cases hz with
    | head => exact a _ hv
    | tail _ h => exact r _ h)
  rw [List.length_cons,Int.natCast_succ,l] at w
  exact absurd (show (1:Int) ≤ 0 by zlin w) (by decide)

end
end Residual
#print axioms Residual.starRoom
#print axioms Residual.rayCapacity
#print axioms Residual.exhaustive

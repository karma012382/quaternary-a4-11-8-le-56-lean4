import QuaternaryA4118.Residual.Projection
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


theorem late (hc : Valid C) (hx : x ∈ C) (mx : ∀ y, y ∈ C → deg C y ≤ 3)
    (next : Peel 3 (Drop C x) B n q) : deg C x = deg B x := by
  rw [rem hc hx]
  suffices ∀ {A n q}, Valid A → Sub A (Drop C x) → Peel 3 A B n q →
      (∀ y, deg A y ≤ deg (Drop C x) y) → deg A x = deg B x from
    this (isDrop hc x) (fun _ h => h) next (fun _ => zle_refl _)
  clear next
  intro A n q ha sub p
  induction p with
  | stop => exact fun _ => rfl
  | @step A E y n q hy l _ _ ih =>
    intro m
    have a := mx y (subDrop (sub _ hy))
    rw [deg_drop hc hx] at a
    have k := zle_antisymm (show irr x y ≤ 0 by zlin zadd_le_add a (zle_trans l (m y))) (iNN _ _)
    rw [deg_drop ha hy,iSym y x,k,zzero_add]
    exact ih (isDrop ha _) (fun _ h => sub _ (subDrop h)) (fun _ => zle_trans (deg_mono ha hy _) (m _))

def used (B C : Code) := lsum B (fun y => rest B y*(deg C y-deg B y))

theorem totalPay (hc : Valid C) (pe : Peel 3 C B d b) (a : Returns B)
    (mx : ∀ y, y ∈ C → deg C y ≤ 3) : 3*d ≤ used B C := by
  induction pe with
  | stop =>
    unfold used; rw [lsum_congr' (g:=fun _ => 0) (fun _ => by ring),lsum_zero]; exact zle_refl _
  | @step C B x n q hx lo top next ih =>
    have l := ih (isDrop hc x) a (fun y hy => zle_trans (deg_mono hc hx _) (mx _ (subDrop hy)))
    have sub := (next.stats (isDrop hc x)).2.1
    have e := late hc hx mx next
    have m := a x (fun _ h => farDrop hc hx (sub _ h)) (e.symm.trans (zle_antisymm (mx _ hx) lo))
    have u : used B C = hits (rest B) B x + used B (Drop C x) := by
      unfold used hits
      rw [← lsum_add]; apply lsum_congr'; intro y; rw [deg_drop hc hx]; ring
    rw [u]; zlin zadd_le_add m l

theorem returnLimit (hc : Valid C) (pe : Peel 3 C B d b) (a : Returns B) :
    d ≤ b+lsum B (rest B) := by
  induction pe with
  | @stop A _ => zlin lsum_nonneg (L:=A) (fun y _ => restNN A y)
  | @step C B x n q hx lo top next ih =>
    rcases zle_or_lt (deg C x) 3 with l|l
    case inr => zlin zadd_le_add (ih (isDrop hc x) a) (zadd_one_le_of_lt l)
    have m := fun y hy => zle_trans (top y hy) l
    have p := totalPay hc (.step hx lo top next) a m
    have sub := (next.stats (isDrop hc x)).2.1
    have t := lsum_le (L:=B) (fun y hy => zmul_le_mul_right (restNN B y)
      (show deg C y-deg B y ≤ 3 by zlin zadd_le_add (m y (subDrop (sub _ hy))) (dn B y)))
    have w : used B C ≤ 3*lsum B (rest B) := by
      unfold used
      rw [lsum_congr' (g:=fun y => (deg C y-deg B y)*rest B y) (fun y => by ring),← lsum_mul]
      exact t
    have u := zle_of_mul_le_mul_left (by decide : (0:Int)<3) (zle_trans p w)
    zlin zadd_le_add u (zadd_le_add lo (next.stats (isDrop hc _)).2.2.2.2.1)

end
end Residual
#print axioms Residual.late
#print axioms Residual.totalPay
#print axioms Residual.returnLimit

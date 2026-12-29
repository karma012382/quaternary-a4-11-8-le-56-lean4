import QuaternaryA4118.TriangleWitness.Fork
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



def chi (B : Code) (i : Nat) := ind (decide (0 < gain B i))
def width (B : Code) := S 11 (chi B)
def load (C B : Code) (x : W) := S 11 (fun k => chi B k*inside C k x)

theorem widthNN (B : Code) : 0 ≤ width B := S_nonneg (fun _ _ => ind_nonneg _)
theorem loadLe (C B : Code) (x : W) : load C B x ≤ width B := by
  apply S_le; intro k _
  zlin zmul_le_mul_left (show 0 ≤ chi B k from ind_nonneg _) (show inside C k x ≤ 1 from ind_le_one _)

theorem steep (v : Model C B d b p t m e j D U R T) :
    ∃ i, Rich B i ∧ 30 < 4*width B+3*gain B i := by
  have h : S 11 (fun i => (30-4*width B)*chi B i) < S 11 (fun i => 3*gain B i) := by
    rw [S_mul,S_mul]
    change (30-4*width B)*width B < 3*S 11 (gain B)
    apply zlt_of_le_of_lt (b:=(2*30-1))
    · apply zle_of_mul_le_mul_left (by decide : (0:Int) < 4)
      zlin zadd_le_add (zsq_nonneg (4*width B-15)) (by decide : (0:Int) ≤ 11)
    exact zlt_of_lt_of_le (by decide : ((2*30-1):Int) < 3*20) (zmul_le_mul_left (by decide) (gainTotal v))
  obtain ⟨i,hi,u⟩ := some_lt h
  unfold chi at u
  cases w : decide (0 < gain B i) with
  | false =>
    have a := zle_of_not_lt (of_decide_eq_false w)
    rw [w,ind_false] at u
    exact absurd u (znot_lt_of_le (by zlin zmul_le_mul_left (by decide : (0:Int) ≤ 3) a))
  | true =>
    rw [w,ind_true] at u
    exact ⟨i,⟨hi,of_decide_eq_true w⟩,zlt_of_add_one_le (by zlin zadd_one_le_of_lt u)⟩

theorem loadFloor (v : Model C B d b p t m e j D U R T) (r : Rich B i) :
    6*width B+18 ≤ Bill C i + 2*lsum (SS C i) (load C B) := by
  have c := ((boundBill v r.1).2.2 r).1
  have u : ∀ k, lsum (SS C i) (fun x => chi B k*inside C k x) = chi B k*ColumnLoss.X C i k := by
    intro k; rw [lsum_mul,show lsum (SS C i) (inside C k) = ColumnLoss.X C i k from (size_occ _ _ _).symm]
  have h : ∀ k, k < 11 → 6*chi B k+ind (Nat.beq k i)*18 ≤
      off i k*colPP (SS C i) k+2*(chi B k*ColumnLoss.X C i k) := by
    intro k hk
    cases n : Nat.beq k i with
    | true =>
      have s : ColumnLoss.X C i i = 12 := by
        calc
          _ = lsum (SS C i) (inside C i) := size_occ _ _ _
          _ = lsum (SS C i) (fun _ => 1) := lsum_congr (fun _ hx => by
            unfold inside; rw [fixed_cell _ _ _ _ hx,nbeq_refl]; rfl)
          _ = 12 := (lsum_one _).trans (SS_mass c)
      rw [nbeq_eq n,s,off_self,show chi B i = 1 by unfold chi; rw [decide_eq_true r.2]; rfl,ind_true]
      exact zle_of_eq (by ring)
    | false =>
      rw [ind_false,off_ne (nbeq_ne n)]
      unfold chi
      cases decide (0 < gain B k) with
      | false => rw [ind_false]; zlin colPP_nonneg (SS C i) k
      | true =>
        rw [ind_true]
        have l : ColumnLoss.pp (ColumnLoss.X C i k) ≤ colPP (SS C i) k :=
          ssingle (sg_lt C k) (fun b => ColumnLoss.pp (size (SS C i) k b)) (fun _ _ => pp_nonneg _)
        zlin zle_trans (pp_ge _) l
  have a := S_le h
  rw [S_add,S_mul,S_beq r.1,S_add,S_mul] at a
  unfold load; rw [lsum_S,S_congr (fun k _ => u k)]; exact a

end
end TriangleWitness
#print axioms TriangleWitness.widthNN
#print axioms TriangleWitness.loadLe
#print axioms TriangleWitness.steep
#print axioms TriangleWitness.loadFloor

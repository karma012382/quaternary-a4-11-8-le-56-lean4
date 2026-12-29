import QuaternaryA4118.GramSpace.Diagonal
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace GramSpace
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling
noncomputable section

theorem z0mul (a : Int) : 0*a=0 := by ring

def single (i : Nat) (w : Vi) : V := (0,fun j a => ind (Nat.beq j i)*w a)
def Below (n : Nat) (v : V) := v.1 = 0 ∧ ∀ j, n ≤ j → ∀ a, v.2 j a = 0
def pat (a b : Nat) : Vi := fun c => bit a c+bit b c

theorem dotSingle {i : Nat} (hi : i < 11) (u v : Vi) :
    prodV (single i u) (single i v) = blk u v := by
  unfold prodV single
  dsimp only
  rw [S_single hi _ (fun j _ hj => by rw [nbeq_false hj,ind_false]; unfold blk cp tot; dsimp only; simp only [z0mul]; ring),
    nbeq_refl,ind_true]
  unfold blk cp tot; dsimp only; simp only [zone_mul]; ring

theorem singleBelow (i : Nat) (u : Vi) : Below (i+1) (single i u) := by
  refine ⟨rfl,?_⟩
  intro j hj a
  unfold single; dsimp only
  rw [nbeq_false (Nat.ne_of_gt hj),ind_false]; ring

theorem belowUp {i : Nat} {v : V} (h : Below i v) : Below (i+1) v :=
  ⟨h.1,fun j hj => h.2 j (Nat.le_trans (Nat.le_succ _) hj)⟩

theorem singleOut {i : Nat} (hi : i < 11) {v : V} (h : Below i v) (u : Vi) :
    Orth (single i u) v := by
  unfold Orth prodV single; dsimp only
  rw [S_single hi _ (fun j _ hj => by rw [nbeq_false hj,ind_false]; unfold blk cp tot; dsimp only; simp only [z0mul]; ring)]
  refine ⟨0,?_⟩
  unfold blk cp
  rw [h.2 i (Nat.le_refl _) 0,h.2 i (Nat.le_refl _) 1,h.2 i (Nat.le_refl _) 2,
    h.2 i (Nat.le_refl _) 3]; ring

theorem threeAxes (n : Nat) (h : n ≤ 11) : Diag (Below n) (3*(n:Int)) 1 := by
  induction n with
  | zero => exact .nil
  | succ i ih =>
    have k := ih (Nat.le_of_succ_le h)
    let x := single i (pat 0 1)
    let y := single i (pat 0 2)
    let z := single i (pat 1 2)
    have hx : Norm x 1 := by unfold Norm x; rw [dotSingle h]; exact ⟨1,rfl⟩
    have hy : Norm y 1 := by unfold Norm y; rw [dotSingle h]; exact ⟨1,rfl⟩
    have hz : Norm z 1 := by unfold Norm z; rw [dotSingle h]; exact ⟨1,rfl⟩
    have xy : Orth x y := by unfold Orth x y; rw [dotSingle h]; exact ⟨0,rfl⟩
    have xz : Orth x z := by unfold Orth x z; rw [dotSingle h]; exact ⟨0,rfl⟩
    have yz : Orth y z := by unfold Orth y z; rw [dotSingle h]; exact ⟨0,rfl⟩
    have s : UnitSign 1 := .inl rfl
    rw [Int.natCast_succ,show 3*((i:Int)+1) = 1+(1+(1+3*i)) by ring]
    exact .cons (singleBelow _ _) s hx (.cons ⟨singleBelow _ _,xy⟩ s hy
      (.cons ⟨⟨singleBelow _ _,xz⟩,yz⟩ s hz (k.mono (fun _ v =>
        ⟨⟨⟨belowUp v,singleOut h v _⟩,singleOut h v _⟩,singleOut h v _⟩))))

theorem ambient : Diag (fun _ => True) 34 (-1) := by
  let a : V := (1,fun _ _ => 0)
  have n : Norm a (-1) := ⟨4,rfl⟩
  have h : ∀ v, Below 11 v → Orth a v := by
    intro v hv
    unfold Orth prodV a; dsimp only
    rw [hv.1,S_eq_zero (fun _ _ => by unfold blk cp tot; ring)]
    exact ⟨0,rfl⟩
  exact Diag.cons True.intro (.inr rfl) n ((threeAxes 11 (Nat.le_refl _)).mono
    (fun v hv => ⟨True.intro,h v hv⟩))
end
end GramSpace
#print axioms GramSpace.z0mul
#print axioms GramSpace.dotSingle
#print axioms GramSpace.singleBelow
#print axioms GramSpace.belowUp
#print axioms GramSpace.singleOut
#print axioms GramSpace.threeAxes
#print axioms GramSpace.ambient

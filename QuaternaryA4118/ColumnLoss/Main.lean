import QuaternaryA4118.ColumnLoss.Spec
import QuaternaryA4118.ColumnLoss.High
import QuaternaryA4118.ColumnLoss.C1



set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 8000000

namespace ColumnLoss
open CodeLab AqIV CodeFoundation

 
def Shape112 (C : Code) : Prop :=
  count C = 112 ∧ cc C = 6 ∧ W2 C = 0 ∧
    ∃ x0, x0 ∈ C ∧ tx C x0 = 6 ∧ ∀ x, x ∈ C → diag x0 x = 0 → tx C x ≤ 2

 
def GapRank : Prop :=
  ∀ C : Code, IsCode 4 11 8 C → mass C = 57 → No16 C → (count C ≤ 111 ∨ Shape112 C) → False

 
def Gap16 : Prop :=
  ∀ C : Code, IsCode 4 11 8 C → mass C = 57 → ∀ i b, i < 11 → b < 4 → size C i b = 16 → False

 
theorem base_57 : AqIV.IsUB 4 11 8 57 := q4_11_8

 
theorem formal_no16 {C : Code} (hc : IsCode 4 11 8 C) (h57 : mass C = 57) (no16 : No16 C) :
    count C ≤ 112 ∧ (112 ≤ count C → Shape112 C) := by
  have hb := high_bound hc h57 no16
  refine ⟨hb, fun h112 => ?_⟩
  have hs := shape112 hc h57 no16 h112
  exact ⟨zle_antisymm hb h112, hs.1, hs.2.1, hs.2.2⟩

 
theorem no16_of_gap {C : Code} (hc : IsCode 4 11 8 C) (h57 : mass C = 57) (h : Gap16) :
    No16 C := by
  intro i b hi hb
  rcases zle_or_lt (size C i b) 15 with h1|h1
  · exact h1
  · have h2 : size C i b ≤ 16 := cap (isCell hc i b) hi (fixed_cell C i b)
    have e : size C i b = 16 := zle_antisymm h2 (zadd_one_le_of_lt h1)
    exact absurd (h C hc h57 i b hi hb e) (fun z => z)

 
theorem a4_11_8_le_56_of (h1 : GapRank) (h2 : Gap16) : Target := by
  apply target_of_no57
  intro C hC hl
  have h57 : mass C = 57 := congrArg (fun n : Nat => (n : Int)) hl
  have no16 := no16_of_gap hC h57 h2
  apply h1 C hC h57 no16
  have F := formal_no16 hC h57 no16
  rcases zle_or_lt (count C) 111 with h|h
  · exact .inl h
  · exact .inr (F.2 (zadd_one_le_of_lt h))

 
theorem no57_of (h1 : GapRank) (h2 : Gap16) : No57 :=
  no57_of_target (a4_11_8_le_56_of h1 h2)

end ColumnLoss

#print axioms ColumnLoss.base_57
#print axioms ColumnLoss.formal_no16
#print axioms ColumnLoss.no16_of_gap
#print axioms ColumnLoss.a4_11_8_le_56_of
#print axioms ColumnLoss.no57_of

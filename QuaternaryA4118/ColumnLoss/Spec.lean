import QuaternaryA4118.CodeFoundation



set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

namespace ColumnLoss
open CodeLab AqIV CodeFoundation

 
abbrev Word4 : Type := AqIV.Word 4 11

 
abbrev IsCode8 (C : List Word4) : Prop := AqIV.IsCode 4 11 8 C

 
def Target : Prop := AqIV.IsUB 4 11 8 56

 
def No57 : Prop := ∀ C : List Word4, IsCode8 C → C.length = 57 → False

 
theorem target_of_no57 (h : No57) : Target :=
  exact_size_reduction' (N := 57) h

 
theorem no57_of_target (h : Target) : No57 := by
  intro C hC hl
  have e := h C hC
  rw [hl] at e
  exact Nat.not_succ_le_self 56 e

theorem target_iff_no57 : Target ↔ No57 := ⟨no57_of_target, target_of_no57⟩

 
theorem far_iff_agree (x y : Word4) : 8 ≤ AqIV.hd x y ↔ AqIV.ag2 x y ≤ 3 := by
  have e := AqIV.ag2_add_hd x y
  constructor
  · intro h
    exact CodeFoundation.low ⟨h, Nat.lt_of_lt_of_le (by decide) h⟩
  · intro h
    apply Nat.le_of_not_lt
    intro hlt
    have h1 : AqIV.ag2 x y + AqIV.hd x y ≤ 3 + 7 :=
      Nat.add_le_add h (Nat.le_of_lt_succ hlt)
    rw [e] at h1
    exact Nat.not_succ_le_self 10 h1

end ColumnLoss

#print axioms ColumnLoss.target_of_no57
#print axioms ColumnLoss.no57_of_target
#print axioms ColumnLoss.target_iff_no57
#print axioms ColumnLoss.far_iff_agree

import QuaternaryA4118.EdgeProfiles.Layouts
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace EdgeProfiles
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}

theorem edge108 : Edge108 := fun _ hc hm hn _ g _ _ => no108 hc hm hn g
theorem at108 (P : Branch) : At108 P := fun _ _ _ _ _ _ _ _ _ _ _ _ _ v g _ _ _ _ =>
  no108 v.valid v.mass57 v.no g
theorem fourLeft : FourLeft := at108 _
theorem longLeft : LongLeft := at108 _
theorem sevenLeft : SevenLeft := at108 _
theorem highBand : HighBand :=
  ⟨four_of_left fourLeft,long_of_left longLeft,wide108,tail108,seven_of_left sevenLeft⟩
theorem upper106 (hc : Valid C) (hm : mass C = 57) : count C ≤ 106 := by
  rcases split_count hc hm with u|u|u
  · exact zle_trans u (by decide)
  · exact zle_of_eq u
  exact False.elim (no108 hc hm (no16_of_gap hc hm gap16_closed) u)
theorem of_bands (l : LowBand) (b : Band106) : AqIV.IsUB 4 11 8 56 :=
  ExtremalBand.a4_11_8_le_56_of_remaining ⟨l,b,fourLeft,longLeft,sevenLeft⟩
end
end EdgeProfiles
#print axioms EdgeProfiles.edge108
#print axioms EdgeProfiles.at108
#print axioms EdgeProfiles.fourLeft
#print axioms EdgeProfiles.longLeft
#print axioms EdgeProfiles.sevenLeft
#print axioms EdgeProfiles.highBand
#print axioms EdgeProfiles.upper106
#print axioms EdgeProfiles.of_bands

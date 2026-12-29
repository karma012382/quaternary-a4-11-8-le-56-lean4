import QuaternaryA4118.TriangleWitness.Main

namespace QuaternaryA4118

theorem a4_11_8_le_56 : AqIV.IsUB 4 11 8 56 :=
  TriangleWitness.a4_11_8_le_56

theorem a4_12_8_le_224 : AqIV.IsUB 4 12 8 224 :=
  AqIV.shorten_ub a4_11_8_le_56

end QuaternaryA4118

#print axioms QuaternaryA4118.a4_11_8_le_56
#print axioms QuaternaryA4118.a4_12_8_le_224

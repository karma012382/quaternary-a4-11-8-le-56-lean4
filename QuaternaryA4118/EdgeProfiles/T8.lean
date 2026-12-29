import QuaternaryA4118.EdgeProfiles.Table
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace EdgeProfiles
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}

def Q8 (x0 x1 x2 x3 x4 x5 x6 : Nat) (m : Int) :=
  ((203:Int)*(bit x0 1))+
  ((131:Int)*(bit x1 1))+
  ((131:Int)*(bit x2 1))+
  ((40:Int)*(bit x3 2))+
  ((40:Int)*(bit x4 2))+
  ((57:Int)*(bit x5 2))+
  ((57:Int)*(bit x6 2))+
  ((-20:Int)*((bit x0 1)*(bit x3 2)))+
  ((-20:Int)*((bit x0 1)*(bit x4 2)))+
  ((-13:Int)*((bit x0 1)*(bit x5 2)))+
  ((-13:Int)*((bit x0 1)*(bit x6 2)))+
  ((88:Int)*((bit x1 1)*(bit x2 1)))+
  ((-15:Int)*((bit x1 1)*(bit x3 2)))+
  ((-15:Int)*((bit x1 1)*(bit x4 2)))+
  ((-16:Int)*((bit x1 1)*(bit x5 2)))+
  ((-14:Int)*((bit x1 1)*(bit x6 2)))+
  ((-15:Int)*((bit x2 1)*(bit x3 2)))+
  ((-15:Int)*((bit x2 1)*(bit x4 2)))+
  ((-14:Int)*((bit x2 1)*(bit x5 2)))+
  ((-16:Int)*((bit x2 1)*(bit x6 2)))+
  ((-19:Int)*((bit x3 2)*(bit x4 2)))+
  ((-7:Int)*((bit x3 2)*(bit x5 2)))+
  ((-7:Int)*((bit x3 2)*(bit x6 2)))+
  ((-7:Int)*((bit x4 2)*(bit x5 2)))+
  ((-7:Int)*((bit x4 2)*(bit x6 2)))+
  ((-26:Int)*((bit x5 2)*(bit x6 2)))+
  ((144:Int)*(bit x2 2))+
  ((41:Int)*(bit x6 1))+
  ((-28:Int)*((bit x0 1)*(bit x2 2)))+
  ((40:Int)*((bit x0 1)*(bit x6 1)))+
  ((-27:Int)*((bit x1 1)*(bit x2 2)))+
  ((46:Int)*((bit x1 1)*(bit x6 1)))+
  ((-12:Int)*((bit x2 2)*(bit x3 2)))+
  ((-12:Int)*((bit x2 2)*(bit x4 2)))+
  ((-36:Int)*((bit x2 2)*(bit x5 2)))+
  ((-82:Int)*((bit x2 2)*(bit x6 1)))+
  ((-15:Int)*((bit x3 2)*(bit x6 1)))+
  ((-15:Int)*((bit x4 2)*(bit x6 1)))+
  ((-11:Int)*((bit x5 2)*(bit x6 1)))+
  ((-36:Int)*((bit x2 2)*(bit x6 2)))+
  ((-4:Int)*((bit x0 1)*m))+
  ((144:Int)*(bit x1 2))+
  ((41:Int)*(bit x5 1))+
  ((-28:Int)*((bit x0 1)*(bit x1 2)))+
  ((40:Int)*((bit x0 1)*(bit x5 1)))+
  ((-27:Int)*((bit x1 2)*(bit x2 1)))+
  ((-12:Int)*((bit x1 2)*(bit x3 2)))+
  ((-12:Int)*((bit x1 2)*(bit x4 2)))+
  ((-82:Int)*((bit x1 2)*(bit x5 1)))+
  ((-36:Int)*((bit x1 2)*(bit x6 2)))+
  ((46:Int)*((bit x2 1)*(bit x5 1)))+
  ((-15:Int)*((bit x3 2)*(bit x5 1)))+
  ((-15:Int)*((bit x4 2)*(bit x5 1)))+
  ((-11:Int)*((bit x5 1)*(bit x6 2)))+
  ((-36:Int)*((bit x1 2)*(bit x5 2)))+
  ((43:Int)*(bit x3 1))+
  ((96:Int)*((bit x0 1)*(bit x3 1)))+
  ((-65:Int)*((bit x1 2)*(bit x2 2)))+
  ((-20:Int)*((bit x1 2)*(bit x3 1)))+
  ((-20:Int)*((bit x2 2)*(bit x3 1)))+
  ((-15:Int)*((bit x3 1)*(bit x4 2)))+
  ((-13:Int)*((bit x3 1)*(bit x5 2)))+
  ((-13:Int)*((bit x3 1)*(bit x6 2)))+
  ((74:Int)*((bit x3 1)*m))+
  ((43:Int)*(bit x4 1))+
  ((96:Int)*((bit x0 1)*(bit x4 1)))+
  ((-20:Int)*((bit x1 2)*(bit x4 1)))+
  ((-20:Int)*((bit x2 2)*(bit x4 1)))+
  ((-15:Int)*((bit x3 2)*(bit x4 1)))+
  ((-13:Int)*((bit x4 1)*(bit x5 2)))+
  ((-13:Int)*((bit x4 1)*(bit x6 2)))+
  ((74:Int)*((bit x4 1)*m))+
  ((-18:Int)*((bit x1 2)*(bit x6 1)))+
  ((-18:Int)*((bit x2 2)*(bit x5 1)))+
  ((-14:Int)*((bit x5 1)*m))+
  ((-14:Int)*((bit x6 1)*m))+
  ((200:Int)*(bit x0 2))+
  ((-20:Int)*((bit x0 2)*(bit x1 1)))+
  ((-20:Int)*((bit x0 2)*(bit x2 1)))+
  ((-12:Int)*((bit x0 2)*(bit x3 2)))+
  ((-12:Int)*((bit x0 2)*(bit x4 2)))+
  ((-32:Int)*((bit x0 2)*(bit x5 2)))+
  ((-32:Int)*((bit x0 2)*(bit x6 2)))+
  ((-40:Int)*((bit x0 2)*(bit x2 2)))+
  ((-81:Int)*((bit x0 2)*(bit x3 1)))+
  ((44:Int)*((bit x1 1)*(bit x3 1)))+
  ((-81:Int)*((bit x0 2)*(bit x4 1)))+
  ((44:Int)*((bit x1 1)*(bit x4 1)))+
  ((-17:Int)*((bit x0 2)*(bit x5 1)))+
  ((108:Int)*((bit x1 1)*(bit x5 1)))+
  ((-17:Int)*((bit x0 2)*(bit x6 1)))+
  ((-40:Int)*((bit x0 2)*(bit x1 2)))+
  ((44:Int)*((bit x2 1)*(bit x3 1)))+
  ((44:Int)*((bit x2 1)*(bit x4 1)))+
  ((108:Int)*((bit x2 1)*(bit x6 1)))+
  ((31:Int)*(ind (decide (m ≠ 0))))
def labels8 (x0 x1 x2 x3 x4 x5 x6 : Nat) := ((bit x0 1)+(bit x1 1)+(bit x2 1)+(bit x3 1)+(bit x4 1)+(bit x5 1)+(bit x6 1))
def stats8 (x0 x1 x2 x3 x4 x5 x6 : Nat) (m : Int) :=
  (join (item (bit x0 1) (((bit x3 1)-(bit x3 2))+((bit x4 1)-(bit x4 2))) (((bit x3 1)*((bit x0 2)-(bit x0 1)))+((bit x4 1)*((bit x0 2)-(bit x0 1)))) m 0 (labels8 x0 x1 x2 x3 x4 x5 x6)) (join (item (bit x1 1) (((bit x5 1)-(bit x5 2))) (((bit x5 1)*((bit x1 2)-(bit x1 1)))) m 0 (labels8 x0 x1 x2 x3 x4 x5 x6)) (join (item (bit x2 1) (((bit x6 1)-(bit x6 2))) (((bit x6 1)*((bit x2 2)-(bit x2 1)))) m 0 (labels8 x0 x1 x2 x3 x4 x5 x6)) (join (item (bit x3 1) (((bit x0 1)-(bit x0 2))) (((bit x0 1)*((bit x3 2)-(bit x3 1)))) m 1 (labels8 x0 x1 x2 x3 x4 x5 x6)) (join (item (bit x4 1) (((bit x0 1)-(bit x0 2))) (((bit x0 1)*((bit x4 2)-(bit x4 1)))) m 1 (labels8 x0 x1 x2 x3 x4 x5 x6)) (join (item (bit x5 1) (((bit x1 1)-(bit x1 2))) (((bit x1 1)*((bit x5 2)-(bit x5 1)))) m 1 (labels8 x0 x1 x2 x3 x4 x5 x6)) (item (bit x6 1) (((bit x2 1)-(bit x2 2))) (((bit x2 1)*((bit x6 2)-(bit x6 1)))) m 1 (labels8 x0 x1 x2 x3 x4 x5 x6))))))))
def check8 (x0 x1 x2 x3 x4 x5 x6 : Nat) (m : Int) := check (stats8 x0 x1 x2 x3 x4 x5 x6 m) 3 m 64 (Q8 x0 x1 x2 x3 x4 x5 x6 m)
theorem table8 : allN 3 (fun x0 => allN 3 (fun x1 => allN 3 (fun x2 => allN 3 (fun x3 => allN 3 (fun x4 => allN 3 (fun x5 => allN 3 (fun x6 => allN 3 (fun m => check8 x0 x1 x2 x3 x4 x5 x6 (m:Int))))))))) = true := by decide +kernel
theorem get8 (x0 x1 x2 x3 x4 x5 x6 : Nat) (m : Int) (h0 : x0 < 3) (h1 : x1 < 3) (h2 : x2 < 3) (h3 : x3 < 3) (h4 : x4 < 3) (h5 : x5 < 3) (h6 : x6 < 3) (hm : m = 0 ∨ m = 1 ∨ m = 2) : check8 x0 x1 x2 x3 x4 x5 x6 m = true := by
  have a := (allN_sound 3 _ (allN_sound 3 _ (allN_sound 3 _ (allN_sound 3 _ (allN_sound 3 _ (allN_sound 3 _ (allN_sound 3 _ table8 _ h0) _ h1) _ h2) _ h3) _ h4) _ h5) _ h6)
  rcases hm with h|h|h <;> rw [h]
  · exact allN_sound 3 _ a 0 (by decide)
  · exact allN_sound 3 _ a 1 (by decide)
  · exact allN_sound 3 _ a 2 (by decide)
end
end EdgeProfiles
#print axioms EdgeProfiles.table8
#print axioms EdgeProfiles.get8

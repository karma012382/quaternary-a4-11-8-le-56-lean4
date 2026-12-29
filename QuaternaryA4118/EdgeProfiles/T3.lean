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

def Q3 (x0 x1 x2 x3 x4 x5 x6 : Nat) (m : Int) :=
  ((92:Int)*(bit x0 1))+
  ((44:Int)*(bit x1 1))+
  ((39:Int)*(bit x3 2))+
  ((39:Int)*(bit x4 2))+
  ((39:Int)*(bit x5 2))+
  ((39:Int)*(bit x6 2))+
  ((-16:Int)*((bit x0 1)*(bit x2 2)))+
  ((-1:Int)*((bit x0 1)*(bit x3 2)))+
  ((-1:Int)*((bit x0 1)*(bit x4 2)))+
  ((-1:Int)*((bit x0 1)*(bit x5 2)))+
  ((-1:Int)*((bit x0 1)*(bit x6 2)))+
  ((-16:Int)*((bit x1 1)*(bit x2 2)))+
  ((-23:Int)*((bit x3 2)*(bit x4 2)))+
  ((-10:Int)*((bit x3 2)*(bit x5 2)))+
  ((-10:Int)*((bit x3 2)*(bit x6 2)))+
  ((-10:Int)*((bit x4 2)*(bit x5 2)))+
  ((-10:Int)*((bit x4 2)*(bit x6 2)))+
  ((-23:Int)*((bit x5 2)*(bit x6 2)))+
  ((46:Int)*((bit x1 1)*m))+
  ((44:Int)*(bit x2 1))+
  ((-16:Int)*((bit x0 1)*(bit x1 2)))+
  ((-16:Int)*((bit x1 2)*(bit x2 1)))+
  ((46:Int)*((bit x2 1)*m))+
  ((60:Int)*(bit x3 1))+
  ((-2:Int)*((bit x1 2)*(bit x2 2)))+
  ((-32:Int)*((bit x3 1)*(bit x4 2)))+
  ((60:Int)*(bit x4 1))+
  ((-32:Int)*((bit x3 2)*(bit x4 1)))+
  ((60:Int)*(bit x5 1))+
  ((-32:Int)*((bit x5 1)*(bit x6 2)))+
  ((60:Int)*(bit x6 1))+
  ((-32:Int)*((bit x5 2)*(bit x6 1)))+
  ((71:Int)*(bit x0 2))+
  ((-32:Int)*((bit x0 2)*(bit x1 1)))+
  ((-32:Int)*((bit x0 2)*(bit x2 1)))+
  ((-8:Int)*((bit x0 2)*(bit x3 2)))+
  ((-8:Int)*((bit x0 2)*(bit x4 2)))+
  ((-8:Int)*((bit x0 2)*(bit x5 2)))+
  ((-8:Int)*((bit x0 2)*(bit x6 2)))+
  ((10:Int)*(ind (decide (m ≠ 0))))
def labels3 (x0 x1 x2 x3 x4 x5 x6 : Nat) := ((bit x0 1)+(bit x1 1)+(bit x2 1)+(bit x3 1)+(bit x4 1)+(bit x5 1)+(bit x6 1))
def stats3 (x0 x1 x2 x3 x4 x5 x6 : Nat) (m : Int) :=
  (join (item (bit x0 1) (((bit x1 1)-(bit x1 2))+((bit x2 1)-(bit x2 2))) (((bit x1 1)*((bit x0 2)-(bit x0 1)))+((bit x2 1)*((bit x0 2)-(bit x0 1)))) m 1 (labels3 x0 x1 x2 x3 x4 x5 x6)) (join (item (bit x1 1) (((bit x0 1)-(bit x0 2))) (((bit x0 1)*((bit x1 2)-(bit x1 1)))) m 1 (labels3 x0 x1 x2 x3 x4 x5 x6)) (join (item (bit x2 1) (((bit x0 1)-(bit x0 2))) (((bit x0 1)*((bit x2 2)-(bit x2 1)))) m 1 (labels3 x0 x1 x2 x3 x4 x5 x6)) (join (item (bit x3 1) (((bit x4 1)-(bit x4 2))) (((bit x4 1)*((bit x3 2)-(bit x3 1)))) m 1 (labels3 x0 x1 x2 x3 x4 x5 x6)) (join (item (bit x4 1) (((bit x3 1)-(bit x3 2))) (((bit x3 1)*((bit x4 2)-(bit x4 1)))) m 1 (labels3 x0 x1 x2 x3 x4 x5 x6)) (join (item (bit x5 1) (((bit x6 1)-(bit x6 2))) (((bit x6 1)*((bit x5 2)-(bit x5 1)))) m 1 (labels3 x0 x1 x2 x3 x4 x5 x6)) (item (bit x6 1) (((bit x5 1)-(bit x5 2))) (((bit x5 1)*((bit x6 2)-(bit x6 1)))) m 1 (labels3 x0 x1 x2 x3 x4 x5 x6))))))))
def check3 (x0 x1 x2 x3 x4 x5 x6 : Nat) (m : Int) := check (stats3 x0 x1 x2 x3 x4 x5 x6 m) 2 m 32 (Q3 x0 x1 x2 x3 x4 x5 x6 m)
theorem table3 : allN 3 (fun x0 => allN 3 (fun x1 => allN 3 (fun x2 => allN 3 (fun x3 => allN 3 (fun x4 => allN 3 (fun x5 => allN 3 (fun x6 => allN 3 (fun m => check3 x0 x1 x2 x3 x4 x5 x6 (m:Int))))))))) = true := by decide +kernel
theorem get3 (x0 x1 x2 x3 x4 x5 x6 : Nat) (m : Int) (h0 : x0 < 3) (h1 : x1 < 3) (h2 : x2 < 3) (h3 : x3 < 3) (h4 : x4 < 3) (h5 : x5 < 3) (h6 : x6 < 3) (hm : m = 0 ∨ m = 1 ∨ m = 2) : check3 x0 x1 x2 x3 x4 x5 x6 m = true := by
  have a := (allN_sound 3 _ (allN_sound 3 _ (allN_sound 3 _ (allN_sound 3 _ (allN_sound 3 _ (allN_sound 3 _ (allN_sound 3 _ table3 _ h0) _ h1) _ h2) _ h3) _ h4) _ h5) _ h6)
  rcases hm with h|h|h <;> rw [h]
  · exact allN_sound 3 _ a 0 (by decide)
  · exact allN_sound 3 _ a 1 (by decide)
  · exact allN_sound 3 _ a 2 (by decide)
end
end EdgeProfiles
#print axioms EdgeProfiles.table3
#print axioms EdgeProfiles.get3

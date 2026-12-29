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

def Q6 (x0 x1 x2 x3 x4 x5 x6 : Nat) (m : Int) :=
  ((207:Int)*(bit x0 1))+
  ((256:Int)*(bit x1 1))+
  ((43:Int)*(bit x2 1))+
  ((27:Int)*(bit x3 2))+
  ((27:Int)*(bit x4 2))+
  ((61:Int)*(bit x5 2))+
  ((43:Int)*(bit x6 2))+
  ((-63:Int)*((bit x0 1)*(bit x1 1)))+
  ((21:Int)*((bit x0 1)*(bit x2 1)))+
  ((-28:Int)*((bit x0 1)*(bit x3 2)))+
  ((-28:Int)*((bit x0 1)*(bit x4 2)))+
  ((3:Int)*((bit x1 1)*(bit x2 1)))+
  ((-62:Int)*((bit x1 1)*(bit x5 2)))+
  ((-44:Int)*((bit x1 1)*(bit x6 2)))+
  ((-1:Int)*((bit x2 1)*(bit x3 2)))+
  ((-1:Int)*((bit x2 1)*(bit x4 2)))+
  ((-13:Int)*((bit x2 1)*(bit x5 2)))+
  ((-13:Int)*((bit x2 1)*(bit x6 2)))+
  ((-16:Int)*((bit x3 2)*(bit x4 2)))+
  ((-5:Int)*((bit x3 2)*(bit x5 2)))+
  ((-5:Int)*((bit x3 2)*(bit x6 2)))+
  ((-5:Int)*((bit x4 2)*(bit x5 2)))+
  ((-5:Int)*((bit x4 2)*(bit x6 2)))+
  ((-24:Int)*((bit x5 2)*(bit x6 2)))+
  ((-143:Int)*((bit x1 1)*m))+
  ((151:Int)*(bit x1 2))+
  ((-20:Int)*((bit x1 2)*(bit x2 1)))+
  ((-12:Int)*((bit x1 2)*(bit x3 2)))+
  ((-12:Int)*((bit x1 2)*(bit x4 2)))+
  ((-34:Int)*((bit x1 2)*(bit x5 2)))+
  ((-16:Int)*((bit x1 2)*(bit x6 2)))+
  ((-6:Int)*((bit x2 1)*m))+
  ((34:Int)*(bit x3 1))+
  ((21:Int)*((bit x0 1)*(bit x3 1)))+
  ((-15:Int)*((bit x1 2)*(bit x3 1)))+
  ((-9:Int)*((bit x3 1)*(bit x4 2)))+
  ((-12:Int)*((bit x3 1)*(bit x5 2)))+
  ((-12:Int)*((bit x3 1)*(bit x6 2)))+
  ((33:Int)*((bit x3 1)*m))+
  ((34:Int)*(bit x4 1))+
  ((21:Int)*((bit x0 1)*(bit x4 1)))+
  ((-15:Int)*((bit x1 2)*(bit x4 1)))+
  ((-9:Int)*((bit x3 2)*(bit x4 1)))+
  ((-12:Int)*((bit x4 1)*(bit x5 2)))+
  ((-12:Int)*((bit x4 1)*(bit x6 2)))+
  ((33:Int)*((bit x4 1)*m))+
  ((64:Int)*(bit x5 1))+
  ((-109:Int)*((bit x1 2)*(bit x5 1)))+
  ((-9:Int)*((bit x3 2)*(bit x5 1)))+
  ((-9:Int)*((bit x4 2)*(bit x5 1)))+
  ((-24:Int)*((bit x5 1)*(bit x6 2)))+
  ((46:Int)*(bit x6 1))+
  ((-27:Int)*((bit x1 2)*(bit x6 1)))+
  ((-9:Int)*((bit x3 2)*(bit x6 1)))+
  ((-9:Int)*((bit x4 2)*(bit x6 1)))+
  ((-24:Int)*((bit x5 2)*(bit x6 1)))+
  ((-57:Int)*((bit x5 1)*m))+
  ((-57:Int)*((bit x6 1)*m))+
  ((151:Int)*(bit x1 3))+
  ((-20:Int)*((bit x1 3)*(bit x2 1)))+
  ((-12:Int)*((bit x1 3)*(bit x3 2)))+
  ((-12:Int)*((bit x1 3)*(bit x4 2)))+
  ((-34:Int)*((bit x1 3)*(bit x5 2)))+
  ((-16:Int)*((bit x1 3)*(bit x6 2)))+
  ((-15:Int)*((bit x1 3)*(bit x3 1)))+
  ((-15:Int)*((bit x1 3)*(bit x4 1)))+
  ((-45:Int)*((bit x1 3)*(bit x5 1)))+
  ((-91:Int)*((bit x1 3)*(bit x6 1)))+
  ((144:Int)*(bit x0 2))+
  ((-4:Int)*((bit x0 2)*(bit x3 2)))+
  ((-4:Int)*((bit x0 2)*(bit x4 2)))+
  ((-1:Int)*((bit x0 2)*(bit x5 2)))+
  ((-1:Int)*((bit x0 2)*(bit x6 2)))+
  ((-68:Int)*((bit x0 2)*(bit x3 1)))+
  ((-68:Int)*((bit x0 2)*(bit x4 1)))+
  ((-4:Int)*((bit x0 2)*(bit x5 1)))+
  ((34:Int)*((bit x1 1)*(bit x5 1)))+
  ((-4:Int)*((bit x0 2)*(bit x6 1)))+
  ((51:Int)*((bit x1 1)*(bit x6 1)))+
  ((-10:Int)*((bit x0 2)*(bit x1 2)))+
  ((52:Int)*((bit x2 1)*(bit x3 1)))+
  ((52:Int)*((bit x2 1)*(bit x4 1)))+
  ((52:Int)*((bit x2 1)*(bit x5 1)))+
  ((52:Int)*((bit x2 1)*(bit x6 1)))+
  ((-5:Int)*((bit x3 1)*(bit x4 1)))+
  ((-10:Int)*((bit x0 2)*(bit x1 3)))+
  ((125:Int)*(ind (decide (m ≠ 0))))
def labels6 (x0 x1 x2 x3 x4 x5 x6 : Nat) := ((bit x0 1)+(bit x1 1)+(bit x2 1)+(bit x3 1)+(bit x4 1)+(bit x5 1)+(bit x6 1))
def stats6 (x0 x1 x2 x3 x4 x5 x6 : Nat) (m : Int) :=
  (join (item (bit x0 1) (((bit x3 1)-(bit x3 2))+((bit x4 1)-(bit x4 2))) (((bit x3 1)*((bit x0 2)-(bit x0 1)))+((bit x4 1)*((bit x0 2)-(bit x0 1)))) m 0 (labels6 x0 x1 x2 x3 x4 x5 x6)) (join (item (bit x1 1) (((bit x5 1)-(bit x5 2))+((bit x6 1)-(bit x6 2))) (((bit x5 1)*((bit x1 2)-(bit x1 1)))+((bit x6 1)*((bit x1 3)-(bit x1 1)))) m 0 (labels6 x0 x1 x2 x3 x4 x5 x6)) (join (item (bit x2 1) (0:Int) (0:Int) m 0 (labels6 x0 x1 x2 x3 x4 x5 x6)) (join (item (bit x3 1) (((bit x0 1)-(bit x0 2))) (((bit x0 1)*((bit x3 2)-(bit x3 1)))) m 1 (labels6 x0 x1 x2 x3 x4 x5 x6)) (join (item (bit x4 1) (((bit x0 1)-(bit x0 2))) (((bit x0 1)*((bit x4 2)-(bit x4 1)))) m 1 (labels6 x0 x1 x2 x3 x4 x5 x6)) (join (item (bit x5 1) (((bit x1 1)-(bit x1 2))) (((bit x1 1)*((bit x5 2)-(bit x5 1)))) m 1 (labels6 x0 x1 x2 x3 x4 x5 x6)) (item (bit x6 1) (((bit x1 1)-(bit x1 3))) (((bit x1 1)*((bit x6 2)-(bit x6 1)))) m 1 (labels6 x0 x1 x2 x3 x4 x5 x6))))))))
def check6 (x0 x1 x2 x3 x4 x5 x6 : Nat) (m : Int) := check (stats6 x0 x1 x2 x3 x4 x5 x6 m) 3 m 64 (Q6 x0 x1 x2 x3 x4 x5 x6 m)
theorem table6 : allN 3 (fun x0 => allN 4 (fun x1 => allN 2 (fun x2 => allN 3 (fun x3 => allN 3 (fun x4 => allN 3 (fun x5 => allN 3 (fun x6 => allN 3 (fun m => check6 x0 x1 x2 x3 x4 x5 x6 (m:Int))))))))) = true := by decide +kernel
theorem get6 (x0 x1 x2 x3 x4 x5 x6 : Nat) (m : Int) (h0 : x0 < 3) (h1 : x1 < 4) (h2 : x2 < 2) (h3 : x3 < 3) (h4 : x4 < 3) (h5 : x5 < 3) (h6 : x6 < 3) (hm : m = 0 ∨ m = 1 ∨ m = 2) : check6 x0 x1 x2 x3 x4 x5 x6 m = true := by
  have a := (allN_sound 3 _ (allN_sound 3 _ (allN_sound 3 _ (allN_sound 3 _ (allN_sound 2 _ (allN_sound 4 _ (allN_sound 3 _ table6 _ h0) _ h1) _ h2) _ h3) _ h4) _ h5) _ h6)
  rcases hm with h|h|h <;> rw [h]
  · exact allN_sound 3 _ a 0 (by decide)
  · exact allN_sound 3 _ a 1 (by decide)
  · exact allN_sound 3 _ a 2 (by decide)
end
end EdgeProfiles
#print axioms EdgeProfiles.table6
#print axioms EdgeProfiles.get6

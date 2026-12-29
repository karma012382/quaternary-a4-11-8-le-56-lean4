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

def Q5 (x0 x1 x2 x3 x4 x5 x6 : Nat) (m : Int) :=
  ((111:Int)*(bit x0 1))+
  ((111:Int)*(bit x1 1))+
  ((-65:Int)*(bit x2 1))+
  ((38:Int)*(bit x3 2))+
  ((38:Int)*(bit x4 2))+
  ((38:Int)*(bit x5 2))+
  ((38:Int)*(bit x6 2))+
  ((-1:Int)*((bit x0 1)*(bit x1 1)))+
  ((101:Int)*((bit x0 1)*(bit x2 1)))+
  ((-23:Int)*((bit x0 1)*(bit x3 2)))+
  ((-23:Int)*((bit x0 1)*(bit x4 2)))+
  ((-3:Int)*((bit x0 1)*(bit x5 2)))+
  ((-3:Int)*((bit x0 1)*(bit x6 2)))+
  ((101:Int)*((bit x1 1)*(bit x2 1)))+
  ((-3:Int)*((bit x1 1)*(bit x3 2)))+
  ((-3:Int)*((bit x1 1)*(bit x4 2)))+
  ((-23:Int)*((bit x1 1)*(bit x5 2)))+
  ((-23:Int)*((bit x1 1)*(bit x6 2)))+
  ((-14:Int)*((bit x2 1)*(bit x3 2)))+
  ((-14:Int)*((bit x2 1)*(bit x4 2)))+
  ((-14:Int)*((bit x2 1)*(bit x5 2)))+
  ((-14:Int)*((bit x2 1)*(bit x6 2)))+
  ((-24:Int)*((bit x3 2)*(bit x4 2)))+
  ((-14:Int)*((bit x3 2)*(bit x5 2)))+
  ((-14:Int)*((bit x3 2)*(bit x6 2)))+
  ((-14:Int)*((bit x4 2)*(bit x5 2)))+
  ((-14:Int)*((bit x4 2)*(bit x6 2)))+
  ((-24:Int)*((bit x5 2)*(bit x6 2)))+
  ((-22:Int)*((bit x0 1)*m))+
  ((-22:Int)*((bit x1 1)*m))+
  ((95:Int)*(bit x1 2))+
  ((-10:Int)*((bit x0 1)*(bit x1 2)))+
  ((-10:Int)*((bit x1 2)*(bit x2 1)))+
  ((-13:Int)*((bit x1 2)*(bit x3 2)))+
  ((-13:Int)*((bit x1 2)*(bit x4 2)))+
  ((-13:Int)*((bit x1 2)*(bit x5 2)))+
  ((-13:Int)*((bit x1 2)*(bit x6 2)))+
  ((24:Int)*((bit x2 1)*m))+
  ((25:Int)*(bit x3 1))+
  ((32:Int)*((bit x0 1)*(bit x3 1)))+
  ((-10:Int)*((bit x1 2)*(bit x3 1)))+
  ((-13:Int)*((bit x3 1)*(bit x4 2)))+
  ((-13:Int)*((bit x3 1)*(bit x5 2)))+
  ((-13:Int)*((bit x3 1)*(bit x6 2)))+
  ((33:Int)*((bit x3 1)*m))+
  ((25:Int)*(bit x4 1))+
  ((32:Int)*((bit x0 1)*(bit x4 1)))+
  ((-10:Int)*((bit x1 2)*(bit x4 1)))+
  ((-13:Int)*((bit x3 2)*(bit x4 1)))+
  ((-13:Int)*((bit x4 1)*(bit x5 2)))+
  ((-13:Int)*((bit x4 1)*(bit x6 2)))+
  ((33:Int)*((bit x4 1)*m))+
  ((25:Int)*(bit x5 1))+
  ((-42:Int)*((bit x1 2)*(bit x5 1)))+
  ((-13:Int)*((bit x3 2)*(bit x5 1)))+
  ((-13:Int)*((bit x4 2)*(bit x5 1)))+
  ((-13:Int)*((bit x5 1)*(bit x6 2)))+
  ((25:Int)*(bit x6 1))+
  ((-42:Int)*((bit x1 2)*(bit x6 1)))+
  ((-13:Int)*((bit x3 2)*(bit x6 1)))+
  ((-13:Int)*((bit x4 2)*(bit x6 1)))+
  ((-13:Int)*((bit x5 2)*(bit x6 1)))+
  ((33:Int)*((bit x5 1)*m))+
  ((33:Int)*((bit x6 1)*m))+
  ((95:Int)*(bit x0 2))+
  ((-10:Int)*((bit x0 2)*(bit x1 1)))+
  ((-10:Int)*((bit x0 2)*(bit x2 1)))+
  ((-13:Int)*((bit x0 2)*(bit x3 2)))+
  ((-13:Int)*((bit x0 2)*(bit x4 2)))+
  ((-13:Int)*((bit x0 2)*(bit x5 2)))+
  ((-13:Int)*((bit x0 2)*(bit x6 2)))+
  ((-42:Int)*((bit x0 2)*(bit x3 1)))+
  ((-42:Int)*((bit x0 2)*(bit x4 1)))+
  ((-10:Int)*((bit x0 2)*(bit x5 1)))+
  ((32:Int)*((bit x1 1)*(bit x5 1)))+
  ((-10:Int)*((bit x0 2)*(bit x6 1)))+
  ((32:Int)*((bit x1 1)*(bit x6 1)))+
  ((-14:Int)*((bit x0 2)*(bit x1 2)))+
  ((123:Int)*((bit x2 1)*(bit x3 1)))+
  ((123:Int)*((bit x2 1)*(bit x4 1)))+
  ((123:Int)*((bit x2 1)*(bit x5 1)))+
  ((123:Int)*((bit x2 1)*(bit x6 1)))
def labels5 (x0 x1 x2 x3 x4 x5 x6 : Nat) := ((bit x0 1)+(bit x1 1)+(bit x2 1)+(bit x3 1)+(bit x4 1)+(bit x5 1)+(bit x6 1))
def stats5 (x0 x1 x2 x3 x4 x5 x6 : Nat) (m : Int) :=
  (join (item (bit x0 1) (((bit x3 1)-(bit x3 2))+((bit x4 1)-(bit x4 2))) (((bit x3 1)*((bit x0 2)-(bit x0 1)))+((bit x4 1)*((bit x0 2)-(bit x0 1)))) m 0 (labels5 x0 x1 x2 x3 x4 x5 x6)) (join (item (bit x1 1) (((bit x5 1)-(bit x5 2))+((bit x6 1)-(bit x6 2))) (((bit x5 1)*((bit x1 2)-(bit x1 1)))+((bit x6 1)*((bit x1 2)-(bit x1 1)))) m 0 (labels5 x0 x1 x2 x3 x4 x5 x6)) (join (item (bit x2 1) (0:Int) (0:Int) m 0 (labels5 x0 x1 x2 x3 x4 x5 x6)) (join (item (bit x3 1) (((bit x0 1)-(bit x0 2))) (((bit x0 1)*((bit x3 2)-(bit x3 1)))) m 1 (labels5 x0 x1 x2 x3 x4 x5 x6)) (join (item (bit x4 1) (((bit x0 1)-(bit x0 2))) (((bit x0 1)*((bit x4 2)-(bit x4 1)))) m 1 (labels5 x0 x1 x2 x3 x4 x5 x6)) (join (item (bit x5 1) (((bit x1 1)-(bit x1 2))) (((bit x1 1)*((bit x5 2)-(bit x5 1)))) m 1 (labels5 x0 x1 x2 x3 x4 x5 x6)) (item (bit x6 1) (((bit x1 1)-(bit x1 2))) (((bit x1 1)*((bit x6 2)-(bit x6 1)))) m 1 (labels5 x0 x1 x2 x3 x4 x5 x6))))))))
def check5 (x0 x1 x2 x3 x4 x5 x6 : Nat) (m : Int) := check (stats5 x0 x1 x2 x3 x4 x5 x6 m) 3 m 32 (Q5 x0 x1 x2 x3 x4 x5 x6 m)
theorem table5 : allN 3 (fun x0 => allN 3 (fun x1 => allN 2 (fun x2 => allN 3 (fun x3 => allN 3 (fun x4 => allN 3 (fun x5 => allN 3 (fun x6 => allN 3 (fun m => check5 x0 x1 x2 x3 x4 x5 x6 (m:Int))))))))) = true := by decide +kernel
theorem get5 (x0 x1 x2 x3 x4 x5 x6 : Nat) (m : Int) (h0 : x0 < 3) (h1 : x1 < 3) (h2 : x2 < 2) (h3 : x3 < 3) (h4 : x4 < 3) (h5 : x5 < 3) (h6 : x6 < 3) (hm : m = 0 ∨ m = 1 ∨ m = 2) : check5 x0 x1 x2 x3 x4 x5 x6 m = true := by
  have a := (allN_sound 3 _ (allN_sound 3 _ (allN_sound 3 _ (allN_sound 3 _ (allN_sound 2 _ (allN_sound 3 _ (allN_sound 3 _ table5 _ h0) _ h1) _ h2) _ h3) _ h4) _ h5) _ h6)
  rcases hm with h|h|h <;> rw [h]
  · exact allN_sound 3 _ a 0 (by decide)
  · exact allN_sound 3 _ a 1 (by decide)
  · exact allN_sound 3 _ a 2 (by decide)
end
end EdgeProfiles
#print axioms EdgeProfiles.table5
#print axioms EdgeProfiles.get5

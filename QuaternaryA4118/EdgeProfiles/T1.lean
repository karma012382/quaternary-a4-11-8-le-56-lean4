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

def Q1 (x0 x1 x2 x3 x4 x5 : Nat) (m : Int) :=
  ((2:Int)*(bit x0 1))+
  ((2:Int)*((bit x0 1)*m))+
  ((1:Int)*(bit x0 2))+
  ((4:Int)*(bit x1 1))+
  ((-1:Int)*((bit x1 1)*m))+
  ((3:Int)*(bit x1 2))+
  ((3:Int)*(bit x1 3))+
  ((2:Int)*(bit x2 1))+
  ((2:Int)*((bit x2 1)*m))+
  ((1:Int)*(bit x2 2))+
  ((1:Int)*(bit x3 1))+
  ((2:Int)*((bit x3 1)*m))+
  ((1:Int)*(bit x4 1))+
  ((2:Int)*((bit x4 1)*m))+
  ((1:Int)*(bit x5 1))+
  ((2:Int)*((bit x5 1)*m))+
  ((-1:Int)*((bit x0 1)*(bit x1 1)))+
  ((-2:Int)*((bit x0 1)*(bit x1 2)))+
  ((-1:Int)*((bit x0 1)*(bit x1 3)))+
  ((-2:Int)*((bit x0 2)*(bit x1 1)))+
  ((-2:Int)*((bit x0 1)*(bit x2 1)))+
  ((-2:Int)*((bit x0 1)*(bit x2 2)))+
  ((-2:Int)*((bit x0 2)*(bit x2 1)))+
  ((1:Int)*((bit x0 1)*(bit x3 1)))+
  ((1:Int)*((bit x0 1)*(bit x4 1)))+
  ((1:Int)*((bit x0 1)*(bit x5 1)))+
  ((-1:Int)*((bit x1 1)*(bit x2 1)))+
  ((-2:Int)*((bit x1 1)*(bit x2 2)))+
  ((-1:Int)*((bit x1 2)*(bit x2 1)))+
  ((-2:Int)*((bit x1 3)*(bit x2 1)))+
  ((1:Int)*((bit x1 1)*(bit x3 1)))+
  ((-1:Int)*((bit x1 2)*(bit x3 1)))+
  ((-1:Int)*((bit x1 3)*(bit x3 1)))+
  ((1:Int)*((bit x1 1)*(bit x4 1)))+
  ((-1:Int)*((bit x1 2)*(bit x4 1)))+
  ((-1:Int)*((bit x1 3)*(bit x4 1)))+
  ((1:Int)*((bit x1 1)*(bit x5 1)))+
  ((-1:Int)*((bit x1 2)*(bit x5 1)))+
  ((-1:Int)*((bit x1 3)*(bit x5 1)))+
  ((1:Int)*((bit x2 1)*(bit x3 1)))+
  ((1:Int)*((bit x2 1)*(bit x4 1)))+
  ((1:Int)*((bit x2 1)*(bit x5 1)))+
  ((2:Int)*((bit x3 1)*(bit x4 1)))+
  ((2:Int)*((bit x3 1)*(bit x5 1)))+
  ((2:Int)*((bit x4 1)*(bit x5 1)))
def labels1 (x0 x1 x2 x3 x4 x5 : Nat) := ((bit x0 1)+(bit x1 1)+(bit x2 1)+(bit x3 1)+(bit x4 1)+(bit x5 1))
def stats1 (x0 x1 x2 x3 x4 x5 : Nat) (m : Int) :=
  (join (item (bit x0 1) (((bit x1 1)-(bit x1 2))) (((bit x1 1)*((bit x0 2)-(bit x0 1)))) m 1 (labels1 x0 x1 x2 x3 x4 x5)) (join (item (bit x1 1) (((bit x0 1)-(bit x0 2))+((bit x2 1)-(bit x2 2))) (((bit x0 1)*((bit x1 2)-(bit x1 1)))+((bit x2 1)*((bit x1 3)-(bit x1 1)))) m 1 (labels1 x0 x1 x2 x3 x4 x5)) (join (item (bit x2 1) (((bit x1 1)-(bit x1 3))) (((bit x1 1)*((bit x2 2)-(bit x2 1)))) m 1 (labels1 x0 x1 x2 x3 x4 x5)) (join (item (bit x3 1) (0:Int) (0:Int) m 0 (labels1 x0 x1 x2 x3 x4 x5)) (join (item (bit x4 1) (0:Int) (0:Int) m 0 (labels1 x0 x1 x2 x3 x4 x5)) (item (bit x5 1) (0:Int) (0:Int) m 0 (labels1 x0 x1 x2 x3 x4 x5)))))))
def checkOne (x0 x1 x2 x3 x4 x5 : Nat) (m : Int) := check (stats1 x0 x1 x2 x3 x4 x5 m) 2 m 1 (Q1 x0 x1 x2 x3 x4 x5 m)
theorem table1 : allN 3 (fun x0 => allN 4 (fun x1 => allN 3 (fun x2 => allN 2 (fun x3 => allN 2 (fun x4 => allN 2 (fun x5 => allN 3 (fun m => checkOne x0 x1 x2 x3 x4 x5 (m:Int)))))))) = true := by decide +kernel
theorem get1 (x0 x1 x2 x3 x4 x5 : Nat) (m : Int) (h0 : x0 < 3) (h1 : x1 < 4) (h2 : x2 < 3) (h3 : x3 < 2) (h4 : x4 < 2) (h5 : x5 < 2) (hm : m = 0 ∨ m = 1 ∨ m = 2) : checkOne x0 x1 x2 x3 x4 x5 m = true := by
  have a := (allN_sound 2 _ (allN_sound 2 _ (allN_sound 2 _ (allN_sound 3 _ (allN_sound 4 _ (allN_sound 3 _ table1 _ h0) _ h1) _ h2) _ h3) _ h4) _ h5)
  rcases hm with h|h|h <;> rw [h]
  · exact allN_sound 3 _ a 0 (by decide)
  · exact allN_sound 3 _ a 1 (by decide)
  · exact allN_sound 3 _ a 2 (by decide)
end
end EdgeProfiles
#print axioms EdgeProfiles.table1
#print axioms EdgeProfiles.get1

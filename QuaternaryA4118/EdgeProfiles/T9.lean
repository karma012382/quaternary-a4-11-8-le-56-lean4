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

def Q9 (x0 x1 x2 x3 x4 x5 x6 : Nat) (m : Int) :=
  ((250:Int)*(bit x0 1))+
  ((149:Int)*(bit x1 1))+
  ((149:Int)*(bit x2 1))+
  ((36:Int)*(bit x3 2))+
  ((36:Int)*(bit x4 2))+
  ((42:Int)*(bit x5 2))+
  ((42:Int)*(bit x6 2))+
  ((-31:Int)*((bit x0 1)*(bit x3 2)))+
  ((-31:Int)*((bit x0 1)*(bit x4 2)))+
  ((-21:Int)*((bit x0 1)*(bit x5 2)))+
  ((-21:Int)*((bit x0 1)*(bit x6 2)))+
  ((38:Int)*((bit x1 1)*(bit x2 1)))+
  ((-16:Int)*((bit x1 1)*(bit x3 2)))+
  ((-16:Int)*((bit x1 1)*(bit x4 2)))+
  ((-43:Int)*((bit x1 1)*(bit x5 2)))+
  ((-16:Int)*((bit x2 1)*(bit x3 2)))+
  ((-16:Int)*((bit x2 1)*(bit x4 2)))+
  ((-43:Int)*((bit x2 1)*(bit x6 2)))+
  ((-26:Int)*((bit x3 2)*(bit x4 2)))+
  ((-1:Int)*((bit x3 2)*(bit x5 2)))+
  ((-1:Int)*((bit x3 2)*(bit x6 2)))+
  ((-1:Int)*((bit x4 2)*(bit x5 2)))+
  ((-1:Int)*((bit x4 2)*(bit x6 2)))+
  ((106:Int)*(bit x2 2))+
  ((68:Int)*(bit x6 1))+
  ((-23:Int)*((bit x0 1)*(bit x2 2)))+
  ((-19:Int)*((bit x1 1)*(bit x2 2)))+
  ((-2:Int)*((bit x2 2)*(bit x3 2)))+
  ((-2:Int)*((bit x2 2)*(bit x4 2)))+
  ((-85:Int)*((bit x2 2)*(bit x6 1)))+
  ((-5:Int)*((bit x3 2)*(bit x6 1)))+
  ((-5:Int)*((bit x4 2)*(bit x6 1)))+
  ((-22:Int)*((bit x5 2)*(bit x6 1)))+
  ((-22:Int)*((bit x2 2)*(bit x6 2)))+
  ((-76:Int)*((bit x0 1)*m))+
  ((106:Int)*(bit x1 2))+
  ((68:Int)*(bit x5 1))+
  ((-23:Int)*((bit x0 1)*(bit x1 2)))+
  ((-19:Int)*((bit x1 2)*(bit x2 1)))+
  ((-2:Int)*((bit x1 2)*(bit x3 2)))+
  ((-2:Int)*((bit x1 2)*(bit x4 2)))+
  ((-85:Int)*((bit x1 2)*(bit x5 1)))+
  ((-5:Int)*((bit x3 2)*(bit x5 1)))+
  ((-5:Int)*((bit x4 2)*(bit x5 1)))+
  ((-22:Int)*((bit x5 1)*(bit x6 2)))+
  ((-22:Int)*((bit x1 2)*(bit x5 2)))+
  ((58:Int)*(bit x3 1))+
  ((73:Int)*((bit x0 1)*(bit x3 1)))+
  ((-16:Int)*((bit x1 2)*(bit x2 2)))+
  ((-22:Int)*((bit x1 2)*(bit x3 1)))+
  ((-22:Int)*((bit x2 2)*(bit x3 1)))+
  ((-32:Int)*((bit x3 1)*(bit x4 2)))+
  ((-22:Int)*((bit x3 1)*(bit x5 2)))+
  ((-22:Int)*((bit x3 1)*(bit x6 2)))+
  ((-23:Int)*((bit x3 1)*m))+
  ((58:Int)*(bit x4 1))+
  ((73:Int)*((bit x0 1)*(bit x4 1)))+
  ((-22:Int)*((bit x1 2)*(bit x4 1)))+
  ((-22:Int)*((bit x2 2)*(bit x4 1)))+
  ((-32:Int)*((bit x3 2)*(bit x4 1)))+
  ((-22:Int)*((bit x4 1)*(bit x5 2)))+
  ((-22:Int)*((bit x4 1)*(bit x6 2)))+
  ((-23:Int)*((bit x4 1)*m))+
  ((-21:Int)*((bit x1 2)*(bit x6 1)))+
  ((-21:Int)*((bit x2 2)*(bit x5 1)))+
  ((-38:Int)*((bit x5 1)*(bit x6 1)))+
  ((22:Int)*((bit x5 1)*m))+
  ((22:Int)*((bit x6 1)*m))+
  ((107:Int)*(bit x0 2))+
  ((-2:Int)*((bit x0 2)*(bit x1 1)))+
  ((-2:Int)*((bit x0 2)*(bit x2 1)))+
  ((-3:Int)*((bit x0 2)*(bit x3 2)))+
  ((-3:Int)*((bit x0 2)*(bit x4 2)))+
  ((-2:Int)*((bit x0 2)*(bit x2 2)))+
  ((-87:Int)*((bit x0 2)*(bit x3 1)))+
  ((-23:Int)*((bit x0 2)*(bit x4 1)))+
  ((-20:Int)*((bit x0 2)*(bit x5 1)))+
  ((45:Int)*((bit x1 1)*(bit x5 1)))+
  ((-20:Int)*((bit x0 2)*(bit x6 1)))+
  ((-2:Int)*((bit x0 2)*(bit x1 2)))+
  ((45:Int)*((bit x2 1)*(bit x6 1)))+
  ((11:Int)*((bit x3 1)*(bit x4 1)))+
  ((107:Int)*(bit x0 3))+
  ((-2:Int)*((bit x0 3)*(bit x1 1)))+
  ((-2:Int)*((bit x0 3)*(bit x2 1)))+
  ((-3:Int)*((bit x0 3)*(bit x3 2)))+
  ((-3:Int)*((bit x0 3)*(bit x4 2)))+
  ((-2:Int)*((bit x0 3)*(bit x2 2)))+
  ((-23:Int)*((bit x0 3)*(bit x3 1)))+
  ((-87:Int)*((bit x0 3)*(bit x4 1)))+
  ((-20:Int)*((bit x0 3)*(bit x5 1)))+
  ((-20:Int)*((bit x0 3)*(bit x6 1)))+
  ((-2:Int)*((bit x0 3)*(bit x1 2)))+
  ((69:Int)*(ind (decide (m ≠ 0))))
def labels9 (x0 x1 x2 x3 x4 x5 x6 : Nat) := ((bit x0 1)+(bit x1 1)+(bit x2 1)+(bit x3 1)+(bit x4 1)+(bit x5 1)+(bit x6 1))
def stats9 (x0 x1 x2 x3 x4 x5 x6 : Nat) (m : Int) :=
  (join (item (bit x0 1) (((bit x3 1)-(bit x3 2))+((bit x4 1)-(bit x4 2))) (((bit x3 1)*((bit x0 2)-(bit x0 1)))+((bit x4 1)*((bit x0 3)-(bit x0 1)))) m 0 (labels9 x0 x1 x2 x3 x4 x5 x6)) (join (item (bit x1 1) (((bit x5 1)-(bit x5 2))) (((bit x5 1)*((bit x1 2)-(bit x1 1)))) m 0 (labels9 x0 x1 x2 x3 x4 x5 x6)) (join (item (bit x2 1) (((bit x6 1)-(bit x6 2))) (((bit x6 1)*((bit x2 2)-(bit x2 1)))) m 0 (labels9 x0 x1 x2 x3 x4 x5 x6)) (join (item (bit x3 1) (((bit x0 1)-(bit x0 2))) (((bit x0 1)*((bit x3 2)-(bit x3 1)))) m 1 (labels9 x0 x1 x2 x3 x4 x5 x6)) (join (item (bit x4 1) (((bit x0 1)-(bit x0 3))) (((bit x0 1)*((bit x4 2)-(bit x4 1)))) m 1 (labels9 x0 x1 x2 x3 x4 x5 x6)) (join (item (bit x5 1) (((bit x1 1)-(bit x1 2))) (((bit x1 1)*((bit x5 2)-(bit x5 1)))) m 1 (labels9 x0 x1 x2 x3 x4 x5 x6)) (item (bit x6 1) (((bit x2 1)-(bit x2 2))) (((bit x2 1)*((bit x6 2)-(bit x6 1)))) m 1 (labels9 x0 x1 x2 x3 x4 x5 x6))))))))
def check9 (x0 x1 x2 x3 x4 x5 x6 : Nat) (m : Int) := check (stats9 x0 x1 x2 x3 x4 x5 x6 m) 3 m 64 (Q9 x0 x1 x2 x3 x4 x5 x6 m)
theorem table9 : allN 4 (fun x0 => allN 3 (fun x1 => allN 3 (fun x2 => allN 3 (fun x3 => allN 3 (fun x4 => allN 3 (fun x5 => allN 3 (fun x6 => allN 3 (fun m => check9 x0 x1 x2 x3 x4 x5 x6 (m:Int))))))))) = true := by decide +kernel
theorem get9 (x0 x1 x2 x3 x4 x5 x6 : Nat) (m : Int) (h0 : x0 < 4) (h1 : x1 < 3) (h2 : x2 < 3) (h3 : x3 < 3) (h4 : x4 < 3) (h5 : x5 < 3) (h6 : x6 < 3) (hm : m = 0 ∨ m = 1 ∨ m = 2) : check9 x0 x1 x2 x3 x4 x5 x6 m = true := by
  have a := (allN_sound 3 _ (allN_sound 3 _ (allN_sound 3 _ (allN_sound 3 _ (allN_sound 3 _ (allN_sound 3 _ (allN_sound 4 _ table9 _ h0) _ h1) _ h2) _ h3) _ h4) _ h5) _ h6)
  rcases hm with h|h|h <;> rw [h]
  · exact allN_sound 3 _ a 0 (by decide)
  · exact allN_sound 3 _ a 1 (by decide)
  · exact allN_sound 3 _ a 2 (by decide)
end
end EdgeProfiles
#print axioms EdgeProfiles.table9
#print axioms EdgeProfiles.get9

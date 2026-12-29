import QuaternaryA4118.ExtremalBand.Reduce
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace ExtremalBand
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace
noncomputable section

variable {C A B : Code} {i j k : Nat} {x y : W} {d b p t m e r : Int}

variable {o : W}

def alone1 (x y : W) := ind (Nat.beq (ag2 x y) 1)
def alone2 (x y : W) := ind (Nat.beq (ag2 x y) 2)
def amount (x y : W) := 2*alone1 x y + alone2 x y

theorem edgeParts (x y : W) : alone1 x y + alone2 x y = irr x y := by
  unfold alone1 alone2 irr
  cases a : Nat.beq (ag2 x y) 1 <;> cases b : Nat.beq (ag2 x y) 2
  all_goals first | rfl | exact absurd ((nbeq_eq a).symm.trans (nbeq_eq b)) (by decide)

theorem amountSymm (x y : W) : amount x y = amount y x := by
  unfold amount alone1 alone2; rw [ag_comm]

def ports (C A : Code) (f : W → W → Int) (i : Nat) (x : W) :=
  lsum A (fun y => lab C y i*f x y)

def value (A : Code) (o : W) (u : W → Int) (x : W) :=
  (2-u x)*deg A x+hits u A x+4*irr o x

theorem twoCount (hc : Valid C) (ho : o ∈ C) (u : W → Int) :
    lsum (Drop C o) (value (Drop C o) o u) = 2*count C := by
  have e : lsum (Drop C o) (hits u (Drop C o)) = lsum (Drop C o) (fun x => u x*deg (Drop C o) x) := by
    unfold hits; rw [lsum_swap]
    apply lsum_congr'; intro x
    unfold deg; rw [← lsum_mul]; exact lsum_congr' (fun _ => by rw [iSym])
  unfold value
  rw [lsum_add,lsum_add,lsum_mul,e,← lsum_add,lsum_congr' (f:=fun x =>
    (2-u x)*deg (Drop C o) x+u x*deg (Drop C o) x) (g:=fun x => 2*deg (Drop C o) x) (fun _ => by ring),
    lsum_mul,countDrop hc ho,rem hc ho]
  unfold count deg; ring

theorem valueBlock (C A : Code) (n : Nat → Int) (x : W) :
    hits (fun y => S 11 (fun i => n i*lab C y i)) A x =
    S 11 (fun i => n i*(ports C A alone1 i x+ports C A alone2 i x)) := by
  unfold hits ports
  rw [lsum_congr' (fun y => (S_mul_right 11 (irr x y) (fun i => n i*lab C y i)).symm),lsum_S]
  apply S_congr; intro i _
  rw [← lsum_add,← lsum_mul]
  exact lsum_congr' (fun _ => by rw [← edgeParts]; ring)

theorem dualBound (hc : Valid C) (ho : o ∈ C) (u v : W → Int)
    (bound : ∀ x, x ∈ Drop C o → v x ≤ value (Drop C o) o u x) :
    lsum (Drop C o) v ≤ 2*count C := by
  rw [← twoCount hc ho u]; exact lsum_le bound

theorem slots (C A : Code) (x : W) (f : W → W → Int) (nn : ∀ y, 0 ≤ f x y)
    (cap : ∀ y, y ∈ A → tx C y ≤ m) :
    S 11 (fun i => ports C A f i x) ≤ m*lsum A (f x) := by
  unfold ports
  rw [← lsum_S,← lsum_mul]
  apply lsum_le; intro y hy
  rw [S_mul_right]; exact zmul_le_mul_right (nn _) (cap _ hy)

theorem intersect (C : Code) (x y : W) : S 11 (fun i => lab C x i*lab C y i) ≤ ag x y := by
  rw [← show S 11 (fun i => posEq i x y) = ag x y from agS x y]
  apply S_le; intro i _
  rcases lab_cases C x i with e|⟨e,_,_,u⟩
  · rw [e]; zlin (show 0 ≤ posEq i x y from ind_nonneg _)
  rcases lab_cases C y i with l|⟨l,_,_,v⟩
  · rw [l]; zlin (show 0 ≤ posEq i x y from ind_nonneg _)
  unfold posEq; rw [e,l,u,v,nbeq_refl]; exact zle_refl _

theorem markedSlots (C A : Code) (x : W) (f : W → W → Int) (nn : ∀ y, 0 ≤ f x y)
    (cap : ∀ y, ag x y*f x y ≤ m*f x y) :
    S 11 (fun i => lab C x i*ports C A f i x) ≤ m*lsum A (f x) := by
  unfold ports
  rw [← lsum_mul,S_congr (fun i _ => (lsum_mul A (lab C x i) (fun y => lab C y i*f x y)).symm),
    ← lsum_S]
  apply lsum_le; intro y _
  rw [S_congr (fun i _ => (zmul_assoc (lab C x i) (lab C y i) (f x y)).symm),S_mul_right]
  exact zle_trans (zmul_le_mul_right (nn _) (intersect C x y)) (cap _)

theorem positiveSlots (C A : Code) (x : W) :
    S 11 (fun i => lab C x i*ports C A alone1 i x) ≤ lsum A (alone1 x) := by
  rw [← zone_mul (lsum A (alone1 x))]
  apply markedSlots C A x alone1 (fun _ => ind_nonneg _)
  intro y; unfold alone1 ag
  cases q : Nat.beq (ag2 x y) 1 with
  | false => rw [ind_false]; exact zle_of_eq (by ring)
  | true => rw [nbeq_eq q]; exact zle_refl _

theorem lossSlots (C A : Code) (x : W) :
    S 11 (fun i => lab C x i*ports C A amount i x) ≤ 2*deg A x := by
  have k : ∀ y, ag x y*amount x y ≤ 2*irr x y := by
    intro y; unfold ag amount alone1 alone2 irr
    cases a : Nat.beq (ag2 x y) 1 with
    | true => rw [nbeq_eq a]; decide
    | false =>
      cases b : Nat.beq (ag2 x y) 2 with
      | true => rw [nbeq_eq b]; decide
      | false => simp only [Bool.false_or,ind_false]; exact zle_of_eq (by ring)
  unfold ports deg
  rw [← lsum_mul,S_congr (fun i _ => (lsum_mul A (lab C x i) (fun y => lab C y i*amount x y)).symm),
    ← lsum_S]
  apply lsum_le; intro y _
  rw [S_congr (fun i _ => (zmul_assoc (lab C x i) (lab C y i) (amount x y)).symm),S_mul_right]
  have z : 0 ≤ amount x y := by
    unfold amount alone1 alone2
    cases Nat.beq (ag2 x y) 1 <;> cases Nat.beq (ag2 x y) 2 <;> decide
  exact zle_trans (zmul_le_mul_right z (intersect C x y)) (k _)

end
end ExtremalBand
#print axioms ExtremalBand.edgeParts
#print axioms ExtremalBand.amountSymm
#print axioms ExtremalBand.twoCount
#print axioms ExtremalBand.valueBlock
#print axioms ExtremalBand.dualBound
#print axioms ExtremalBand.slots
#print axioms ExtremalBand.intersect
#print axioms ExtremalBand.markedSlots
#print axioms ExtremalBand.positiveSlots
#print axioms ExtremalBand.lossSlots

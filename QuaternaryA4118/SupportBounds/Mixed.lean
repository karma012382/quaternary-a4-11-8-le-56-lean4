import QuaternaryA4118.SupportBounds.Section
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace SupportBounds
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles SliceBounds
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}

variable {T X Y : List V} {D U : List PV} {P v : V} {y a : W} {B : Code}

structure Pool (C : Code) (T : List V) (triangles : Int) : Prop where
  valid : Valid C
  real : Realized C T triangles
  perp : ∀ v, v ∈ T → Perp v C
  sep : T.Pairwise Sep
  rays : Rays C T
  zeroIn : nullV ∈ T

def Mixed (T : List V) (n m : Int) := ∀ {g : TestV} {U : List PV},
  EvenV g → g nullV = true → Basis (lfilter g T) U → (U.length:Int) ≤ n →
  Lit (lfilter g T) centerV → ((lfilter g T).length:Int) ≤ m

variable {g : TestV}
theorem uniformStep (s : Pool C T t) (a : Mixed T n m)
    (e : EvenV g) (z : g nullV = true) (l : Basis (lfilter g T) U)
    (k : (U.length:Int) ≤ n+1) (p : 2*m < ((lfilter g T).length:Int)+1)
    (hi : i < 11) : ∃ b, b < 4 ∧ Uniform (lfilter g T) (probe i b) := by
  let X := lfilter g T
  have r : Rays C X := fun _ h => s.rays _ (mem_lfilter _ _ _ h).1
  have y := allSlots r (mem_lfilter_of _ _ _ s.zeroIn z) hi
  have b : S 4 (fun b => lsum X (nz (probe i b))) < S 4 (fun _ => (X.length:Int)-m) := by
    rw [S_const,show (↑(4:Nat):Int)=4 by rfl]
    apply zlt_of_add_one_le
    change 2*m < (X.length:Int)+1 at p
    zlin zadd_le_add (zadd_le_add y (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt p)))
      zzero_le_one
  obtain ⟨b,hb,d⟩ := some_lt b
  rcases chooseUniform X (probe i b) with t|⟨t,v,hv,j,o⟩
  · exact ⟨_,hb,t⟩
  obtain ⟨D,u⟩ := basis (lfilter (restr g (probe i b)) T)
  have a' := restrictRank l u (fun _ h => (restrMem.mp h).1) (fun _ h => (restrMem.mp h).2) t
  have m' := a (restrEven e _) (by unfold restr; rw [z,divYes (zero _)]; rfl) u (by zlin zle_trans a' k)
    ⟨v,restrMem.mpr ⟨hv,o⟩,j⟩
  have eq := restrLen g (probe i b) T
  exact False.elim (znot_lt_of_le (show (X.length:Int)-m ≤ lsum X (nz (probe i b)) by
    unfold X; zlin zadd_le_add m' (zle_of_eq eq.symm)) d)

theorem mixedStep (s : Pool C T t) (a : Mixed T n m) (f : Level C n w)
    (q : 2*m ≤ r+1) (u : w+8 ≤ r) : Mixed T (n+1) r := by
  intro g U e z l k lit
  rcases zle_or_lt ((lfilter g T).length:Int) r with b|b
  · exact b
  have p : 2*m < ((lfilter g T).length:Int)+1 := by
    apply zlt_of_add_one_le; zlin zadd_le_add q (zadd_one_le_of_lt b)
  have h := fourPositive s.valid s.real s.perp e (fun _ hi => uniformStep s a e z l k p hi)
  have y := litCost (fun _ x => s.rays _ (mem_lfilter _ _ _ x).1) (sepFilter g s.sep) l k f lit
  zlin zadd_le_add (zle_trans y h) u

theorem mixedThree (s : Pool C T t) : Mixed T 3 15 :=
  mixedStep s (n:=2) (m:=7) (fun _ _ h k _ =>
    level2 s.valid (fun _ t => s.rays _ (mem_lfilter _ _ _ t).1) (sepFilter _ s.sep) h k)
    (level2 s.valid) (by decide) (by decide)
theorem mixedFour (s : Pool C T t) : Mixed T 4 29 :=
  mixedStep s (mixedThree s) (level3 s.valid) (by decide) (by decide)
theorem mixedFive (s : Pool C T t) : Mixed T 5 63 :=
  mixedStep s (mixedFour s) (level4 s.valid) (by decide) (by decide)

theorem trueList (T : List V) : lfilter (fun _ => true) T = T := by
  induction T with
  | nil => rfl
  | cons v T ih => exact congrArg (List.cons v) ih

theorem negFive (s : Pool C T t) (l : Basis T U) (k : (U.length:Int) ≤ 5)
    (a : 64 ≤ (T.length:Int)) : ∀ v, v ∈ T → Orth v centerV := by
  rcases silentOr T centerV with h|h
  · exact h
  have b := mixedFive s (g:=fun _ => true) (U:=U) (fun _ => rfl) rfl
  rw [trueList] at b
  exact False.elim (absurd (zle_trans a (b l k h)) (by decide))

end
end SupportBounds
#print axioms SupportBounds.uniformStep
#print axioms SupportBounds.mixedStep
#print axioms SupportBounds.mixedThree
#print axioms SupportBounds.mixedFour
#print axioms SupportBounds.mixedFive
#print axioms SupportBounds.trueList
#print axioms SupportBounds.negFive

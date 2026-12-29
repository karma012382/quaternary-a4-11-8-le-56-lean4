import QuaternaryA4118.SupportBounds.Couple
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

variable {g : TestV}
theorem missingUnits {a : Nat → Nat} (b : ∀ i, i < 11 → a i < 4) (h : Missing T a) :
    units (active T) ≤ 11*3 := by
  have z : S 11 (fun i => S 4 (fun j => ind (active T i j))) ≤ S 11 (fun _ => 3) := by
    apply S_le; intro i hi
    have u : lsum T (nz (probe i (a i))) = 0 := by
      rw [lsum_congr (g:=fun _ => 0) (fun _ t => nzO (h _ hi _ t)),lsum_zero]
    have y : active T i (a i) = false := by unfold EdgeProfiles.active; rw [u]; rfl
    have n := ssingle (b i hi) (fun j => 1-ind (active T i j)) (fun _ _ => zsub_nonneg (ind_le_one _))
    rw [y,ind_false,S_sub,S_const,show (↑(4:Nat):Int)=4 by rfl] at n
    zlin n
  rw [S_const] at z; exact z

theorem mixedFifteen (s : Pool C T t) (e : EvenV g) (z : g nullV = true)
    (u : Basis (lfilter g T) U) (k : (U.length:Int) ≤ 3)
    (l : 15 ≤ ((lfilter g T).length:Int)) (lit : Lit (lfilter g T) centerV) : False := by
  let X := lfilter g T
  have rays : Rays C X := fun _ h => s.rays _ (mem_lfilter _ _ _ h).1
  obtain ⟨a,b,h⟩ := omitAll rays (sepFilter g s.sep) u k (level2 s.valid) (zlt_of_add_one_le l)
  have cap := missingUnits b h
  have pos := fourPositive s.valid s.real s.perp e (fun i hi => ⟨_,b i hi,.inl (fun _ w _ => h i hi _ w)⟩)
  have low := litCost rays (sepFilter g s.sep) u k (level2 s.valid) lit
  have pm := zle_antisymm pos (by zlin zadd_le_add low l)
  have len : ((night X).length:Int) ≤ 7 := by rw [nightLen,totalDark]; zlin low
  have charge := zle_trans (cost18 (T:=night X) (fun _ t => rays _ (nightMem.mp t).1)
    (fun _ t => (nightMem.mp t).2) (nightMem.mpr ⟨mem_lfilter_of _ _ _ s.zeroIn z,zero _⟩))
    (zmul_le_mul_left (by decide : (0:Int) ≤ 18) (show ((night X).length:Int)-1 ≤ 7-1 by zlin len))
  obtain ⟨A,r⟩ := collectPrize s.valid s.real s.perp e
  have m : mass A = 8 := by rw [filterSum] at pm; exact r.2.2.1.trans pm
  have q : S 11 (fun _ => 10*mass A) ≤ S 11 (fun i =>
      2*collision A i + lsum (night X) (fun v => S 4 (fun j => nz (probe i j) v))+
      8*S 4 (fun j => ind (active X i j))) := by
    apply S_le; intro i hi
    have w := S_le (n:=4) (fun _ hb => coupledBin s r u k l m hi hb)
    rw [S_mul,size_sum,S_add,S_add,S_mul,size_sq,S_mul] at w
    rw [lsum_S]; exact w
  rw [S_const,S_add,S_add,S_mul,S_mul,← lsum_S,m,show (↑(11:Nat):Int)=11 by rfl] at q
  change 11*(10*8) ≤ 2*S 11 (collision A) + lsum (night X) effort + 8*units (active X) at q
  have sm := smoothBound r.2.1
  rw [enSum,m] at sm
  exact absurd (show (11*(10*8):Int) ≤ 15*8+2*3*8*8+18*(7-1)+8*(11*3) by
    zlin zadd_le_add q (zadd_le_add (zadd_le_add sm charge)
      (zmul_le_mul_left (by decide : (0:Int) ≤ 8) cap))) (by decide)

theorem sharpenThree (s : Pool C T t) : Mixed T 3 14 := by
  intro g U e z u k lit
  rcases zle_or_lt ((lfilter g T).length:Int) 14 with l|l
  · exact l
  exact False.elim (mixedFifteen s e z u k (zadd_one_le_of_lt l) lit)

theorem sharpenFour (s : Pool C T t) : Mixed T 4 27 :=
  mixedStep s (sharpenThree s) (level3 s.valid) (by decide) (by decide)

theorem forceNegative (s : Pool C T t) (u : Basis T U) (k : (U.length:Int) ≤ 5)
    (l : 54 ≤ (T.length:Int)) (lit : Lit T centerV) :
    lsum T (nz centerV) ≤ 8 ∧ StripLimit (lsum T dark-1) t := by
  have h := trueList T
  have a : ∀ i, i < 11 → ∃ b, b < 4 ∧ Uniform (lfilter (fun _ => true) T) (probe i b) := by
    intro i hi
    refine uniformStep s (sharpenFour s) (fun _ => rfl) rfl (U:=U) (by rw [h]; exact u) k ?_ hi
    rw [h]; apply zlt_of_add_one_le; zlin l
  have m := fourPositive s.valid s.real s.perp (g:=fun _ => true) (fun _ => rfl) a
  rw [h] at m
  obtain ⟨D,d⟩ := basis (night T)
  have r := restrictRank u d (fun _ h => (nightMem.mp h).1) (fun _ h => (nightMem.mp h).2) lit
  exact ⟨m,priceNight s d (by zlin zle_trans r k)⟩

end
end SupportBounds
#print axioms SupportBounds.missingUnits
#print axioms SupportBounds.mixedFifteen
#print axioms SupportBounds.sharpenThree
#print axioms SupportBounds.sharpenFour
#print axioms SupportBounds.forceNegative

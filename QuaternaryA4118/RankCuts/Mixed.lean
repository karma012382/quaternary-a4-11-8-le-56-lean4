import QuaternaryA4118.RankCuts.Single
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 200000
namespace RankCuts
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles SliceBounds SupportBounds
noncomputable section
variable {C A B : Code} {i b : Nat} {o x y : W} {m p n d t w q r z : Int}
variable {T X Y R : List V} {D U : List PV} {P v : V} {f : Mask} {g : TestV}
variable {e j b : Int}

theorem oddLen (s : Realized C T t) (e : EvenV g) (z : g nullV = true) :
    ∃ n : Int, ((lfilter g T).length:Int) = 2*n+1 := by
  rw [lfilter_length]
  induction s with
  | nil => exact ⟨0,by rw [lsum_cons,z,lsum_nil]; rfl⟩
  | skip _ _ _ ih => exact ih
  | @pair _ _ _ _ x y _ _ _ _ _ _ _ _ ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n+ind (g (radical x y)),by rw [GramSpace.both,lsum_cons,lsum_cons,e,h]; ring⟩
  | @tri _ _ _ _ x y a _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n+ind (g (radical x y))+ind (g (radical y a))+ind (g (radical a x)),by
      simp only [GramSpace.both,lsum_cons,h]; rw [e,e,e]; ring⟩

theorem three13 (s : SupportBounds.Pool C T t) : Mixed T 3 13 := by
  intro g D e z u k l
  have a := sharpenThree s e z u k l
  obtain ⟨n,b⟩ := oddLen s.real e z
  rw [b] at a ⊢
  rcases zle_or_lt n 6 with p|p
  · zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) p
  exact absurd (zle_trans (zadd_le_add (zmul_le_mul_left (by decide) (zadd_one_le_of_lt p))
    (zle_refl _)) a) (by decide)

theorem single25 (s : SupportBounds.Pool C T t) (e : EvenV g) (z : g nullV = true)
    (u : Basis (lfilter g T) U) (k : (U.length:Int) ≤ 4) (lit : Lit (lfilter g T) centerV)
    (h : monoPrize g T C) : ((lfilter g T).length:Int) ≤ 25 := by
  rcases zle_or_lt ((lfilter g T).length:Int) 25 with l|l
  · exact l
  obtain ⟨n,b⟩ := oddLen s.real e z
  have a := sharpenFour s e z u k lit
  have v : ((lfilter g T).length:Int) = 27 := by
    apply zle_antisymm a
    rw [b] at l ⊢
    rcases zle_or_lt n 12 with q|q
    · exact absurd l (znot_lt_of_le (show 2*n+1 ≤ 25 by zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) q))
    zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt q)
  have y : ∀ i, i < 11 → ∃ b, b < 4 ∧ Uniform (lfilter g T) (probe i b) :=
    fun _ hi => uniformStep s (three13 s) e z u k (by rw [v]; decide) hi
  have p := fourPositive s.valid s.real s.perp e y
  have r := litCost (fun _ t => s.rays _ (mem_lfilter _ _ _ t).1) (sepFilter _ s.sep) u k (level3 s.valid) lit
  rw [v] at r
  have a8 := zle_antisymm p r
  rw [filterSum] at a8
  obtain ⟨A,m,q⟩ := h
  have l8 := m.2.2.1.trans a8
  have o := S_le (n:=11) (f:=fun _ => 22) (g:=collision A) (by
    intro i hi
    obtain ⟨b,hb,t⟩ := y i hi
    have j := third A i hb (colorCost m hi hb t)
    rw [l8] at j
    rcases zle_or_lt (collision A i) 21 with d|d
    · exact False.elim (absurd (zle_trans j (zmul_le_mul_left (by decide) d)) (by decide))
    exact zadd_one_le_of_lt d)
  rw [S_const,show (↑(11:Nat):Int)=11 by rfl] at o
  rw [enSum,l8] at q
  exact absurd (show (11*22:Int) ≤ 6*8+3*8*8 by zlin zadd_le_add o q) (by decide)
end
end RankCuts
#print axioms RankCuts.oddLen
#print axioms RankCuts.three13
#print axioms RankCuts.single25

import QuaternaryA4118.RankCuts.Trace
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

def col (i : Nat) (v : V) := S 4 (fun b => nz (probe i b) v)

theorem evenCol (h : Far 8 x y) (a : irr x y = 1) (o : Orth (radical x y) centerV)
    (hi : i < 11) : ∃ n : Int, col i (radical x y) = 2*n := by
  have l : ag x y = 2 := by
    rcases values h a with l|l
    · unfold Orth radical at o; rw [symmetric,centerDot,l] at o
      exact absurd o (notTriGap 7 22 (by decide) (by decide))
    exact l
  have u := S_le (n:=4) (fun b hb => probeRule h a (.inl rfl) hi hb)
  rw [S_add,S_beq' (c_lt x) (fun _ => 1-ag x y*posEq i x y),S_beq' (c_lt y) (fun _ => 1),l] at u
  unfold posEq at u
  cases z : Nat.beq (coord i x) (coord i y) with
  | true =>
    rw [z,ind_true] at u
    exact ⟨0,zle_antisymm u (S_nonneg (fun _ _ => (nzBounds _ _).1))⟩
  | false =>
    rw [z,ind_false] at u
    have b : ¬ Orth (radical x y) (probe i (coord i y)) := by
      unfold Orth radical
      rw [linear,l,probe_eq x hi (c_lt y),probe_eq y hi (c_lt y),nbeq_refl,z]
      exact notTriGap 29 88 (by decide) (by decide)
    have k := twoTerms (c_lt (i:=i) x) (c_lt y) (nbeq_ne z)
      (f:=fun j => nz (probe i j) (radical x y)) (fun _ _ => (nzBounds _ _).1)
    rw [nzN b,nzN (shines h a hi (nbeq_ne z))] at k
    exact ⟨1,zle_antisymm u k⟩

theorem pushCol (e : EvenV g) (hi : i < 11) (h : Far 8 x y) (a : irr x y = 1)
    (o : ∀ v, v ∈ lfilter g (GramSpace.both x y T) → Orth v centerV)
    (k : (∀ v, v ∈ lfilter g T → Orth v centerV) → ∃ n : Int, lsum (lfilter g T) (col i) = 4*n) :
    ∃ n : Int, lsum (lfilter g (GramSpace.both x y T)) (col i) = 4*n := by
  obtain ⟨n,t⟩ := k (fun _ hv => by
    obtain ⟨r,p⟩ := mem_lfilter _ _ _ hv
    exact o _ (mem_lfilter_of _ _ _ (.tail _ (.tail _ r)) p))
  rw [filterSum] at t
  rw [filterSum,GramSpace.both,lsum_cons,lsum_cons,e,t]
  cases q : g (radical x y) with
  | false => exact ⟨n,by rw [ind_false]; ring⟩
  | true =>
    obtain ⟨r,w⟩ := evenCol h a (o _ (mem_lfilter_of _ _ _ (.head _) q)) hi
    have b : col i (invV (radical x y)) = col i (radical x y) := by
      apply S_congr; intro j _
      rcases orthoOr (radical x y) (probe i j) with m|m
      · rw [nzO m,nzO ((sameInv _ _).mpr m)]
      rw [nzN m,nzN (fun f => m ((sameInv _ _).mp f))]
    exact ⟨n+r,by rw [b,w,ind_true]; ring⟩

theorem fourCol (s : Realized B T t) (e : EvenV g) (hi : i < 11)
    (o : ∀ v, v ∈ lfilter g T → Orth v centerV) :
    ∃ n : Int, lsum (lfilter g T) (col i) = 4*n := by
  induction s with
  | nil =>
    have a : col i nullV = 0 := S_eq_zero (fun _ _ => nzO (zero _))
    exact ⟨0,by rw [filterSum,lsum_cons,a,lsum_nil]; ring⟩
  | skip _ _ _ ih => exact ih o
  | pair h a _ _ _ _ _ _ ih => exact pushCol e hi h a o ih
  | tri h a l b c d _ _ _ _ _ _ _ ih =>
    exact pushCol e hi h b o (fun q => pushCol e hi a c q (fun r => pushCol e hi l d r ih))
end
end RankCuts
#print axioms RankCuts.evenCol
#print axioms RankCuts.pushCol
#print axioms RankCuts.fourCol

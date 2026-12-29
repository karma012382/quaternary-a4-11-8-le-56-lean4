import QuaternaryA4118.RankCuts.Tangent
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

theorem roundSix (h : 22*r ≤ 4*n) (a : r ≤ 3) : 24*r ≤ 4*n+4 := by
  rcases zle_or_lt (6*r) (n+1) with b|b
  · zlin zmul_le_mul_left (by decide : (0:Int) ≤ 4) b
  exact absurd (show (8:Int) ≤ 2*3 by zlin zadd_le_add (zadd_le_add h (zmul_le_mul_left (by decide : (0:Int) ≤ 4) (zadd_one_le_of_lt b))) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) a)) (by decide)

theorem cap31 (s : SupportBounds.Pool B T t) (e : EvenV g) (z : g nullV = true)
    (u : Basis (lfilter g T) U) (k : (U.length:Int) ≤ 4)
    (o : ∀ v, v ∈ lfilter g T → Orth v centerV)
    (h : 41 ≤ ((lfilter g T).length:Int)) : units (active (lfilter g T)) ≤ 31 := by
  let X := lfilter g T
  have a : Rays B X := fun _ t => s.rays _ (mem_lfilter _ _ _ t).1
  have b := sepFilter g s.sep
  have f := mem_lfilter_of _ _ _ s.zeroIn z
  have m := cost18 a o f
  change 41 ≤ (X.length:Int) at h
  change units (active X) ≤ 31
  rcases zle_or_lt (units (active X)) 31 with l|l
  · exact l
  have l32 := zadd_one_le_of_lt l
  have pc := zle_trans (pricedEffort s.valid a b u k) m
  have len : (X.length:Int) ≤ 41 := by
    have pos := zsub_nonneg (zle_trans (by decide : (19:Int) ≤ 41) h)
    have q := zle_trans (zmul_le_mul_left pos l32) pc
    obtain ⟨n,r⟩ := oddLen s.real e z
    change (X.length:Int) = 2*n+1 at r
    rw [r] at q ⊢
    rcases zle_or_lt n 20 with b|b
    · zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) b
    exact absurd (show (14*(40+3):Int) ≤ 32*19-18 by
      zlin zadd_le_add q (zmul_le_mul_left (by decide : (0:Int) ≤ 28) (zadd_one_le_of_lt b))) (by decide)
  have p : S 11 (fun i => 24*S 4 (fun b => ind (active X i b))) ≤
      S 11 (fun i => lsum X (col i)+4) := by
    apply S_le; intro i hi
    have r := colPrice s.valid a b u k i
    have rr := zle_trans (zmul_le_mul_right (S_nonneg (n:=4) (fun j _ => ind_nonneg (active X i j))) (show 22 ≤ (X.length:Int)-19 by zlin h)) r
    have y := allSlots a f hi
    rw [← lsum_S] at y
    have lim : S 4 (fun b => ind (active X i b)) ≤ 3 := by
      rcases zle_or_lt (S 4 (fun b => ind (active X i b))) 3 with q|q
      · exact q
      change lsum X (col i)+2 ≤ 2*(X.length:Int) at y
      exact absurd (show (22*4+2:Int) ≤ 2*41 by zlin zadd_le_add (zle_trans (zmul_le_mul_left (by decide) (zadd_one_le_of_lt q)) rr) (zle_trans y (zmul_le_mul_left (by decide) len))) (by decide)
    obtain ⟨n,v⟩ := fourCol s.real e hi o
    change lsum X (col i) = 4*n at v
    rw [v] at rr ⊢; exact roundSix rr lim
  rw [S_mul,S_add,S_const,← lsum_S,show (↑(11:Nat):Int)=11 by rfl] at p
  change 24*units (active X) ≤ lsum X effort+11*4 at p
  have v := zle_trans (zmul_le_mul_left (by decide : (0:Int) ≤ 24) l32) p
  exact absurd (show (24*32:Int) ≤ 18*(41-1)+11*4 by zlin zadd_le_add v (zadd_le_add m (zmul_le_mul_left (by decide : (0:Int) ≤ 18) len))) (by decide)
end
end RankCuts
#print axioms RankCuts.roundSix
#print axioms RankCuts.cap31

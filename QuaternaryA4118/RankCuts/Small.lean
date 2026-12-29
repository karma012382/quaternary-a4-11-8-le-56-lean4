import QuaternaryA4118.RankCuts.Round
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

theorem outside19 (hc : Valid C) (hm : mass C = 57) (hn : No16 C)
    (k : units f ≤ 29) : 19 ≤ mass (cold C f) := by
  let m := mass (cold C f)
  have a := shiftCost hc hm hn f _ rfl
  rcases zle_or_lt m 18 with b|b
  case inr => exact zadd_one_le_of_lt b
  have u : 0 ≤ 8*5*15-5*5-2*5*m := by
    zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2*5) b) (by decide : (0:Int) ≤ 8*5*15-5*5-2*5*18)
  have w : 8*5*9*57-11*6*5*5-(8*5*15-5*5)*29 ≤ m*m+(4*8+8*5*9-2*5*29)*m := by
    unfold m at *
    zlin zadd_le_add a (zmul_le_mul_left u k)
  exact absurd (show (8*5*9*57-11*6*5*5-(8*5*15-5*5)*29:Int) ≤ 18*18+(4*8+8*5*9-2*5*29)*18 by
    zlin zadd_le_add w (zmul_le_mul_right (show 0 ≤ m+18+(4*8+8*5*9-2*5*29) by
      zlin zadd_le_add (show 0 ≤ m from znn_ofNat _) (by decide : (0:Int) ≤ 18+(4*8+8*5*9-2*5*29))) b)) (by decide)

theorem sectionBound (hc : Valid C) (hm : mass C = 57) (hn : No16 C) (sub : Sub B C)
    (s : SupportBounds.Pool B T t) (e : EvenV g) (z : g nullV = true)
    (u : Basis (lfilter g T) U) (k : (U.length:Int) ≤ 4)
    (o : ∀ v, v ∈ lfilter g T → Orth v centerV)
    (h : 45 ≤ ((lfilter g T).length:Int)) : ((lfilter g T).length:Int) ≤ 39+3*t := by
  have l := outside19 hc hm hn (cap29 s e z u k o h)
  zlin zadd_le_add l (coldSize hc hm sub s e (allActive _))

theorem rankGate (v : Model C B d b p t m e j D U R T)
    (g : count C ≤ 2*53) (a : 25 ≤ (D.length:Int)) : p+3*t ≤ 21 := by
  rcases zle_or_lt (p+3*t) 21 with l|l
  · exact l
  obtain ⟨hc,F,X,f,h,r,w⟩ := makeFan v.rank.parts
  obtain ⟨y,z⟩ := raySelection w
  have s : SupportBounds.Pool B X t := ⟨hc,r,f.properties.1,f.signed.sep,y,z⟩
  obtain ⟨V,u⟩ := basis X
  have k : (V.length:Int) ≤ 4 := by
    rcases zle_or_lt (V.length:Int) 4 with b|b
    · exact b
    exact absurd (zle_trans (zadd_le_add a (zmul_le_mul_left (by decide)
      (zadd_one_le_of_lt b))) (f.rank v.rank.gramFrame u.good u.rows)) (by decide)
  have n : 45 ≤ (X.length:Int) := by rw [h]; zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt l)
  have sm : Small B := fun _ hx => by zlin zadd_one_le_of_lt ((v.trace.stats v.valid).2.2.1 _ hx)
  have q := negativeFour hc sm w s.sep u k (zle_trans (by decide) n)
  have j := sectionBound v.valid v.mass57 v.no (v.trace.stats v.valid).2.1 s (g:=fun _ => true)
    (U:=V) (fun _ => rfl) rfl
  rw [trueList] at j
  have x := j u k q n
  rw [h] at x
  have b := ledgerFloor v v.dimensions.2.2.2.1 g
  exact absurd (show (40+1:Int) ≤ 39 by zlin zadd_le_add (zadd_le_add b x) v.ledger.nonneg.2.1) (by decide)
end
end RankCuts
#print axioms RankCuts.outside19
#print axioms RankCuts.sectionBound
#print axioms RankCuts.rankGate

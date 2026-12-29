import QuaternaryA4118.RankCuts.Twig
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


theorem rank23 (v : Model C B d b p t m e j D U R T) (g : count C = 106) :
    23 ≤ (D.length:Int) := by
  rcases zle_or_lt (D.length:Int) 22 with h|h
  case inr => exact zadd_one_le_of_lt h
  have k := zle_antisymm h (SliceBounds.rank22 v g)
  have z := flat22 v g h
  have l := (zle_antisymm (v.rank.shortUpper (by rw [z]; decide)) v.rank.upper).trans k
  have a : d+b+m ≤ 5 := by zlin ledgerCeil v (w:=53) h (zle_of_eq g)
  obtain ⟨_,bn,_,_,mn,_⟩ := v.ledger.nonneg
  have q : 48+m ≤ p+3*t+2*d := by
    zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zle_of_eq v.ledger.massEq))
      (zmul_le_mul_left (by decide : (0:Int) ≤ 3) (zle_of_eq l))
  have j : 38+2*b ≤ p+3*t := by
    zlin zadd_le_add q (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) a)
      (zmul_le_mul_left (by decide : (0:Int) ≤ 3) mn))
  have w : Large p t d b m e D.length := ⟨zle_trans (by zlin (by decide : (34:Int) ≤ 38)) j,
    .inr ⟨k,z⟩,by zlin zadd_le_add j (zmul_le_mul_left (by decide : (0:Int) ≤ 2) bn),
    zle_trans (show d+m ≤ 5 by zlin zadd_le_add a bn) (by decide)⟩
  rcases centerGate v g w with r|⟨r,_⟩
  · have x := r.2 w.2.2.1
    have y : 35 ≤ p+2*t+d := by
      zlin zadd_le_add (zle_of_eq v.ledger.massEq) (zle_of_eq l)
    exact absurd (show (2*35:Int) ≤ 48+4*5 by
      zlin zadd_le_add (zadd_le_add x (zmul_le_mul_left (by decide : (0:Int) ≤ 2) y))
        (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 4) a)
          (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) bn)
            (zmul_le_mul_left (by decide : (0:Int) ≤ 3) mn)))) (by decide)
  have c := (longGate v w.1 w.2.1 (by
    zlin zadd_le_add j (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) r)
      (by decide : (39:Int) ≤ 38+2*2)))).1
  exact absurd (zle_trans (show (5+2:Int) ≤ d+b+m by zlin zadd_le_add c r) a) (by decide)

theorem tail23 (v : Model C B d b p t m e j D U R T) (g : count C = 106)
    (k : (D.length:Int) = 23) : d+b ≤ 3 ∧ m ≤ 4 := by
  have q : d+b+m ≤ 8 := by zlin ledgerCeil v (w:=53) (zle_of_eq k) (zle_of_eq g)
  obtain ⟨_,bn,_,_,mn,_⟩ := v.ledger.nonneg
  have db := dbThree v g
  have f := v.rank.parts.tailEdges
  have a : 8+3*(p+t+m-23) ≤ d+b+m+e ∧ d+b+m+e ≤ 8+3*(p+t+m-23) := by
    have s := v.ledger.countEq
    rw [g] at s
    constructor
    · apply zle_of_mul_le_mul_left (by decide : (0:Int)<2)
      zlin zadd_le_add (zle_of_eq s) (zmul_le_mul_left (by decide : (0:Int) ≤ 4) (zle_of_eq v.ledger.massEq.symm))
    apply zle_of_mul_le_mul_left (by decide : (0:Int)<2)
    zlin zadd_le_add (zle_of_eq s.symm) (zmul_le_mul_left (by decide : (0:Int) ≤ 4) (zle_of_eq v.ledger.massEq))
  rcases f.2 with z|z
  · have u := SupportBounds.central v z (zle_of_eq k.symm)
    have x := zle_trans (v.rank.shortUpper (by rw [z]; decide)) (zle_of_eq k)
    exact False.elim (absurd (show (2*57:Int) ≤ 27+3*23+2*8 by
      zlin zadd_le_add (zadd_le_add u (zmul_le_mul_left (by decide : (0:Int) ≤ 3) x))
        (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2)
          (zadd_le_add q (zle_of_eq v.ledger.massEq))) (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 3) mn)
          (zmul_le_mul_left (by decide : (0:Int) ≤ 2) bn)))) (by decide))
  have m3 := (forest3 v.rank.parts).resolve_left (fun s => absurd (zle_trans z (zle_of_eq s)) (by decide))
  rcases zle_or_lt e 3 with u|u
  · have x := zle_trans (v.rank.shortUpper u) (zle_of_eq k)
    have y : d+b+m+e ≤ 8 := by zlin zadd_le_add a.2 (zmul_le_mul_left (by decide : (0:Int) ≤ 3) x)
    exact ⟨by zlin zadd_le_add y (zadd_le_add m3 z),
      zle_trans (show m ≤ 3 by zlin zadd_le_add y (zadd_le_add db z)) (by decide)⟩
  have e4 := zadd_one_le_of_lt u
  have o : p+t+m ≤ 24 := by
    rcases zle_or_lt (p+t+m) 24 with x|x
    · exact x
    have l := v.loss.2.1
    rw [k] at l
    exact False.elim (absurd (show (3*(25-23)+3:Int) ≤ 8 by
      zlin zadd_le_add (zadd_le_add q db) (zadd_le_add l
        (zmul_le_mul_left (by decide : (0:Int) ≤ 3) (zadd_one_le_of_lt x)))) (by decide))
  have y : d+b+m+e ≤ 11 := by zlin zadd_le_add a.2 (zmul_le_mul_left (by decide : (0:Int) ≤ 3) o)
  exact ⟨by zlin zadd_le_add y (zadd_le_add (zle_trans e4 f.1) e4),
    by zlin zadd_le_add y (zadd_le_add db e4)⟩
end
end RankCuts
#print axioms RankCuts.rank23
#print axioms RankCuts.tail23

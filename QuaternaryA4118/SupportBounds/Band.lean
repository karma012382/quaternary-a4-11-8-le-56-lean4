import QuaternaryA4118.SupportBounds.Barrier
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

variable {e j b : Int} {R : List V}
theorem rawMass (v : Model C B d b p t m e j D U R T)
    (g : count C ≤ 2*47) : 2*57-47+d+b+m+e ≤ 3*(p+t+m) := by
  rw [v.ledger.countEq] at g
  apply zle_of_mul_le_mul_left (by decide : (0:Int)<2)
  zlin zadd_le_add g (zmul_le_mul_left (by decide : (0:Int) ≤ 4) (zle_of_eq v.ledger.massEq))

theorem lowBarrier (v : Model C B d b p t m e j D U R T)
    (g : count C ≤ 2*47) (k : (D.length:Int) ≤ 24) : False := by
  obtain ⟨a,c,_,tn,mn,_⟩ := v.ledger.nonneg
  have r : 23 ≤ (D.length:Int) := by
    rcases zle_or_lt (D.length:Int) 22 with i|i
    · exact False.elim (absurd (show (2*57-47:Int) ≤ 3*22 by
        zlin zadd_le_add (ledgerCeil v i g) (zadd_le_add (zadd_le_add a c) mn)) (by decide))
    exact zadd_one_le_of_lt i
  have h := zadd_le_add a c
  have m5 : m ≤ 5 := by zlin zadd_le_add (ledgerCeil v k g) h
  have s : U.length = 5 := by
    rcases zle_or_lt (U.length:Int) 4 with y|y
    · have q := zle_trans (ledgerFloor v k g) (zmul_le_mul_left (by decide) (dimFour v y).1)
      exact False.elim (absurd (show (2*26:Int) ≤ 2*25 by
        zlin zadd_le_add q (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 3) tn) c)) (by decide))
    rcases zle_or_lt (U.length:Int) 5 with u|u
    · exact Int.ofNat.inj (zle_antisymm u (zadd_one_le_of_lt y))
    exact False.elim (absurd (zle_trans (zadd_le_add r (zmul_le_mul_left (by decide)
      (zadd_one_le_of_lt u))) v.rank.bound) (by decide))
  have f := v.rank.parts.tailEdges
  rcases f.2 with z|z
  · have l := central v z r
    have x := zle_trans (v.rank.shortUpper (by rw [z]; decide)) k
    have j := zadd_le_add l (zmul_le_mul_left (by decide : (0:Int) ≤ 3) x)
    have o : d+m ≤ 5 := by zlin zadd_le_add (ledgerCeil v k g) c
    have y := zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) o) j
    exact absurd (show (2*57:Int) ≤ 2*5+27+3*24 by
      zlin zadd_le_add (zadd_le_add y (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zle_of_eq v.ledger.massEq)))
        (zmul_le_mul_left (by decide : (0:Int) ≤ 3) mn)) (by decide)
  have m3 := (forest3 v.rank.parts).resolve_left (fun u => absurd (zle_trans z (zle_of_eq u)) (by decide))
  have u : 2*57-47+m+e ≤ 3*(p+t+m) := by zlin zadd_le_add (rawMass v g) h
  rcases zle_or_lt e 3 with q|q
  · have n := zle_trans (v.rank.shortUpper q) k
    have b := zle_trans u (zmul_le_mul_left (by decide) n)
    have e2 := zle_antisymm (show e ≤ 2 by zlin zadd_le_add b m3) z
    apply tailDisc v s (w:=1) (.inl ⟨e2,rfl⟩)
    apply zle_antisymm (by zlin n)
    apply zle_of_mul_le_mul_left (by decide : (0:Int)<3)
    zlin zadd_le_add u (zadd_le_add m3 z)
  have e4 := zadd_one_le_of_lt q
  have m4 := zle_trans e4 f.1
  have i : p+t+m ≤ 25 := by
    rcases zle_or_lt (p+t+m) 25 with i|i
    · exact i
    have l := zadd_le_add (zadd_one_le_of_lt i) k
    exact False.elim (absurd (show (3*2:Int) ≤ 5 by zlin zadd_le_add (zle_trans v.loss.2.1 m5) (zmul_le_mul_left (by decide : (0:Int) ≤ 3) l)) (by decide))
  have b := zle_trans u (zmul_le_mul_left (by decide) i)
  have eq := zle_antisymm (show e ≤ 4 by zlin zadd_le_add b m4) e4
  apply tailDisc v s (w:=2) (.inr ⟨eq,by zlin zadd_le_add b e4,rfl⟩)
  apply zle_antisymm (by zlin i)
  apply zle_of_mul_le_mul_left (by decide : (0:Int)<3)
  zlin zadd_le_add u (zadd_le_add m4 e4)

theorem lower96 (hc : Valid C) (hm : mass C = 57) : 96 ≤ count C := by
  obtain ⟨B,d,b,p,t,m,e,j,D,U,R,T,v⟩ := model57 hc hm
  obtain ⟨q,y⟩ := count_even hc
  rcases zle_or_lt q 47 with u|u
  · have g : count C ≤ 2*47 := by rw [y]; exact zmul_le_mul_left (by decide) u
    rcases zle_or_lt (D.length:Int) 24 with k|k
    · exact False.elim (lowBarrier v g k)
    exact False.elim (highBarrier v g (zadd_one_le_of_lt k))
  rw [y]; exact zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt u)

end
end SupportBounds
#print axioms SupportBounds.rawMass
#print axioms SupportBounds.lowBarrier
#print axioms SupportBounds.lower96

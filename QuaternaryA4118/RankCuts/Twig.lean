import QuaternaryA4118.RankCuts.Light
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


def Large (p t d b m e k : Int) := 34+2*b ≤ p+3*t ∧
    (23 ≤ k ∨ (k = 22 ∧ e = 0)) ∧ 38 ≤ p+3*t ∧ d+m ≤ 11

theorem twigGate (v : Model C B d b p t m e j D U R T) (l : Large p t d b m e D.length)
    {a : Nat} (w : Twig C i a) : 2*(p+3*t) ≤ 48+2*d+2*b+2*t+m := by
  obtain ⟨_,X,V,_,s,u,k,n,o,_⟩ := bulkReturn v l.1 l.2.1
  obtain ⟨hc,sub,z,_,_,h,_⟩ := v.trace.stats v.valid
  have sm : Small B := fun _ r => by zlin zadd_one_le_of_lt (z _ r)
  obtain ⟨f,y⟩ := w.buildFull
  have lit : Lit X (probe i (sg C i)) := by
    rcases silentOr X (probe i (sg C i)) with b|b
    · have q := branchCross v.valid y sub s (fun _ _ h a r =>
        darkEq w.hi C (negAg h a (o _ r).1) (b _ r))
      rw [n] at q
      exact False.elim (absurd (show (2*38+1+2*21:Int) ≤ 1+106 by
        zlin zadd_le_add q (zadd_le_add (SupportBounds.upper106 v.valid v.mass57)
          (zmul_le_mul_left (by decide : (0:Int) ≤ 2) l.2.2.1))) (by decide))
    exact b
  have q : 32 ≤ units (active X) := by
    rcases zle_or_lt (units (active X)) 31 with b|b
    · have z := coldSize v.valid v.mass57 sub s (g:=fun _ => true) (fun _ => rfl) (allActive _)
      rw [trueList,n] at z
      exact False.elim (absurd (show (12:Int) ≤ 11 by
        zlin zadd_le_add (zadd_le_add z (zle_of_eq v.ledger.massEq)) (zadd_le_add
          (outside12 v.valid v.mass57 v.no b) l.2.2.2)) (by decide))
    exact zadd_one_le_of_lt b
  have bv := lit43 s sm (fun _ r => (o _ r).1) u (by rw [k]; decide)
    (by rw [n]; change (2*38+1:Int) ≤ 2*(p+3*t)+1; zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) l.2.2.1) q lit
  rw [n] at bv
  have a := payLit s sm w.hi C
  have r := y.tightBound v.valid v.trace v.rank.parts (l:=0) (by decide) (by decide)
  have eq : lsum C (inside C i) = 12 := (size_occ C i (sg C i)).symm.trans (isC_sg w.ci)
  unfold absent at r
  rw [lsum_sub,lsum_sub,lsum_one,lsum_one,eq,show (C.length:Int) = d+(B.length:Int) from h] at r
  change 42+2*(2+2*0)*(d+(B.length:Int)-12-((B.length:Int)-lsum B (inside C i))) ≤ 2*(3*d+b+0*(2*d+2))+2*(1-0)*t+m at r
  rw [show d+(B.length:Int)-12-((B.length:Int)-lsum B (inside C i)) = d-12+lsum B (inside C i) by ring] at r
  zlin zadd_le_add (zadd_le_add a bv) r

def Budget (p t d b m e : Int) := Pressure d b p t m e ∧
    (38 ≤ p+3*t → 2*(p+3*t) ≤ 48+2*d+2*b+2*t+m)

theorem centerGate (v : Model C B d b p t m e j D U R T) (g : count C = 106)
    (w : Large p t d b m e D.length) :
    Budget p t d b m e ∨ (2 ≤ b ∧ (b ≤ 8 → cc C ≤ 7)) := by
  have q : Budget p t d b m e ∨ ¬ Budget p t d b m e := by
    unfold Budget Pressure; exact Decidable.em _
  rcases q with r|r
  · exact .inl r
  have a : Bare C := fun _ _ h => r ⟨twigPressure v h,fun _ => twigGate v w h⟩
  obtain ⟨o,ho,mx,p⟩ := profile106 v.valid v.mass57 v.no g
  have cap := atMostEight v g ho p
  have u := bareFull v.valid v.mass57 v.no g cap a ho mx p
  have l := center_degree v.valid v.mass57 v.no ho u
  rw [g] at l
  have n : 6+3*W2 C ≤ 4*b := by
    zlin zle_trans l (zmul_le_mul_left (by decide : (0:Int) ≤ 4) (v.ledger.max _ ho))
  right
  constructor
  · rcases zle_or_lt b 1 with y|y
    · exact absurd (show (6:Int) ≤ 4*1 by
        zlin zadd_le_add (zle_trans n (zmul_le_mul_left (by decide) y))
          (zmul_le_mul_left (by decide : (0:Int) ≤ 3) (W2_nonneg v.valid v.mass57 v.no))) (by decide)
    exact zadd_one_le_of_lt y
  intro h
  rcases p with ⟨c,_⟩|⟨c,_⟩|⟨c,_⟩|⟨c,t,_⟩|⟨c,_⟩
  · rw [c]; decide
  · rw [c]; decide
  · rw [c]; decide
  · exact absurd (show (6+3*10:Int) ≤ 4*8 by
      zlin zadd_le_add (zle_trans n (zmul_le_mul_left (by decide) h))
        (zmul_le_mul_left (by decide : (0:Int) ≤ 3) t)) (by decide)
  · rw [c] at cap; exact absurd cap (by decide)
end
end RankCuts
#print axioms RankCuts.twigGate
#print axioms RankCuts.centerGate

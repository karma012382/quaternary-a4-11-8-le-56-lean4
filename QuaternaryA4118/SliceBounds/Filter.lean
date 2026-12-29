import QuaternaryA4118.SliceBounds.Partial
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace SliceBounds
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}


variable {B : Code} {e r b : Int} {D U : List PV} {R T : List V}

def Pressure (d b p t m e : Int) : Prop :=
  11 ≤ 4*d+2*b ∧ 42 ≤ 6*d+2*b+2*t+m ∧ 38 ≤ 10*d+2*b+m ∧
    (e = 0 → 21 ≤ 3*d+b+t ∧ 19 ≤ 5*d+b) ∧ 0 ≤ p

theorem twigPressure (v : Model C B d b p t m e r D U R T) (a : Twig C i j) :
    Pressure d b p t m e := by
  obtain ⟨_,f⟩ := a.buildFull
  have w := v.rank.parts
  have q := absentNN (f:=inside C i) v.valid v.trace (fun _ => ind_le_one _)
  refine ⟨zle_trans (leafBill a) v.ledger.excess,?_,?_,?_,v.ledger.nonneg.2.2.1⟩
  · zlin zadd_le_add (f.tightBound a.hc v.trace w (l:=0) (by decide) (by decide))
      (zmul_le_mul_left (by decide : (0:Int) ≤ 4) q)
  · zlin zadd_le_add (f.tightBound a.hc v.trace w (l:=1) (by decide) (by decide))
      (zmul_le_mul_left (by decide : (0:Int) ≤ 8) q)
  intro u
  constructor <;> apply zle_of_mul_le_mul_left (by decide : (0:Int) < 2)
  · zlin zadd_le_add (f.boundFlat a.hc v.trace w u (l:=0) (by decide) (by decide))
      (zmul_le_mul_left (by decide : (0:Int) ≤ 4) q)
  zlin zadd_le_add (f.boundFlat a.hc v.trace w u (l:=1) (by decide) (by decide))
    (zmul_le_mul_left (by decide : (0:Int) ≤ 8) q)

theorem bareFull (hc : Valid C) (hm : mass C = 57) (hn : No16 C)
    (g : count C = 106) (cap : cc C ≤ 8) (a : Bare C)
    (ho : o ∈ C) (ma : ∀ x, x ∈ C → tx C x ≤ tx C o)
    (pro : Profile106 (cc C) (W2 C) (tx C o)) : tx C o = cc C := by
  have u := nearCenter hc hm hn g a cap ho
  rcases pro with ⟨c,h|h⟩|⟨c,h|⟨w,h|h⟩⟩|⟨c,_,h|h⟩|⟨c,_,h|h⟩|⟨c,_,h⟩
  · exact False.elim (fiveSmall hc hm hn g a c (fun _ hx => zle_trans (ma _ hx) h))
  · exact h.trans c.symm
  · exact h.trans c.symm
  · exact False.elim (sixTriple ⟨hc,hm,hn,by rw [g,c,w]; rfl⟩ a c w ho h)
  all_goals first | exact h.trans c.symm | exact False.elim (u (by rw [h,c]; rfl))

def Alternatives (C : Code) (o : W) (d b p t m e : Int) : Prop :=
  Pressure d b p t m e ∨
    (tx C o = cc C ∧ 2 ≤ b ∧ 18+3*W2 C ≤ 4*deg C o ∧ 6+3*W2 C ≤ 4*b)

theorem screen106 (v : Model C B d b p t m e r D U R T) (g : count C = 106)
    (ho : o ∈ C) (ma : ∀ x, x ∈ C → tx C x ≤ tx C o)
    (pro : Profile106 (cc C) (W2 C) (tx C o)) : Alternatives C o d b p t m e := by
  have u : Pressure d b p t m e ∨ ¬ Pressure d b p t m e := by
    unfold Pressure
    exact Decidable.em _
  rcases u with a|a
  · exact .inl a
  have z := bareFull v.valid v.mass57 v.no g (atMostEight v g ho pro)
    (fun _ _ h => a (twigPressure v h)) ho ma pro
  have t := center_degree v.valid v.mass57 v.no ho z
  rw [g] at t
  have q : 6+3*W2 C ≤ 4*b := by
    zlin zle_trans t (zmul_le_mul_left (by decide : (0:Int) ≤ 4) (v.ledger.max _ ho))
  refine .inr ⟨z,?_,t,q⟩
  rcases zle_or_lt b 1 with l|l
  · have f := zle_trans (zle_trans (zadd_le_add (zle_refl _) (zmul_le_mul_left (by decide : (0:Int) ≤ 3)
      (W2_nonneg v.valid v.mass57 v.no))) q) (zmul_le_mul_left (by decide) l)
    exact absurd f (by decide)
  exact zadd_one_le_of_lt l
end
end SliceBounds
#print axioms SliceBounds.twigPressure
#print axioms SliceBounds.bareFull
#print axioms SliceBounds.screen106

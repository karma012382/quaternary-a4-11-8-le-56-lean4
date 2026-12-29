import QuaternaryA4118.SupportBounds.Restore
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

def Bulk (C B : Code) (t L : Int) :=
  ∃ F X V, Fan B F X ∧ Pool B X t ∧ Basis X V ∧ V.length = 5 ∧
    (X.length:Int) = 2*L+1 ∧ (∀ z, z ∈ X → Orth z centerV ∧ Perp z C) ∧
    (∀ W, Frame C C W → (W.length:Int) ≤ 24)

theorem bulk (v : Model C B d b p t m e j D U R T)
    (h : 34+2*b ≤ p+3*t)
    (u : 23 ≤ (D.length:Int) ∨ ∀ F X V, Fan B F X → Selection B X →
      (X.length:Int) = 2*(p+3*t)+1 → Basis X V → (V.length:Int) ≤ 5) :
    Bulk C B t (p+3*t) := by
  obtain ⟨hc,F,X,f,l,a,w⟩ := makeFan v.rank.parts
  obtain ⟨r,y⟩ := raySelection w
  have s : Pool B X t := ⟨hc,a,f.properties.1,f.signed.sep,r,y⟩
  obtain ⟨V,j⟩ := basis X
  have n : 34 ≤ p+3*t := by
    zlin zadd_le_add h (zmul_le_mul_left (by decide : (0:Int) ≤ 2) v.ledger.nonneg.2.1)
  have b : (V.length:Int) ≤ 5 := by
    rcases u with hi|hi
    · rcases zle_or_lt (V.length:Int) 5 with k|k
      · exact k
      exact absurd (zle_trans (zadd_le_add hi (zmul_le_mul_left (by decide)
        (zadd_one_le_of_lt k))) (f.rank v.rank.gramFrame j.good j.rows)) (by decide)
    exact hi _ _ _ f w l j
  have vl : 5 ≤ (V.length:Int) := by
    rcases zle_or_lt (V.length:Int) 4 with k|k
    · have q := level4 hc r s.sep j k; rw [l] at q
      exact False.elim (absurd (zle_trans (zadd_le_add (zmul_le_mul_left (by decide) n)
        (zle_refl _)) q) (by decide))
    exact zadd_one_le_of_lt k
  have len : 64 ≤ (X.length:Int) := by
    rw [l]; zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) n)
      (by decide : (64:Int) ≤ 2*34+1)
  have z := restoreAll v f w l j b (level4 hc) (by
    apply zlt_of_add_one_le; zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) h) zzero_le_one)
  have o : ∀ q, q ∈ V → Perp q.1 C := fun _ m _ i => j.rows _ m _ (fun _ a => z _ a _ i)
  have i : ∀ q, q ∈ V → ∀ l, l ∈ V → Orth q.1 l.1 :=
    fun _ a _ m => j.rows _ a _ (fun _ d => f.properties.2 _ d _
      (fun _ h => o _ m _ ((v.trace.stats v.valid).2.1 _ h)))
  refine ⟨F,X,V,f,s,j,Int.ofNat.inj (zle_antisymm b vl),l,fun _ d => ⟨negFive s j b len _ d,z _ d⟩,?_⟩
  intro W g
  have q := rank34 g.ladder j.good i
    (fun _ a _ m => ⟨symO (g.rows _ m _ (o _ a)),symO (g.cols _ m _ (o _ a))⟩)
  zlin zadd_le_add q (zmul_le_mul_left (by decide : (0:Int) ≤ 2) vl)

end
end SupportBounds
#print axioms SupportBounds.bulk

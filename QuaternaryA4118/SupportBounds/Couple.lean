import QuaternaryA4118.SupportBounds.Cut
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
theorem totalDark (T : List V) : lsum T dark = (T.length:Int)-lsum T (nz centerV) := by
  unfold dark; rw [lsum_sub,lsum_one]

theorem touchNight (X : List V) (P : V) :
    lsum X (touched P centerV) = lsum X (nz centerV) + lsum (night X) (nz P) := by
  rw [night,filterSum,← lsum_add]
  apply lsum_congr'; intro v
  unfold touched nz; ring

theorem coupledBin (s : Pool C T t) (r : Prize g T A C)
    (u : Basis (lfilter g T) U) (k : (U.length:Int) ≤ 3)
    (l : 15 ≤ ((lfilter g T).length:Int)) (m : mass A = 8)
    (hi : i < 11) (hb : b < 4) :
    10*size A i b ≤ 2*(size A i b*size A i b)+lsum (night (lfilter g T)) (nz (probe i b))+
      8*ind (active (lfilter g T) i b) := by
  let X := lfilter g T
  let P := probe i b
  have f : 0 ≤ lsum (night X) (nz P) := lsum_nonneg (fun _ _ => (nzBounds _ _).1)
  have zeroCase : (∀ v, v ∈ X → ¬ Orth v centerV → Orth v P) → size A i b = 0 := by
    intro a
    have h := r.2.2.2 (fun x => 0-ind (Nat.beq (coord i x) b)) (by
      intro x y t e k
      have n : ¬ Orth (radical x y) centerV := by
        unfold Orth radical; rw [symmetric,centerDot,e]; exact notTriGap 7 22 (by decide) (by decide)
      have j := a _ (mem_lfilter_of _ _ _ t k) n
      unfold P Orth radical at j
      rw [linear,e,probe_eq _ hi hb,probe_eq _ hi hb] at j
      cases q : Nat.beq (coord i x) b <;> cases w : Nat.beq (coord i y) b <;> rw [q,w] at j
      · decide
      · exact absurd j (notTriGap 14 44 (by decide) (by decide))
      · exact absurd j (notTriGap 14 44 (by decide) (by decide))
      exact absurd j (notTriGap 29 88 (by decide) (by decide)))
    rw [lsum_sub,lsum_zero] at h
    rw [size_occ]; unfold occB
    exact zle_antisymm (by zlin h) (lsum_nonneg (fun _ _ => ind_nonneg _))
  cases z : active (lfilter g T) i b with
  | false =>
    rw [zeroCase (fun _ hv _ => allActive _ _ hv i b hi hb z),ind_false]
    change 10*0 ≤ 2*(0*0)+lsum (night X) (nz P)+8*0
    zlin f
  | true =>
    rw [ind_true]
    change 10*size A i b ≤ 2*(size A i b*size A i b)+lsum (night X) (nz P)+8*1
    rcases chooseUniform X P with a|a
    · rcases colorCost r hi hb a with e|e
      · rw [e]; zlin zadd_le_add f (by decide : (0:Int) ≤ 8)
      rw [m] at e
      have y : 4 ≤ size A i b := zle_of_mul_le_mul_left (by decide : (0:Int)<2) e
      have p : 0 ≤ size A i b-1 := by zlin zle_trans (by decide : (1:Int) ≤ 4) y
      zlin zadd_le_add f (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zmul_nonneg (zsub_nonneg y) p))
    obtain ⟨lit,v,hv,q,o⟩ := a
    have j := jointPrice (fun _ h => s.rays _ (mem_lfilter _ _ _ h).1) (sepFilter g s.sep) u k
      (level1 C) (Q:=centerV) ⟨lit,v,hv,o,q⟩
    have e : lsum X (nz centerV) = 8 := by rw [show X=lfilter g T from rfl,filterSum]; exact r.2.2.1.symm.trans m
    rw [touchNight,e] at j
    have a : 4 ≤ lsum (night X) (nz P) := by zlin zadd_le_add l j
    zlin zadd_le_add a (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (consec_nonneg (size A i b-2)))

end
end SupportBounds
#print axioms SupportBounds.totalDark
#print axioms SupportBounds.touchNight
#print axioms SupportBounds.coupledBin

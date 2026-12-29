import QuaternaryA4118.ExtremalBand.Twice
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace ExtremalBand
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace
noncomputable section

variable {C A B : Code} {i j k : Nat} {x y : W} {d b p t m e r : Int}

variable {D U : List PV} {R T : List V}

theorem lastTwo (hc : Valid C) (pe : Peel 3 C B d b) (u : Center108 C) (q : 2 ≤ d) :
    ∃ A x, Valid A ∧ x ∈ A ∧ B = Drop A x ∧ Sub A C ∧ 3 ≤ deg A x ∧
      (d-1)*(deg A x-3) ≤ b-5 ∧ 2*(deg A x-3) ≤ b ∧ (∀ y, y ∈ A → deg A y ≤ deg A x) := by
  cases pe with
  | stop => exact absurd q (by decide)
  | @step C B z d b hz _ top pe =>
    obtain ⟨o,ho,_,_,_,_,alt⟩ := u
    have v : 8 ≤ deg C z := by
      refine zle_trans ?_ (top _ ho)
      rcases alt with ⟨_,_,l⟩|⟨_,_,l⟩
      · exact l
      exact zle_trans (by decide) l
    have a : 1 ≤ d := by zlin q
    obtain ⟨A,x,ha,hx,f,l,i,t,s,n⟩ := pe.last (isDrop hc z) (zlt_of_add_one_le a)
    refine ⟨A,x,ha,hx,f,fun _ h => subDrop (s _ h),l,by zlin zadd_le_add i v,?_,t⟩
    have z' := zle_trans (n x) (zle_trans (deg_mono hc hz x) (top x (subDrop (s _ hx))))
    zlin zadd_le_add z' (zle_trans (zmul_le_mul_right (zsub_nonneg l) a) i)

theorem allFour (v : Model C B d b p t m e r D U R T) (g : count C = 108)
    (u : Border108 C) (c : Center108 C) (h : Border C d b p t m e r D.length U.length)
    (s : (U.length:Int) = 4) : Lifted C B d b T := by
  rcases zle_or_lt d 3 with q|q
  case inr => exact liftFour v c h s (zadd_one_le_of_lt q)
  obtain ⟨hd2,lim,cap,_⟩ := limits108 v g u h
  obtain ⟨A,x,ha,hx,f,w,l,i,z,top⟩ := lastTwo v.valid v.trace c hd2
  refine ⟨A,x,ha,hx,f,w,l,i,top,wholeSlice v.rank (zle_of_eq s) ha hx f ?_⟩
  have u : 30 ≤ p+3*t := by
    have eq := zle_of_eq h.total
    zlin zadd_le_add (zadd_le_add eq lim) (zadd_le_add h.cost (zmul_le_mul_left (by decide : (0:Int) ≤ 2) q))
  rcases zle_or_lt d 2 with a|a
  · have k : 32 ≤ p+3*t := by
      zlin zadd_le_add (zadd_le_add (zle_of_eq h.total) lim)
        (zadd_le_add h.cost (zmul_le_mul_left (by decide : (0:Int) ≤ 2) a))
    zlin zadd_le_add k (zle_trans z cap)
  have t0 : 2 ≤ d-1 := by zlin zadd_one_le_of_lt a
  have k := zle_trans (zmul_le_mul_right (zsub_nonneg l) t0) i
  zlin zadd_le_add (zadd_le_add k cap) (zadd_le_add u (by decide : (27:Int) ≤ 30))

end
end ExtremalBand
#print axioms ExtremalBand.lastTwo
#print axioms ExtremalBand.allFour

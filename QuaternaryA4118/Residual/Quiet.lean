import QuaternaryA4118.Residual.Four
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 200000
namespace Residual
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles SliceBounds SupportBounds RankCuts
noncomputable section
variable {C A B : Code} {i b : Nat} {o x y : W} {m p n d t w q r z : Int}
variable {T X Y R : List V} {D U : List PV} {P v : V} {f : Mask} {g : TestV}
variable {e j b : Int}


def hush (x : W) := restr (fun _ => true) (liftW x)
theorem hushEven (x : W) : EvenV (hush x) := restrEven (fun _ => rfl) _
theorem hushZero (x : W) : hush x nullV = true := by unfold hush restr; rw [divYes (zero _)]; rfl

theorem saved (h : Far 8 o x) (k : Far 8 o y) (f : Far 8 x y) (e : irr x y = 1)
    (t : radical x y ∈ T) (a : hitsAll (lfilter (hush o) T) (EdgeProfiles.active (lfilter (hush o) T))) :
    2 ≤ (ind (hush o (radical x y))+ind (hush o (invV (radical x y))))+2*(irr o x+irr o y) ∧
    2 ≤ picked (active (lfilter (hush o) T)) x+picked (active (lfilter (hush o) T)) y+
      2*(irr o x+irr o y) := by
  have w : 2 ≤ (ind (hush o (radical x y))+ind (hush o (invV (radical x y))))+2*(irr o x+irr o y) := by
    rw [hushEven]
    rcases ir01 o x with r|r <;> rcases ir01 o y with s|s
    · have p : Orth (radical x y) (liftW o) := oMix _ (symO (zeroO h r)) (symO (zeroO k s))
      unfold hush restr; rw [divYes p,r,s]; exact zle_refl _
    all_goals rw [r,s]; cases hush o (radical x y) <;> decide
  exact ⟨w,zle_trans w (zadd_le_add (edgePick f e (hushEven _) a t) (zle_refl _))⟩

theorem triSaving {a c l : Int}
    (h : 2 ≤ a+2*(p+q)) (k : 2 ≤ c+2*(q+r)) (u : 2 ≤ l+2*(r+p))
    (w : 0 ≤ a+c+l) : 4 ≤ a+c+l+2*(p+q+r) := by
  rcases zle_or_lt (p+q+r) 1 with y|y
  · zlin zadd_le_add (zadd_le_add h (zadd_le_add k u)) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) y)
  zlin zadd_le_add w (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt y))

theorem held (hc : Valid B) (s : Realized B T t) (l : ∀ x, x ∈ B → Far 8 o x)
    (f : Mask) (a : hitsAll (lfilter (hush o) T) f) :
    (T.length:Int) ≤ ((lfilter (hush o) T).length:Int)+2*deg B o+2*t ∧
    (T.length:Int) ≤ lsum B (picked f)+2*deg B o+3*t+1 := by
  have j : ∀ x y, x ∈ B → y ∈ B → Far 8 x y → irr x y = 1 → radical x y ∈ T →
      2 ≤ (ind (hush o (radical x y))+ind (hush o (invV (radical x y))))+2*(irr o x+irr o y) ∧
      2 ≤ picked f x+picked f y+2*(irr o x+irr o y) := by
    intro x y hx hy g e t
    have m := (saved (l _ hx) (l _ hy) g e t (allActive _)).1
    exact ⟨m,zle_trans m (zadd_le_add (edgePick g e (hushEven _) a t) (zle_refl _))⟩
  rw [lfilter_length]
  induction s with
  | nil =>
    rw [lsum_cons,hushZero,lsum_nil,lsum_nil]; exact ⟨zle_refl _,zle_refl _⟩
  | @skip C B T _ sub vb _ ih =>
    have d := ih vb (fun _ h => l _ (sub _ h)) a (fun _ _ h k => j _ _ (sub _ h) (sub _ k))
    have r := monoSum hc vb sub (u:=picked f) (fun _ => ind_nonneg _)
    have m := monoSum hc vb sub (u:=irr o) (iNN _)
    unfold deg at *
    exact ⟨by zlin zadd_le_add d.1 (zmul_le_mul_left (by decide : (0:Int) ≤ 2) m),
      by zlin zadd_le_add d.2 (zadd_le_add r (zmul_le_mul_left (by decide : (0:Int) ≤ 2) m))⟩
  | @pair C B T _ x y g e hx hy sub eq vb _ ih =>
    have i : ∀ v, v ∈ T → v ∈ both x y T := fun _ h => .tail _ (.tail _ h)
    have d := ih vb (fun _ h => l _ (sub _ h)) (fun _ h => by
      obtain ⟨t,v⟩ := mem_lfilter _ _ _ h
      exact a _ (mem_lfilter_of _ _ _ (i _ t) v))
      (fun _ _ h k r w m => j _ _ (sub _ h) (sub _ k) r w (i _ m))
    have q := j _ _ hx hy g e (.head _)
    unfold deg at *
    rw [GramSpace.both,lsum_cons,lsum_cons,eq,eq,List.length_cons,List.length_cons,Int.natCast_succ,Int.natCast_succ]
    exact ⟨by zlin zadd_le_add q.1 d.1,by zlin zadd_le_add q.2 d.2⟩
  | @tri C B T _ x y z g h r e b c hx hy hz sub eq vb _ ih =>
    have i : ∀ v, v ∈ T → v ∈ both x y (both y z (both z x T)) :=
      fun _ h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h)))))
    have d := ih vb (fun _ h => l _ (sub _ h)) (fun _ h => by
      obtain ⟨t,v⟩ := mem_lfilter _ _ _ h
      exact a _ (mem_lfilter_of _ _ _ (i _ t) v))
      (fun _ _ h k r w m => j _ _ (sub _ h) (sub _ k) r w (i _ m))
    have u := j _ _ hx hy g e (.head _)
    have v := j _ _ hy hz h b (.tail _ (.tail _ (.head _)))
    have w := j _ _ hz hx r c (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    have yy := triSaving u.1 v.1 w.1 (zadd_le_add (zadd_le_add (zadd_le_add (ind_nonneg _) (ind_nonneg _))
      (zadd_le_add (ind_nonneg _) (ind_nonneg _))) (zadd_le_add (ind_nonneg _) (ind_nonneg _)))
    unfold deg at *
    rw [eq,eq]
    have len : ((GramSpace.both x y (GramSpace.both y z (GramSpace.both z x T))).length:Int) = (T.length:Int)+6 := by
      simp only [GramSpace.both,List.length_cons,Int.natCast_succ]; ring
    rw [len]; simp only [GramSpace.both,lsum_cons]
    refine ⟨by zlin zadd_le_add d.1 yy,?_⟩
    have ww : 3 ≤ picked f x+(picked f y+picked f z)+2*(irr o x+(irr o y+irr o z)) := by
      apply zle_of_mul_le_mul_left (by decide : (0:Int)<2)
      zlin zadd_le_add u.2 (zadd_le_add v.2 w.2)
    zlin zadd_le_add d.2 ww

end
end Residual
#print axioms Residual.hushEven
#print axioms Residual.hushZero
#print axioms Residual.saved
#print axioms Residual.triSaving
#print axioms Residual.held

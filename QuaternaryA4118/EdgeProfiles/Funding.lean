import QuaternaryA4118.EdgeProfiles.Incidence
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace EdgeProfiles
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}


variable {B : Code} {e j : Int}
def Fund (C : Code) (p t : Int) := ∃ R T, Fan C R T ∧ (T.length:Int) = 2*(p+3*t)+1 ∧
  ∀ f : Mask, hitsAll T f → lsum T effort+18*p ≤ 3*lsum C (wage f)+27*t

theorem pairFund (w : Walk C x B 1) (hc : Valid C) (h : Fund B p t) : Fund C (1+p) (0+t) := by
  obtain ⟨R,T,f,len,u⟩ := h
  have o := w.out hc
  obtain ⟨y,hx,_,hy,e,v⟩ := w.next
  have p := v.out (isDrop hc x)
  have s : Sub B (Drop C x) := fun _ h => subDrop (v.sub _ h)
  have xy := farDrop hc hx hy
  have t := oPair xy e
  cases v with
  | stop =>
    have a : ∀ z, z ∈ C → z = x ∨ z = y ∨ z ∈ Drop (Drop C x) y := by
      intro z hz
      exact (splitDrop hc hx hz).imp_right (splitDrop (isDrop hc x) hy)
    have j := GramSpace.keep (C:=C) (fun _ h => subDrop (s _ h)) (by
      intro z hz
      rcases a z hz with rfl|rfl|b
      · exact .inr o
      · exact .inr p
      · exact .inl b) f
    have b : Perp (radical x y) C := by
      intro z hz
      rcases a z hz with rfl|rfl|b
      · exact t.1
      · exact t.2
      · exact oMix _ (o _ b) (p _ b)
    refine ⟨_,_,j.push hx (subDrop hy) xy b (f.freshBoth xy (fun _ h => farDrop hc hx (s _ h))),?_,?_⟩
    · change (T.length:Int)+1+1 = _; rw [len]; ring
    intro g m
    have a := u g (fun _ hv => m _ (.tail _ (.tail _ hv)))
    have k := (feeBound xy e m (.head _)).1
    unfold fee at k
    rw [sumDrop hc hx,sumDrop (isDrop hc x) hy,lsum_cons,lsum_cons]
    zlin zadd_le_add a k

theorem triFund {x y z : W} (t : Triple C B x y z) (m : Minus x y z) (h : Fund B p q) :
    Fund C (0+p) (1+q) := by
  obtain ⟨R,T,f,len,uf⟩ := h
  have i := oPair t.xy t.e
  have j := oPair t.yz t.a
  have k := oPair t.zx t.b
  have r : Perp (radical x y) B := fun _ h => oMix _ (t.ox _ h) (t.oy _ h)
  have s : Perp (radical y z) B := fun _ h => oMix _ (t.oy _ h) (t.oz _ h)
  have u : Perp (radical z x) B := fun _ h => oMix _ (t.oz _ h) (t.ox _ h)
  rcases trichotomy t.xy t.yz t.zx t.e t.a t.b with ⟨_,a,b,c⟩|⟨a,_,_⟩
  · have base := GramSpace.keep t.sub (by
      intro v hv
      rcases t.cases4 _ hv with rfl|rfl|rfl|l
      · exact .inr t.ox
      · exact .inr t.oy
      · exact .inr t.oz
      · exact .inl l) f
    have o : ∀ w : V, Orth w (liftW x) → Orth w (liftW y) → Orth w (liftW z) → Perp w B → Perp w C := by
      intro w g h l v p hp
      rcases t.cases4 _ hp with rfl|rfl|rfl|d
      · exact g
      · exact h
      · exact l
      · exact v _ d
    have h₁ := base.push t.zC t.xC t.zx (o _ k.2 c k.1 u) (f.freshBoth t.zx t.fz)
    have h₂ := h₁.push t.yC t.zC t.yz (o _ b j.1 j.2 s)
      (prepend (fork t.yz (farRev t.xy)) (f.freshBoth t.yz t.fy))
    have h₃ := h₂.push t.xC t.yC t.xy (o _ i.1 i.2 a r)
      (prepend (fork t.xy (farRev t.zx)) (prepend (fork t.zx (farRev t.yz)).rev (f.freshBoth t.xy t.fx)))
    refine ⟨_,_,h₃,?_,?_⟩
    · change (T.length:Int)+1+1+1+1+1+1 = _; rw [len]; ring
    intro g n
    have l := uf g (fun _ hv => n _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hv)))))))
    have l₁ := (feeBound t.xy t.e n (.head _)).2
    have l₂ := (feeBound t.yz t.a n (.tail _ (.tail _ (.head _)))).2
    have l₃ := (feeBound t.zx t.b n (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).2
    have tri : fee x y + fee y z + fee z x ≤ 3*(wage g x+wage g y+wage g z)+27 := by
      apply zle_of_mul_le_mul_left (by decide : (0:Int) < 2)
      zlin zadd_le_add l₁ (zadd_le_add l₂ l₃)
    have e : ∀ x y T, lsum (radical x y :: invV (radical x y) :: T) effort = fee x y+lsum T effort := by
      intro x y T; unfold fee; rw [lsum_cons,lsum_cons]; ring
    rw [t.sum,e,e,e]
    zlin zadd_le_add l tri
  · exfalso
    apply a
    unfold Orth radical
    rw [linear,wdot,wdot,show ag x z = ag z x from congrArg Int.ofNat (ag_comm x z)]
    unfold Minus at m
    rcases values t.xy t.e with l|l <;> rcases values t.yz t.a with p|p <;>
      rcases values t.zx t.b with q|q <;> rw [l,p,q] at m ⊢
    all_goals first | exact absurd m (by decide) | exact ⟨4,rfl⟩ | exact ⟨8,rfl⟩

theorem wageNN (b : Mask) (x : W) : 0 ≤ wage b x := S_nonneg (fun _ _ => ind_nonneg _)
theorem walkW {C B : Code} {n : Nat} {x : W} (w : Walk C x B n)
    (hc : Valid C) (b : Mask) : lsum B (wage b) ≤ lsum C (wage b) := by
  induction w with
  | @stop _ x hx _ => rw [sumDrop hc hx]; zlin wageNN b x
  | @step _ x _ _ _ hx _ _ _ _ ih =>
    rw [sumDrop hc hx]; zlin zadd_le_add (wageNN b x) (ih (isDrop hc _))

theorem compW {C B : Code} {n : Nat} {r : Int} (c : Component C B n r)
    (hc : Valid C) (b : Mask) : lsum B (wage b) ≤ lsum C (wage b) := by
  cases c with
  | path w => exact walkW w hc b
  | @cycle x _ _ _ hx _ _ _ w _ =>
    rw [sumDrop hc hx]; zlin zadd_le_add (wageNN b x) (walkW w (isDrop hc _) b)


theorem forestFund (h : Forest C p t m e j) : Fund C p t := by
  induction h with
  | nil =>
    have n : effort nullV = 0 :=
      S_eq_zero (fun _ _ => S_eq_zero (fun _ _ => nzO ⟨0,null_left _⟩))
    refine ⟨_,_,emptyFan,rfl,?_⟩
    intro f _; rw [lsum_cons,n]; exact zle_refl _
  | @cons C B p t _ _ _ a b _ _ _ hc h _ ih =>
    cases h.shape with
    | pair w => exact pairFund w hc ih
    | tri t m => exact triFund t m ih
    | tail c _ _ _ _ =>
      obtain ⟨R,T,f,len,u⟩ := ih
      have sub : Sub B C := by
        cases c with
        | path w => exact fun _ v => subDrop (w.sub _ v)
        | cycle _ _ _ _ w _ => exact fun _ v => subDrop (subDrop (w.sub _ v))
      have l : ∀ z, z ∈ C → z ∈ B ∨ Perp (liftW z) B := by
        cases c with
        | path w => exact w.separated hc
        | @cycle x _ _ _ hx _ _ _ w closed =>
          intro z hz
          rcases splitDrop hc hx hz with rfl|g
          · exact .inr (noEdge (fun _ v => farDrop hc hx (subDrop (w.sub _ v))) (zle_of_eq closed))
          · exact w.separated (isDrop hc _) _ g
      refine ⟨_,_,GramSpace.keep sub l f,by rw [len]; ring,?_⟩
      intro g w; zlin zadd_le_add (u g w) (zmul_le_mul_left (by decide : (0:Int) ≤ 3) (compW c hc g))
end
end EdgeProfiles
#print axioms EdgeProfiles.pairFund
#print axioms EdgeProfiles.triFund
#print axioms EdgeProfiles.wageNN
#print axioms EdgeProfiles.walkW
#print axioms EdgeProfiles.compW
#print axioms EdgeProfiles.forestFund

import QuaternaryA4118.SupportBounds.Prize
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace SupportBounds
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles SliceBounds
noncomputable section

inductive Realized : Code → List V → Int → Prop where
  | nil : Realized [] [nullV] 0
  | skip {C B T n} (s : Sub B C) (vb : Valid B) (l : Realized B T n) : Realized C T n
  | pair {C B T n x y} (f : Far 8 x y) (e : irr x y = 1)
      (hx : x ∈ C) (hy : y ∈ C) (s : Sub B C) (a : ∀ g, lsum C g = g x+(g y+lsum B g))
      (vb : Valid B) (l : Realized B T n) : Realized C (GramSpace.both x y T) n
  | tri {C B T n x y z} (f : Far 8 x y) (g : Far 8 y z) (h : Far 8 z x)
      (e : irr x y = 1) (i : irr y z = 1) (j : irr z x = 1)
      (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) (s : Sub B C)
      (a : ∀ w, lsum C w = w x+(w y+(w z+lsum B w)))
      (vb : Valid B) (l : Realized B T n) : Realized C (GramSpace.both x y (GramSpace.both y z (GramSpace.both z x T))) (1+n)

variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}

variable {T X Y : List V} {D U : List PV} {P v : V} {y a : W} {B : Code}
variable {g : TestV}
theorem maxTwo (f : Far 8 x y) (e : irr x y = 1) : ag x y ≤ 2 := by
  rcases values f e with h|h <;> rw [h] <;> decide

theorem winBoth (g : TestV) (x y : W) (T : List V) : lsum (both x y T) (win g) =
    (win g (radical x y) + win g (invV (radical x y))) + lsum T (win g) := by
  rw [GramSpace.both,lsum_cons,lsum_cons]; ring

theorem collectPrize (hc : Valid C) (s : Realized C T t) (o : ∀ v, v ∈ T → Perp v C)
    (eg : EvenV g) : ∃ A, Prize g T A C := by
  induction s with
  | nil =>
    refine ⟨[],⟨(fun _ h => nomatch h),⟨0,zle_refl _,zle_refl _⟩,?_,(fun _ _ => zle_refl _)⟩⟩
    rw [lsum_cons,win,nzO (zero _),lsum_nil]; change (0:Int) = _; ring
  | @skip C B T _ sub vb _ ih =>
    obtain ⟨A,r⟩ := ih vb (fun _ hv _ hx => o _ hv _ (sub _ hx))
    exact ⟨A,prizeMove r sub (fun _ h => h) rfl⟩
  | @pair C B T _ x y f e hx hy sub eq vb _ ih =>
    have l : ∀ v, v ∈ T → v ∈ both x y T := fun _ h => .tail _ (.tail _ h)
    obtain ⟨A,r⟩ := ih vb (fun _ hv _ hz => o _ (l _ hv) _ (sub _ hz))
    rcases wonPair eg f e with t|⟨t,i,j⟩
    · exact ⟨A,prizeMove r sub l (by rw [winBoth,t]; ring)⟩
    have u := apart hc hx sub r.1 (fun p a => by rw [eq]; zlin a y)
    have v := apart hc hy sub r.1 (fun p a => by rw [eq]; zlin a x)
    exact ⟨_,prizeTwo r sub l (by rw [winBoth,t]) hx hy u v ⟨.head _,i,j⟩⟩
  | @tri C B T _ x y a f h p e i j hx hy ha sub eq vb _ ih =>
    let X := both x y (both y a (both a x T))
    have l : ∀ v, v ∈ T → v ∈ X := fun _ b => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ b)))))
    obtain ⟨A,r⟩ := ih vb (fun _ hv _ hz => o _ (l _ hv) _ (sub _ hz))
    have u := apart hc hx sub r.1 (fun b q => by rw [eq]; zlin zadd_le_add (q y) (q a))
    have v := apart hc hy sub r.1 (fun b q => by rw [eq]; zlin zadd_le_add (q x) (q a))
    have w := apart hc ha sub r.1 (fun b q => by rw [eq]; zlin zadd_le_add (q x) (q y))
    have ax : radical x y ∈ X := .head _
    have ay : radical y a ∈ X := .tail _ (.tail _ (.head _))
    have az : radical a x ∈ X := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
    rcases wonPair eg f e with t|⟨t,ex,gx⟩ <;> rcases wonPair eg h i with b|⟨b,ey,gy⟩ <;>
      rcases wonPair eg p j with c|⟨c,ez,gz⟩
    · exact ⟨A,prizeMove r sub l (by rw [winBoth,winBoth,winBoth,t,b,c]; ring)⟩
    · exact ⟨_,prizeTwo r sub l (by rw [winBoth,winBoth,winBoth,t,b,c]; ring) ha hx w u ⟨az,ez,gz⟩⟩
    · exact ⟨_,prizeTwo r sub l (by rw [winBoth,winBoth,winBoth,t,b,c]; ring) hy ha v w ⟨ay,ey,gy⟩⟩
    · exact ⟨_,prizeFour r sub l (by rw [winBoth,winBoth,winBoth,t,b,c]; ring)
        hy ha hx v w u ⟨ay,ey,gy⟩ ⟨az,ez,gz⟩ (maxTwo f e)⟩
    · exact ⟨_,prizeTwo r sub l (by rw [winBoth,winBoth,winBoth,t,b,c]; ring) hx hy u v ⟨ax,ex,gx⟩⟩
    · exact ⟨_,prizeFour r sub l (by rw [winBoth,winBoth,winBoth,t,b,c]; ring)
        ha hx hy w u v ⟨az,ez,gz⟩ ⟨ax,ex,gx⟩ (maxTwo h i)⟩
    · exact ⟨_,prizeFour r sub l (by rw [winBoth,winBoth,winBoth,t,b,c]; ring)
        hx hy ha u v w ⟨ax,ex,gx⟩ ⟨ay,ey,gy⟩ (maxTwo p j)⟩
    rcases GramSpace.trichotomy f h p e i j with ⟨m,_⟩|m
    · unfold Minus at m; rw [ex,ey,ez] at m; exact absurd m (by decide)
    exact absurd (o _ ax _ ha) m.1

end
end SupportBounds
#print axioms SupportBounds.maxTwo
#print axioms SupportBounds.winBoth
#print axioms SupportBounds.collectPrize

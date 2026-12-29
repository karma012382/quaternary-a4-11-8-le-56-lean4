import QuaternaryA4118.RankCuts.Small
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

def monoPrize (g : TestV) (T : List V) (C : Code) :=
  ∃ A, Prize g T A C ∧ en A ≤ 6*mass A

def clip (i b : Nat) := restr (fun _ => true) (probe i b)

theorem clipEven (i b : Nat) : EvenV (clip i b) := restrEven (fun _ => rfl) _
theorem clipZero (i b : Nat) : clip i b nullV = true := by
  unfold clip restr; rw [divYes (zero _)]; rfl

theorem clipHit (hi : i < 11) {c : Nat} (hc : c < 4) (p : ag x y = 1)
    (a : clip i c (radical x y) = true) : coord i x ≠ c ∧ coord i y ≠ c := by
  have h : Orth (radical x y) (probe i c) := divOf a
  unfold Orth radical at h
  rw [linear,p,probe_eq _ hi hc,probe_eq _ hi hc] at h
  cases q : Nat.beq (coord i x) c <;> cases r : Nat.beq (coord i y) c <;> rw [q,r] at h
  · exact ⟨nbeq_ne q,nbeq_ne r⟩
  · exact absurd h (notTriGap 14 44 (by decide) (by decide))
  · exact absurd h (notTriGap 14 44 (by decide) (by decide))
  exact absurd h (notTriGap 29 88 (by decide) (by decide))

theorem lonePair (h : en A ≤ 6*mass A) (u : Away x A) (v : Away y A) (a : ag x y = 1) :
    en (x::y::A) ≤ 6*mass (x::y::A) := by
  rw [enAdd,enAdd,lsum_cons,a]
  change _ ≤ 6*(mass A+1+1)
  zlin zadd_le_add h (zmul_le_mul_left (by decide : (0:Int) ≤ 2)
    (zadd_le_add (awayCost u) (awayCost v)))

theorem realNN (s : Realized C T t) : 0 ≤ t := by
  induction s with
  | nil => exact zle_refl _
  | skip _ _ _ ih | pair _ _ _ _ _ _ _ _ ih => exact ih
  | tri _ _ _ _ _ _ _ _ _ _ _ _ _ ih => zlin zadd_le_add zzero_le_one ih

theorem singleClip (hc : Valid C) (s : Realized C T t) (hi : i < 11) (k : t ≤ 1) :
    ∃ c : Nat, c < 4 ∧ ∀ j : Nat, j < 4 → (t = 0 ∨ j = c) → monoPrize (clip i j) T C := by
  induction s with
  | nil =>
    refine ⟨0,by decide,fun j _ _ => ⟨[],⟨(fun _ h => nomatch h),⟨0,zle_refl _,zle_refl _⟩,?_,(fun _ _ => zle_refl _)⟩,zle_refl _⟩⟩
    rw [lsum_cons,win,nzO (zero _),lsum_nil]; change (0:Int) = _; ring
  | @skip C B T _ sub vb _ ih =>
    obtain ⟨c,b,y⟩ := ih vb k
    refine ⟨c,b,?_⟩
    intro j hj l
    obtain ⟨A,r,u⟩ := y j hj l
    exact ⟨A,prizeMove r sub (fun _ h => h) rfl,u⟩
  | @pair C B T _ x y f e hx hy sub eq vb _ ih =>
    obtain ⟨c,b,h⟩ := ih vb k
    refine ⟨c,b,?_⟩
    intro j hj a
    obtain ⟨A,r,q⟩ := h j hj a
    have l : ∀ v, v ∈ T → v ∈ both x y T := fun _ h => .tail _ (.tail _ h)
    rcases wonPair (clipEven i j) f e with t|⟨t,n,m⟩
    · exact ⟨A,prizeMove r sub l (by rw [winBoth,t]; ring),q⟩
    have u := apart hc hx sub r.1 (fun p a => by rw [eq]; zlin a y)
    have v := apart hc hy sub r.1 (fun p a => by rw [eq]; zlin a x)
    exact ⟨_,prizeTwo r sub l (by rw [winBoth,t]) hx hy u v ⟨.head _,n,m⟩,lonePair q u v n⟩
  | @tri C B T n x y a f h p e j l hx hy ha sub eq vb tail ih =>
    have n0 : n = 0 := zle_antisymm (by zlin k) (realNN tail)
    refine ⟨coord i x,c_lt x,?_⟩
    intro b hb yb
    have bx := (yb.resolve_left (by rw [n0]; decide)).symm
    have hp : n ≤ 1 := by rw [n0]; decide
    obtain ⟨_,_,o⟩ := ih vb hp
    obtain ⟨A,r,q⟩ := o b hb (.inl n0)
    let X := both x y (both y a (both a x T))
    have z : ∀ v, v ∈ T → v ∈ X := fun _ b => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ b)))))
    have eg := clipEven i b
    rcases wonPair eg f e with t|⟨_,ex,gx⟩
    case inr => exact False.elim ((clipHit hi hb ex gx).1 bx)
    rcases wonPair eg p l with c|⟨_,ez,gz⟩
    case inr => exact False.elim ((clipHit hi hb ez gz).2 bx)
    rcases wonPair eg h j with m|⟨m,ey,gy⟩
    · exact ⟨A,prizeMove r sub z (by rw [winBoth,winBoth,winBoth,t,m,c]; ring),q⟩
    have v := apart hc hy sub r.1 (fun b q => by rw [eq]; zlin zadd_le_add (q x) (q a))
    have w := apart hc ha sub r.1 (fun b q => by rw [eq]; zlin zadd_le_add (q x) (q y))
    exact ⟨_,prizeTwo r sub z (by rw [winBoth,winBoth,winBoth,t,m,c]; ring) hy ha v w
      ⟨.tail _ (.tail _ (.head _)),ey,gy⟩,lonePair q v w ey⟩
end
end RankCuts
#print axioms RankCuts.clipEven
#print axioms RankCuts.clipZero
#print axioms RankCuts.clipHit
#print axioms RankCuts.lonePair
#print axioms RankCuts.realNN
#print axioms RankCuts.singleClip

import QuaternaryA4118.SupportBounds.Joint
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
instance num31k (ρ : List Int) : Reify ρ (31 : Int) (.num 31) ρ := reifyNum ρ 31

variable {e j b : Int} {R : List V}
theorem extendedCenter (h : Forest C p t m e j) (f : Fan C R T) (u : Basis T U)
    (z : e = 0) (s : U.length = 5) (k : p+t+m = 24 ∨ p+t+m = 23) :
    Lit T centerV := by
  rcases silentOr T centerV with g|g
  case inr => exact g
  have o : ∀ q, q ∈ U → Perp q.1 C :=
    fun _ a _ b => u.rows _ a _ (fun _ v => f.properties.1 _ v _ b)
  have i : ∀ q, q ∈ U → ∀ l, l ∈ U → Orth q.1 l.1 :=
    fun _ a _ b => u.rows _ a _ (fun _ v => f.properties.2 _ v _ (o _ b))
  have b := boundQuotient u.good i
  have y := diagonalQuotient u.good i (by rw [s]; decide)
  rw [s] at b y
  have x : Left U centerV := fun _ a => u.rows _ a _ g
  have q : Norm centerV (-1) := by unfold Norm; rw [centerDot]; exact ⟨4,rfl⟩
  have w : Negative (Marked (Left U) centerV) (p+t+m) :=
    (marked_reps h z).mono (fun _ d => ⟨fun _ j => symO (d.1 _ (o _ j)),d.2⟩)
  apply False.elim
  rcases k with r|r
  · rw [r] at w
    exact centerFull 24 (leftClosed U) x q w b rfl (zle_refl _)
  rw [r] at w
  exact centerLine 23 (leftClosed U) x q w b y ⟨11,.inr ⟨rfl,rfl⟩⟩ rfl (zle_refl _)

def Gates (L t e k : Int) : Prop :=
  (25 ≤ k → StripLimit (2*L) t) ∧
  (e = 0 → 23 ≤ k → k ≤ 24 →
    L ≤ 31 ∧ (28 ≤ L → 2*L-8 ≤ 37+3*t) ∧ (30 ≤ L → 2*L-8 ≤ 21+3*t))

theorem mixedGates (s : Pool C T t) (u : Basis T U) (k : (U.length:Int) ≤ 5)
    (l : (T.length:Int) = 2*n+1) (a : Lit T centerV) (y : 28 ≤ n) :
    n ≤ 31 ∧ 2*n-8 ≤ 37+3*t ∧ (30 ≤ n → 2*n-8 ≤ 21+3*t) := by
  have len : 54 ≤ (T.length:Int) := by
    rw [l]; zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) y) (by decide : (54:Int) ≤ 2*28+1)
  obtain ⟨b,x,r⟩ := forceNegative s u k len a
  have h : 2*n-8 ≤ lsum T dark-1 := by rw [totalDark,l]; zlin b
  refine ⟨?_,zle_trans h (x (zle_trans ?_ h)),fun p => zle_trans h (r (zle_trans ?_ h))⟩
  · rcases zle_or_lt n 31 with p|p
    · exact p
    have v : 64 ≤ (T.length:Int) := by
      rw [l]; zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt p)) zzero_le_one
    obtain ⟨w,m,q⟩ := a
    exact absurd (negFive s u k v _ m) q
  · zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) y) (by decide : (48+8:Int) ≤ 2*28)
  zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) p

theorem gates (v : Model C B d b p t m e j D U R T) : Gates (p+3*t) t e D.length := by
  obtain ⟨hc,F,X,f,l,a,w⟩ := makeFan v.rank.parts
  obtain ⟨r,y⟩ := raySelection w
  have s : Pool B X t := ⟨hc,a,f.properties.1,f.signed.sep,r,y⟩
  obtain ⟨V,u⟩ := basis X
  have bound := f.rank v.rank.gramFrame u.good u.rows
  constructor
  · intro h
    have k : (V.length:Int) ≤ 4 := by
      rcases zle_or_lt (V.length:Int) 4 with g|g
      · exact g
      exact absurd (zle_trans (zadd_le_add h (zmul_le_mul_left (by decide) (zadd_one_le_of_lt g))) bound) (by decide)
    have len : 39 ≤ (X.length:Int) := by
      rw [l]; zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) v.dimensions.2.2.2.2)
        (by decide : (39:Int) ≤ 2*20+1)
    have sm : Small B := fun _ hx => by zlin zadd_one_le_of_lt ((v.trace.stats v.valid).2.2.1 _ hx)
    have z := negativeFour hc sm w s.sep u k len
    obtain ⟨H,j⟩ := basis (night X)
    have hk := u.maximal j.good (fun _ q _ p => j.rows _ q _ (fun _ h => p _ (nightMem.mp h).1))
    have b := priceNight s j (zle_trans hk k)
    rw [totalDark,lsum_congr (L:=X) (f:=nz centerV) (g:=fun _ => 0)
      (fun _ h => nzO (z _ h)),lsum_zero,l,show 2*(p+3*t)+1-0-1=2*(p+3*t) by ring] at b
    exact b
  intro z lo hi
  rcases zle_or_lt (p+3*t) 27 with h|h
  · exact ⟨zle_trans h (by decide),fun j => absurd (zle_trans j h) (by decide),
      fun j => absurd (zle_trans j h) (by decide)⟩
  have g := zadd_one_le_of_lt h
  have k : (V.length:Int) ≤ 5 := by
    rcases zle_or_lt (V.length:Int) 5 with q|q
    · exact q
    exact absurd (zle_trans (zadd_le_add lo (zmul_le_mul_left (by decide) (zadd_one_le_of_lt q))) bound) (by decide)
  have n : V.length = 5 := by
    rcases zle_or_lt (V.length:Int) 4 with q|q
    · have o := level4 hc s.rays s.sep u q; rw [l] at o
      exact absurd (zle_trans (zadd_le_add (zmul_le_mul_left (by decide) g) (zle_refl _)) o) (by decide)
    exact Int.ofNat.inj (zle_antisymm k (zadd_one_le_of_lt q))
  have m' : p+t+m = 24 ∨ p+t+m = 23 := by
    have p' := zle_antisymm (v.rank.shortUpper (by rw [z]; decide)) v.rank.upper
    rw [p']
    rcases zle_or_lt (D.length:Int) 23 with q|q
    · exact .inr (zle_antisymm q lo)
    exact .inl (zle_antisymm hi (zadd_one_le_of_lt q))
  obtain ⟨h,b,q⟩ := mixedGates s u k l (extendedCenter v.rank.parts f u z n m') g
  exact ⟨h,fun _ => b,q⟩

end
end SupportBounds
#print axioms SupportBounds.extendedCenter
#print axioms SupportBounds.mixedGates
#print axioms SupportBounds.gates

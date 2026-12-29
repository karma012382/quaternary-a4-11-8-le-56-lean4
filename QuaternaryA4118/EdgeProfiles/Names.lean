import QuaternaryA4118.EdgeProfiles.Parts
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace EdgeProfiles
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}

abbrev Dye := Nat → Nat
def readAt (i : Nat) (f : Dye) (x : W) := f (coord i x)
structure MapOK (C : Code) (i n : Nat) (f : Dye) : Prop where
  c : Col C i
  bound : ∀ u, f u < n
  zero : f (sg C i) = 1
  small : ∀ u, bit (f u) 1 = bit u (sg C i)
  find : ∀ k, 1 < k → k < n → ∃ u, u < 4 ∧ u ≠ sg C i ∧ f u = k ∧ ∀ v, bit (f v) k = bit v u

def delta (u a : Nat) := if a = 0 then (0:Int) else bit u a - bit u 1
def Link (C : Code) (i j : Nat) (f : Dye) (a : Nat) :=
  ∀ v, v < 4 → Y C j i v = 3+delta (f v) a

variable {a b l u v : Nat} {f g : Dye}
theorem MapOK.labEq (h : MapOK C i b f) (x : W) :
    bit (readAt i f x) 1 = lab C x i := by
  unfold readAt; rw [h.small,lab_eq,h.c.one,zone_mul]; rfl

theorem blank (ci : Col C i) : ∃ f, MapOK C i 2 f := by
  refine ⟨fun u => cond (Nat.beq u (sg C i)) 1 0,ci,?_,?_,?_,?_⟩
  · intro u; cases Nat.beq u (sg C i) <;> decide
  · rw [nbeq_refl]; rfl
  · intro u; unfold bit; cases Nat.beq u (sg C i) <;> rfl
  intro k hk h; exact absurd h (Nat.not_lt.mpr hk)

def paint (s a b : Nat) (u : Nat) : Nat :=
  cond (Nat.beq u s) 1 (cond (Nat.beq u a) 2 (cond (Nat.beq u b) 3 0))

theorem color (ci : Col C i) (ha : a < 4) (na : a ≠ sg C i)
    (hb : b < 4) (nb : b ≠ sg C i) :
    MapOK C i (cond (Nat.beq a b) 3 4) (paint (sg C i) a b) ∧
    (∀ u, bit (paint (sg C i) a b u) 2 = bit u a) ∧
    (a ≠ b → ∀ u, bit (paint (sg C i) a b u) 3 = bit u b) := by
  have n : ∀ u, bit (paint (sg C i) a b u) 2 = bit u a := by
    intro u; unfold bit paint
    cases h : Nat.beq u (sg C i) with
    | true => rw [nbeq_eq h,nbeq_false na.symm]; rfl
    | false => cases Nat.beq u a <;> cases Nat.beq u b <;> rfl
  have l : a ≠ b → ∀ u, bit (paint (sg C i) a b u) 3 = bit u b := by
    intro ne u; unfold bit paint
    cases h : Nat.beq u (sg C i) with
    | true => rw [nbeq_eq h,nbeq_false nb.symm]; rfl
    | false =>
      cases z : Nat.beq u a with
      | true => rw [nbeq_eq z,nbeq_false ne]; rfl
      | false => cases Nat.beq u b <;> rfl
  refine ⟨⟨ci,?_,?_,?_,?_⟩,n,l⟩
  · intro u; unfold paint
    cases e : Nat.beq a b with
    | true => rw [nbeq_eq e]; cases Nat.beq u (sg C i) <;> cases Nat.beq u b <;> decide
    | false => cases Nat.beq u (sg C i) <;> cases Nat.beq u a <;> cases Nat.beq u b <;> decide
  · unfold paint; rw [nbeq_refl]; rfl
  · intro u; unfold paint bit
    cases Nat.beq u (sg C i) <;> cases Nat.beq u a <;> cases Nat.beq u b <;> rfl
  intro k hk h
  rcases Nat.eq_or_lt_of_le (show 2 ≤ k from hk) with u|u
  · rw [← u]; exact ⟨a,ha,na,by unfold paint; rw [nbeq_false na,nbeq_refl]; rfl,n⟩
  cases e : Nat.beq a b with
  | true => rw [e] at h; exact absurd h (Nat.not_lt.mpr u)
  | false =>
    rw [e] at h
    have z : k = 3 := Nat.le_antisymm (Nat.le_of_lt_succ h) u
    rw [z]; exact ⟨b,hb,nb,by unfold paint; rw [nbeq_false nb,nbeq_false (nbeq_ne e).symm,nbeq_refl]; rfl,l (nbeq_ne e)⟩

theorem named (top : Top C) (ci : Col C i) (cj : Col C j) (arc : Arc C j i) :
    ∃ u, u < 4 ∧ u ≠ sg C i ∧
      ∀ v, v < 4 → Y C j i v = 3+(bit v u-bit v (sg C i)) := by
  obtain ⟨u,hu,n,l,r⟩ := top.uniqueLarge cj.1 ci.1 arc.ne cj.2 ci.2 arc
  refine ⟨u,hu,n,?_⟩; intro v hv; unfold bit
  cases e : Nat.beq v u with
  | true => rw [nbeq_eq e,nbeq_false n,l]; rfl
  | false =>
    cases z : Nat.beq v (sg C i) with
    | true =>
      rw [nbeq_eq z]
      exact (top.ident cj.1 ci.1 (zle_of_eq arc.symm)).2.2.2.2
    | false => rw [r v hv (nbeq_ne z) (nbeq_ne e)]; rfl

theorem solo (top : Top C) (ci : Col C i) (cj : Col C j) (e : Arc C i j) :
    ∃ f, MapOK C i 3 f ∧ Link C i j f 2 := by
  obtain ⟨u,h,n,z⟩ := named top ci cj e.flip
  obtain ⟨a,b,_⟩ := color ci h n h n
  rw [nbeq_refl] at a
  refine ⟨_,a,?_⟩; intro v hv
  rw [z _ hv,show delta (paint (sg C i) u u v) 2 = bit (paint (sg C i) u u v) 2 -
    bit (paint (sg C i) u u v) 1 from rfl,b,a.small]

def Hub (C : Code) (i j k r : Nat) (f : Dye) :=
  MapOK C i (r+1) f ∧ Link C i j f 2 ∧ Link C i k f r

theorem hub (top : Top C) (s : Fork C i j k) :
    (∃ f, Hub C i j k 2 f) ∨ ∃ f, Hub C i j k 3 f := by
  obtain ⟨u,h,n,z⟩ := named top s.ci s.cj s.e.flip
  obtain ⟨v,l,m,y⟩ := named top s.ci s.ck s.u.flip
  obtain ⟨a,b,c⟩ := color s.ci h n l m
  let f := paint (sg C i) u v
  have g : Link C i j f 2 := by
    intro d hd; change _ = 3+(bit (paint (sg C i) u v d) 2-bit (paint (sg C i) u v d) 1)
    rw [z _ hd,b,a.small]
  cases e : Nat.beq u v with
  | true =>
    rw [e] at a
    refine .inl ⟨f,a,g,?_⟩
    intro d hd; change _ = 3+(bit (paint (sg C i) u v d) 2-bit (paint (sg C i) u v d) 1)
    rw [y _ hd,b,a.small,nbeq_eq e]
  | false =>
    rw [e] at a
    refine .inr ⟨f,a,g,?_⟩
    intro d hd; change _ = 3+(bit (paint (sg C i) u v d) 3-bit (paint (sg C i) u v d) 1)
    rw [y _ hd,c (nbeq_ne e),a.small]
end
end EdgeProfiles
#print axioms EdgeProfiles.MapOK.labEq
#print axioms EdgeProfiles.blank
#print axioms EdgeProfiles.color
#print axioms EdgeProfiles.named
#print axioms EdgeProfiles.solo
#print axioms EdgeProfiles.hub

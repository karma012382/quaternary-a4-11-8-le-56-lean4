import QuaternaryA4118.SupportBounds.Column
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

theorem sepFilter (g : TestV) (s : T.Pairwise Sep) : (lfilter g T).Pairwise Sep := by
  induction T with
  | nil => exact .nil
  | cons v T ih =>
    cases s with
    | cons a b =>
      rw [lfilter]
      cases g v
      · exact ih b
      exact .cons (fun _ h => a _ (mem_lfilter g _ _ h).1) (ih b)

def restr (g : TestV) (P : V) (v : V) := g v && divisible (prodV v P)
theorem restrEven (e : EvenV g) (P : V) : EvenV (restr g P) := by
  intro v; unfold restr; rw [e]
  rcases orthoOr v P with h|h
  · rw [divYes h,divYes ((sameInv _ _).mpr h)]
  have d : ∀ {u : V}, ¬ Orth u P → divisible (prodV u P) = false := by
    intro u n; cases t : divisible (prodV u P)
    · rfl
    exact absurd (divOf t) n
  rw [d h,d (fun a => h ((sameInv _ _).mp a))]

theorem restrMem : v ∈ lfilter (restr g P) T ↔ v ∈ lfilter g T ∧ Orth v P := by
  constructor
  · intro h
    obtain ⟨u,e⟩ := mem_lfilter _ _ _ h
    unfold restr at e
    cases a : g v <;> cases b : divisible (prodV v P) <;> rw [a,b] at e
    all_goals try exact absurd e (by decide)
    exact ⟨mem_lfilter_of _ _ _ u a,divOf b⟩
  intro h
  obtain ⟨u,e⟩ := mem_lfilter _ _ _ h.1
  exact mem_lfilter_of _ _ _ u (by unfold restr; rw [e,divYes h.2]; rfl)

theorem restrLen (g : TestV) (P : V) (T : List V) :
    ((lfilter (restr g P) T).length:Int) + lsum (lfilter g T) (nz P) = ((lfilter g T).length:Int) := by
  rw [lfilter_length,filterSum,lfilter_length,← lsum_add]
  apply lsum_congr'; intro v; unfold restr nz
  cases g v <;> cases divisible (prodV v P) <;> decide

theorem chooseUniform (X : List V) (P : V) :
    Uniform X P ∨ (Lit X P ∧ ∃ v, v ∈ X ∧ ¬ Orth v centerV ∧ Orth v P) := by
  rcases silentOr X P with h|h
  · exact .inl (.inl (fun _ m _ => h _ m))
  suffices (∀ v, v ∈ X → ¬ Orth v centerV → ¬ Orth v P) ∨
      (∃ v, v ∈ X ∧ ¬ Orth v centerV ∧ Orth v P) from
    this.elim (fun l => .inl (.inr l)) (fun l => .inr ⟨h,l⟩)
  clear h
  induction X with
  | nil => exact .inl (fun _ h => nomatch h)
  | cons v X ih =>
    rcases ih with l|⟨u,m,n,o⟩
    case inr => exact .inr ⟨u,.tail _ m,n,o⟩
    have k : (¬ Orth v centerV → ¬ Orth v P) ∨ (¬ Orth v centerV ∧ Orth v P) := by
      rcases orthoOr v centerV with a|a
      · exact .inl (fun e => absurd a e)
      rcases orthoOr v P with b|b
      · exact .inr ⟨a,b⟩
      exact .inl (fun _ => b)
    rcases k with t|⟨m,n⟩
    · left; intro w hw; cases hw with
      | head => exact t
      | tail _ d => exact l _ d
    exact .inr ⟨_,.head _,m,n⟩

theorem twoSlots (r : Rays C X) (h : v ∈ X) (hi : i < 11) :
    S 4 (fun b => nz (probe i b) v) ≤ 2 := by
  rcases r v h with u|⟨x,y,_,_,f,e,l⟩
  · rw [S_eq_zero (fun _ _ => nzO (u _))]; decide
  have a := S_le (n:=4) (f:=fun b => nz (probe i b) v)
    (g:=fun b => ind (Nat.beq (coord i x) b)*1+ind (Nat.beq (coord i y) b)*1) (by
      intro b hb
      cases p : Nat.beq (coord i x) b <;> cases q : Nat.beq (coord i y) b
      · have u : Orth (radical x y) (probe i b) := by
          unfold Orth radical; rw [linear,probe_eq _ hi hb,probe_eq _ hi hb,p,q,ind_false]
          exact ⟨0,by ring⟩
        rw [nzO ((l _).mpr u)]; decide
      all_goals exact zle_trans (nzBounds _ _).2 (by decide))
  rw [S_add,S_beq' (c_lt x) (fun _ => 1),S_beq' (c_lt y) (fun _ => 1)] at a
  exact a

theorem allSlots (r : Rays C X) (h : nullV ∈ X) (hi : i < 11) :
    S 4 (fun b => lsum X (nz (probe i b))) + 2 ≤ 2*(X.length:Int) := by
  have k := singleNN h (f:=fun v => 2-S 4 (fun b => nz (probe i b) v))
    (fun _ hv => zsub_nonneg (twoSlots r hv hi))
  rw [S_eq_zero (f:=fun b => nz (probe i b) nullV) (fun _ _ => nzO (zero _)),
    lsum_sub,lsum_const,lsum_S] at k
  zlin k

end
end SupportBounds
#print axioms SupportBounds.sepFilter
#print axioms SupportBounds.restrEven
#print axioms SupportBounds.restrMem
#print axioms SupportBounds.restrLen
#print axioms SupportBounds.chooseUniform
#print axioms SupportBounds.twoSlots
#print axioms SupportBounds.allSlots

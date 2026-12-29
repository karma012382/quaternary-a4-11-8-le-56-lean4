import QuaternaryA4118.SliceBounds.Level
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace SliceBounds
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}


variable {T X R : List V} {U : List PV} {P : V} {a : Nat → Nat} {y : W}

theorem silentOr (T : List V) (P : V) : (∀ v, v ∈ T → Orth v P) ∨ Lit T P := by
  induction T with
  | nil => exact .inl (fun _ h => nomatch h)
  | cons v T ih =>
    rcases orthoOr v P with f|f
    case inr => exact .inr ⟨_,.head _,f⟩
    rcases ih with t|⟨u,h,l⟩
    · left; intro x hx; cases hx with
      | head => exact f
      | tail _ h => exact t _ h
    exact .inr ⟨_,.tail _ h,l⟩

theorem spanCut (r : Rays C T) (g : Basis T U) (k : (U.length:Int) ≤ n+1)
    (l : Level C n m) (s : X.Pairwise Sep) (sub : ∀ v, v ∈ X → v ∈ T)
    (o : ∀ v, v ∈ X → Orth v P) (p : m < (X.length:Int)) :
    ∀ v, v ∈ T → Orth v P := by
  rcases silentOr T P with f|f
  · exact f
  obtain ⟨D,d⟩ := basis X
  exact False.elim (znot_lt_of_le (l (fun _ h => r _ (sub _ h)) s d
    (by zlin zle_trans (restrictRank g d sub o f) k)) p)

theorem omitAt (r : Rays C T) (s : T.Pairwise Sep) (g : Basis T U)
    (k : (U.length:Int) ≤ n+1) (l : Level C n m) (p : 2*m < (T.length:Int))
    (hi : i < 11) : ∃ b, b < 4 ∧ ∀ v, v ∈ T → Orth v (probe i b) := by
  have u : ∀ v, v ∈ T → ∃ a c, a < 4 ∧ c < 4 ∧
      ∀ b, b < 4 → b ≠ a → b ≠ c → Orth v (probe i b) := by
    intro v h
    rcases r _ h with z|⟨x,y,_,_,_,_,f⟩
    · exact ⟨0,0,by decide,by decide,fun _ _ _ _ => z _⟩
    refine ⟨coord i x,coord i y,c_lt x,c_lt y,?_⟩
    intro c hc n m
    apply (f _).mpr
    unfold Orth radical
    rw [linear,probe_eq _ hi hc,probe_eq _ hi hc,nbeq_false n.symm,nbeq_false m.symm,ind_false]
    exact ⟨0,by ring⟩
  obtain ⟨X,q,t⟩ := fourQuiet s u
  have y : S 4 (fun _ => m) < S 4 (fun b => ((X b).length:Int)) := by
    rw [S_const,show (↑(4:Nat):Int)=4 by rfl]
    apply zlt_of_add_one_le
    zlin zadd_le_add t (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt p)) zzero_le_one)
  obtain ⟨b,hb,d⟩ := some_lt y
  obtain ⟨s,w⟩ := q b hb
  exact ⟨_,hb,spanCut r g k l s (fun _ h => (w _ h).1) (fun _ h => (w _ h).2) d⟩

theorem omitAll (r : Rays C T) (s : T.Pairwise Sep) (g : Basis T U)
    (k : (U.length:Int) ≤ n+1) (l : Level C n m) (p : 2*m < (T.length:Int)) :
    ∃ b, (∀ i, i < 11 → b i < 4) ∧ Missing T b := by
  have h : ∀ n, n ≤ 11 → ∃ b : Nat → Nat,
      ∀ i, i < n → b i < 4 ∧ ∀ v, v ∈ T → Orth v (probe i (b i)) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨fun _ => 0,fun _ e => absurd e (Nat.not_lt_zero _)⟩
    | succ n ih =>
      intro hn
      obtain ⟨b,w⟩ := ih (Nat.le_of_succ_le hn)
      obtain ⟨a,u⟩ := omitAt r s g k l p (i:=n) hn
      refine ⟨fun i => cond (Nat.beq i n) a (b i),?_⟩
      intro i hi
      dsimp only
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
      · rw [e,nbeq_refl]; exact u
      · rw [nbeq_false (Nat.ne_of_lt e)]; exact w i e
  obtain ⟨b,w⟩ := h 11 (Nat.le_refl _)
  exact ⟨b,fun i hi => (w _ hi).1,fun i hi => (w _ hi).2⟩

def cleanWord (a : Nat → Nat) (x : W) := decide (outside a x = 11)
theorem cleanMiss (h : cleanWord a x = true) (hi : i < 11) : coord i x ≠ a i := by
  have t : outside a x = 11 := of_decide_eq_true h
  unfold GramSpace.outside at t
  rw [S_sub,S_const] at t
  intro e
  have u := ssingle hi (fun j => ind (Nat.beq (coord j x) (a j))) (fun _ _ => ind_nonneg _)
  rw [e,nbeq_refl,ind_true] at u
  change 11*1-_ = (11:Int) at t
  exact absurd (show (1:Int) ≤ 0 by zlin zadd_le_add u (zle_of_eq t.symm)) (by decide)

theorem cleanMoment (h : ∀ x, x ∈ A → cleanWord a x = true) (ha : ∀ i, i < 11 → a i < 4)
    (hi : i < 11) : mass A * mass A ≤ 3 * collision A i := by
  have z : size A i (a i) = 0 := by
    rw [size_occ]; unfold occB
    rw [lsum_congr (g:=fun _ => 0) (fun x hx => by rw [nbeq_false (cleanMiss (h x hx) hi)]; rfl),lsum_zero]
  have e := S_nonneg (n:=4) (f:=fun b => 9*(size A i b*size A i b)-6*mass A*size A i b+
    (mass A*mass A-ind (Nat.beq b (a i))*(mass A*mass A))) (by
      intro b _
      cases u : Nat.beq b (a i) with
      | true => rw [ind_true,nbeq_eq u,z]; exact zle_of_eq (by ring)
      | false => rw [ind_false]; zlin zsq_nonneg (3*size A i b-mass A))
  rw [S_add,S_sub,S_mul,S_mul,size_sq,size_sum,S_sub,S_const,S_beq (ha _ hi),show (↑(4:Nat):Int)=4 by rfl] at e
  apply zle_of_mul_le_mul_left (by decide : (0:Int)<3)
  zlin e

theorem cleanPrice (hc : Valid A) (h : ∀ x, x ∈ A → cleanWord a x = true)
    (ha : ∀ i, i < 11 → a i < 4) : 4*mass A + 2*localLoss A ≤ 3*25 := by
  have k := S_le (n:=11) (fun _ hi => cleanMoment h ha hi)
  rw [S_const,S_mul,show (↑(11:Nat):Int)=11 by rfl] at k
  rw [loss_eq hc]
  apply zle_of_mul_le_mul_left (by decide : (0:Int)<3)
  zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) k) (zsq_nonneg (2*mass A-15))
end
end SliceBounds
#print axioms SliceBounds.silentOr
#print axioms SliceBounds.spanCut
#print axioms SliceBounds.omitAt
#print axioms SliceBounds.omitAll
#print axioms SliceBounds.cleanMiss
#print axioms SliceBounds.cleanMoment
#print axioms SliceBounds.cleanPrice

import QuaternaryA4118.GramSpace.Rank
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace GramSpace
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling
noncomputable section

def Quiet (T : List V) (i b : Nat) (X : List V) :=
  X.Pairwise Sep ∧ ∀ v, v ∈ X → v ∈ T ∧ Orth v (probe i b)

theorem support {C : Code} {R T : List V} (f : Fan C R T) {v : V} (h : v ∈ T)
    {i : Nat} (hi : i < 11) : ∃ a c, a < 4 ∧ c < 4 ∧
    ∀ b, b < 4 → b ≠ a → b ≠ c → Orth v (probe i b) := by
  obtain ⟨u,g,t⟩ := f.signed.src _ h
  rcases f.desc _ g with rfl|⟨x,y,_,_,rfl⟩
  · exact ⟨0,0,by decide,by decide,fun _ _ _ _ => orth_side t (by
      unfold Orth; rw [null_left]; exact ⟨0,rfl⟩)⟩
  refine ⟨coord i x,coord i y,c_lt x,c_lt y,?_⟩
  intro b hb a c
  apply orth_side t
  unfold Orth radical
  rw [linear,probe_eq _ hi hb,probe_eq _ hi hb,nbeq_false a.symm,nbeq_false c.symm,ind_false]
  exact ⟨0,by ring⟩

theorem fourQuiet {T : List V} (s : T.Pairwise Sep) {i : Nat}
    (h : ∀ v, v ∈ T → ∃ a c, a < 4 ∧ c < 4 ∧
    ∀ b, b < 4 → b ≠ a → b ≠ c → Orth v (probe i b)) :
    ∃ X : Nat → List V, (∀ b, b < 4 → Quiet T i b (X b)) ∧
      2*(T.length:Int) ≤ S 4 (fun b => ((X b).length:Int)) := by
  induction T with
  | nil => exact ⟨fun _ => [],fun _ _ => ⟨.nil,fun _ g => nomatch g⟩,by decide⟩
  | cons v T ih =>
    cases s with
    | cons u l =>
      obtain ⟨X,q,k⟩ := ih l (fun _ t => h _ (.tail _ t))
      obtain ⟨a,c,ha,hc,z⟩ := h v (.head _)
      let Y := fun b => cond (Nat.beq b a || Nat.beq b c) (X b) (v::X b)
      refine ⟨Y,?_,?_⟩
      · intro b hb
        obtain ⟨sep,m⟩ := q b hb
        have r : Quiet (v::T) i b (X b) := ⟨sep,fun _ g => ⟨.tail _ (m _ g).1,(m _ g).2⟩⟩
        unfold Y
        cases e : Nat.beq b a <;> cases d : Nat.beq b c
        · refine ⟨.cons (fun _ g => u _ (m _ g).1) sep,?_⟩
          intro w hw
          change w ∈ v::X b at hw
          cases hw with
          | head => exact ⟨.head _,z _ hb (nbeq_ne e) (nbeq_ne d)⟩
          | tail _ g => exact r.2 _ g
        all_goals exact r
      · have r : ∀ b, b < 4 → ((X b).length:Int)+1-ind (Nat.beq b a)*1-ind (Nat.beq b c)*1 ≤
            ((Y b).length:Int) := by
          intro b _
          unfold Y
          cases Nat.beq b a <;> cases Nat.beq b c <;>
            simp only [Bool.false_or,Bool.true_or,Bool.cond_true,Bool.cond_false,ind_false,ind_true,
              List.length_cons,Int.natCast_succ]
          · exact zle_of_eq (by ring)
          · exact zle_of_eq (by ring)
          · exact zle_of_eq (by ring)
          · zlin zzero_le_one
        have b := S_le r
        rw [S_sub,S_sub,S_add,S_const,S_beq ha,S_beq hc,show (↑(4:Nat):Int)=4 by rfl] at b
        rw [List.length_cons,Int.natCast_succ]
        zlin zadd_le_add k b

theorem missingAt {C : Code} {R T : List V} (f : Fan C R T) {D : List PV}
    (d : Basis T D) (k : (D.length:Int) ≤ 4) (m : 55 ≤ (T.length:Int))
    {i : Nat} (hi : i < 11) : ∃ b, b < 4 ∧ ∀ v, v ∈ T → Orth v (probe i b) := by
  obtain ⟨X,q,t⟩ := fourQuiet f.signed.sep (fun _ h => support f h hi)
  have y : ∃ b, b < 4 ∧ 28 ≤ ((X b).length:Int) := by
    have a : ∀ n, (∀ b, b < n → ((X b).length:Int) ≤ 27) ∨ ∃ b, b < n ∧ 28 ≤ ((X b).length:Int) := by
      intro n
      induction n with
      | zero => exact .inl (fun _ h => absurd h (Nat.not_lt_zero _))
      | succ n ih =>
        rcases ih with l|⟨b,h,e⟩
        · rcases zle_or_lt ((X n).length:Int) 27 with r|r
          · left; intro b hb
            rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hb) with e|e
            · rw [e]; exact r
            · exact l b e
          · exact .inr ⟨_,Nat.lt_succ_self _,zadd_one_le_of_lt r⟩
        exact .inr ⟨_,Nat.lt_succ_of_lt h,e⟩
    rcases a 4 with p|p
    · have h := S_le p
      rw [S_const] at h
      exact absurd (zle_trans (zmul_le_mul_left (by decide : (0:Int) ≤ 2) m)
        (zle_trans t h)) (by decide)
    exact p
  obtain ⟨b,hb,p⟩ := y
  obtain ⟨s,w⟩ := q b hb
  exact ⟨_,hb,d.spanFrom (n:=3) k s (fun _ g => (w _ g).1) (fun _ g => (w _ g).2) p⟩

theorem missing {C : Code} {R T : List V} (f : Fan C R T) {D : List PV}
    (d : Basis T D) (k : (D.length:Int) ≤ 4) (m : 55 ≤ (T.length:Int)) :
    ∃ b, (∀ i, i < 11 → b i < 4) ∧ Missing T b := by
  have h : ∀ n, n ≤ 11 → ∃ b : Nat → Nat,
      ∀ i, i < n → b i < 4 ∧ ∀ v, v ∈ T → Orth v (probe i (b i)) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨fun _ => 0,fun _ e => absurd e (Nat.not_lt_zero _)⟩
    | succ n ih =>
      intro hn
      obtain ⟨b,g⟩ := ih (Nat.le_of_succ_le hn)
      obtain ⟨a,u⟩ := missingAt f d k m (i:=n) hn
      refine ⟨fun i => cond (Nat.beq i n) a (b i),?_⟩
      intro i hi
      dsimp only
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
      · rw [e,nbeq_refl]; exact u
      · rw [nbeq_false (Nat.ne_of_lt e)]; exact g i e
  obtain ⟨b,g⟩ := h 11 (Nat.le_refl _)
  exact ⟨b,fun i hi => (g _ hi).1,fun i hi => (g _ hi).2⟩
end
end GramSpace
#print axioms GramSpace.support
#print axioms GramSpace.fourQuiet
#print axioms GramSpace.missingAt
#print axioms GramSpace.missing

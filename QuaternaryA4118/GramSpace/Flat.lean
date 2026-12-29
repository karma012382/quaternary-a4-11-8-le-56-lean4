import QuaternaryA4118.GramSpace.Discriminant
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace GramSpace
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling
noncomputable section

theorem oneRep {C B : Code} {p t m e j : Int} (hc : Valid C)
    (h : Piece C B p t m e j) (z : e = 0) :
    p+t+m = 1 ∧ Sub B C ∧ ∃ x, x ∈ C ∧ Perp (liftW x) B := by
  cases h with
  | pair w =>
    obtain ⟨_,hx,_⟩ := w.next
    exact ⟨rfl,fun _ k => subDrop (w.sub _ k),_,hx,w.out hc⟩
  | tri u _ => exact ⟨rfl,u.sub,_,u.xC,u.ox⟩
  | @tail n r j c _ _ _ _ =>
    cases c with
    | @path x B n w =>
      have a : (n:Int) = 0 := by lin_eq z
      have u := Int.ofNat.inj (show (n:Int) = (↑(0:Nat):Int) from a)
      rw [u] at w ⊢
      have hx : x ∈ C := by cases w with | stop hx _ => exact hx
      exact ⟨rfl,fun _ k => subDrop (w.sub _ k),_,hx,w.out hc⟩
    | @cycle _ _ _ n _ _ _ _ _ _ =>
      simp only [Int.natCast_succ] at z
      exact absurd (show (3:Int) ≤ 0 by zlin zadd_le_add (znn_ofNat n) (zle_of_eq z)) (by decide)

theorem Forest.negative {C : Code} {p t m e j : Int} (h : Forest C p t m e j) (z : e = 0) :
    Negative (InSpace C) (p+t+m) := by
  induction h with
  | nil => exact .nil
  | @cons C B p t m e j a b c d u hc h r ih =>
    have i := h.nn.2.2.2.1
    have l := r.totals.nn.2.2.2.1
    have e0 := zle_antisymm (show e ≤ 0 by zlin zadd_le_add l (zle_of_eq z)) i
    obtain ⟨one,s,x,hx,o⟩ := oneRep hc h.shape e0
    have k := ih (zle_antisymm (by zlin zadd_le_add i (zle_of_eq z)) l)
    rw [show p+a+(t+b)+(m+c) = p+t+m+(a+b+c) by ring,one]
    refine .cons (fromWord hx) ?_ (k.mono (fun _ v => ⟨fun _ q => v _ (fun _ y => q _ (s _ y)),symO (v _ o)⟩))
    unfold Norm; rw [wdot,ag,ag_self]
    exact ⟨15,rfl⟩

theorem smallGain {C B : Code} {p t m e j : Int} (hc : Valid C) (h : Block C B p t m e j)
    (sm : e ≤ 3) : Gain C B (p+t+m) := by
  intro D F
  rcases zle_or_lt e 2 with a|a
  · have g := h.edges
    have b := h.nn.2.2.2.2
    have z : j = 0 := by
      rcases zle_or_lt j 0 with k|k
      · exact zle_antisymm k b
      exact absurd (zle_trans (zmul_le_mul_left (by decide : (0:Int) ≤ 3) (zadd_one_le_of_lt k))
        (zle_trans g a)) (by decide)
    rw [show p+t+m=p+t+m-j by rw [z]; ring]
    exact h.pivots F
  have eq := zle_antisymm sm (show 3 ≤ e from zadd_one_le_of_lt a)
  cases h.shape with
  | pair => exact absurd eq (by decide)
  | tri => exact absurd eq (by decide)
  | @tail n r j c ok _ _ _ =>
    cases c with
    | @path x B n w =>
      have b := Int.ofNat.inj (show (n:Int) = (↑(3:Nat):Int) by
        change (n:Int) = 3; lin_eq eq)
      rw [b] at w ⊢; exact short4 w hc F
    | @cycle x y B n hx d hy g w z =>
      simp only [Int.natCast_succ] at eq
      have b := Int.ofNat.inj (show (n:Int) = (↑(0:Nat):Int) by change (n:Int) = 0; lin_eq eq)
      rw [b] at ok ⊢
      obtain ⟨_,_,_,v,k⟩ := ok.1 rfl rfl
      rcases v.dichotomy with ⟨i,_⟩|⟨_,i⟩
      · exact False.elim (k i)
      exact i F

theorem Forest.small {C : Code} {p t m e j : Int} (h : Forest C p t m e j) (z : e ≤ 3) :
    ∃ D, Frame C C D ∧ (D.length:Int) = p+t+m := by
  induction h with
  | nil => exact ⟨[],⟨True.intro,(fun _ g => nomatch g),(fun _ g => nomatch g)⟩,rfl⟩
  | cons hc h r ih =>
    obtain ⟨D,l,g⟩ := ih (by zlin zadd_le_add z h.nn.2.2.2.1)
    obtain ⟨L,k,i⟩ := smallGain hc h (by zlin zadd_le_add z r.totals.nn.2.2.2.1) l
    exact ⟨L,k,by rw [i,g]; ring⟩

variable {C : Code} {p t m e j : Int} {D U : List PV} {R T : List V}

theorem RankData.orth (a : RankData C p t m e j D U R T) :
    ∀ q, q ∈ U → Perp q.1 C :=
  fun _ h _ hx => a.isoBasis.rows _ h _ (fun _ hv => a.fan.properties.1 _ hv _ hx)

theorem RankData.iso (a : RankData C p t m e j D U R T) :
    ∀ q, q ∈ U → ∀ l, l ∈ U → Orth q.1 l.1 :=
  fun _ h _ f => a.isoBasis.rows _ h _ (fun _ hv => a.fan.properties.2 _ hv _ (a.orth _ f))

theorem RankData.flat (a : RankData C p t m e j D U R T) (h : e ≤ 3) :
    p+t+m+2*(U.length:Int) ≤ 34 := by
  obtain ⟨L,l,v⟩ := a.parts.small h
  rw [← v]; exact a.fan.rank l a.isoBasis.good a.isoBasis.rows

theorem RankData.det (a : RankData C p t m e j D U R T) (h : e = 0)
    (u : (U.length:Int) ≤ 16) (eq : p+t+m+2*(U.length:Int) = 34)
    (w : Wrong (p+t+m) (disc U.length)) : False := by
  have n := (a.parts.negative h).mono (Q:=Left U) (fun _ hv _ hq => symO (hv _ (a.orth _ hq)))
  have k := diagonalQuotient a.isoBasis.good a.iso u
  have b := boundQuotient a.isoBasis.good a.iso
  rw [show 34-2*(U.length:Int) = p+t+m by lin_eq eq.symm] at k b
  exact determinant (leftClosed U) n b k w
end
end GramSpace
#print axioms GramSpace.oneRep
#print axioms GramSpace.Forest.negative
#print axioms GramSpace.smallGain
#print axioms GramSpace.Forest.small
#print axioms GramSpace.RankData.orth
#print axioms GramSpace.RankData.iso
#print axioms GramSpace.RankData.flat
#print axioms GramSpace.RankData.det

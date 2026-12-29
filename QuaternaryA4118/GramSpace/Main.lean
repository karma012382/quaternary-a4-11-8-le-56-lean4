import QuaternaryA4118.GramSpace.Window
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace GramSpace
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling
noncomputable section

variable {C B : Code} {d b p t m e j k s : Int} {D U : List PV} {R T : List V}

structure Model (C B : Code) (d b p t m e j : Int) (D U : List PV) (R T : List V) : Prop where
  valid : Valid C
  mass57 : mass C = 57
  no : No16 C
  charges : Charges C
  trace : Peel 3 C B d b
  rank : RankData B p t m e j D U R T
  ledger : Census C d b p t m e j D.length U.length
  pressure : 84+2*b ≤ count C
  ceiling : count C ≤ 108
  dimensions : 4 ≤ (U.length:Int) ∧ (U.length:Int) ≤ 6 ∧ 20 ≤ (D.length:Int) ∧
    (D.length:Int) ≤ 26 ∧ 20 ≤ p+3*t
  missingBound : (U.length:Int) ≤ 4 → 27 ≤ p+3*t → 2*p+3*t ≤ 52
  diag : Diag (Left U) (34-2*(U.length:Int)) (disc U.length)
  ceilingQuot : Bounded (Left U) (34-2*(U.length:Int))
  loss : 0 ≤ p+t+m-(D.length:Int) ∧ 3*(p+t+m-(D.length:Int)) ≤ m ∧
    3*(p+t+m-(D.length:Int)) ≤ e

theorem Model.flatFull (v : Model C B d b p t m e j D U R T) (z : e = 0)
    (full : (D.length:Int)+2*(U.length:Int) = 34) : (U.length:Int) = 5 ∧ (D.length:Int) = 24 := by
  have a := v.rank
  have f := zle_antisymm (a.shortUpper (by rw [z]; decide)) a.upper
  have r : ¬ Wrong (p+t+m) (disc U.length) :=
    a.det z (zle_trans v.dimensions.2.1 (by decide)) (by rw [f]; exact full)
  rw [f] at r
  have u : (U.length:Int) = 5 := by
    rcases zle_or_lt (U.length:Int) 4 with h|h
    · have q : U.length = 4 := Int.ofNat.inj (zle_antisymm h v.dimensions.1)
      rw [q] at full r
      exact False.elim (r ⟨13,.inl ⟨by change (D.length:Int)+2*4 = 34 at full; lin_eq full,rfl⟩⟩)
    rcases zle_or_lt (U.length:Int) 5 with g|g
    · exact zle_antisymm g (zadd_one_le_of_lt h)
    have q : U.length = 6 := Int.ofNat.inj (zle_antisymm v.dimensions.2.1 (zadd_one_le_of_lt g))
    rw [q] at full r
    exact False.elim (r ⟨11,.inl ⟨by change (D.length:Int)+2*6 = 34 at full; lin_eq full,rfl⟩⟩)
  rw [u] at full
  exact ⟨u,by lin_eq full⟩

theorem modelAfter (hc : Valid C) (hm : mass C = 57) (pe : Peel 3 C B d b) :
    ∃ p t m e j D U R T, Model C B d b p t m e j D U R T := by
  have hn := no16_of_gap hc hm gap16_closed
  obtain ⟨p,t,m,e,j,D,U,R,T,a,h⟩ := afterPeel hc hm hn pe
  have g := upper108 hc hm
  have w := window h g
  have l := maxSix hc hm hn pe a h
  have r := zmul_le_mul_left (by decide : (0:Int) ≤ 3) h.lower
  exact ⟨_,_,_,_,_,_,_,_,_,hc,hm,hn,Peeling.charges hc hm hn,pe,a,h,strict h a,g,
    ⟨w.1,l,w.2.2⟩,missingDim hc hm hn pe a,diagonalQuotient a.isoBasis.good a.iso
      (zle_trans l (by decide)),boundQuotient a.isoBasis.good a.iso,
    by zlin a.upper,by zlin zadd_le_add r h.points,by zlin zadd_le_add r h.edges⟩

theorem model57 (hc : Valid C) (hm : mass C = 57) :
    ∃ B d b p t m e j D U R T, Model C B d b p t m e j D U R T := by
  obtain ⟨B,d,b,h⟩ := Peeling.peel 3 C.length hc (zle_refl _)
  exact ⟨_,_,_,modelAfter hc hm h⟩

def LowBand := ∀ C B d b p t m e j D U R T, Model C B d b p t m e j D U R T →
  count C ≤ 104 → False

def Band106 := ∀ C B d b p t m e j D U R T, Model C B d b p t m e j D U R T →
  count C = 106 → (∃ o, o ∈ C ∧ (∀ x, x ∈ C → tx C x ≤ tx C o) ∧
  Profile106 (cc C) (W2 C) (tx C o)) → False

abbrev Branch := Code → Code → Int → Int → Int → Int → Int → Int → Int → Int → Int → List V → Prop

def At108 (P : Branch) := ∀ C B d b p t m e j D U R T, Model C B d b p t m e j D U R T →
  count C = 108 → Border108 C → Center108 C → Border C d b p t m e j D.length U.length →
  P C B d b p t m e j D.length U.length T → False

def Four108 := At108 (fun _ _ _ _ p t _ _ _ _ s _ => DimFour s (p+3*t))
def Long108 := At108 (fun _ _ _ _ p t _ e _ k s T => Long e k s (p+3*t) T)
def Wide108 := At108 (fun C _ d b p t m e _ k s _ => cc C = 6 ∧ Wide d b m e k s (p+3*t))
def Tail108 := At108 (fun C _ d b p t m e _ k s _ => cc C = 6 ∧ Tail d b m e k s (p+3*t))
def Seven108 := At108 (fun C B d b p t m e j k s T => cc C = 6 ∧ Short C B d b p t m e j k s T)

def HighBand := Four108 ∧ Long108 ∧ Wide108 ∧ Tail108 ∧ Seven108
def Residual := LowBand ∧ Band106 ∧ HighBand

theorem edge108_of_high (f : HighBand) : Edge108 := by
  intro C hc hm _ _ g r u
  obtain ⟨B,d,b,p,t,m,e,j,D,U,R,T,v⟩ := model57 hc hm
  have h := makeBorder hc v.trace g u v.ledger v.rank
  have run : ∀ P : Branch, At108 P → P C B d b p t m e j D.length U.length T → False :=
    fun _ l => l _ _ _ _ _ _ _ _ _ _ _ _ _ v g r u h
  rcases route108 hc v.trace u v.rank h with y|y|⟨x,y⟩
  · exact run _ f.1 y
  · exact run _ f.2.1 y
  rcases y with a|a|a
  · exact run _ f.2.2.1 ⟨x,a⟩
  · exact run _ f.2.2.2.1 ⟨x,a⟩
  exact run _ f.2.2.2.2 ⟨x,a⟩

theorem remaining_of_residual (f : Residual) : Peeling.Remaining := by
  refine ⟨?_,?_,edge108_of_high f.2.2⟩
  · intro C hc hm _ _ g
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,v⟩ := model57 hc hm
    exact f.1 _ _ _ _ _ _ _ _ _ _ _ _ _ v g
  intro C hc hm _ _ g r
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,v⟩ := model57 hc hm
  exact f.2.1 _ _ _ _ _ _ _ _ _ _ _ _ _ v g r

theorem residual_iff_remaining : Residual ↔ Peeling.Remaining := by
  refine ⟨remaining_of_residual,fun f => ?_⟩
  have h : ∀ P, At108 P := fun _ C _ _ _ _ _ _ _ _ _ _ _ _ v g r u _ _ =>
    f.2.2 C v.valid v.mass57 v.no v.charges g r u
  exact ⟨fun C _ _ _ _ _ _ _ _ _ _ _ _ v => f.1 C v.valid v.mass57 v.no v.charges,
    fun C _ _ _ _ _ _ _ _ _ _ _ _ v => f.2.1 C v.valid v.mass57 v.no v.charges,
    h _,h _,h _,h _,h _⟩

theorem a4_11_8_le_56_of_residual (f : Residual) : AqIV.IsUB 4 11 8 56 :=
  Peeling.a4_11_8_le_56_of_remaining (remaining_of_residual f)

end
end GramSpace
#print axioms GramSpace.Model.flatFull
#print axioms GramSpace.modelAfter
#print axioms GramSpace.model57
#print axioms GramSpace.edge108_of_high
#print axioms GramSpace.remaining_of_residual
#print axioms GramSpace.residual_iff_remaining
#print axioms GramSpace.a4_11_8_le_56_of_residual

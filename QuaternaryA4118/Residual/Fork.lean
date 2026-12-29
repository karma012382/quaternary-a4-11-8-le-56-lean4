import QuaternaryA4118.Residual.Positive
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 200000
namespace Residual
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles SliceBounds SupportBounds RankCuts
noncomputable section
variable {C A B : Code} {i b : Nat} {o x y : W} {m p n d t w q r z : Int}
variable {T X Y R : List V} {D U : List PV} {P v : V} {f : Mask} {g : TestV}
variable {e j b : Int}



def Fork (B : Code) (i : Nat) (L : List Nat) :=
  i < 11 ∧ ∃ x y z, x ∈ B ∧ y ∈ B ∧ z ∈ B ∧
    Far 8 x z ∧ Far 8 y z ∧ ag x z = 2 ∧ ag y z = 2 ∧
    coord i x ≠ coord i y ∧ coord i x ≠ coord i z ∧ coord i y ≠ coord i z ∧
    ∀ j, j ∈ L → coord j x = coord j z ∧ coord j y = coord j z

def Chain (B : Code) : List Nat → Prop
  | [] => True
  | i::L => Fork B i L ∧ Chain B L

def Targets (L : List Nat) (v : V) :=
    v = centerV ∨ ∃ i b, i ∈ L ∧ i < 11 ∧ b < 4 ∧ v = probe i b

theorem twoIrr (h : ag x y = 2) : irr x y = 1 := by
  have e := Int.ofNat.inj (show (ag2 x y:Int) = (↑(2:Nat):Int) from h)
  unfold irr; rw [e]; rfl

theorem quietMatch {L : List Nat} (k : ag x y = 2) (a : ∀ j, j ∈ L → coord j x = coord j y)
    (l : Targets L P) : Orth (radical x y) P := by
  rcases l with rfl|⟨i,b,u,h,t,rfl⟩
  · exact centerZero k
  unfold Orth radical
  rw [linear,k,probe_eq _ h t,probe_eq _ h t,a _ u]
  exact ⟨44*ind (Nat.beq (coord i y) b),by ring⟩

theorem allSpan (v : Model C B d b p t m e j D U R T) (hx : x ∈ B) (hy : y ∈ B)
    (f : Far 8 x y) (e : irr x y = 1) : Span T (radical x y) := by
  intro P q
  have r : Rays B [radical x y] := by
    intro w hw
    cases hw with
    | head => exact .inr ⟨_,_,hx,hy,f,e,fun _ => Iff.rfl⟩
    | tail _ i => nomatch i
  exact exhaustive (v.trace.stats v.valid).1 (raySelection v.rank.origins).1
    v.rank.fan.signed.sep (complete v) q r _ (.head _)

theorem chainRank (v : Model C B d b p t m e j D U R T) (L : List Nat) (c : Chain B L) :
    ∃ F : List PV, Ladder prodV F ∧ (∀ w, w ∈ F → Span T w.1 ∧ Targets L w.2) ∧
      (F.length:Int) = 1+2*(L.length:Int) := by
  induction L with
  | nil =>
    obtain ⟨z,h,n⟩ := centerLit v
    refine ⟨[(z,centerV)],⟨n,(fun _ h => nomatch h),True.intro⟩,?_,rfl⟩
    intro w hw; cases hw with
    | head => exact ⟨fun _ u => u _ h,.inl rfl⟩
    | tail _ t => nomatch t
  | cons i L ih =>
    obtain ⟨⟨hi,x,y,z,hx,hy,hz,f,g,k,l,xy,xz,yz,w⟩,h⟩ := c
    obtain ⟨F,m,r,t⟩ := ih h
    have a := twoIrr k
    have b := twoIrr l
    have j : Orth (radical x z) (probe i (coord i y)) := by
      unfold Orth radical
      rw [linear,k,probe_eq _ hi (c_lt y),probe_eq _ hi (c_lt y),nbeq_false xy,nbeq_false (fun u => yz u.symm)]
      exact ⟨0,rfl⟩
    refine ⟨(radical x z,probe i (coord i x))::(radical y z,probe i (coord i y))::F,
      ⟨shines f a hi xz,consO j (fun _ q => quietMatch k (fun _ h => (w _ h).1) (r _ q).2),
       shines g b hi yz,(fun _ q => quietMatch l (fun _ h => (w _ h).2) (r _ q).2),m⟩,?_,
       by simp only [List.length_cons,Int.natCast_succ,t]; ring⟩
    intro p hp; cases hp with
    | head => exact ⟨allSpan v hx hz f a,.inr ⟨_,_,.head _,hi,c_lt _,rfl⟩⟩
    | tail _ hp =>
      cases hp with
      | head => exact ⟨allSpan v hy hz g b,.inr ⟨_,_,.head _,hi,c_lt _,rfl⟩⟩
      | tail _ hp =>
        refine ⟨(r _ hp).1,?_⟩
        rcases (r _ hp).2 with q|⟨j,b,s,o,a,u⟩
        · exact .inl q
        exact .inr ⟨j,b,.tail _ s,o,a,u⟩

theorem twoForks (v : Model C B d b p t m e j D U R T) (L : List Nat) (c : Chain B L) :
    (L.length:Int) ≤ 2 := by
  obtain ⟨F,m,q,l⟩ := chainRank v L c
  have h := v.rank.isoBasis.maximal m (fun _ w => (q _ w).1)
  rw [l,(fullSix v).1] at h
  rcases zle_or_lt (L.length:Int) 2 with p|p
  · exact p
  exact absurd (zle_trans (zadd_le_add (zle_refl _) (zmul_le_mul_left (by decide)
    (zadd_one_le_of_lt p))) h) (by decide)

end
end Residual
#print axioms Residual.twoIrr
#print axioms Residual.quietMatch
#print axioms Residual.allSpan
#print axioms Residual.chainRank
#print axioms Residual.twoForks

import QuaternaryA4118.SliceBounds.TwentyFive
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace SliceBounds
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}


variable {T X : List V} {D U : List PV} {P Q : V}

def Separate (T : List V) (P Q : V) := Lit T P ∧ ∃ v, v ∈ T ∧ Orth v P ∧ ¬ Orth v Q
def touched (P Q v : V) := 1-(1-nz P v)*(1-nz Q v)
theorem twoRanks (g : Basis T D) (h : Basis X U) (sub : ∀ v, v ∈ X → v ∈ T)
    (o : ∀ v, v ∈ X → Orth v P ∧ Orth v Q) (p : Separate T P Q) :
    (U.length:Int)+2 ≤ (D.length:Int) := by
  obtain ⟨⟨v,hv,a⟩,w,hw,t,b⟩ := p
  have k := snoc U (w,Q) h.good b (fun q hq => h.rows _ hq _ (fun _ l => (o _ l).2))
  have j := snoc (U++[(w,Q)]) (v,P) k a (by
    intro q hq
    rcases last_mem U (w,Q) q hq with m|m
    · exact h.rows _ m _ (fun _ l => (o _ l).1)
    rw [m]; exact t)
  have r := g.maximal j (by
    intro q hq z hz
    rcases last_mem (U++[(w,Q)]) (v,P) q hq with m|m
    · rcases last_mem U (w,Q) q m with l|l
      · exact h.rows q l _ (fun _ t => hz _ (sub _ t))
      rw [l]; exact hz _ hw
    rw [m]; exact hz _ hv)
  rw [appendOne,appendOne,Int.natCast_succ,Int.natCast_succ] at r
  zlin r

theorem collectBoth (s : T.Pairwise Sep) (P Q : V) :
    ∃ X : List V, X.Pairwise Sep ∧ (∀ v, v ∈ X → v ∈ T ∧ Orth v P ∧ Orth v Q) ∧
      (T.length:Int) = (X.length:Int)+lsum T (touched P Q) := by
  induction T with
  | nil => exact ⟨[],.nil,(fun _ h => nomatch h),rfl⟩
  | cons v T ih =>
    cases s with
    | cons a b =>
      obtain ⟨X,h,u,l⟩ := ih b
      rw [lsum_cons,List.length_cons,Int.natCast_succ,l]
      have y : (Orth v P ∧ Orth v Q ∧ touched P Q v = 0) ∨ touched P Q v = 1 := by
        unfold touched
        rcases orthoOr v P with m|m
        · rcases orthoOr v Q with n|n
          · exact .inl ⟨m,n,by rw [nzO m,nzO n]; rfl⟩
          exact .inr (by rw [nzN n]; ring)
        exact .inr (by rw [nzN m]; ring)
      rcases y with ⟨m,n,t⟩|t
      · refine ⟨v::X,.cons (fun x hx => a _ (u x hx).1) h,?_,by rw [t,List.length_cons,Int.natCast_succ]; ring⟩
        intro x hx; cases hx with
        | head => exact ⟨.head _,m,n⟩
        | tail _ g => exact ⟨.tail _ (u _ g).1,(u _ g).2⟩
      exact ⟨X,h,fun _ g => ⟨.tail _ (u _ g).1,(u _ g).2⟩,by rw [t]; ring⟩

theorem jointPrice (r : Rays C T) (s : T.Pairwise Sep) (g : Basis T D)
    (k : (D.length:Int) ≤ n+2) (l : Level C n m) (p : Separate T P Q) :
    (T.length:Int)-m ≤ lsum T (touched P Q) := by
  obtain ⟨X,h,u,y⟩ := collectBoth s P Q
  obtain ⟨U,f⟩ := basis X
  have v := twoRanks g f (fun _ t => (u _ t).1) (fun _ t => (u _ t).2) p
  have a := l (fun _ t => r _ (u _ t).1) h f (by zlin zle_trans v k)
  rw [y]; zlin a
end
end SliceBounds
#print axioms SliceBounds.twoRanks
#print axioms SliceBounds.collectBoth
#print axioms SliceBounds.jointPrice

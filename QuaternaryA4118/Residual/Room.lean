import QuaternaryA4118.Residual.Rank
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



variable {H J : V → Prop}
def Room (H : V → Prop) (n : Int) := ∀ {T : List V}, T.Pairwise Sep →
  (∀ v, v ∈ T → H v) → (T.length:Int) ≤ n

theorem divide (s : T.Pairwise Sep) (f : ∀ v, v ∈ T → H v ∨ J v) :
    ∃ X Y : List V, X.Pairwise Sep ∧ Y.Pairwise Sep ∧
    (∀ v, v ∈ X → v ∈ T ∧ H v) ∧ (∀ v, v ∈ Y → v ∈ T ∧ J v) ∧
    (T.length:Int) = (X.length:Int)+(Y.length:Int) := by
  induction T with
  | nil => exact ⟨[],[],.nil,.nil,(fun _ h => nomatch h),(fun _ h => nomatch h),rfl⟩
  | cons v T ih =>
    cases s with | cons a b =>
      obtain ⟨X,Y,i,j,l,r,k⟩ := ih b (fun _ t => f _ (.tail _ t))
      rcases f _ (.head _) with g|g
      · refine ⟨v::X,Y,.cons (fun _ t => a _ (l _ t).1) i,j,?_,
          fun _ t => ⟨.tail _ (r _ t).1,(r _ t).2⟩,by simp only [List.length_cons,Int.natCast_succ,k]; ring⟩
        intro x t; cases t with
        | head => exact ⟨.head _,g⟩
        | tail _ m => exact ⟨.tail _ (l _ m).1,(l _ m).2⟩
      refine ⟨X,v::Y,i,.cons (fun _ t => a _ (r _ t).1) j,
        fun _ t => ⟨.tail _ (l _ t).1,(l _ t).2⟩,?_,by simp only [List.length_cons,Int.natCast_succ,k]; ring⟩
      intro x t; cases t with
      | head => exact ⟨.head _,g⟩
      | tail _ m => exact ⟨.tail _ (r _ m).1,(r _ m).2⟩

theorem unionRoom {F : V → Prop} (i : Room H n) (j : Room J m)
    (k : ∀ v, F v → H v ∨ J v) : Room F (n+m) := by
  intro T s f
  obtain ⟨X,Y,a,b,l,r,t⟩ := divide s (fun _ h => k _ (f _ h))
  rw [t]
  exact zadd_le_add (i a (fun _ h => (l _ h).2)) (j b (fun _ h => (r _ h).2))

theorem rayRoom (g : Far 8 x y) (e : irr x y = 1) : Room (fun v => Same v (radical x y)) 2 := by
  intro T s t
  obtain ⟨i,h,n,_⟩ := spare g g g
  have w := shines g e h (fun r => n r.symm)
  have a : (nullV::T).Pairwise Sep := by
    refine .cons ?_ s
    intro z hz
    refine ⟨probe i (coord i x),fun u => w ((t _ hz _).mp ?_)⟩
    rw [diff_eq,null_left] at u
    unfold Orth
    have p := tmul (-1) u
    rw [show -1*(0-prodV z (probe i (coord i x))) = prodV z (probe i (coord i x)) by ring] at p
    exact p
  rcases zle_or_lt (T.length:Int) 2 with q|q
  · exact q
  apply False.elim
  apply few a (by rw [List.length_cons,Int.natCast_succ]; apply zlt_of_add_one_le; zlin zadd_one_le_of_lt q) _ _ w
  intro z o v hv; cases hv with
  | head => exact zero _
  | tail _ hv => exact (t _ hv _).mpr o

end
end Residual
#print axioms Residual.divide
#print axioms Residual.unionRoom
#print axioms Residual.rayRoom

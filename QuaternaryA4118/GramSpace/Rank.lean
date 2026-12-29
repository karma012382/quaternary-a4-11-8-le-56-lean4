import QuaternaryA4118.GramSpace.Dimension
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace GramSpace
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling
noncomputable section

theorem Fan.properties {C : Code} {R T : List V} (f : Fan C R T) :
    (∀ u, u ∈ T → Perp u C) ∧ (∀ u, u ∈ T → InSpace C u) := by
  constructor
  · intro u h v hv
    obtain ⟨w,g,t⟩ := f.signed.src _ h
    exact orth_side t (f.perp w g v hv)
  intro u h v hv
  obtain ⟨w,g,t⟩ := f.signed.src _ h
  exact orth_side t (symO (cross_rad (f.desc _ g) hv))

theorem Fan.rank {C : Code} {R T : List V} (f : Fan C R T)
    {D U : List PV} (d : Frame C C D) (l : Ladder prodV U)
    (rows : ∀ q, q ∈ U → Span T q.1) :
    (D.length:Int) + 2*(U.length:Int) ≤ 34 := by
  obtain ⟨a,b⟩ := f.properties
  have o : ∀ q, q ∈ U → Perp q.1 C :=
    fun q h x hx => rows q h _ (fun w hw => a w hw x hx)
  exact rank34 d.ladder l
    (fun p hp q hq => rows p hp _ (fun w hw => b w hw _ (o q hq)))
    (fun p hp q hq => ⟨symO (d.rows _ hq _ (o p hp)),symO (d.cols _ hq _ (o p hp))⟩)

theorem pow_mono {m n : Nat} (h : (m:Int) ≤ (n:Int)) : pow3 m ≤ pow3 n := by
  have p : ∀ i, 0 ≤ pow3 i := by
    intro i
    induction i with
    | zero => exact zzero_le_one
    | succ i ih => exact zmul_nonneg (by decide : (0:Int) ≤ 3) ih
  induction n generalizing m with
  | zero =>
    have e := Int.ofNat.inj (zle_antisymm h (znn_ofNat m))
    rw [e]; exact zle_refl _
  | succ n ih =>
    rcases zle_or_lt (m:Int) n with b|b
    · rw [pow3]
      zlin zadd_le_add (ih b) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (p n))
    · have e := Int.ofNat.inj (zle_antisymm h (zadd_one_le_of_lt b))
      rw [e]; exact zle_refl _

structure RankData (C : Code) (p t m e j : Int) (D U : List PV) (R T : List V) : Prop where
  parts : Forest C p t m e j
  gramFrame : Frame C C D
  full : ∀ z, InSpace C z → Left D z → Perp z C
  lower : p+t+m-j ≤ (D.length:Int)
  fan : Fan C R T
  signedEq : (T.length:Int) = 2*(p+3*t)+1
  cover : Cover C [] [nullV] T (2*p+3*t)
  origins : Selection C T
  isoBasis : Basis T U
  cap : (T.length:Int) ≤ pow3 U.length
  bound : (D.length:Int)+2*(U.length:Int) ≤ 34

theorem rankData {C : Code} (hc : Valid C) (s : Small C) :
    ∃ p t m e j D U R T, RankData C p t m e j D U R T := by
  obtain ⟨p,t,m,e,j,h⟩ := forest C.length hc s (zle_refl _)
  obtain ⟨L,l,k⟩ := h.totals.pivots
  obtain ⟨D,d,a,b⟩ := gram l
  obtain ⟨R,T,f,q,o,sel⟩ := h.totals.rays
  obtain ⟨U,u⟩ := basis T
  rw [k] at a
  exact ⟨_,_,_,_,_,_,_,_,_,h,d,b,a,f,by rw [f.signed.n,q]; ring,o,sel,u,u.size f.signed.sep,
    f.rank d u.good u.rows⟩

theorem Basis.spanFrom {T : List V} {D : List PV} (d : Basis T D)
    {n : Nat} (k : (D.length:Int) ≤ (n:Int)+1)
    {X : List V} (s : X.Pairwise Sep) (sub : ∀ v, v ∈ X → v ∈ T)
    {z : V} (o : ∀ v, v ∈ X → Orth v z) (m : pow3 n < (X.length:Int)) :
    ∀ v, v ∈ T → Orth v z := by
  intro v hv
  rcases orthoOr v z with e|e
  · exact e
  obtain ⟨U,u⟩ := basis X
  have h := snoc U (v,z) u.good e (fun q hq => u.rows _ hq _ o)
  have r := d.maximal h (by
    intro q hq a ha
    rcases last_mem U (v,z) q hq with y|y
    · exact u.rows q y _ (fun _ t => ha _ (sub _ t))
    rw [y]; exact ha _ hv)
  rw [appendOne,Int.natCast_succ] at r
  have t : (U.length:Int) ≤ (n:Int) := by zlin zle_trans r k
  exact absurd m (znot_lt_of_le (zle_trans (u.size s) (pow_mono t)))
end
end GramSpace
#print axioms GramSpace.Fan.properties
#print axioms GramSpace.Fan.rank
#print axioms GramSpace.pow_mono
#print axioms GramSpace.rankData
#print axioms GramSpace.Basis.spanFrom

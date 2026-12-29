import QuaternaryA4118.GramSpace.Block
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace GramSpace
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling
noncomputable section

 
inductive Forest : Code → Int → Int → Int → Int → Int → Prop where
  | nil : Forest [] 0 0 0 0 0
  | cons {C B p t m e j a b c d u} (valid : Valid C) (h : Block C B p t m e j) (rest : Forest B a b c d u) :
      Forest C (p+a) (t+b) (m+c) (e+d) (j+u)

theorem forest (l : Nat) {C : Code} (hc : Valid C) (sm : Small C) (b : mass C ≤ (l:Int)) :
    ∃ p t m e j, Forest C p t m e j := by
  induction l generalizing C with
  | zero =>
    cases C with
    | nil => exact ⟨_,_,_,_,_,.nil⟩
    | cons x A =>
      change (A.length:Int)+1 ≤ 0 at b
      exact absurd (show (1:Int) ≤ 0 by zlin zadd_le_add b (znn_ofNat A.length)) (by decide)
  | succ l ih =>
    cases C with
    | nil => exact ⟨_,_,_,_,_,.nil⟩
    | cons x A =>
      obtain ⟨B,n,r,c⟩ := component hc sm
      obtain ⟨h,s,_,a,_⟩ := c.stats hc sm
      rw [Int.natCast_succ,a] at b
      obtain ⟨_,_,_,_,_,g⟩ := ih h s (by zlin zadd_le_add b (znn_ofNat n))
      obtain ⟨_,_,_,_,_,k⟩ := block c hc sm
      exact ⟨_,_,_,_,_,.cons hc k g⟩

structure Totals (C : Code) (p t m e j : Int) : Prop where
  massEq : mass C = 2*p+3*t+m
  edgeEq : count C = 2*(p+3*t+e)
  nn : 0 ≤ p ∧ 0 ≤ t ∧ 0 ≤ m ∧ 0 ≤ e ∧ 0 ≤ j
  points : 3*j ≤ m
  edges : 3*j ≤ e
  pivots : ∃ D, Frame C C D ∧ (D.length:Int) = p+t+m-j
  rays : ∃ R T, Fan C R T ∧ (R.length:Int) = p+3*t+1 ∧ Cover C [] [nullV] T (2*p+3*t) ∧ Selection C T

theorem emptyFan : Fan [] [nullV] [nullV] := by
  refine ⟨?_,⟨.cons (fun _ h => nomatch h) .nil,fun v h => ⟨v,h,.inl rfl⟩,rfl⟩,fun _ _ _ h => nomatch h⟩
  intro v h; cases h with
  | head => exact .inl rfl
  | tail _ k => nomatch k

theorem Forest.totals {C : Code} {p t m e j : Int} (f : Forest C p t m e j) :
    Totals C p t m e j := by
  induction f with
  | nil =>
    exact ⟨rfl,rfl,by decide,by decide,by decide,
      ⟨[],⟨True.intro,(fun _ h => nomatch h),(fun _ h => nomatch h)⟩,rfl⟩,⟨_,_,emptyFan,rfl,(fun _ _ h => ⟨h,zle_refl _⟩),.nil⟩⟩
  | @cons _ _ p t _ _ _ a₁ b₁ _ _ _ _ h _ ih =>
    obtain ⟨a,b,c,d,u⟩ := h.nn
    obtain ⟨v,w,x,y,z⟩ := ih.nn
    obtain ⟨D,l,r⟩ := ih.pivots
    obtain ⟨L,k,q⟩ := h.pivots l
    obtain ⟨R,T,g,i,cv,o⟩ := ih.rays
    obtain ⟨R',T',g',i',cv',o'⟩ := h.rays g
    refine ⟨by rw [h.massEq,ih.massEq]; ring,by rw [h.edgeEq,ih.edgeEq]; ring,
      ⟨by zlin zadd_le_add a v,by zlin zadd_le_add b w,by zlin zadd_le_add c x,
        by zlin zadd_le_add d y,by zlin zadd_le_add u z⟩,by zlin zadd_le_add h.points ih.points,
      by zlin zadd_le_add h.edges ih.edges,⟨L,k,by rw [q,r]; ring⟩,⟨R',T',g',by rw [i',i]; ring,?_,o' o⟩⟩
    rw [show 2*(p+a₁)+3*(t+b₁) = 2*p+3*t+(2*a₁+3*b₁) by ring]
    exact Cover.chain cv' cv
end
end GramSpace
#print axioms GramSpace.forest
#print axioms GramSpace.emptyFan
#print axioms GramSpace.Forest.totals

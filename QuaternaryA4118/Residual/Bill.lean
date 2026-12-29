import QuaternaryA4118.Residual.Score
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



def Invoice (C : Code) (p t m e k : Int) :=
   (e = 0 ∧ k = p+t+m) ∨ Score p t m e k (Flip (InSpace C) (k-1))

theorem freeAdd {a c u : Int} (g : Invoice B a b c d u)
    (s : Sub B C) (hx : x ∈ C) (o : Perp (liftW x) B) (one : p+t+m = 1) (mn : 0 ≤ m) :
    Invoice C (p+a) (t+b) (m+c) (0+d) (1+u) := by
  rw [zzero_add]
  rcases g with ⟨z,r⟩|⟨l,r,ca,cb,f⟩
  · exact .inl ⟨z,by rw [r]; lin_eq one.symm⟩
  right
  have eq : fee (p+a) (t+b) (m+c) d (1+u) = fee a b c d u+m := by
    unfold fee; rw [← one]; ring
  unfold Score; rw [eq]
  refine ⟨by zlin zadd_le_add l mn,?_,?_,?_,?_⟩
  · intro h
    rcases r (by zlin zadd_le_add h mn) with y|⟨y,z⟩
    · exact .inl y
    have q := zle_antisymm (show m ≤ 0 by zlin zadd_le_add h l) mn
    exact .inr ⟨y,by rw [q,z]; rfl⟩
  · zlin ca
  · intro w; exact cb (by zlin zadd_le_add w mn)
  intro h
  rw [show 1+u-1=1+(u-1) by ring]
  exact .step (fromWord hx) (unitWord x)
    (grow (f (by zlin zadd_le_add h mn)) (fun _ v => ⟨incSpace s v,symO (v _ o)⟩))

theorem paidAdd {a c u k : Int} (g : Invoice B a b c d u) (r : Forest B a b c d j)
    (w : Earn C B m e k) : Invoice C (0+a) (0+b) (m+c) (e+d) (k+u) := by
  right
  have eq : fee (0+a) (0+b) (m+c) (e+d) (k+u) = fee 0 0 m e k+fee a b c d u := by
    unfold fee; ring
  unfold Score; rw [eq]
  obtain ⟨_,l,h,ma,mb,f⟩ := w
  rcases g with ⟨z,v⟩|⟨i,ir,ca,_,_⟩
  · have mn := r.totals.nn.2.2.1
    rw [show fee a b c d u=c by unfold fee; rw [z,v]; ring,z,show e+0=e by ring]
    refine ⟨by zlin zadd_le_add l mn,?_,?_,?_,?_⟩
    · intro y
      have a := zle_antisymm (show c ≤ 0 by zlin zadd_le_add y l) mn
      rw [a,show m+0=m by ring]
      exact h (by zlin zadd_le_add y mn)
    · zlin ma
    · intro w; exact mb (by zlin zadd_le_add w mn)
    intro y
    rw [v,show k+(a+b+c)-1=k-1+(a+b+c) by ring]
    exact f (by zlin zadd_le_add y mn) (r.negative z)
  have q := zadd_le_add l i
  refine ⟨zle_trans (by decide) q,fun h => False.elim (absurd (zle_trans q h) (by decide)),
    zadd_le_add ma ca,?_,fun h => False.elim (absurd (zle_trans q h) (by decide))⟩
  intro y
  have a : e ≤ 4 := by
    rcases h (by zlin zadd_le_add y i) with u|u
    · exact zle_trans u (by decide)
    exact zle_of_eq u.1
  have b : d ≤ 4 := by
    rcases ir (by zlin zadd_le_add y l) with u|u
    · exact zle_trans u (by decide)
    exact zle_of_eq u.1
  exact zadd_le_add a b

theorem forestBill (h : Forest C p t m e j) :
    ∃ D, Frame C C D ∧ Invoice C p t m e D.length := by
  induction h with
  | nil => exact ⟨[],⟨True.intro,(fun _ g => nomatch g),(fun _ g => nomatch g)⟩,.inl ⟨rfl,rfl⟩⟩
  | @cons C B p t m e j a b c d u hc h r ih =>
    obtain ⟨D,f,g⟩ := ih
    rcases h.shape.tailEdges.2 with z|z
    · obtain ⟨v,s,x,hx,o⟩ := oneRep hc h.shape z
      obtain ⟨L,k,y⟩ := one s hx o f
      refine ⟨L,k,?_⟩
      rw [z,y,show (D.length:Int)+1=1+(D.length:Int) by ring]
      exact freeAdd g s hx o v h.nn.2.2.1
    obtain ⟨a0,b0,k,w⟩ := tailScore hc h.shape z
    obtain ⟨L,l,y⟩ := w.1 f
    refine ⟨L,l,?_⟩
    rw [y,a0,b0,show (D.length:Int)+k=k+(D.length:Int) by ring]
    exact paidAdd g r w

end
end Residual
#print axioms Residual.freeAdd
#print axioms Residual.paidAdd
#print axioms Residual.forestBill

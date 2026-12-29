import QuaternaryA4118.GramSpace.Quiet
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace GramSpace
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling
noncomputable section

variable {C B : Code} {d b p t m e j k s : Int} {D U : List PV} {R T : List V}

def Active (T : List V) := ∃ v, v ∈ T ∧ ¬ Orth v centerV

def Restored (C B : Code) (T : List V) :=
  ∃ A x, Valid A ∧ x ∈ A ∧ B = Drop A x ∧ Sub A C ∧ 3 ≤ deg A x ∧ deg A x ≤ 4 ∧
    ∃ X : List V, X.Pairwise Sep ∧ (∀ v, v ∈ X → v ∈ T ∧ Orth v (liftW x)) ∧ 45 ≤ (X.length:Int)

theorem sevenSlice (hc : Valid C) (pe : Peel 3 C B d b) (u : Center108 C)
    (a : RankData B p t m e j D U R T) (q : Seven d b p t m) :
    FirstReturn C B d b (p+3*t) ∧ Restored C B T := by
  have r := restore hc pe u q
  refine ⟨r,?_⟩
  obtain ⟨A,x,g,xm,f,sub,l,_,y,_,k,_⟩ := r
  refine ⟨A,x,g,xm,f,sub,l,y,a.slice 45 A x g xm f ?_⟩
  rw [a.signedEq]
  zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) k

def DimFour (s L : Int) := s = 4 ∧ 22 ≤ L ∧ L ≤ 40
def Wide (d b m e k s L : Int) := s = 5 ∧ k = 22 ∧ d = 1 ∧ b = 5 ∧ m = 0 ∧ e = 0 ∧ L = 46
def Tail (d b m e k s L : Int) := s = 5 ∧ 35 ≤ L ∧ 2 ≤ e ∧ k = 24 ∧ 2 ≤ m ∧ d+b ≤ 8
def Long (e k s L : Int) (T : List V) := s = 5 ∧ 35 ≤ L ∧ e = 0 ∧ (k = 24 ∨ k = 23) ∧ Active T
def Short (C B : Code) (d b p t m e j k s : Int) (T : List V) :=
  s = 5 ∧ k = 24 ∧ e = 0 ∧ j = 0 ∧ Seven d b p t m ∧ Active T ∧
    FirstReturn C B d b (p+3*t) ∧ Restored C B T

theorem Border.noSix (h : Border C d b p t m e j D.length U.length)
    (a : RankData B p t m e j D U R T) (z : 6 ≤ (U.length:Int)) : False := by
  obtain ⟨s,k,_,_,_,r,_⟩ := h.six z
  have f : p+t+m = 22 := by
    rw [← k]
    exact zle_antisymm (a.shortUpper (by rw [r]; decide)) a.upper
  have i : U.length = 6 := Int.ofNat.inj s
  apply a.det r (by rw [s]; decide) (by rw [f,s]; rfl)
  rw [i,f]; exact ⟨11,.inl ⟨rfl,rfl⟩⟩

theorem route108 (hc : Valid C) (pe : Peel 3 C B d b) (u : Center108 C)
    (a : RankData B p t m e j D U R T) (h : Border C d b p t m e j D.length U.length) :
    DimFour U.length (p+3*t) ∨ Long e D.length U.length (p+3*t) T ∨
    (cc C = 6 ∧ (Wide d b m e D.length U.length (p+3*t) ∨
      Tail d b m e D.length U.length (p+3*t) ∨ Short C B d b p t m e j D.length U.length T)) := by
  have six : b ≤ 8 → cc C = 6 := by
    intro f
    obtain ⟨o,ho,_,_,_,_,alt⟩ := u
    rcases alt with c|c
    · exact c.1
    exact False.elim (absurd (show (13:Int) ≤ 11 by zlin zadd_le_add (zle_trans c.2.2 (h.max _ ho)) f) (by decide))
  rcases zle_or_lt (U.length:Int) 4 with y|y
  · have r : 2*(p+3*t)+1 ≤ 2*40+1 := h.cap 4 y
    exact .inl ⟨zle_antisymm y h.four.1,h.four.2,
      zle_of_mul_le_mul_left (by decide : (0:Int) < 2) (by zlin r)⟩
  have f : 5 ≤ (U.length:Int) := zadd_one_le_of_lt y
  rcases zle_or_lt (U.length:Int) 5 with s|s
  · have z := zle_antisymm s f
    have sn : U.length = 5 := Int.ofNat.inj z
    rcases zle_or_lt (p+3*t) 34 with l|l
    · obtain ⟨k,r,i,w⟩ := h.seven f l
      obtain ⟨lo,_,_,nn,eq,tv,pv⟩ := show Seven d b p t m from w
      have v : b ≤ 8 := by rw [eq]; zlin zadd_le_add lo nn
      have ac := centerActive a r sn (.inl (by rw [tv,pv]; ring))
      exact .inr (.inr ⟨six v,.inr (.inr ⟨z,k,r,i,w,ac,sevenSlice hc pe u a w⟩)⟩)
    have lt : 35 ≤ p+3*t := zadd_one_le_of_lt l
    rcases h.cost2 with q|q
    · have k := zle_antisymm h.kmax (a.shortUpper (by rw [q]; decide))
      rcases zle_or_lt (D.length:Int) 22 with g|g
      · have w := h.twentytwo (zle_trans h.lower g)
        exact .inr (.inr ⟨six (by rw [w.2.1]; decide),.inl ⟨z,zle_antisymm g
          (zle_trans h.k22 h.lower),w⟩⟩)
      have a0 : (D.length:Int) = 24 ∨ (D.length:Int) = 23 := by
        rcases zle_or_lt (D.length:Int) 23 with i|i
        · exact .inr (zle_antisymm i (zadd_one_le_of_lt g))
        exact .inl (zle_antisymm (h.large f).2.2 (zadd_one_le_of_lt i))
      exact .inr (.inl ⟨z,lt,q,a0,centerActive a q sn (by rw [← k]; exact a0)⟩)
    have w := h.withEdges f q a.shortUpper
    exact .inr (.inr ⟨six (by zlin zadd_le_add w.2.2 h.nonneg.1),.inr (.inl ⟨z,lt,q,w⟩)⟩)
  exact False.elim (h.noSix a (zadd_one_le_of_lt s))

end
end GramSpace
#print axioms GramSpace.sevenSlice
#print axioms GramSpace.Border.noSix
#print axioms GramSpace.route108

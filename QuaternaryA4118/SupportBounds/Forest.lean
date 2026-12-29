import QuaternaryA4118.SupportBounds.Tail
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace SupportBounds
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles SliceBounds
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}

variable {T X Y : List V} {D U : List PV} {P v : V} {y a : W} {B : Code}

variable {e j b : Int} {R : List V}

theorem forestFlip (h : Forest C p t m e j) (y : Short m e w) :
    Flip (InSpace C) (p+t+m-w) := by
  induction h with
  | nil => rcases y with ⟨a,_⟩|⟨a,_⟩ <;> exact absurd a (by decide)
  | @cons C B p t m e j a b c d u hc h r ih =>
    have l := r.totals.nn.2.2.1
    rcases h.shape.tailEdges.2 with z|z
    · obtain ⟨one,s,x,hx,o⟩ := oneRep hc h.shape z
      rw [show p+a+(t+b)+(m+c)-w=p+t+m+(a+b+c-w) by ring,one]
      unfold Short at y; rw [z,zzero_add] at y
      have k : Short c d w := by
        rcases y with g|⟨v,i,q⟩
        · exact .inl g
        exact .inr ⟨v,by zlin zadd_le_add i h.nn.2.2.1,q⟩
      exact .step (fromWord hx) (unitWord x)
        (grow (ih k) (fun _ v => ⟨incSpace s v,symO (v _ o)⟩))
    have t0 : d = 0 := by
      rcases r.tailEdges.2 with f|f
      · exact f
      rcases y with ⟨v,_⟩|⟨_,v,_⟩
      · exact False.elim (absurd (show (2+2:Int) ≤ 2 by zlin zadd_le_add (zadd_le_add z f) (zle_of_eq v)) (by decide))
      have i := (piece3 h.shape).resolve_left (fun b => absurd (show (2:Int) ≤ 0 by rw [b] at z; exact z) (by decide))
      have q := (forest3 r).resolve_left (fun b => absurd (show (2:Int) ≤ 0 by rw [b] at f; exact f) (by decide))
      exact False.elim (absurd (zle_trans (zadd_le_add i q) v) (by decide))
    unfold Short at y; rw [t0,show e+0=e by ring] at y
    have k : Short m e w := by
      rcases y with v|⟨v,i,q⟩
      · exact .inl v
      exact .inr ⟨v,by zlin zadd_le_add i l,q⟩
    rw [show p+a+(t+b)+(m+c)-w=p+t+m+(a+b+c)-w by ring]
    exact pieceFlip hc h.shape k (r.negative t0)

theorem tailDisc (v : Model C B d b p t m e j D U R T) (s : U.length = 5)
    (y : Short m e w) (r : p+t+m-w=23) : False := by
  have h := forestFlip v.rank.parts y
  rw [r] at h
  have g : Flip (Left U) 23 := grow h (fun _ v' _ i => symO (v' _ (v.rank.orth _ i)))
  have a := v.diag
  have k := v.ceilingQuot
  rw [s] at a k
  exact flipBad g (leftClosed U) k a ⟨11,.inr ⟨rfl,rfl⟩⟩

end
end SupportBounds
#print axioms SupportBounds.forestFlip
#print axioms SupportBounds.tailDisc

import QuaternaryA4118.ExtremalBand.Score
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace ExtremalBand
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace
noncomputable section

variable {C A B : Code} {i j k : Nat} {x y : W} {d b p t m e r : Int}

variable {f g h : W → Int} {l : Int} {z : W}

structure Run (C B : Code) (f g h : W → Int) (l : Int) : Prop where
  dm : Demand C f g h
  nn : 0 ≤ l
  up : l ≤ 1
  valid : Valid B
  small : Small B
  sub : Sub B C
  le : ∀ x, hits f B x ≤ hits f C x

theorem Run.adj (a : Run C B f g h l) (_hx : x ∈ B) (hy : y ∈ B) (e : irr x y = 1)
    (k : deg B x = 1) : hits f B x = f y := by
  rw [hitsDrop a.valid hy,iSym y x,e]
  rw [deg_drop a.valid hy,iSym y x,e] at k
  rw [zle_antisymm (zle_trans (a.dm.hitsLe _ _) (by zlin zle_of_eq k)) (a.dm.hitsNN _ _)]
  ring

theorem Run.two (a : Run C B f g h l) (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
    (e : irr x y = 1) (r : irr x z = 1) (v : Far 8 y z) :
    hits f B x = f y+f z ∧ deg B x = 2 := by
  have h := a.valid
  have m : z ∈ Drop B y := mem_lfilter_of _ _ _ hz (by rw [nbeq_false (Nat.ne_of_gt v.2)]; rfl)
  have q := a.small x hx
  rw [deg_drop h hy,deg_drop (isDrop h y) m,iSym y x,iSym z x,e,r] at q ⊢
  have k := zle_antisymm (show deg (Drop (Drop B y) z) x ≤ 0 by zlin q) (dn _ _)
  rw [hitsDrop h hy,hitsDrop (isDrop h y) m,iSym y x,iSym z x,e,r,k,
    zle_antisymm (zle_trans (a.dm.hitsLe _ _) (zle_of_eq k)) (a.dm.hitsNN _ _)]
  exact ⟨by ring,rfl⟩

theorem Run.zero (a : Run C B f g h l) (hx : x ∈ B) (v : f x = 0) :
    charge C B f g l x ≤ 1 ∧ charge C B f g l x ≤ hits f B x := by
  obtain ⟨p,q⟩ := a.dm.upper x (a.sub _ hx) v
  unfold charge; rw [v]; exact ⟨by zlin zadd_le_add p (a.le x),by zlin q⟩

theorem Run.one (a : Run C B f g h l) (hx : x ∈ B) (v : f x = 1) :
    charge C B f g l x ≤ 0 ∧ (hits f B x+1 ≤ hits f C x → charge C B f g l x ≤ -(1+l)) := by
  obtain ⟨_,_,w⟩ := a.dm.lower x (a.sub _ hx) v
  have p : 0 ≤ 1+l := by zlin zadd_le_add zzero_le_one a.nn
  unfold charge; rw [v,w]
  exact ⟨by zlin zmul_nonneg p (zsub_nonneg (a.le x)), fun e => by zlin zmul_le_mul_left p e⟩

theorem Run.solo (a : Run C B f g h l) (hx : x ∈ B) (v : f x = 1) (q : hits f B x = 0) :
    charge C B f g l x ≤ -(1+l) :=
  (a.one hx v).2 (by rw [q]; exact (a.dm.lower x (a.sub _ hx) v).1)

theorem Run.pair (a : Run C B f g h l) (hx : x ∈ B) (hy : y ∈ B)
    (e : irr x y = 1) (dx : deg B x = 1) (dy : deg B y = 1) :
    score C B f g l x + score C B f g l y ≤ 0 := by
  have i := a.adj hx hy e dx
  have j := a.adj hy hx ((iSym _ _).trans e) dy
  unfold score
  rw [dx,dy,i,j]
  apply zle_trans (b:=2*(charge C B f g l x+charge C B f g l y)) (zle_of_eq (by ring))
  apply zle_trans (b:=2*0) _ (zle_refl _)
  apply zmul_le_mul_left (by decide)
  rcases a.dm.bit x with p|p <;> rcases a.dm.bit y with q|q
  · rw [q] at i; rw [p] at j
    zlin zadd_le_add (zle_trans (a.zero hx p).2 (zle_of_eq i)) (zle_trans (a.zero hy q).2 (zle_of_eq j))
  · zlin zadd_le_add (zadd_le_add (a.zero hx p).1 (a.solo hy q (j.trans p))) a.nn
  · zlin zadd_le_add (zadd_le_add (a.solo hx p (i.trans q)) (a.zero hy q).1) a.nn
  zlin zadd_le_add (a.one hx p).1 (a.one hy q).1

theorem Run.double (a : Run C B f g h l) (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
    (xy : Far 8 x y) (yz : Far 8 y z) (zx : Far 8 z x)
    (e : irr x y = 1) (r : irr y z = 1) (s : irr z x = 1) (mn : Minus x y z)
    (v : f x = 0) (u : f y = 1) (w : f z = 1) :
    charge C B f g l x + charge C B f g l y + charge C B f g l z ≤ 0 := by
  have ix := (a.two hx hy hz e ((iSym _ _).trans s) yz).1
  have iy := (a.two hy hz hx r ((iSym _ _).trans e) zx).1
  have iz := (a.two hz hx hy s ((iSym _ _).trans r) xy).1
  rw [u,w] at ix; rw [w,v] at iy; rw [v,u] at iz
  obtain ⟨p,q⟩ := a.one hy u
  obtain ⟨m,n⟩ := a.one hz w
  rcases zle_or_lt (hits f C y) 1 with y1|y1
  case inr =>
    have k := q (by rw [iy]; exact zadd_one_le_of_lt y1)
    zlin zadd_le_add (zadd_le_add (a.zero hx v).1 m) (zadd_le_add k a.nn)
  rcases zle_or_lt (hits f C z) 1 with z1|z1
  case inr =>
    have k := n (by rw [iz]; exact zadd_one_le_of_lt z1)
    zlin zadd_le_add (zadd_le_add (a.zero hx v).1 p) (zadd_le_add k a.nn)
  have k : charge C B f g l x ≤ 0 := by
    unfold charge; rw [v,ix]
    rcases zle_or_lt (hits f C x) 2 with x2|x2
    · have l' := a.le x; rw [ix] at l'
      zlin zadd_le_add l' (a.dm.wedge _ _ _ (a.sub _ hx) (a.sub _ hy) (a.sub _ hz) v u w
        xy yz zx e r s mn x2 y1 z1)
    zlin zadd_le_add (zadd_one_le_of_lt x2) (a.dm.upper x (a.sub _ hx) v).1
  zlin zadd_le_add (zadd_le_add k p) m

theorem rot {x y z : W} (w : Minus x y z) : Minus y z x := by
  unfold Minus at w ⊢; rw [show ag y z*ag z x*ag x y = ag x y*ag y z*ag z x by ring]; exact w

theorem Run.tri (a : Run C B f g h l) (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
    (xy : Far 8 x y) (yz : Far 8 y z) (zx : Far 8 z x)
    (e : irr x y = 1) (r : irr y z = 1) (s : irr z x = 1) (mn : Minus x y z) :
    score C B f g l x + score C B f g l y + score C B f g l z ≤ 2*(1-l) := by
  obtain ⟨ix,dx⟩ := a.two hx hy hz e ((iSym _ _).trans s) yz
  obtain ⟨iy,dy⟩ := a.two hy hz hx r ((iSym _ _).trans e) zx
  obtain ⟨iz,dz⟩ := a.two hz hx hy s ((iSym _ _).trans r) xy
  unfold score
  rw [ix,iy,iz,dx,dy,dz]
  apply zle_trans (b:=2*(charge C B f g l x+charge C B f g l y+charge C B f g l z))
    (zle_of_eq (by ring))
  apply zmul_le_mul_left (by decide)
  rcases a.dm.bit x with p|p <;> rcases a.dm.bit y with q|q <;> rcases a.dm.bit z with t|t
  · rw [q,t] at ix; rw [t,p] at iy; rw [p,q] at iz
    zlin zadd_le_add (zadd_le_add (zle_trans (a.zero hx p).2 (zle_of_eq ix))
      (zle_trans (a.zero hy q).2 (zle_of_eq iy))) (zadd_le_add (zle_trans (a.zero hz t).2 (zle_of_eq iz)) a.up)
  · rw [p,q] at iz
    zlin zadd_le_add (zadd_le_add (a.zero hx p).1 (a.zero hy q).1) (a.solo hz t iz)
  · rw [t,p] at iy
    zlin zadd_le_add (zadd_le_add (a.zero hx p).1 (a.zero hz t).1) (a.solo hy q iy)
  · zlin zadd_le_add (a.double hx hy hz xy yz zx e r s mn p q t) a.up
  · rw [q,t] at ix
    zlin zadd_le_add (zadd_le_add (a.zero hy q).1 (a.zero hz t).1) (a.solo hx p ix)
  · zlin zadd_le_add (a.double hy hz hx yz zx xy r s e (rot mn) q t p) a.up
  · zlin zadd_le_add (a.double hz hx hy zx xy yz s e r (rot (rot mn)) t p q) a.up
  zlin zadd_le_add (zadd_le_add (a.one hx p).1 (a.one hy q).1) (zadd_le_add (a.one hz t).1 a.up)

end
end ExtremalBand
#print axioms ExtremalBand.Run.adj
#print axioms ExtremalBand.Run.two
#print axioms ExtremalBand.Run.zero
#print axioms ExtremalBand.Run.one
#print axioms ExtremalBand.Run.solo
#print axioms ExtremalBand.Run.pair
#print axioms ExtremalBand.Run.double
#print axioms ExtremalBand.rot
#print axioms ExtremalBand.Run.tri

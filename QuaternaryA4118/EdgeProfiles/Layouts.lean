import QuaternaryA4118.EdgeProfiles.C0
import QuaternaryA4118.EdgeProfiles.C1
import QuaternaryA4118.EdgeProfiles.C2
import QuaternaryA4118.EdgeProfiles.C3
import QuaternaryA4118.EdgeProfiles.C4
import QuaternaryA4118.EdgeProfiles.C5
import QuaternaryA4118.EdgeProfiles.C6
import QuaternaryA4118.EdgeProfiles.C7
import QuaternaryA4118.EdgeProfiles.C8
import QuaternaryA4118.EdgeProfiles.C9
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace EdgeProfiles
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}

variable {f : Nat → Int}
theorem twoFree (p : Pool C f) (n : S 11 f = 2) (w : wt f (debt C) = 0) :
    ∃ i j, Island C i ∧ Island C j ∧ ∀ v, wt f v = v i+v j := by
  obtain ⟨i,g,ci,a,u,z,l⟩ := p.single (by rw [n]; decide) w
  rw [n] at u
  obtain ⟨j,r,cj,b,t,_,y⟩ := a.single (by rw [u]; decide) z
  rw [u] at t
  exact ⟨i,j,ci,cj,fun v => by rw [l,y,b.empty t]; ring⟩

theorem twoPairs (p : Pool C f) (cl : Closed C f) (light : LightPool f C)
    (n : S 11 f = 4) (w : wt f (debt C) = 4) :
    ∃ i j k l, Pair C i j ∧ Pair C k l ∧ ∀ v, wt f v = v i+(v j+(v k+v l)) := by
  obtain ⟨i,j,g,ij,a,u,t,y,z,l⟩ := p.pair cl light (by rw [w]; decide)
  rw [n] at y; rw [w] at z
  obtain ⟨k,r,s,kr,b,_,_,q,_,v⟩ := a.pair u t (by rw [z]; decide)
  rw [y] at q
  exact ⟨i,j,k,r,ij,kr,fun x => by rw [l,v,b.empty q]; ring⟩

theorem six (h : Base C o 2) (c : cc C = 6) (w : W2 C = 4) : False := by
  obtain ⟨a,cl,g⟩ := full h.toTop
  rw [w] at g; unfold cc at c
  rcases a.choose with l|⟨i,ci,y,z⟩
  · obtain ⟨i,j,f,ij,p,u,t,v,y,e⟩ := a.pair cl l (by rw [g]; decide)
    rw [c] at v; rw [g] at y
    obtain ⟨k,r,s,kr,b,_,_,q,z,d⟩ := p.pair u t (by rw [y]; decide)
    rw [v] at q; rw [y] at z
    obtain ⟨x,m,cx,cm,s⟩ := twoFree b q z
    refine close2 h ?_ ij kr cx cm
    intro u; rw [e,d,s]; simp only [lsum]; ring
  obtain ⟨j,k,f,ij,p,_,v,b,e⟩ := a.fork cl (regSix h.toTop w) ci y z
  rw [c] at v; rw [g] at b
  obtain ⟨l,r,sl,d,m,s,u⟩ := p.single (by rw [v]; decide) b
  rw [v] at m
  obtain ⟨x,q,cx,cq,s⟩ := twoFree d m s
  have R : Roster C [j,i,k,l,x,q] := by
    intro g; rw [e,u,s]; simp only [lsum]; ring
  rcases hub h.toTop ij with ⟨_,l⟩|⟨_,l⟩
  · exact close0 h R ij sl cx cq l
  exact close1 h R ij sl cx cq l

theorem sevenTwo (h : Base C o 2) (c : cc C = 7) (w : W2 C = 8) (dg : 13 ≤ deg C o) : False := by
  obtain ⟨a,cl,g⟩ := full h.toTop
  rw [w] at g
  have l := regPairs h.toTop c w h.ho h.full h.cap
  have n : S 11 (cind C) = 7 := c
  obtain ⟨i,ci,y,z⟩ := a.find (t:=1) (by rw [g,n]; decide)
  obtain ⟨j,k,f,ij,p,u,v,b,e⟩ := a.fork cl l ci y z
  rw [n] at v; rw [g] at b
  rcases p.choose with t|⟨x,cx,hx,dx⟩
  · obtain ⟨r,s,q,m,rs,qm,d⟩ := twoPairs p u t v b
    have R : Roster C [i,j,k,r,s,q,m] := by intro g; rw [e,d]; simp only [lsum]; ring
    rcases hub h.toTop ij with ⟨_,l⟩|⟨_,l⟩
    · exact close3 h R ij rs qm l dg
    exact close4 h R ij rs qm l dg
  obtain ⟨_,_,_,_,q,_,r,s,_⟩ := p.fork u l cx hx dx
  rw [v] at r; rw [b] at s
  obtain ⟨_,_,z,_⟩ := q.single (by rw [r]; decide) s
  have k := h.toTop.pairs c h.ho h.full h.cap z.ci.1 z.ci.2
  rw [z.di] at k; exact absurd k (by decide)

theorem sevenThree (h : Base C o 3) (c : cc C = 7) (w : W2 C = 8) (dg : 13 ≤ deg C o)
    (hx : x ∈ C) (tx3 : tx C x = 3) : False := by
  obtain ⟨a,cl,g⟩ := full h.toTop
  rw [w] at g
  have l := regTriple h.toTop c w hx tx3
  have n : S 11 (cind C) = 7 := c
  obtain ⟨i,ci,y,z⟩ := a.find (t:=1) (by rw [g,n]; decide)
  obtain ⟨j,k,f,ij,p,u,v,b,e⟩ := a.fork cl l ci y z
  rw [n] at v; rw [g] at b
  rcases p.choose with t|⟨x,cx,hx,dx⟩
  · obtain ⟨r,s,q,m,rs,qm,d⟩ := twoPairs p u t v b
    have R : Roster C [i,r,q,j,k,s,m] := by intro g; rw [e,d]; simp only [lsum]; ring
    rcases hub h.toTop ij with ⟨_,l⟩|⟨_,l⟩
    · exact close8 h R ij rs qm l dg
    exact close9 h R ij rs qm l dg
  obtain ⟨r,s,t,rs,q,_,m,d,z⟩ := p.fork u l cx hx dx
  rw [v] at m; rw [b] at d
  obtain ⟨o',_,cs,ps,ns,_,os⟩ := q.single (by rw [m]; decide) d
  rw [m] at ns
  have R : Roster C [i,x,o',j,k,r,s] := by intro g; rw [e,z,os,ps.empty ns]; simp only [lsum]; ring
  rcases hub h.toTop ij with ⟨_,a⟩|⟨_,a⟩ <;> rcases hub h.toTop rs with ⟨_,b⟩|⟨_,b⟩
  · exact close5 h R ij rs cs a b dg
  · exact close6 h R ij rs cs a b dg
  · have T : Roster C [x,i,o',r,s,j,k] := by intro g; rw [e,z,os,ps.empty ns]; simp only [lsum]; ring
    exact close6 h T rs ij cs b a dg
  exact close7 h R ij rs cs a b dg

theorem no108 (hc : Valid C) (hm : mass C = 57) (hn : No16 C) (g : count C = 108) : False := by
  have a := top108 hc hm hn g (border108 hc hm hn g)
  obtain ⟨o,ho,t,_,_,_,v⟩ := center108 hc hm hn g
  rcases v with ⟨c,w,_⟩|⟨c,w,d⟩
  · exact six ⟨a,ho,t,g,by rw [c]; decide,by decide,fun _ h => a.sixLabels ho t c w h⟩ c w
  have q : ∀ y, y ∈ Drop C o → tx C y ≤ 3 := by
    intro y hy
    have b := tx_pair C o y (low (farDrop hc ho hy)); rw [t] at b; zlin b
  have l : cc C < 11 := by rw [c]; decide
  cases z : Drop C o with
  | nil =>
    refine sevenTwo ⟨a,ho,t,g,l,by decide,?_⟩ c w d
    rw [z]; intro _ h; nomatch h
  | cons x X =>
    obtain ⟨y,hy,b⟩ := exists_max (tx C) x X
    rw [← z] at hy b
    rcases zle_or_lt (tx C y) 2 with u|u
    · exact sevenTwo ⟨a,ho,t,g,l,by decide,fun _ h => zle_trans (b _ h) u⟩ c w d
    exact sevenThree ⟨a,ho,t,g,l,by decide,q⟩ c w d (subDrop hy) (zle_antisymm (q y hy) (zadd_one_le_of_lt u))
end
end EdgeProfiles
#print axioms EdgeProfiles.twoFree
#print axioms EdgeProfiles.twoPairs
#print axioms EdgeProfiles.six
#print axioms EdgeProfiles.sevenTwo
#print axioms EdgeProfiles.sevenThree
#print axioms EdgeProfiles.no108

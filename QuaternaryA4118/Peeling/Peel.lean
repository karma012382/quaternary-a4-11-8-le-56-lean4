import QuaternaryA4118.Peeling.Table
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Peeling
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells
noncomputable section



inductive Peel (r : Int) : Code → Code → Int → Int → Prop where
  | stop {C : Code} (low : ∀ x, x ∈ C → deg C x < r) : Peel r C C 0 0
  | step {C B : Code} {x : W} {d b : Int} (hx : x ∈ C) (lo : r ≤ deg C x)
      (top : ∀ y, y ∈ C → deg C y ≤ deg C x)
      (next : Peel r (Drop C x) B d b) : Peel r C B (1+d) (deg C x-r+b)

theorem peel (r : Int) (n : Nat) {C : Code} (hc : IsCode 4 11 8 C) (u : mass C ≤ (n:Int)) :
    ∃ B d b, Peel r C B d b := by
  induction n generalizing C with
  | zero =>
    cases C with
    | nil => exact ⟨_,_,_,.stop (fun _ h => nomatch h)⟩
    | cons x C =>
      change (C.length:Int)+1 ≤ 0 at u
      exact absurd (show (1:Int) ≤ 0 by zlin zadd_le_add (znn_ofNat C.length) u) (by decide)
  | succ n ih =>
    cases C with
    | nil => exact ⟨_,_,_,.stop (fun _ h => nomatch h)⟩
    | cons a L =>
      let C := a::L
      obtain ⟨x,hx,top⟩ := exists_max (deg C) a L
      rcases zle_or_lt r (deg C x) with v|v
      · change mass C ≤ (↑(n+1) : Int) at u
        rw [Int.natCast_succ,massDrop hc hx] at u
        obtain ⟨B,d,b,t⟩ := ih (isDrop hc x) (by zlin u)
        exact ⟨B,_,_,.step hx v top t⟩
      · exact ⟨_,_,_,.stop (fun y hy => zlt_of_le_of_lt (top _ hy) v)⟩

theorem Peel.stats {r d b : Int} {C B : Code} (p : Peel r C B d b) (hc : IsCode 4 11 8 C) :
    IsCode 4 11 8 B ∧ (∀ y, y ∈ B → y ∈ C) ∧ (∀ y, y ∈ B → deg B y < r) ∧
    0 ≤ d ∧ 0 ≤ b ∧ mass C = d + mass B ∧ count C = 2*(r*d+b)+count B ∧
    (∀ y, y ∈ C → deg C y ≤ r+b) := by
  induction p with
  | stop low =>
    exact ⟨hc,fun _ h => h,low,zle_refl _,zle_refl _,by ring,by ring,
      fun y hy => by zlin zle_of_lt (low y hy)⟩
  | @step C B x d b hx lo top _ ih =>
    obtain ⟨k,l,u,v,w,e,f,_⟩ := ih (isDrop hc x)
    refine ⟨k,fun y h => subDrop (l y h),u,?_,?_,?_,?_,?_⟩
    · zlin zadd_le_add zzero_le_one v
    · zlin zadd_le_add lo w
    · rw [massDrop hc hx,e]; ring
    · rw [countDrop hc hx,f]; ring
    · intro y hy; zlin zadd_le_add (top y hy) w

theorem deg_drop {C : Code} (hc : IsCode 4 11 8 C) {x : W} (hx : x ∈ C) (y : W) :
    deg C y = irr x y + deg (Drop C x) y := by
  unfold deg; rw [sumDrop hc hx (irr y),iSym y x]

theorem deg_mono {C : Code} (hc : IsCode 4 11 8 C) {x : W} (hx : x ∈ C) (y : W) :
    deg (Drop C x) y ≤ deg C y := by rw [deg_drop hc hx]; zlin iNN x y

def excess (d : Int) : Int := if d ≤ 2 then 0 else d-2
def exc (C : Code) := lsum C (fun x => excess (deg C x))

theorem excess_step (n a : Int) (v : 0 ≤ a) : excess (a+n) ≤ a + excess n := by
  unfold excess
  split <;> rename_i h
  · split <;> rename_i g
    · zlin v
    · zlin zadd_le_add v (zle_of_lt (zlt_of_not_le g))
  · split <;> rename_i g
    · zlin g
    · exact zle_of_eq (by ring)

theorem exc_drop {C : Code} (hc : IsCode 4 11 8 C) {x : W} (hx : x ∈ C)
    (hi : 3 ≤ deg C x) : exc C ≤ 2*deg C x-2+exc (Drop C x) := by
  have a : excess (deg C x) = deg C x - 2 := by
    unfold excess; split
    · rename_i h; exact absurd (zle_trans hi h) (by decide)
    · rfl
  have v : lsum (Drop C x) (fun y => excess (deg C y)) ≤
      lsum (Drop C x) (fun y => irr x y + excess (deg (Drop C x) y)) :=
    lsum_le (fun y _ => by rw [deg_drop hc hx y]; exact excess_step _ _ (iNN _ _))
  have e := sumDrop hc hx (irr x)
  rw [zeroSelf,zzero_add] at e
  change deg C x = _ at e
  rw [lsum_add,← e] at v
  unfold exc; rw [sumDrop hc hx,a]; zlin v

theorem Peel.excess_bound {d b : Int} {C B : Code} (p : Peel 3 C B d b) (hc : IsCode 4 11 8 C) :
    exc C ≤ 4*d+2*b := by
  generalize h : (3:Int) = r at p
  induction p with
  | @stop C low =>
    have z : exc C = 0 := by
      unfold exc
      rw [lsum_congr (g:=fun _ => 0) (fun x hx => by
        have u := zadd_one_le_of_lt (low x hx)
        rw [← h] at u
        exact ite_eq_left (show deg C x ≤ 2 by zlin u))]
      exact lsum_zero C
    rw [z]; decide
  | @step C B x d b hx lo _ _ ih =>
    have q := ih (isDrop hc x)
    rw [← h] at lo ⊢
    zlin zadd_le_add (exc_drop hc hx lo) q



theorem Peel.cap {r d b M : Int} {C B : Code} (p : Peel r C B d b) (hc : IsCode 4 11 8 C)
    (mx : ∀ x, x ∈ C → deg C x ≤ M) : b ≤ d*(M-r) := by
  induction p with
  | stop => exact zle_of_eq (by ring)
  | @step C B x d b hx _ _ _ ih =>
    have u := ih (isDrop hc x) (fun y hy => zle_trans (deg_mono hc hx y) (mx y (subDrop hy)))
    zlin zadd_le_add (mx x hx) u

theorem Peel.last {r d b : Int} {C B : Code} (p : Peel r C B d b) (hc : IsCode 4 11 8 C)
    (pos : 0 < d) :
    ∃ A x, IsCode 4 11 8 A ∧ x ∈ A ∧ B = Drop A x ∧ r ≤ deg A x ∧ d*(deg A x-r) ≤ b ∧
      (∀ y, y ∈ A → deg A y ≤ deg A x) ∧ (∀ y, y ∈ A → y ∈ C) ∧ (∀ y, deg A y ≤ deg C y) := by
  induction p with
  | stop => exact absurd pos (zlt_irrefl _)
  | @step C B x d b hx lo top next ih =>
    rcases zle_or_lt d 0 with v|v
    · obtain ⟨_,_,_,dn,bn,_,_,_⟩ := next.stats (isDrop hc x)
      have w := zle_antisymm v dn
      have e : B = Drop C x := by
        generalize eq : Drop C x = L at next
        cases next with
        | stop => rfl
        | @step L B y f a hy _ _ step =>
          have nn := (step.stats (isDrop (eq ▸ isDrop hc x) y)).2.2.2.1
          exact absurd (show (1:Int) ≤ 0 by zlin zadd_le_add nn v) (by decide)
      refine ⟨C,x,hc,hx,e,lo,?_,top,fun _ h => h,fun _ => zle_refl _⟩
      rw [w]; zlin bn
    · obtain ⟨A,y,ha,hy,e,l,u,ma,sub,dg⟩ := ih (isDrop hc x) v
      have m := fun z => zle_trans (dg z) (deg_mono hc hx z)
      have t := zle_trans (m y) (top y (subDrop (sub y hy)))
      refine ⟨A,y,ha,hy,e,l,?_,ma,fun w h => subDrop (sub w h),m⟩
      zlin zadd_le_add u t

end
end Peeling
#print axioms Peeling.peel
#print axioms Peeling.Peel.stats
#print axioms Peeling.deg_drop
#print axioms Peeling.deg_mono
#print axioms Peeling.excess_step
#print axioms Peeling.exc_drop
#print axioms Peeling.Peel.excess_bound
#print axioms Peeling.Peel.cap
#print axioms Peeling.Peel.last

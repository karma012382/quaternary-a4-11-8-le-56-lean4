import QuaternaryA4118.EdgeProfiles.Port
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace EdgeProfiles
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}

def odd (d : Int) := decide (d = 2*((d.toNat/2 : Nat):Int)+1)

theorem noOdd (e : odd d = true) (h : d = 2*n) : False := by
  have v := of_decide_eq_true e
  generalize ((d.toNat/2 : Nat):Int) = b at v
  rw [h] at v
  rcases zle_or_lt n b with u|u
  · exact absurd (show (1:Int) ≤ 0 by zlin zadd_le_add (zle_of_eq v.symm) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) u)) (by decide)
  exact absurd (show (1:Int) ≤ 0 by zlin zadd_le_add (zle_of_eq v) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt u))) (by decide)

def guess (a : Stat) (tau : Int) : Int :=
  let l := ((a.marked+1).toNat/2 : Nat)
  let v := ((a.need+tau-1).toNat/tau.toNat : Nat)
  let bump := if tau = 2 ∧ a.need = 2*(v:Int) ∧ odd a.demand = true then 1 else 0
  (max l (v+bump) : Nat)

def bonus (a : Stat) (k tau : Int) :=
  ind (decide (tau = 2 ∧ a.used < 2 ∧ 2*k < a.marked+a.poke))

def test (a : Stat) (tau m w q : Int) : Bool :=
  let k := guess a tau
  !a.good || (decide (a.used ≤ 2) &&
    decide (tau*(k-1) < a.need ∨ 2*(k-1) < a.marked ∨
       (tau = 2 ∧ a.need = 2*(k-1) ∧ odd a.demand = true)) &&
    decide (q ≤ w*((2-a.used)*k+a.price+bonus a k tau+4*ind (decide (m ≠ 0)))))

theorem lower {a : Stat} {l b f k tau g u v : Int} (aa : Paid a p n l b f)
    (hp : p ≤ tau*u) (hn : n ≤ tau*v) (eq : u+v = g) (ht : 0 ≤ tau)
    (loss : a.marked ≤ 2*g)
    (check : tau*(k-1) < a.need ∨ 2*(k-1) < a.marked ∨
       (tau = 2 ∧ a.need = 2*(k-1) ∧ odd a.demand = true)) : k ≤ g := by
  rcases zle_or_lt k g with h|h
  · exact h
  have y : g ≤ k-1 := by zlin zadd_one_le_of_lt h
  rw [← eq] at y
  have z : p+n ≤ tau*(k-1) := by zlin zadd_le_add (zadd_le_add hp hn) (zmul_le_mul_left ht y)
  rcases check with c|c|⟨c,e,r⟩
  · exact absurd c (znot_lt_of_le (zle_trans aa.min z))
  · rw [← eq] at loss
    exact absurd c (znot_lt_of_le (zle_trans loss (zmul_le_mul_left (by decide) y)))
  rw [c] at hp hn z
  have s := aa.sat (zle_antisymm aa.min (by rw [e]; exact z))
  have ne : n = 2*v := zle_antisymm hn (by
    have t := aa.min; rw [e] at t
    zlin zadd_le_add (zadd_le_add hp t) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) y))
  exact False.elim (noOdd (n:=p+v) r (by rw [← s,ne]; ring))

theorem sound {a : Stat} {l b f tau g u v : Int} (aa : Paid a p n l b f)
    (hp : p ≤ tau*u) (hn : n ≤ tau*v) (eq : u+v = g) (ht : 0 ≤ tau)
    (loss : 2*l+b ≤ 2*g) (poke : 2*l+n ≤ 2*g ∨ tau ≠ 2)
    (hw : 0 ≤ w) (h : test a tau m w q = true) :
    q ≤ w*((2-a.used)*g+f+4*ind (decide (m ≠ 0))) := by
  unfold test at h
  rw [aa.good] at h
  have z := or_r h rfl
  have cap := of_decide_eq_true (and_l (and_l z))
  have ck := of_decide_eq_true (and_r (and_l z))
  have cost := of_decide_eq_true (and_r z)
  let k := guess a tau
  have lk : k ≤ g := lower aa hp hn eq ht (by rw [aa.loss]; exact loss) ck
  have b0 : (2-a.used)*k + a.price + bonus a k tau ≤ (2-a.used)*g+f := by
    have base := zadd_le_add (zmul_le_mul_left (zsub_nonneg cap) lk) aa.price
    rcases poke with y|y
    · unfold bonus
      cases e : decide (tau = 2 ∧ a.used < 2 ∧ 2*k < a.marked+a.poke) with
      | false => rw [ind_false]; zlin base
      | true =>
        rw [ind_true]
        obtain ⟨_,h1,h2⟩ := of_decide_eq_true e
        rcases zle_or_lt g k with u|u
        · have v : a.price+1 ≤ f := by
            zlin zadd_le_add (zadd_le_add (zadd_one_le_of_lt h2) aa.poke)
              (zadd_le_add y (zmul_le_mul_left (by decide : (0:Int) ≤ 2) u))
          zlin zadd_le_add (zmul_le_mul_left (zsub_nonneg cap) lk) v
        zlin zadd_le_add (zadd_le_add (zmul_le_mul_left (zsub_nonneg cap) (zadd_one_le_of_lt u))
          (zadd_one_le_of_lt h1)) aa.price
    unfold bonus; rw [decide_eq_false (fun h => y h.1),ind_false]; zlin base
  exact zle_trans cost (zmul_le_mul_left hw (zadd_le_add b0 (zle_refl _)))
end
end EdgeProfiles
#print axioms EdgeProfiles.noOdd
#print axioms EdgeProfiles.lower
#print axioms EdgeProfiles.sound

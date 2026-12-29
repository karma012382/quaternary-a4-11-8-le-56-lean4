import QuaternaryA4118.ExtremalBand.Main
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace EdgeProfiles
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}


def residue (z : Int) := if z = -4 ∨ z = -1 ∨ z = 2 then (2:Int)
  else if z = -2 ∨ z = 1 then 1 else 0

theorem smallRange (a : -4 ≤ z) (b : z ≤ 2) :
    z = -4 ∨ z = -3 ∨ z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 := by
  rcases zle_or_lt z (-4) with h|h
  · exact .inl (zle_antisymm h a)
  right
  rcases zle_or_lt z (-3) with l|l
  · exact .inl (zle_antisymm l (zadd_one_le_of_lt h))
  right
  rcases zle_or_lt z (-2) with f|f
  · exact .inl (zle_antisymm f (zadd_one_le_of_lt l))
  right
  rcases zle_or_lt z (-1) with e|e
  · exact .inl (zle_antisymm e (zadd_one_le_of_lt f))
  right
  rcases zle_or_lt z 0 with v|v
  · exact .inl (zle_antisymm v (zadd_one_le_of_lt e))
  right
  rcases zle_or_lt z 1 with g|g
  · exact .inl (zle_antisymm g (zadd_one_le_of_lt v))
  exact .inr (zle_antisymm b (zadd_one_le_of_lt g))

theorem resOK (a : -4 ≤ z) (b : z ≤ 2) :
    0 ≤ residue z ∧ residue z ≤ 2 ∧ Tri (residue z-z) := by
  rcases smallRange a b with h|h|h|h|h|h|h <;> rw [h]
  all_goals refine ⟨by decide,by decide,?_⟩
  all_goals first | exact ⟨2,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨0,rfl⟩

def half (d : Int) := if d = 0 then (0:Int) else if d ≤ 2 then 1 else 2

theorem roundPort (a : 0 ≤ d) (b : d ≤ 4) :
    d ≤ 2*half d ∧ 2*half d ≤ d+1 := by
  unfold half
  split
  · rename_i h; rw [h]; decide
  rename_i h
  split
  · rename_i f
    have u := zadd_one_le_of_lt (zlt_of_not_le (fun l => h (zle_antisymm l a)))
    exact ⟨f,by zlin u⟩
  rename_i f
  exact ⟨b,by zlin zadd_one_le_of_lt (zlt_of_not_le f)⟩

theorem leastPort (hp : 0 ≤ p) (hn : 0 ≤ n) (hd : 0 ≤ d) (up : d ≤ 4)
    (alt : 2*p+n = d ∨ (d ≤ 2 ∧ Tri (2*p+n-d))) :
    half d ≤ p+n ∧ (half d = p+n → 2*p+n = d) := by
  have a := (roundPort hd up).2
  have f : 2*p+n = d ∨ d+3 ≤ 2*p+n := by
    rcases alt with h|⟨h,k,e⟩
    · exact .inl h
    rcases zle_or_lt k 0 with v|v
    · rcases zle_or_lt 0 k with y|y
      · rw [zle_antisymm v y] at e; exact .inl (by lin_eq e)
      have u := zmul_le_mul_left (by decide : (0:Int) ≤ 3) (zadd_one_le_of_lt y)
      have z : (1:Int) ≤ 0 := by
        zlin zadd_le_add (zadd_le_add u (zle_of_eq e)) (zadd_le_add h
          (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) hp) hn))
      exact absurd z (by decide)
    right; zlin zadd_le_add (zle_of_eq e.symm) (zmul_le_mul_left (by decide : (0:Int) ≤ 3) (zadd_one_le_of_lt v))
  rcases f with e|e
  · refine ⟨?_,fun _ => e⟩
    rcases zle_or_lt (half d) (p+n) with u|u
    · exact u
    have a : 2*half d ≤ 2*p+n+1 := by zlin zadd_le_add a (zle_of_eq e.symm)
    exact absurd (show (1:Int) ≤ 0 by zlin zadd_le_add a (zadd_le_add hn
      (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt u)))) (by decide)
  have l : half d+1 ≤ p+n := zle_of_mul_le_mul_left (by decide : (0:Int) < 2)
    (by zlin zadd_le_add a (zadd_le_add e hn))
  exact ⟨zle_of_lt l,fun h => False.elim (znot_lt_of_le (zle_of_eq h.symm) l)⟩

structure Stat where
  labels : Int
  used : Int
  demand : Int
  need : Int
  marked : Int
  price : Int
  poke : Int
  good : Bool

def join (a b : Stat) : Stat :=
  ⟨a.labels+b.labels,a.used+b.used,a.demand+b.demand,a.need+b.need,
   a.marked+b.marked,a.price+b.price,a.poke+b.poke,a.good && b.good⟩


def item (s h y m j t : Int) : Stat :=
  let d := if s = 1 then 2+h-m else residue (h-m)
  ⟨s,j*s,d,half d,s*d,j*half d,j*(1-s)*ind (decide (d = 1)),
    decide (0 ≤ d ∧ (s = 1 ∨ t-2 ≤ y))⟩

structure Paid (a : Stat) (p n l b f : Int) : Prop where
  good : a.good = true
  min : a.need ≤ p+n
  sat : a.need = p+n → 2*p+n = a.demand
  loss : a.marked = 2*l+b
  price : a.price ≤ f
  poke : a.marked+a.poke+a.price ≤ 2*l+n+f

theorem merge {a c : Stat} {l b f u v g h y : Int}
    (aa : Paid a p n l b f) (cc : Paid c u v g h y) :
    Paid (join a c) (p+u) (n+v) (l+g) (b+h) (f+y) := by
  refine ⟨by unfold join; dsimp only; rw [aa.good,cc.good]; rfl,?_,?_,?_,?_,?_⟩
  · change a.need+c.need ≤ _; zlin zadd_le_add aa.min cc.min
  · intro e; change a.need+c.need = _ at e
    have q := aa.sat (zle_antisymm aa.min (by zlin zadd_le_add (zle_of_eq e.symm) cc.min))
    have r := cc.sat (zle_antisymm cc.min (by zlin zadd_le_add (zle_of_eq e.symm) aa.min))
    change _ = a.demand+c.demand; rw [← q,← r]; ring
  · change a.marked+c.marked = _; rw [aa.loss,cc.loss]; ring
  · exact zadd_le_add aa.price cc.price
  · change a.marked+c.marked+(a.poke+c.poke)+(a.price+c.price) ≤ _
    zlin zadd_le_add aa.poke cc.poke

theorem payItem {s h y j : Int} (hp : 0 ≤ p) (hn : 0 ≤ n) (hs : s = 0 ∨ s = 1)
    (hj : j = 0 ∨ j = 1) (lo : -4 ≤ h-m) (up : h-m ≤ 2)
    (ins : s = 1 → 2*p+n = 2+h-m) (ext : s = 0 → Tri (2*p+n-(h-m)))
    (bill : s = 0 → t-2 ≤ y) :
    Paid (item s h y m j t) p n (s*p) (s*n) (j*(p+n)) := by
  have jn : 0 ≤ j := by rcases hj with e|e <;> rw [e] <;> decide
  rcases hs with e|e <;> rw [e] at ins ext bill ⊢
  · have a := resOK lo up
    have u : Tri (2*p+n-residue (h-m)) := by
      rw [show 2*p+n-residue (h-m) = 2*p+n-(h-m)-(residue (h-m)-(h-m)) by ring]
      exact tsub (ext rfl) a.2.2
    have v := leastPort hp hn a.1 (zle_trans a.2.1 (by decide)) (.inr ⟨a.2.1,u⟩)
    unfold item
    dsimp only; rw [ite_eq_right (by decide : (0:Int) ≠ 1)]
    refine ⟨decide_eq_true ⟨a.1,.inr (bill rfl)⟩,v.1,v.2,by dsimp only; ring,
      zmul_le_mul_left jn v.1,?_⟩
    dsimp only
    rcases hj with z|z
    · rw [z]; zlin hn
    rw [z]
    cases f : decide (residue (h-m) = 1) with
    | false => rw [ind_false]; zlin zadd_le_add v.1 hn
    | true =>
      rw [ind_true]
      rcases zle_or_lt (p+n) (half (residue (h-m))) with a|a
      · have g := v.2 (zle_antisymm v.1 a)
        rw [of_decide_eq_true f] at g
        have i : 1 ≤ n := by
          rcases zle_or_lt p 0 with b|b
          · zlin zadd_le_add (zle_of_eq g.symm) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) b)
          exact absurd (show (1:Int) ≤ 0 by zlin zadd_le_add (zle_of_eq g) (zadd_le_add hn
            (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt b)))) (by decide)
        zlin zadd_le_add v.1 i
      zlin zadd_le_add (zadd_one_le_of_lt a) hn
  · have r := ins rfl
    have a : 0 ≤ 2+h-m := by rw [← r]; zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) hp) hn
    have v := leastPort hp hn a (by zlin up) (.inl r)
    unfold item
    dsimp only; rw [ite_eq_left (rfl : (1:Int) = 1)]
    refine ⟨decide_eq_true ⟨a,.inl rfl⟩,v.1,v.2,?_,zmul_le_mul_left jn v.1,?_⟩
    · dsimp only; rw [← r]; ring
    dsimp only; zlin zadd_le_add (zle_of_eq r.symm) (zmul_le_mul_left jn v.1)
end
end EdgeProfiles
#print axioms EdgeProfiles.smallRange
#print axioms EdgeProfiles.resOK
#print axioms EdgeProfiles.roundPort
#print axioms EdgeProfiles.leastPort
#print axioms EdgeProfiles.merge
#print axioms EdgeProfiles.payItem

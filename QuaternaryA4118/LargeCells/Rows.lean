import QuaternaryA4118.LargeCells.Mid
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

 
namespace LargeCells
open CodeLab AqIV CodeFoundation ColumnLoss
noncomputable section


def row (L : Code) (x : W) := lsum L (loss x)
def heat (L : Code) (f : W → Int) := lsum L (fun x => f x * row L x)
def heatCol (C : Code) (f : W → Int) (i : Nat) := S 4 (fun b => heat (cell C i b) f)
def freq (C : Code) (x : W) := S 11 (fun k => flag C k x)
theorem rowNN {C : Code} (hc : IsCode 4 11 8 C) {x : W} (hx : x ∈ C) :
    0 ≤ row C x := lsum_nonneg (fun _ hy => (pair_facts hc hx hy).1)

theorem heatSum (L : Code) (f : Nat → W → Int) :
    heat L (fun x => S 11 (fun k => f k x)) = S 11 (fun k => heat L (f k)) := by
  unfold heat
  rw [lsum_congr' (fun x => (S_mul_right 11 (row L x) (fun k => f k x)).symm),lsum_S]

theorem heat_all {C : Code} (hc : IsCode 4 11 8 C) (f : W → Int) :
    S 11 (heatCol C f) = 2*lsum C (fun x => f x * deg C x) := by
  unfold heatCol heat row
  rw [S_congr (fun i _ => sumCell C i (fun b x => f x * lsum (cell C i b) (loss x))),← lsum_S,← lsum_mul]
  apply lsum_congr
  intro x hx
  rw [S_mul, zmul_comm (2:Int), zmul_assoc]
  apply congrArg (fun z => f x * z)
  unfold cell deg
  rw [S_congr (fun i _ => filterSum (fun y => Nat.beq (coord i y) (coord i x)) (loss x) C),
    ← lsum_S,zmul_comm _ (2:Int),← lsum_mul]
  apply lsum_congr
  intro y hy
  rw [S_mul_right,agS,show (ag2 y x : Int) = ag x y by unfold ag; rw [ag_comm]]
  exact (pair_facts hc hx hy).2.1

theorem cover {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57)
    {k : Nat} (hk : k < 11) :
    82*howmany C k ≤ S 11 (heatCol C (flag C k)) := by
  have u := lsum_le (L:=C) (fun _ hx => duty hc hk hx)
  rw [lsum_sub,lsum_const,flag_sum,lsum_swap,show (C.length:Int) = 57 from hm] at u
  rw [lsum_congr' (fun y => lsum_mul_right C (flag C k y) (fun x => irr x y))] at u
  have eq : lsum C (fun y => lsum C (fun x => irr x y)*flag C k y) =
      lsum C (fun y => flag C k y*deg C y) := by
    apply lsum_congr'
    intro y
    rw [zmul_comm,lsum_congr' (fun x => iSym x y)]
    rfl
  rw [eq] at u
  rw [heat_all hc]
  zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) u

theorem coverAll {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) :
    82*H C ≤ S 11 (heatCol C (freq C)) := by
  have u := S_le (n:=11) (fun k hk => cover hc hm hk)
  rw [S_mul,S_swap] at u
  apply zle_trans u
  apply zle_of_eq
  apply S_congr
  intro i _
  unfold heatCol freq
  rw [S_swap]
  exact S_congr (fun b _ => (heatSum (cell C i b) (flag C)).symm)

theorem zero16 {C : Code} (hc : IsCode 4 11 8 C) {i b : Nat}
    (hi : i < 11) (t : size C i b = 16) : localLoss (cell C i b) = 0 := by
  apply zle_antisymm _ (cell_loss_nn hc i b)
  rw [loss_exact (isCell hc i b) hi (fixed_cell C i b)]
  change 2*capPoly (size C i b) - _ ≤ 0
  rw [t]; unfold capPoly; zlin dd_nonneg (cell C i b) i

theorem full_zero {C : Code} (hc : IsCode 4 11 8 C) {i : Nat} (hi : i < 11)
    {x y : W} (hx : x ∈ C) (hy : y ∈ C) (e : Nat.beq (cell C i (coord i x)).length 16 = true)
    (eq : coord i x = coord i y) : loss x y = 0 := by
  let L := cell C i (coord i x)
  have l : IsCode 4 11 8 L := isCell hc _ _
  have a : x ∈ L := mem_lfilter_of _ C x hx (nbeq_refl _)
  have b : y ∈ L := mem_lfilter_of (fun w => Nat.beq (coord i w) (coord i x)) C y hy
    (by rw [eq,nbeq_refl])
  have z : localLoss L = 0 := zero16 hc hi (full_card _ _ _ e)
  have v := lsum_zero_each (fun u hu => rowNN l hu) z x a
  exact lsum_zero_each (fun w hw => (pair_facts l a hw).1) v y b

theorem flag_eq {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) {k : Nat}
    (hk : k < 11) {x y : W} (fx : Nat.beq (cell C k (coord k x)).length 16 = true)
    (fy : Nat.beq (cell C k (coord k y)).length 16 = true) : coord k x = coord k y := by
  cases e : Nat.beq (coord k x) (coord k y) with
  | true => exact nbeq_eq e
  | false =>
    have u : S 4 (fun a => ind (Nat.beq a (coord k x))*1 + ind (Nat.beq a (coord k y))*1) ≤ howmany C k := by
      apply S_le
      intro a _
      unfold full
      cases p : Nat.beq a (coord k x) with
      | true => rw [nbeq_eq p,e,fx]; decide
      | false =>
        rw [ind_false]
        cases q : Nat.beq a (coord k y) with
        | true => rw [nbeq_eq q,fy]; decide
        | false => rw [ind_false]; exact ind_nonneg _
    rw [S_add,S_beq (c_lt x) (fun _ => 1),S_beq (c_lt y) (fun _ => 1)] at u
    exact absurd (zle_trans u (atMostOne hc hm hk)) (by decide)

theorem half {C L : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) {k : Nat}
    (hk : k < 11) (sub : ∀ x, x ∈ L → x ∈ C) :
    2*heat L (flag C k) ≤ howmany C k * localLoss L := by
  let f := flag C k
  have single : ∀ x, f x ≤ howmany C k := fun x => ssingle (c_lt x) (full C k) (fun _ _ => ind_nonneg _)
  have u : lsum L (fun x => lsum L (fun y => f x * loss x y + f y * loss y x))
      ≤ lsum L (fun x => lsum L (fun y => howmany C k * loss x y)) := by
    apply lsum_le
    intro x hx
    apply lsum_le
    intro y hy
    have n := (pair_facts hc (sub _ hx) (sub _ hy)).1
    rw [show loss y x = loss x y by unfold loss ag diag; rw [ag_comm,hd_comm]]
    rcases zle_or_lt (f x + f y) (howmany C k) with a|a
    · zlin zmul_le_mul_right n a
    have p : Nat.beq (cell C k (coord k x)).length 16 = true := by
      cases h : Nat.beq (cell C k (coord k x)).length 16 with
      | true => rfl
      | false => exact absurd a (znot_lt_of_le (by rw [show f x = 0 by unfold f flag full; rw [h,ind_false]]; zlin single y))
    have q : Nat.beq (cell C k (coord k y)).length 16 = true := by
      cases h : Nat.beq (cell C k (coord k y)).length 16 with
      | true => rfl
      | false => exact absurd a (znot_lt_of_le (by rw [show f y = 0 by unfold f flag full; rw [h,ind_false]]; zlin single x))
    rw [full_zero hc hk (sub _ hx) (sub _ hy) p (flag_eq hc hm hk p q)]
    zlin zle_refl (0:Int)
  rw [lsum_congr' (fun x => lsum_add L (fun y => f x * loss x y) (fun y => f y * loss y x)),
      lsum_add,lsum_swap L L (fun x y => f y * loss y x),
      lsum_congr' (fun x => lsum_mul L (f x) (loss x)),
      lsum_congr' (fun x => lsum_mul L (howmany C k) (loss x)),lsum_mul] at u
  unfold heat row localLoss
  unfold f at u
  zlin u

theorem subcell (C : Code) (i b : Nat) : ∀ x, x ∈ cell C i b → x ∈ C :=
  fun x hx => (mem_lfilter (fun w => Nat.beq (coord i w) b) C x hx).1

theorem heat_self {C : Code} (hc : IsCode 4 11 8 C) {i : Nat} (hi : i < 11) (b : Nat) :
    heat (cell C i b) (flag C i) = 0 := by
  have e : heat (cell C i b) (flag C i) = full C i b * localLoss (cell C i b) := by
    unfold heat localLoss row
    rw [← lsum_mul]
    exact lsum_congr (fun x hx => by unfold flag; rw [fixed_cell C i b x hx])
  rw [e]
  unfold full
  cases q : Nat.beq (cell C i b).length 16 with
  | false => rw [ind_false]; ring
  | true => rw [zero16 hc hi (full_card C i b q),ind_true]; rfl

theorem halfAll {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57)
    {i : Nat} (_hi : i < 11) (b : Nat) :
    2*heat (cell C i b) (freq C) ≤ H C * localLoss (cell C i b) := by
  have u := S_le (n:=11) (fun k hk => half hc hm hk (subcell C i b))
  rw [S_mul,S_mul_right,← heatSum (cell C i b) (flag C)] at u
  exact u

def miss (u : Int) : Int := if u ≤ 3 then 3-u else 0
theorem missNN (u : Int) : 0 ≤ miss u := by
  unfold miss; split
  · rename_i h; zlin h
  · exact zle_refl _
theorem missCut (u : Int) : 2*miss u ≤ pp u := by
  unfold miss; split
  · exact pp_ge u
  · exact pp_nonneg _
theorem missSum (u : Int) : u*miss u ≤ pp u := by
  unfold miss; split
  · rename_i h
    rcases zle_or_lt u 2 with a|a
    · exact zle_trans (zmul_le_mul_right (zsub_nonneg h) a) (pp_ge u)
    · rw [zle_antisymm h (zadd_one_le_of_lt a)]; decide
  · zlin pp_nonneg u

def er (L : Code) (j : Nat) (x : W) := miss (size L j (coord j x))
def err (L : Code) (i : Nat) (x : W) := S 11 (fun j => off i j * er L j x)

theorem erSum (L : Code) (j : Nat) : lsum L (er L j) ≤ colPP L j := by
  unfold er
  rw [← sumCell L j (fun a _ => miss (size L j a))]
  apply S_le
  intro a _
  rw [lsum_const]
  exact missSum (size L j a)
theorem errSum (L : Code) (i : Nat) : lsum L (err L i) ≤ dd L i := by
  unfold err
  rw [lsum_S]
  apply S_le
  intro j _
  rw [lsum_mul]
  exact zmul_le_mul_left (off_nonneg i j) (erSum L j)
theorem errBound (L : Code) (i : Nat) (x : W) : 2*err L i x ≤ dd L i := by
  unfold err; rw [← S_mul]
  apply S_le; intro j _
  rw [rmul_left_comm]
  exact zmul_le_mul_left (off_nonneg i j) (zle_trans (missCut _)
    (ssingle (c_lt x) (fun a => pp (size L j a)) (fun _ _ => pp_nonneg _)))

theorem rowEq {C : Code} (hc : IsCode 4 11 8 C) {j b : Nat} (hj : j < 11)
    {x : W} (hx : x ∈ cell C j b) :
    row (cell C j b) x = 2*size C j b - 22 +
      S 11 (fun k => off j k * (3 - size (cell C j b) k (coord k x))) := by
  have hG := isCell hc j b
  have e1 : lsum (cell C j b) (loss x) = lsum (cell C j b) (fun _ => 3) -
      lsum (cell C j b) (fun y => (ag2 x y : Int)) + 8 * lsum (cell C j b) (diag x) := by
    rw [← lsum_mul, ← lsum_sub, ← lsum_add]; exact lsum_congr' (fun y => rfl)
  have e3 : lsum (cell C j b) (fun _ => (3:Int)) = size C j b * 3 := lsum_const _ _
  have e4 : lsum (cell C j b) (diag x) = 1 := lsum_diag_one hG hx
  have e2 : lsum (cell C j b) (fun y => (ag2 x y : Int)) =
      S 11 (fun k => size (cell C j b) k (coord k x)) := by
    rw [lsum_congr' (fun y => (agS x y).symm), lsum_S]
    apply S_congr; intro k _
    rw [size_occ]; unfold occB
    exact lsum_congr' (fun y => by rw [nbeq_comm])
  have hxj : coord j x = b := nbeq_eq (mem_lfilter (fun y => Nat.beq (coord j y) b) C x hx).2
  have s1 : S 11 (fun k => size (cell C j b) k (coord k x)) =
      S 11 (fun k => off j k * size (cell C j b) k (coord k x)) +
        S 11 (fun k => ind (Nat.beq k j) * size (cell C j b) k (coord k x)) := by
    rw [← S_add]; exact S_congr (fun k _ => by unfold off; ring)
  have s2 : S 11 (fun k => ind (Nat.beq k j) * size (cell C j b) k (coord k x)) = size C j b := by
    have t : S 11 (fun k => ind (Nat.beq k j) * size (cell C j b) k (coord k x)) =
        size (cell C j b) j (coord j x) := S_beq hj (fun k => size (cell C j b) k (coord k x))
    rw [t, hxj, size_self]
  have e6 : S 11 (fun k => off j k * (3 - size (cell C j b) k (coord k x))) =
      3 * S 11 (off j) - S 11 (fun k => off j k * size (cell C j b) k (coord k x)) := by
    rw [← S_mul, ← S_sub]; exact S_congr (fun k _ => by ring)
  unfold row
  rw [e6, offsum hj,e1,e3,e4,e2,s1,s2]
  ring

theorem cross4 {C : Code} (hc : IsCode 4 11 8 C) {i b j : Nat} (hi : i < 11)
    (hb : b < 4) (hj : j < 11) (ne : j ≠ i) (x : W)
    (q : Nat.beq (cell C j (coord j x)).length 16 = true) :
    size (cell C i b) j (coord j x) = 4 := by
  rw [size_symm]
  exact full_uniform (isCell hc j _) hj (fixed_cell C j _) (full_card C j _ q) hi ne.symm hb

theorem rowBound {C : Code} (hc : IsCode 4 11 8 C) {i b : Nat} (hi : i < 11)
    (hb : b < 4) {x : W} (hx : x ∈ cell C i b) :
    row (cell C i b) x + (freq C x - flag C i x) ≤ 2*size C i b - 22 + err (cell C i b) i x := by
  rw [rowEq hc hi hx]
  unfold freq err
  rw [← off_sum hi (fun j => flag C j x),zadd_assoc,← S_add]
  apply zadd_le_add (zle_refl _)
  apply S_le
  intro j hj
  rw [← zmul_add]
  cases e : Nat.beq j i with
  | true => unfold off; rw [e,ind_true]; zlin zle_refl (0:Int)
  | false =>
    apply zmul_le_mul_left (off_nonneg i j)
    unfold flag full er
    cases v : Nat.beq (cell C j (coord j x)).length 16 with
    | true => rw [cross4 hc hi hb hj (nbeq_ne e) x v,ind_true]; decide
    | false =>
      rw [ind_false]
      unfold miss
      split
      · zlin zle_refl (0:Int)
      · rename_i h
        exact zle_trans (by zlin zle_of_lt (zlt_of_not_le h)) (zle_refl _)

end
end LargeCells
#print axioms LargeCells.rowNN
#print axioms LargeCells.heatSum
#print axioms LargeCells.heat_all
#print axioms LargeCells.cover
#print axioms LargeCells.coverAll
#print axioms LargeCells.zero16
#print axioms LargeCells.full_zero
#print axioms LargeCells.flag_eq
#print axioms LargeCells.half
#print axioms LargeCells.subcell
#print axioms LargeCells.heat_self
#print axioms LargeCells.halfAll
#print axioms LargeCells.missNN
#print axioms LargeCells.missCut
#print axioms LargeCells.missSum
#print axioms LargeCells.erSum
#print axioms LargeCells.errSum
#print axioms LargeCells.errBound
#print axioms LargeCells.rowEq
#print axioms LargeCells.cross4
#print axioms LargeCells.rowBound

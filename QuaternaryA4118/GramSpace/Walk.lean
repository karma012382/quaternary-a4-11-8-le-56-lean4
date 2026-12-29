import QuaternaryA4118.Peeling.Main
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace GramSpace
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling
noncomputable section

abbrev Valid := IsCode 4 11 8
def Small (C : Code) := ∀ z, z ∈ C → deg C z ≤ 2
def Sub (B C : Code) := ∀ z, z ∈ B → z ∈ C
def Perp (v : V) (C : Code) := ∀ z, z ∈ C → Orth v (liftW z)

theorem splitDrop {C : Code} (hc : Valid C) {x z : W} (hx : x ∈ C) (hz : z ∈ C) :
    z = x ∨ z ∈ Drop C x := by
  have a : z = x ∨ Far 8 x z := by
    induction C with
    | nil => nomatch hx
    | cons w L ih =>
      cases hx with
      | head =>
        cases hz with
        | head => exact .inl rfl
        | tail _ h => exact .inr (allFar_mem hc.1 _ h)
      | tail _ h =>
        cases hz with
        | head =>
          right; unfold Far; rw [hd_comm]; exact allFar_mem hc.1 _ h
        | tail _ k => exact ih hc.2 h k
  rcases a with e|f
  · exact .inl e
  right; apply mem_lfilter_of _ _ _ hz
  rw [nbeq_false (Nat.ne_of_gt f.2)]; rfl

theorem subSmall {C : Code} (hc : Valid C) (s : Small C) {x : W} (hx : x ∈ C) :
    Small (Drop C x) := fun z hz => zle_trans (deg_mono hc hx z) (s z (subDrop hz))

theorem dn (C : Code) (x : W) : 0 ≤ deg C x := lsum_nonneg (fun _ _ => iNN _ _)

theorem rem {C : Code} (hc : Valid C) {x : W} (hx : x ∈ C) :
    deg C x = deg (Drop C x) x := by rw [deg_drop hc hx,zeroSelf,zzero_add]

 
inductive Walk : Code → W → Code → Nat → Prop where
  | stop {C x} (hx : x ∈ C) (d : deg C x = 0) : Walk C x (Drop C x) 0
  | step {C x y B n} (hx : x ∈ C) (d : deg C x = 1) (hy : y ∈ Drop C x)
      (e : irr x y = 1) (next : Walk (Drop C x) y B n) : Walk C x B (n+1)

theorem walk (l : Nat) {C : Code} (hc : Valid C) (s : Small C) (b : mass C ≤ (l:Int))
    {x : W} (hx : x ∈ C) (d : deg C x ≤ 1) : ∃ B n, Walk C x B n := by
  induction l generalizing C x with
  | zero =>
    rw [massDrop hc hx] at b
    change 1+((Drop C x).length:Int) ≤ 0 at b
    exact absurd (show (1:Int) ≤ 0 by zlin zadd_le_add b (znn_ofNat (Drop C x).length)) (by decide)
  | succ l ih =>
    rcases hasEdge (Drop C x) x with ⟨y,hy,e⟩|a
    · have k := s y (subDrop hy)
      rw [deg_drop hc hx,e] at k
      have u := singleNN hy (f:=irr x) (fun _ _ => iNN _ _)
      rw [e] at u
      rw [Int.natCast_succ,massDrop hc hx] at b
      obtain ⟨B,n,w⟩ := ih (isDrop hc x) (subSmall hc s hx) (by zlin b) hy (by zlin k)
      exact ⟨_,_,.step hx (zle_antisymm d (by rw [rem hc hx]; exact u)) hy e w⟩
    · exact ⟨_,_,.stop hx ((rem hc hx).trans a)⟩

theorem quiet {C : Code} (hc : Valid C) {x y : W} (hx : x ∈ C)
    (hy : y ∈ Drop C x) (d : deg C x = 1) (e : irr x y = 1) :
    deg (Drop (Drop C x) y) x = 0 := by
  rw [rem hc hx,deg_drop (isDrop hc x) hy,iSym y x,e] at d
  lin_eq d

theorem Walk.sub {C B : Code} {x : W} {n : Nat} (w : Walk C x B n) :
    Sub B (Drop C x) := by
  induction w with
  | stop => exact fun _ h => h
  | step _ _ _ _ _ ih => exact fun _ h => subDrop (ih _ h)

theorem Walk.stats {C B : Code} {x : W} {n : Nat} (w : Walk C x B n) (hc : Valid C) :
    Valid B ∧ mass C = 1+(n:Int)+mass B ∧ count C = 2*(n:Int)+count B ∧
    (∀ z, z ∈ B → deg C z = deg B z) := by
  induction w with
  | @stop C x hx d =>
    refine ⟨isDrop hc x,?_,?_,?_⟩
    · rw [massDrop hc hx]; change _ = 1+0+_; ring
    · rw [countDrop hc hx,d]; rfl
    · intro z hz
      have k := singleNN hz (f:=irr x) (fun _ _ => iNN _ _)
      rw [rem hc hx] at d
      rw [deg_drop hc hx,zle_antisymm (zle_trans k (zle_of_eq d)) (iNN x z),zzero_add]
  | @step C x y B n hx d hy e w ih =>
    obtain ⟨a,b,c,u⟩ := ih (isDrop hc x)
    refine ⟨a,?_,?_,?_⟩
    · rw [massDrop hc hx,b,Int.natCast_succ]; ring
    · rw [countDrop hc hx,d,c,Int.natCast_succ]; ring
    · intro z hz
      have k := singleNN (w.sub z hz) (f:=irr x) (fun _ _ => iNN _ _)
      rw [deg_drop hc hx,zle_antisymm (zle_trans k (zle_of_eq (quiet hc hx hy d e))) (iNN x z),zzero_add,u z hz]

theorem Walk.out {C B : Code} {x : W} {n : Nat} (w : Walk C x B n) (hc : Valid C) :
    Perp (liftW x) B := by
  cases w with
  | stop hx d => exact noEdge (fun _ h => farDrop hc hx h) (by rw [← rem hc hx,d]; exact zle_refl _)
  | step hx d hy e w =>
    exact fun _ h => noEdge (fun _ k => farDrop hc hx (subDrop k))
      (zle_of_eq (quiet hc hx hy d e)) _ (w.sub _ h)

inductive Component : Code → Code → Nat → Int → Prop where
  | path {C x B n} (w : Walk C x B n) : Component C B n 0
  | cycle {C x y B n} (hx : x ∈ C) (d : deg C x = 2)
      (hy : y ∈ Drop C x) (e : irr x y = 1) (w : Walk (Drop C x) y B (n+1))
      (closed : deg B x = 0) : Component C B (n+2) 1

theorem component {a : W} {A : Code} (hc : Valid (a::A)) (s : Small (a::A)) :
    ∃ B n r, Component (a::A) B n r := by
  let C := a::A
  obtain ⟨x,hx,l⟩ := exists_max (fun z => -deg C z) a A
  rcases zle_or_lt (deg C x) 1 with d|d
  · obtain ⟨B,n,w⟩ := walk C.length hc s (zle_refl _) hx d
    exact ⟨_,_,_,.path w⟩
  have u : ∀ z, z ∈ C → deg C z = 2 := fun z hz =>
    zle_antisymm (s z hz) (by zlin zadd_le_add (zadd_one_le_of_lt d) (l z hz))
  have t := u x hx
  rcases hasEdge (Drop C x) x with ⟨y,hy,e⟩|none
  case inr => exact absurd (t.symm.trans ((rem hc hx).trans none)) (by decide)
  have k := u y (subDrop hy)
  rw [deg_drop hc hx,e] at k
  have h := isDrop hc x
  obtain ⟨B,n,w⟩ := walk (Drop C x).length h (subSmall hc s hx) (zle_refl _) hy (by zlin zle_of_eq k)
  cases n with
  | zero =>
    cases w with
    | stop _ g => rw [g] at k; exact absurd k (by decide)
  | succ n =>
    obtain ⟨hb,_,_,v⟩ := w.stats h
    have b : deg B x ≤ 1 := by
      rw [rem hc hx,deg_drop h hy,iSym y x,e] at t
      have cmp : ∀ {L R : Code} {p : W} {i : Nat}, Walk L p R i → Valid L → deg R x ≤ deg (Drop L p) x := by
        intro L R p i Wt
        induction Wt with
        | stop => exact fun _ => zle_refl _
        | step _ _ hy _ _ ih => exact fun g => zle_trans (ih (isDrop g _)) (deg_mono (isDrop g _) hy x)
      exact zle_trans (cmp w h) (by zlin zle_of_eq t)
    have eq : (B.length:Int)*2 = deg B x + count B := by
      have g : ∀ z, z ∈ B → (2:Int) = irr x z + deg B z := by
        intro z hz
        have j := u z (subDrop (subDrop (w.sub _ hz)))
        rw [deg_drop hc hx,v z hz] at j
        exact j.symm
      have j := lsum_congr g
      rw [lsum_const,lsum_add] at j; exact j
    obtain ⟨m,f⟩ := count_even hb
    rw [f] at eq
    have z : deg B x = 0 := by
      rcases zle_or_lt (B.length:Int) m with i|i
      · exact zle_antisymm (by zlin zadd_le_add (zle_of_eq eq.symm) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) i)) (dn _ _)
      exact absurd (show (2:Int) ≤ 1 by zlin zadd_le_add (zadd_le_add b (zle_of_eq eq)) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt i))) (by decide)
    exact ⟨_,_,_,.cycle hx (u x hx) hy e w z⟩
end
end GramSpace
#print axioms GramSpace.splitDrop
#print axioms GramSpace.subSmall
#print axioms GramSpace.dn
#print axioms GramSpace.rem
#print axioms GramSpace.walk
#print axioms GramSpace.quiet
#print axioms GramSpace.Walk.sub
#print axioms GramSpace.Walk.stats
#print axioms GramSpace.Walk.out
#print axioms GramSpace.component

import QuaternaryA4118.LargeCells.Base
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

 
namespace LargeCells
open CodeLab AqIV CodeFoundation ColumnLoss
noncomputable section

 
theorem packingPlus (n : Nat) {C : Code} (hc : IsCode 4 11 8 C) (hn : mass C ≤ (n:Int)) :
    ∃ D R, Pack C D R ∧ (D.length:Int)+(R.length:Int) ≤ mass C+1 := by
  induction n generalizing C with
  | zero =>
    cases C with
    | nil =>
      refine ⟨[],[nullV],⟨True.intro,(fun _ h => nomatch h),?_,.cons (fun _ h => nomatch h) .nil,
        ?_,(fun _ _ _ h => nomatch h),by decide,by decide⟩,by decide⟩
      · intro u hu
        cases hu with
        | head => exact .inl rfl
        | tail _ e => nomatch e
      · intro u hu v _
        cases hu with
        | head => unfold Orth; rw [null_left]; exact ⟨0,rfl⟩
        | tail _ e => nomatch e
    | cons z L =>
      change (L.length:Int)+1 ≤ 0 at hn
      exact absurd (show (1:Int) ≤ 0 by zlin zadd_le_add (znn_ofNat L.length) hn) (by decide)
  | succ n ih =>
    rw [Int.natCast_succ] at hn
    have shorter : ∀ z, z ∈ C → mass (Drop C z) ≤ (n:Int) := by
      intro z hz
      have w := hn
      rw [massDrop hc hz] at w
      zlin w
    have high : ∀ z, z ∈ C → 2 ≤ deg C z → ∃ D R, Pack C D R ∧ (D.length:Int)+(R.length:Int) ≤ mass C+1 := by
      intro z hz hg
      obtain ⟨D,R,h,sz⟩ := ih (isDrop hc z) (shorter _ hz)
      refine ⟨D,R,⟨h.diag,?_,fun u hu => subRad (fun _ hk => subDrop hk) (h.desc _ hu),
        h.sep,h.isot,h.ortho,h.size,?_⟩,?_⟩
      · intro p hp
        obtain ⟨x,hx,e⟩ := h.fromC _ hp
        exact ⟨x,subDrop hx,e⟩
      · rw [massDrop hc hz, countDrop hc hz]
        zlin zadd_le_add h.weight (zmul_le_mul_left (by decide : (0:Int) ≤ 2) hg)
      · rw [massDrop hc hz]; zlin zadd_le_add sz zzero_le_one
    have non : C = [] ∨ ∃ x, x ∈ C := by
      cases C with
      | nil => exact .inl rfl
      | cons x X => exact .inr ⟨x,List.Mem.head _⟩
    rcases non with e|⟨x,hx⟩
    · rw [e]; exact ih (isCode_nil _ _ _) (znn_ofNat n)
    have l := isDrop hc x
    have a := massDrop hc hx
    have b := countDrop hc hx
    have d := sumDrop hc hx (irr x)
    rw [zeroSelf,zzero_add] at d
    change deg C x = deg (Drop C x) x at d
    rcases hasEdge (Drop C x) x with ⟨y,hy,e⟩|none
    · have hy' := subDrop hy
      have dx := sumDrop l hy (irr x)
      have dy := sumDrop hc hx (irr y)
      rw [iSym y x,e] at dy
      change deg C y = 1 + deg (Drop C x) y at dy
      rw [e] at dx
      change deg (Drop C x) x = 1 + deg (Drop (Drop C x) y) x at dx
      rcases zle_or_lt (deg (Drop C x) y) 0 with gy|gy
      case inr => exact high y hy' (by rw [dy]; zlin zadd_one_le_of_lt gy)
      rcases zle_or_lt (deg (Drop (Drop C x) y) x) 0 with gx|gx
      case inr => exact high x hx (by rw [d,dx]; zlin zadd_one_le_of_lt gx)
      have gy0 := zle_antisymm gy (lsum_nonneg (fun z _ => iNN y z))
      have gx0 := zle_antisymm gx (lsum_nonneg (fun z _ => iNN x z))
      have ax := massDrop l hy
      have bx := countDrop l hy
      have dy' := sumDrop l hy (irr y)
      rw [zeroSelf,zzero_add] at dy'
      change deg (Drop C x) y = deg (Drop (Drop C x) y) y at dy'
      have le := shorter _ hx
      rw [ax] at le
      have le' : mass (Drop (Drop C x) y) ≤ (n:Int) := by zlin zadd_le_add le zzero_le_one
      obtain ⟨D,R,h,sz⟩ := ih (isDrop l y) le'
      have f : ∀ z, z ∈ Drop (Drop C x) y → Far 8 x z := fun _ hz => farDrop hc hx (subDrop hz)
      refine ⟨_,_,addEdge h (fun _ hz => subDrop (subDrop hz)) hx hy' (farDrop hc hx hy) e f (noEdge f gx)
        (noEdge (fun _ hz => farDrop l hy hz) (by rw [← dy']; exact gy)) ?_ ?_,?_⟩
      · rw [a,ax]; ring
      · rw [b,d,dx,gx0,bx,gy0]; ring
      · change (D.length:Int)+1+((R.length:Int)+1) ≤ mass C + 1
        rw [a,ax]; zlin sz
    · obtain ⟨D,R,h,sz⟩ := ih l (shorter _ hx)
      have o := noEdge (fun _ hz => farDrop hc hx hz) (zle_of_eq none)
      refine ⟨diagV x::D,R,⟨addD h o,addFrom h hx (fun _ hz => subDrop hz),
        fun _ hu => subRad (fun _ hz => subDrop hz) (h.desc _ hu),h.sep,h.isot,addO h o,?_,?_⟩,?_⟩
      · change (R.length:Int) ≤ (D.length:Int)+1+1
        zlin zadd_le_add h.size zzero_le_one
      · change 4*mass C+2 ≤ count C + 4*((D.length:Int)+1) + 2*(R.length:Int)
        rw [a,b,d,none]; zlin h.weight

      · change (D.length:Int)+1+(R.length:Int) ≤ mass C + 1
        rw [a]; zlin sz

theorem probe_norm {i b : Nat} (hi : i < 11) (hb : b < 4) :
    prodV (probe i b) (probe i b) = 374 := by
  unfold prodV probe
  dsimp only
  rw [S_single hi _ (fun j _ hj => by rw [nbeq_false hj,ind_false]; unfold blk cp; ring),nbeq_refl,ind_true]
  rcases tiny (Nat.le_of_lt_succ hb) with h|h|h|h <;> rw [h] <;> decide

theorem exterior {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 41)
    {i b : Nat} (hi : i < 11) (hb : b < 4) (omitB : ∀ x, x ∈ C → coord i x ≠ b) :
    28 ≤ count C := by
  obtain ⟨D,R,h,sz⟩ := packingPlus C.length hc (zle_refl _)
  have hw := h.weight
  rw [hm] at hw sz
  let v := probe i b
  have vo : ∀ x, x ∈ C → Orth v (liftW x) := by
    intro x hx
    apply symO
    unfold Orth v
    rw [probe_eq x hi hb,nbeq_false (omitB x hx),ind_false]
    exact ⟨0,rfl⟩
  let L : List PV := (v,v)::D
  have l : Ladder prodV L := by
    refine ⟨?_,?_,h.diag⟩
    · change ¬Tri (prodV (probe i b) (probe i b))
      rw [probe_norm hi hb]
      exact notTriGap 124 374 (by decide) (by decide)
    · intro p hp
      obtain ⟨x,hx,e⟩ := h.fromC p hp
      rw [e]; exact vo x hx
  have o : ∀ u, u ∈ R → ∀ p, p ∈ L → Orth u p.1 ∧ Orth u p.2 := by
    intro u hu p hp
    unfold L at hp
    cases hp with
    | head =>
      have k := symO (cross_rad (h.desc u hu) vo)
      exact ⟨k,k⟩
    | tail _ hp => exact h.ortho _ hu _ hp
  have ext := fun (n : Nat) => grow n R h.sep h.isot L l (fun u hu w hw' p hp =>
    ⟨difO (o u hu p hp).1 (o w hw' p hp).1,difO (o u hu p hp).2 (o w hw' p hp).2⟩)
  have max : 2*(D.length:Int)+(R.length:Int) ≤ 69 := by
    rcases zle_or_lt (R.length:Int) 3 with a|a
    · have d : (D.length:Int)+1 ≤ 34 := ladder_bound L l
      zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) d) a
    rcases zle_or_lt (R.length:Int) 9 with b'|b'
    · have d : (D.length:Int)+1+2*(1+1) ≤ 34 := ext 1 a
      zlin zadd_le_add (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) d) b') (by decide : (0:Int) ≤ 2)
    have d : (D.length:Int)+1+2*(2+1) ≤ 34 := ext 2 b'
    zlin zadd_le_add d sz
  zlin zadd_le_add hw (zmul_le_mul_left (by decide : (0:Int) ≤ 2) max)

theorem lower110 {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57)
    {i b : Nat} (hi : i < 11) (hb : b < 4) (h16 : size C i b = 16) (h : howmany C i = 1) :
    110 ≤ count C := by
  have a := cross_lower hc hi
  rw [hm,h] at a
  have e : mass (rest C i) = 41 := by rw [out_mass,hm,h]; rfl
  have r : 28 ≤ count (rest C i) := by
    apply exterior (isCode_lfilter _ hc) e hi hb
    intro x hx he
    have k := (mem_lfilter (fun y => !(Nat.beq (cell C i (coord i y)).length 16)) C x hx).2
    have q : (cell C i b).length = 16 := Int.ofNat.inj h16
    rw [he,q] at k
    exact absurd k (by decide)
  zlin zadd_le_add a r

end
end LargeCells
#print axioms LargeCells.packingPlus
#print axioms LargeCells.probe_norm
#print axioms LargeCells.exterior
#print axioms LargeCells.lower110

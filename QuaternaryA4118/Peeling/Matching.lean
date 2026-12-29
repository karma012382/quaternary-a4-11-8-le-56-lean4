import QuaternaryA4118.Peeling.Signed
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Peeling
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells
noncomputable section



theorem matching (n : Nat) {C : Code} (hc : IsCode 4 11 8 C) (u : mass C ≤ (n:Int))
    (low : ∀ x, x ∈ C → deg C x < 2) :
    ∃ D R T, Pack C D R ∧ Signed R T ∧ mass C = (D.length:Int)+(R.length:Int)-1 ∧
      count C = 2*((R.length:Int)-1) := by
  induction n generalizing C with
  | zero =>
    cases C with
    | nil =>
      refine ⟨[],[nullV],[nullV],⟨True.intro,(fun _ h => nomatch h),?_,
        .cons (fun _ h => nomatch h) .nil,?_,(fun _ _ _ h => nomatch h),by decide,by decide⟩,
        ⟨.cons (fun _ h => nomatch h) .nil,fun v h => ⟨v,h,.inl rfl⟩,rfl⟩,rfl,rfl⟩
      · intro v hv
        cases hv with
        | head => exact .inl rfl
        | tail _ e => nomatch e
      · intro v hv w _
        cases hv with
        | head => unfold Orth; rw [null_left]; exact ⟨0,rfl⟩
        | tail _ e => nomatch e
    | cons z L =>
      change (L.length:Int)+1 ≤ 0 at u
      exact absurd (show (1:Int) ≤ 0 by zlin zadd_le_add (znn_ofNat L.length) u) (by decide)
  | succ n ih =>
    rcases (show C = [] ∨ ∃ x, x ∈ C by
      cases C with
      | nil => exact .inl rfl
      | cons x L => exact .inr ⟨x,.head _⟩) with e|⟨x,hx⟩
    · rw [e] at hc low ⊢; exact ih hc (znn_ofNat _) low
    have l := isDrop hc x
    have a := massDrop hc hx
    have b := countDrop hc hx
    have d := deg_drop hc hx x
    rw [zeroSelf,zzero_add] at d
    rw [Int.natCast_succ,a] at u
    have q : mass (Drop C x) ≤ (n:Int) := by zlin u
    have sub : ∀ z, z ∈ Drop C x → deg (Drop C x) z < 2 :=
      fun z h => zlt_of_le_of_lt (deg_mono hc hx z) (low z (subDrop h))
    rcases hasEdge (Drop C x) x with ⟨y,hy,e⟩|none
    · have hy' := subDrop hy
      have dx := deg_drop l hy x
      have dy := deg_drop hc hx y
      rw [iSym y x,e] at dx
      rw [e] at dy
      have lx := zadd_one_le_of_lt (low x hx)
      have ly := zadd_one_le_of_lt (low y hy')
      rw [d,dx] at lx; rw [dy] at ly
      have gy : deg (Drop C x) y = 0 :=
        zle_antisymm (by zlin ly) (lsum_nonneg (fun z _ => iNN y z))
      have gx : deg (Drop (Drop C x) y) x = 0 :=
        zle_antisymm (by zlin lx) (lsum_nonneg (fun z _ => iNN x z))
      have ax := massDrop l hy
      have bx := countDrop l hy
      have dy' := deg_drop l hy y
      rw [zeroSelf,zzero_add] at dy'
      rw [ax] at q
      obtain ⟨D,R,T,h,s,sz,ct⟩ := ih (isDrop l y) (by zlin zadd_le_add q zzero_le_one)
        (fun z hz => zlt_of_le_of_lt (deg_mono l hy z) (sub z (subDrop hz)))
      have f : ∀ z, z ∈ Drop (Drop C x) y → Far 8 x z := fun _ hz => farDrop hc hx (subDrop hz)
      have v : mass C = 2+mass (Drop (Drop C x) y) := by rw [a,ax]; ring
      have w : count C = 2+count (Drop (Drop C x) y) := by rw [b,d,dx,gx,bx,gy]; ring
      refine ⟨_,_,_,addEdge h (fun _ hz => subDrop (subDrop hz)) hx hy' (farDrop hc hx hy) e f
        (noEdge f (zle_of_eq gx)) (noEdge (fun _ hz => farDrop l hy hz)
        (by rw [← dy',gy]; exact zle_refl _)) v w,s.add h (farDrop hc hx hy) f,?_,?_⟩
      · change mass C = (D.length:Int)+1+((R.length:Int)+1)-1
        rw [v,sz]; ring
      · change count C = 2*((R.length:Int)+1-1)
        rw [w,ct]; ring
    · obtain ⟨D,R,T,h,s,sz,ct⟩ := ih l q sub
      have o := noEdge (fun _ hz => farDrop hc hx hz) (zle_of_eq none)
      refine ⟨diagV x::D,R,T,⟨addD h o,addFrom h hx (fun _ hz => subDrop hz),
        fun _ hu => subRad (fun _ hz => subDrop hz) (h.desc _ hu),h.sep,h.isot,addO h o,?_,?_⟩,s,?_,?_⟩
      · change (R.length:Int) ≤ (D.length:Int)+1+1
        zlin zadd_le_add h.size zzero_le_one
      · change 4*mass C+2 ≤ count C + 4*((D.length:Int)+1) + 2*(R.length:Int)
        rw [a,b,d,none]; zlin h.weight
      · change mass C = (D.length:Int)+1+(R.length:Int)-1
        rw [a,sz]; ring
      · rw [b,d,none,ct]; ring

instance n79 (ρ : List Int) : Reify ρ (79 : Int) (.num 79) ρ := reifyNum ρ 79

theorem signed_weight {C : Code} {D : List PV} {R T : List V} (s : Signed R T)
    (h : Pack C D R) : 2*(D.length:Int)+(R.length:Int) ≤ 79 := by
  rcases zle_or_lt (R.length:Int) 11 with a|a
  · zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (ladder_bound _ h.diag)) a
  rcases zle_or_lt (R.length:Int) 14 with b|b
  · have u : pow3 2 < 2*(R.length:Int)-1 := by
      change (9:Int) < _
      apply zlt_of_add_one_le
      zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt a))
        (by decide : (0:Int) ≤ 13)
    have t : (D.length:Int)+2*(2+1) ≤ 34 := s.rank h 2 u
    zlin zadd_le_add (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) t) b)
      (by decide : (0:Int) ≤ 9)
  · have u : pow3 3 < 2*(R.length:Int)-1 := by
      change (27:Int) < _
      apply zlt_of_add_one_le
      zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt b)) zzero_le_one
    have t : (D.length:Int)+2*(3+1) ≤ 34 := s.rank h 3 u
    zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 3) t) h.size

theorem signed_base {C : Code} (hc : IsCode 4 11 8 C) :
    4*mass C ≤ count C + 156 := by
  obtain ⟨B,d,b,p⟩ := peel 2 C.length hc (zle_refl _)
  obtain ⟨hb,_,u,_,bn,e,f,_⟩ := p.stats hc
  obtain ⟨D,R,T,h,s,_,_⟩ := matching B.length hb (zle_refl _) u
  rw [e,f]
  zlin zadd_le_add (zadd_le_add h.weight (zmul_le_mul_left (by decide : (0:Int) ≤ 2)
    (signed_weight s h))) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) bn)

theorem Peel.lower {C B : Code} {d b : Int} (p : Peel 3 C B d b)
    (hc : IsCode 4 11 8 C) (hm : mass C = 57) : 72+2*(d+b) ≤ count C := by
  obtain ⟨hb,_,_,_,_,e,f,_⟩ := p.stats hc
  rw [hm] at e
  have h := signed_base hb
  have m : mass B = 57-d := by lin_eq e.symm
  rw [m] at h
  rw [f]; zlin h

theorem lower72 {C : Code} (hc : IsCode 4 11 8 C) (hm : mass C = 57) :
    72 ≤ count C := by
  have h := signed_base hc
  rw [hm] at h; zlin h

end
end Peeling
#print axioms Peeling.matching
#print axioms Peeling.signed_weight
#print axioms Peeling.signed_base
#print axioms Peeling.Peel.lower
#print axioms Peeling.lower72

import QuaternaryA4118.Residual.Access
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 200000
namespace Residual
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles SliceBounds SupportBounds RankCuts
noncomputable section
variable {C A B : Code} {i b : Nat} {o x y : W} {m p n d t w q r z : Int}
variable {T X Y R : List V} {D U : List PV} {P v : V} {f : Mask} {g : TestV}
variable {e j b : Int}


variable {E : Code}

theorem triTag (he : Valid E) (hc : Sub C E) {z : W} (t : Triple C B x y z) :
    rest E x = 1 ∧ rest E y = 1 ∧ rest E z = 1 := by
  have f : ∀ a b c, a ∈ C → b ∈ C → Far 8 a b → irr c a = 1 → irr c b = 1 → rest E c = 1 := by
    intro a b c ha hb ab ca cb
    have d := twoFee he (a:=fun _ => 0) (fun _ => .inl rfl)
      (hc _ ha) (hc _ hb) ab (x:=c)
      (sameFee (fun _ => .inl rfl) ca rfl) (sameFee (fun _ => .inl rfl) cb rfl)
    have k : 2 ≤ deg E c := by
      unfold withinFee RankCuts.cut at d; rw [lsum_congr' (g:=irr c) (fun y => by ring)] at d; exact d
    unfold rest SliceBounds.single
    have a : ¬ deg E c = 1 := fun e => absurd (zle_trans k (zle_of_eq e)) (by decide)
    rw [decide_eq_false a]; rfl
  exact ⟨f _ _ _ t.yC t.zC t.yz t.e ((iSym _ _).trans t.b),
    f _ _ _ t.zC t.xC t.zx t.a ((iSym _ _).trans t.e),
    f _ _ _ t.xC t.yC t.xy t.b ((iSym _ _).trans t.a)⟩

def Choice (C B E : Code) (o : W) :=
  Sub B C ∧ ∃ x, x ∈ C ∧ Perp (liftW x) B ∧
    irr o x+deg B o ≤ deg C o ∧
    3*deg C o+hits (rest E) B o ≤ 6*irr o x+3*deg B o+hits (rest E) C o

theorem pickRep (hc : Valid C) (he : Valid E) (sub : Sub C E)
    (h : Piece C B p t m e j) (z : e = 0) (o : W) : Choice C B E o := by
  have nn : ∀ x, 0 ≤ rest E x*irr o x := fun x => zmul_nonneg (restNN _ _) (iNN _ _)
  cases h with
  | @pair x w =>
    have a := w.out hc
    obtain ⟨y,hx,_,hy,_,v⟩ := Walk.next (n:=0) w
    have b := v.out (isDrop hc x)
    cases v with
    | stop =>
      refine ⟨fun _ h => subDrop (subDrop h),?_⟩
      unfold deg hits
      rw [sumDrop hc hx,sumDrop (isDrop hc _) hy,sumDrop hc hx,sumDrop (isDrop hc _) hy]
      have d := zadd_le_add (nn x) (nn y)
      rcases ir01 o x with u|u
      · refine ⟨y,subDrop hy,b,by zlin iNN o x,?_⟩
        zlin zadd_le_add d (zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 3) (zle_of_eq u))
          (zmul_le_mul_left (by decide : (0:Int) ≤ 3) (iNN o y)))
      refine ⟨x,hx,a,by zlin iNN o y,?_⟩
      have q : irr o y ≤ irr o x := by rw [u]; exact ind_le_one _
      zlin zadd_le_add d (zmul_le_mul_left (by decide : (0:Int) ≤ 3) q)
  | @tri x y v t _ =>
    obtain ⟨a,b,c⟩ := triTag he sub t
    refine ⟨t.sub,?_⟩
    unfold deg hits
    rw [t.sum,t.sum,a,b,c,zone_mul,zone_mul,zone_mul]
    rcases ir01 o x with q|q
    case inr =>
      refine ⟨x,t.xC,t.ox,by zlin zadd_le_add (iNN o y) (iNN o v),?_⟩
      have r : irr o y+irr o v ≤ 2*irr o x := by rw [q]; exact zadd_le_add (ind_le_one _) (ind_le_one _)
      zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) r
    rcases ir01 o y with l|l
    case inr =>
      refine ⟨y,t.yC,t.oy,by zlin zadd_le_add (iNN o x) (iNN o v),?_⟩
      have r : irr o x+irr o v ≤ 2*irr o y := by rw [l]; exact zadd_le_add (ind_le_one _) (ind_le_one _)
      zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) r
    refine ⟨v,t.zC,t.oz,by zlin zadd_le_add (iNN o x) (iNN o y),?_⟩
    have r : irr o x+irr o y ≤ 2*irr o v := by rw [q,l]; zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) (iNN o v)
    zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) r
  | @tail n r j c _ _ _ _ =>
    cases c with
    | @path x B k w =>
      have h := Int.ofNat.inj (show (n:Int) = (↑(0:Nat):Int) by change (n:Int)=0; lin_eq z)
      rw [h] at w
      have a := w.out hc
      cases w with
      | stop hx _ =>
        refine ⟨fun _ h => subDrop h,x,hx,a,?_,?_⟩
        · unfold deg; rw [sumDrop hc hx]; exact zle_refl _
        unfold deg hits; rw [sumDrop hc hx,sumDrop hc hx]
        zlin zadd_le_add (nn x) (zmul_le_mul_left (by decide : (0:Int) ≤ 3) (iNN o x))
    | @cycle _ _ _ n _ _ _ _ _ _ =>
      simp only [Int.natCast_succ] at z
      exact absurd (show (3:Int) ≤ 0 by zlin zadd_le_add (znn_ofNat n) (zle_of_eq z)) (by decide)
end
end Residual
#print axioms Residual.triTag
#print axioms Residual.pickRep

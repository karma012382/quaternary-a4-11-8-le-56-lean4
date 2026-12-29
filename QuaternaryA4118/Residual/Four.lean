import QuaternaryA4118.Residual.Price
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


theorem four29 (s : SupportBounds.Pool B T t) (sm : Small B) (ev : EvenV g) (z : g nullV = true)
    (u : Basis (lfilter g T) U) (k : (U.length:Int) ≤ 4)
    (o : ∀ v, v ∈ lfilter g T → Orth v centerV)
    (h : 41 ≤ ((lfilter g T).length:Int)) : units (active (lfilter g T)) ≤ 29 := by
  let X := lfilter g T
  rcases zle_or_lt (units (active X)) 29 with a|a
  · exact a
  have p : ∀ i b, i < 11 → b < 4 → Lit X (probe i b) →
      (X.length:Int)-16 ≤ lsum X (nz (probe i b)) := by
    intro i b _ _ l
    let Y := lfilter (restr g (probe i b)) T
    obtain ⟨D,w⟩ := basis Y
    have r := restrLen g (probe i b) T
    change (Y.length:Int)+lsum X (nz (probe i b)) = (X.length:Int) at r
    rcases zle_or_lt (Y.length:Int) 16 with bnd|bnd
    · zlin zadd_le_add bnd (zle_of_eq r.symm)
    have sub : ∀ v, v ∈ Y → v ∈ X := fun _ v => (restrMem.mp v).1
    have quiet : ∀ v, v ∈ Y → Orth v (probe i b) := fun _ v => (restrMem.mp v).2
    have q : (D.length:Int) ≤ 3 := by zlin zle_trans (restrictRank u w sub quiet l) k
    have f : Slice T g B X Y t U := ⟨s,ev,rfl,fun _ v => s.rays _ (mem_lfilter _ _ _ v).1,
      sepFilter _ s.sep,sm,o,u,k,h,sub,sepFilter _ s.sep,zadd_one_le_of_lt bnd⟩
    have y := cap27 s (restrEven ev (probe i b)) (by unfold restr; rw [z,divYes (zero _)]; rfl)
      w q (fun _ v => o _ (sub _ v)) f.wide
    exact absurd (zle_trans (zadd_one_le_of_lt a) (zle_trans (dropTwo f l quiet)
      (zadd_le_add y (zle_refl _)))) (by decide)
  have b := (unitBill s ev z o p).1
  have c := zle_trans (zmul_le_mul_left (zsub_nonneg (zle_trans (by decide : (16:Int) ≤ 41) h))
    (zadd_one_le_of_lt a)) b
  exact absurd (show (12*41:Int) ≤ 30*16-18 by
    zlin zadd_le_add c (zmul_le_mul_left (by decide : (0:Int) ≤ 12) h)) (by decide)

theorem fourSize (hc : Valid C) (hm : mass C = 57) (hn : No16 C) (sub : Sub B C)
    (s : SupportBounds.Pool B T t) (sm : Small B) (ev : EvenV g) (z : g nullV = true)
    (u : Basis (lfilter g T) U) (k : (U.length:Int) ≤ 4) :
    ((lfilter g T).length:Int) ≤ 39+3*t := by
  rcases zle_or_lt ((lfilter g T).length:Int) 39 with a|a
  · zlin zadd_le_add a (zmul_le_mul_left (by decide : (0:Int) ≤ 3) (realNN s.real))
  obtain ⟨n,r⟩ := oddLen s.real ev z
  have h : 41 ≤ ((lfilter g T).length:Int) := by
    rw [r] at a ⊢
    rcases zle_or_lt n 19 with l|l
    · exact absurd (show (39+1:Int) ≤ 2*19+1 by
        zlin zadd_le_add (zadd_one_le_of_lt a) (zmul_le_mul_left (by decide : (0:Int) ≤ 2) l)) (by decide)
    zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt l)
  rcases silentOr (lfilter g T) centerV with o|o
  · have y := outside19 hc hm hn (four29 s sm ev z u k o h)
    zlin zadd_le_add y (coldSize hc hm sub s ev (allActive _))
  exact absurd (zle_trans h (sharpenFour s ev z u k o)) (by decide)

theorem fiveUp (v : Model C B d b p t m e j D U R T) : 5 ≤ (U.length:Int) := by
  rcases zle_or_lt (U.length:Int) 4 with a|a
  case inr => exact zadd_one_le_of_lt a
  have t0 := (forceRank v a).2.2.1
  obtain ⟨hc,sub,deg,_⟩ := v.trace.stats v.valid
  obtain ⟨_,F,X,f,l,r,w⟩ := makeFan v.rank.parts
  obtain ⟨y,z⟩ := raySelection w
  have s : SupportBounds.Pool B X t := ⟨hc,r,f.properties.1,f.signed.sep,y,z⟩
  obtain ⟨V,u⟩ := basis X
  have k : (V.length:Int) ≤ 4 := by
    have b := f.rank v.rank.gramFrame u.good u.rows
    rw [(forceRank v a).1] at b
    exact zle_of_mul_le_mul_left (by decide : (0:Int)<2) (by change 2*(V.length:Int) ≤ 2*4; zlin b)
  have q := fourSize v.valid v.mass57 v.no sub s
    (fun _ v => by zlin zadd_one_le_of_lt (deg _ v)) (g:=fun _ => true) (U:=V) (fun _ => rfl) rfl
  rw [trueList] at q
  have b := q u k
  rw [l] at b
  have c := v.dimensions.2.2.2.2
  rw [t0] at b c
  exact absurd (zle_trans (zadd_le_add (zmul_le_mul_left (by decide) c) (zle_refl _)) b) (by decide)
end
end Residual
#print axioms Residual.four29
#print axioms Residual.fourSize
#print axioms Residual.fiveUp

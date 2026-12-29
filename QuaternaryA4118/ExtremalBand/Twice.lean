import QuaternaryA4118.ExtremalBand.Slice
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace ExtremalBand
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace
noncomputable section

variable {C A B : Code} {i j k : Nat} {x y : W} {d b p t m e r : Int}

variable {D U : List PV} {R T : List V}

theorem getLeaf (hc : Valid C) (hm : mass C = 57) (hn : No16 C)
    (g : count C = 108) (u : Border108 C) : ∃ i j, Leaf C i j := by
  have a := top108 hc hm hn g u
  rcases u.1 with ⟨_,w⟩|⟨c,w⟩
  · exact a.leaf4 w
  obtain ⟨x,hx,z,_⟩ := u.2.1
  have q := a.tips7 c w hx z
  obtain ⟨i,hi,t⟩ := some_lt (f:=fun _ => 0) (g:=tip C) (n:=11)
    (zlt_of_le_of_lt (by decide : S 11 (fun _ => 0) ≤ 3) (zlt_of_add_one_le q))
  have e : debt C i = 1 := by
    unfold tip at t
    cases y : decide (debt C i = 1) with
    | true => exact of_decide_eq_true y
    | false => rw [y,ind_false] at t; exact absurd t (zlt_irrefl _)
  exact ⟨_,a.leaf hi e⟩

theorem once {x : W} (a : Leaf C i j) (hx : x ∈ C)
    (lo : 3 ≤ deg C x) (s : Small (Drop C x)) (w : Forest (Drop C x) p t m e r) :
    42 ≤ 2*deg C x+6+m := by
  obtain ⟨g,f⟩ := a.buildFull
  have q := f.step (l:=1) (by decide) a.hc hx (fun _ h => h) (fun _ => zle_refl _) lo
  rw [lsum_congr' (f:=charge C C (inside C i) g 1) (g:=g) (fun _ => by unfold charge; ring),f.sum] at q
  have l : inside C i x * inside C j x ≤ 1 := by
    rcases in01 C i x with u|u <;> rcases in01 C j x with v|v <;> rw [u,v] <;> decide
  have b : Run C (Drop C x) (inside C i) g (fun y => inside C i y*inside C j y) 1 :=
    ⟨f,by decide,zle_refl _,isDrop a.hc x,s,fun _ h => subDrop h,fun y => by
      rw [hitsDrop a.hc hx]; zlin zmul_nonneg (show 0 ≤ inside C i x from ind_nonneg _) (iNN x y)⟩
  have h : inside C i x ≤ 1 := ind_le_one _
  have k := zadd_le_add (zadd_le_add q l) (zmul_le_mul_left (by decide : (0:Int) ≤ 4) h)
  zlin zadd_le_add (zmul_le_mul_left (by decide : (0:Int) ≤ 2) k) (b.bound w)

theorem twice (a : Leaf C i j) (pe : Peel 3 C B d b) (w : Forest B p t m e r)
    (h : 1 ≤ d) (lim : d+b+m ≤ 18) (cap : b ≤ 12) : 2 ≤ d := by
  cases pe with
  | stop => exact absurd h (by decide)
  | @step C B x d b hx lo top pe =>
    cases pe with
    | stop u =>
      have p := once a hx lo (fun _ v => by zlin zadd_one_le_of_lt (u _ v)) w
      exact False.elim (absurd (show (42:Int) ≤ 40+1 by zlin zadd_le_add p (zadd_le_add lim cap)) (by decide))
    | @step _ _ _ d _ _ _ _ pe =>
      zlin (pe.stats (isDrop (isDrop a.hc x) _)).2.2.2.1

theorem limits108 (v : Model C B d b p t m e r D U R T) (g : count C = 108) (u : Border108 C)
    (h : Border C d b p t m e r D.length U.length) :
    2 ≤ d ∧ d+b+m ≤ 18 ∧ b ≤ 12 ∧ 42 ≤ 6*d+2*b+2*t+m ∧ 38 ≤ 10*d+2*b+m := by
  obtain ⟨i,j,a⟩ := getLeaf v.valid v.mass57 v.no g u
  have l : d+b+m ≤ 18 := by
    zlin zadd_le_add h.ineq.1 (zmul_le_mul_left (by decide : (0:Int) ≤ 3) v.dimensions.2.2.2.1)
  have k : b ≤ 12 := zle_of_mul_le_mul_left (by decide : (0:Int) < 2) (by zlin zle_trans v.pressure v.ceiling)
  obtain ⟨_,_,f⟩ := a.build
  exact ⟨twice a v.trace v.rank.parts h.d1 l k,l,k,
    by zlin f.bound a.hc v.trace v.rank.parts (l:=0) (by decide) (by decide),
    by zlin f.bound a.hc v.trace v.rank.parts (l:=1) (by decide) (by decide)⟩

end
end ExtremalBand
#print axioms ExtremalBand.getLeaf
#print axioms ExtremalBand.once
#print axioms ExtremalBand.twice
#print axioms ExtremalBand.limits108

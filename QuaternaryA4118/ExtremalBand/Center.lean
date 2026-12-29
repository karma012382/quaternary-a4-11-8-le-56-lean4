import QuaternaryA4118.ExtremalBand.Margins
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace ExtremalBand
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace
noncomputable section

variable {C A B : Code} {i j k : Nat} {x y : W} {d b p t m e r : Int}

variable {o : W}

theorem Top.centerRow (a : Top C) (to' : tx C o = cc C) (hi : i < 11)
    (ci : isC C i = true) : changeRow C i o = debt C i := by
  unfold changeRow debt cco dl X Y cind
  apply S_congr; intro j hj
  cases cj : isC C j with
  | true =>
    rw [center_coord to' hj cj,ci,ind_true]; ring
  | false =>
    have z := (tight_col a.hc a.hm a.hn a.sat hj cj).2
    rw [tight_small hj cj z hi ci (c_lt o),ind_false]; ring

theorem Top.centerTotal (a : Top C) (ho : o ∈ C) (to' : tx C o = cc C) (hi : i < 11)
    (ci : isC C i = true) :
    lsum (Drop C o) (fun x => lab C x i * amount x o) = 2+debt C i := by
  have u : inside C i o = 1 := by unfold inside; rw [center_coord to' hi ci,nbeq_refl]; rfl
  have e := portInside a.hc hi ci ho u
  rw [a.centerRow to' hi ci,portDrop a.hc ho to' hi ci,
    show amount o o = 0 by unfold amount alone1 alone2; rw [ag_self]; rfl,zzero_add] at e
  rw [← e]; exact lsum_congr' (fun x => by rw [amountSymm x o])

theorem centerLabel (to' : tx C o = cc C) (x : W) : tx C x ≤ ag x o := by
  have q : tx C x = S 11 (fun i => lab C x i*lab C o i) := by
    apply S_congr; intro i hi
    rcases lab_cases C x i with z|⟨z,_,ci,_⟩
    · rw [z]; ring
    rw [z,show lab C o i = 1 by unfold lab labB; rw [ci,center_coord to' hi ci,nbeq_refl]; rfl]; rfl
  rw [q]
  exact intersect _ _ _

theorem centerLoss (hc : Valid C) (ho : o ∈ C) (to' : tx C o = cc C) (hx : x ∈ Drop C o) :
    tx C x+amount x o ≤ 3 ∧ (amount x o = 0 ∨ amount x o = 1 ∨ amount x o = 2) ∧
      (amount x o = 0 ↔ irr o x = 0) := by
  have q := centerLabel to' x
  have g := low (farRev (farDrop hc ho hx))
  rw [iSym o x]
  unfold amount alone1 alone2 irr
  unfold ag at q
  rcases tiny g with e|e|e|e <;> rw [e] at q ⊢
  all_goals refine ⟨zle_trans (zadd_le_add q (zle_refl _)) (by decide),by decide⟩

theorem Top.sixLabels (a : Top C) (ho : o ∈ C) (to' : tx C o = cc C)
    (c : cc C = 6) (w : W2 C = 4) (hx : x ∈ Drop C o) : tx C x ≤ 2 := by
  have m := tx_pair C o x (low (farDrop a.hc ho hx)); rw [to'] at m
  rcases zle_or_lt (tx C x) 2 with e|e
  · exact e
  have r : tx C x = 3 := zle_antisymm (by zlin m) (zadd_one_le_of_lt e)
  have h := zle_trans (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (lam_lb a.hc a.hm a.hn (subDrop hx)))
    (lam_W a.hc a.hm a.hn x)
  rw [c,r,w] at h
  exact absurd h (by decide)

end
end ExtremalBand
#print axioms ExtremalBand.Top.centerRow
#print axioms ExtremalBand.Top.centerTotal
#print axioms ExtremalBand.centerLabel
#print axioms ExtremalBand.centerLoss
#print axioms ExtremalBand.Top.sixLabels

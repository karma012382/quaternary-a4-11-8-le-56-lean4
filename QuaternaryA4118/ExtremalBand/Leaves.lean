import QuaternaryA4118.ExtremalBand.Tail
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace ExtremalBand
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace
noncomputable section

variable {C A B : Code} {i j k : Nat} {x y : W} {d b p t m e r : Int}

def tip (C : Code) (i : Nat) := ind (decide (debt C i = 1))

theorem Top.gam (a : Top C) (x : W) :
    Gam C x ≤ S 11 (fun i => lab C x i*debt C i) := by
  unfold Gam; rw [S_swap]
  apply S_le; intro i hi
  unfold debt; rw [← S_mul]; apply S_le; intro j hj
  rcases clab_cases C x j with f|⟨c,z,_,_⟩
  · have z := a.nn hi hj; unfold edge at z; rw [f]; zlin zmul_nonneg (lab_nonneg C x i) z
  rcases lab_cases C x i with v|⟨v,u,_,_⟩
  · rw [v]; exact zle_of_eq (by ring)
  have ne : j ≠ i := fun h => by rw [h,v] at z; exact absurd z (by decide)
  unfold cco
  rw [v,c,u,z,off_ne ne]; exact zle_of_eq (by ring)

theorem Top.outDegree (a : Top C) (c : cc C = 7) (hx : x ∈ C) (tx3 : tx C x = 3)
    (hi : i < 11) (ci : isC C i = true) (nl : coord i x ≠ sg C i) :
    1 ≤ debt C i := by
  obtain ⟨k,hk,nk⟩ := notC_exists (C:=C) (by rw [c]; decide)
  have y := basic_bill a.hc a.hm a.hn hx hi ci nl hk nk
  have w := fee_paid a.hc a.hm a.hn x x hi ci nl false (fun e => by cases e)
  rw [tx3] at y
  refine zle_trans (show 1 ≤ paid C x x i by rw [ind_false] at w; zlin zadd_le_add y w) ?_
  apply S_le; intro j hj
  change ind _ * edge C j i ≤ edge C i j
  rw [edgeSym C j i]
  zlin zmul_le_mul_right (a.nn hi hj) (ind_le_one (arrow C x x j i))

theorem Top.markSum (_a : Top C) (c : cc C = 7) (hi : i < 11) (ci : isC C i = true) :
    lsum C (fun x => lab C x i * tx C x) = 30-debt C i := by
  have e : S 11 (cco C i) = 6 := by
    have l := S_beq hi (fun j => cind C i * cind C j)
    have r : cind C i = 1 := by unfold cind; rw [ci]; rfl
    rw [S_congr (fun j _ => show cco C i j =
      cind C i*cind C j-ind (Nat.beq j i)*(cind C i*cind C j) by unfold cco off; ring),
      S_sub,l,S_mul,show S 11 (cind C) = 7 from c,r]; rfl
  have u : S 11 (fun j => cco C i j*X C i j) = 3*S 11 (cco C i)-debt C i := by
    unfold debt dl; rw [← S_mul,← S_sub]
    exact S_congr (fun _ _ => by ring)
  have l : lsum C (fun x => lab C x i * tx C x) =
      S 11 (fun j => cind C i * cind C j * X C i j) := by
    unfold tx
    rw [lsum_congr' (fun x => (S_mul 11 (lab C x i) (lab C x)).symm),lsum_S]
    exact S_congr (fun j _ => lsum_lab2 _ _ _)
  rw [l,split_diag C hi,u,e,show cind C i = 1 by unfold cind; rw [ci]; rfl]; ring

theorem Top.pairs (a : Top C) (c : cc C = 7) (hx : x ∈ C) (tx7 : tx C x = cc C)
    (q : ∀ y, y ∈ Drop C x → tx C y ≤ 2) (hi : i < 11) (ci : isC C i = true) :
    1 ≤ debt C i := by
  have m := a.markSum c hi ci
  have u := lsum_lab C i
  have v := lsum_le (L:=Drop C x) (fun y hy => zmul_le_mul_left (lab_nonneg C y i) (q y hy))
  have k : lab C x i = 1 := by unfold lab labB; rw [ci,center_coord tx7 hi ci,nbeq_refl]; rfl
  rw [sumDrop a.hc hx,k,tx7,c] at m
  rw [sumDrop a.hc hx,k,show cind C i = 1 by unfold cind; rw [ci]; rfl] at u
  rw [lsum_mul_right] at v
  rw [show lsum (Drop C x) (fun y => lab C y i) = 11 by lin_eq u] at v
  rw [show lsum (Drop C x) (fun y => lab C y i * tx C y) = 23-debt C i by lin_eq m] at v
  zlin v

end
end ExtremalBand
#print axioms ExtremalBand.Top.gam
#print axioms ExtremalBand.Top.outDegree
#print axioms ExtremalBand.Top.markSum
#print axioms ExtremalBand.Top.pairs

import QuaternaryA4118.TriangleWitness.Switch
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 200000
namespace TriangleWitness
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles SliceBounds SupportBounds RankCuts Residual
noncomputable section
variable {C A B : Code} {i b : Nat} {o x y : W} {m p n d t w q r z : Int}
variable {T X Y R : List V} {D U : List PV} {P v : V} {f : Mask} {g : TestV}
variable {e j b : Int}



def Kills (T : List V) (P : V) := ∀ v, v ∈ T → Orth v P

theorem stiff (s : SupportBounds.Pool B T t) (g : Basis T U) (k : (U.length:Int) ≤ 6)
    (sub : ∀ v, v ∈ X → v ∈ T) (sep : X.Pairwise Sep) (l : 61 ≤ (X.length:Int))
    {Q : V} (z : Kills X P) (r : Kills X Q)
    (hv : v ∈ T) (h : Orth v P) (w : ¬ Orth v Q) : Kills T P := by
  rcases silentOr T P with a|a
  · exact a
  obtain ⟨D,b⟩ := basis X
  have e := twoRanks g b sub (fun _ h => ⟨z _ h,r _ h⟩) ⟨a,v,hv,h,w⟩
  have m := level4 s.valid (fun _ h => s.rays _ (sub _ h)) sep b (by zlin zle_trans e k)
  exact absurd (zle_trans l m) (by decide)

theorem pole {a : Nat} (hi : i < 11) (ha : a < 4) (r : Rays B T)
    (hv : v ∈ T) (u : ¬ Orth v centerV) (w : ¬ Orth v (probe i a)) :
    Orth v (mix (probe i a) 1 centerV) ∨ Orth v (diff (probe i a) centerV) := by
  rcases r _ hv with h|⟨x,y,_,_,f,e,l⟩
  · exact absurd (h _) u
  have c := (values f e).resolve_right (fun t => u ((l _).mpr (centerZero t)))
  have q : ¬ Orth (radical x y) (probe i a) := fun h => w ((l _).mpr h)
  apply Or.imp (l _).mpr (l _).mpr
  unfold Orth radical diff at *
  rw [symmetric _ (mix _ _ centerV),linear,symmetric (probe i a),centerDot,linear,
    probe_eq _ hi ha,probe_eq _ hi ha,c]
  rw [symmetric _ (mix (probe i a) (-1) centerV),linear,symmetric (probe i a),centerDot,linear,
    probe_eq _ hi ha,probe_eq _ hi ha]
  rw [linear,probe_eq _ hi ha,probe_eq _ hi ha,c] at q
  cases m : Nat.beq (coord i x) a <;> cases n : Nat.beq (coord i y) a <;> rw [m,n] at q
  · exact False.elim (q ⟨0,rfl⟩)
  · exact .inl ⟨22,rfl⟩
  · exact .inl ⟨22,rfl⟩
  exact .inr ⟨22,rfl⟩

theorem rigid (v : Model C B d b p t m e j D U R T)
    (s : SupportBounds.Pool B X t) (l : (X.length:Int) = 2*(p+3*t)+1)
    {a : Nat} (hi : i < 11) (ha : a < 4) (n : lsum X (nz (probe i a)) ≤ 39) :
    Kills X (probe i a) ∨ Kills X (diff (probe i a) centerV) := by
  have tr := (raySelection v.rank.origins).1
  have h : ∀ P, Kills X P → Kills T P := fun _ q =>
    exhaustive s.valid s.rays s.sep (l.trans (v.rank.signedEq.symm.trans (complete v))) q tr
  rcases silentOr X (probe i a) with u|u
  · exact .inl u
  obtain ⟨W,g⟩ := basis X
  have k : (W.length:Int) ≤ 6 := zle_trans (v.rank.isoBasis.maximal g.good (fun _ a _ y =>
    g.rows _ a _ (exhaustive s.valid tr v.rank.fan.signed.sep (complete v) y s.rays))) (zle_of_eq (fullSix v).1)
  let Y := lfilter (clip i a) X
  have f : ∀ y, y ∈ Y → y ∈ X ∧ Orth y (probe i a) := by
    intro y; have w := restrMem (v:=y) (P:=probe i a) (T:=X) (g:=fun _ => true)
    rw [trueList] at w; exact w.mp
  have len := restrLen (fun _ => true) (probe i a) X
  rw [trueList] at len
  have y : 61 ≤ (Y.length:Int) := by
    obtain ⟨r,eq⟩ := oddLen s.real (clipEven i a) (clipZero i a)
    change (Y.length:Int) = 2*r+1 at eq
    change (Y.length:Int)+_ = _ at len
    rw [eq,l] at len; rw [eq]
    rcases zle_or_lt r 29 with b|b
    · exact absurd (show (2*(7+3*14)+1:Int) ≤ 2*29+1+39 by
        zlin zadd_le_add (zadd_le_add (zle_of_eq len.symm) n)
          (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_le_add b (fanLength v)))) (by decide)
    change (2:Int)*30+1 ≤ 2*r+1; zlin zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zadd_one_le_of_lt b)
  have sub : ∀ v, v ∈ Y → v ∈ X := fun _ m => (f _ m).1
  have quiet : Kills Y (probe i a) := fun _ m => (f _ m).2
  have o : Kills Y centerV := by
    rcases silentOr Y centerV with a'|a'
    · exact a'
    obtain ⟨J,q⟩ := basis Y
    have sm : Small B := fun _ h => by zlin zadd_one_le_of_lt ((v.trace.stats v.valid).2.2.1 _ h)
    have z := mixed60 s sm (clipEven i a) (clipZero i a) q (by zlin zle_trans (restrictRank g q sub quiet u) k) a'
    exact absurd (zle_trans y z) (by decide)
  have r : Lit X centerV := by
    rcases silentOr X centerV with r|r
    · obtain ⟨x,hx,w⟩ := centerLit v
      exact absurd (h _ r _ hx) w
    exact r
  obtain ⟨x,hx,w⟩ := r
  have fix := fun {P} (a : Kills Y P) (b : Orth x P) =>
    TriangleWitness.stiff s g k sub (sepFilter _ s.sep) y a o hx b w
  rcases orthoOr x (probe i a) with q|q
  · exact .inl (fix quiet q)
  rcases pole hi ha s.rays hx w q with z|z
  · have r := fix (P:=mix (probe i a) 1 centerV) (fun _ m => symO (oMix _ (symO (quiet _ m)) (symO (o _ m)))) z
    exact False.elim (noSwitch v hi ha (fun _ b => v.rank.isoBasis.rows _ b _ (h _ r)))
  exact .inr (fix (fun _ m => symO (difO (symO (quiet _ m)) (symO (o _ m)))) z)

end
end TriangleWitness
#print axioms TriangleWitness.stiff
#print axioms TriangleWitness.pole
#print axioms TriangleWitness.rigid

import QuaternaryA4118.RankCuts.Weight
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 200000
namespace RankCuts
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand EdgeProfiles SliceBounds SupportBounds
noncomputable section
variable {C A B : Code} {i b : Nat} {o x y : W} {m p n d t w q r z : Int}
variable {T X Y R : List V} {D U : List PV} {P v : V} {f : Mask} {g : TestV}
variable {e j b : Int}

def picked (f : Mask) (x : W) := ind (litWord f x)

theorem edgePick (a : Far 8 x y) (h : irr x y = 1) (e : EvenV g)
    (w : hitsAll (lfilter g T) f) (l : radical x y ∈ T) :
    ind (g (radical x y))+ind (g (invV (radical x y))) ≤ picked f x+picked f y := by
  rw [e]
  cases b : g (radical x y) with
  | false => exact zadd_le_add (ind_nonneg _) (ind_nonneg _)
  | true =>
    obtain ⟨u,v⟩ := endpoints w a h (mem_lfilter_of _ _ _ l b)
    unfold picked; rw [u,v]; exact zle_refl _

theorem traceSize (hc : Valid B) (s : Realized B T t) (e : EvenV g)
    (w : hitsAll (lfilter g T) f) :
    lsum T (fun v => ind (g v)) ≤ lsum B (picked f)+3*t+1 := by
  induction s with
  | nil => rw [lsum_cons,lsum_nil,lsum_nil]; zlin ind_le_one (g nullV)
  | skip u h _ ih =>
    zlin zadd_le_add (ih h w) (monoSum hc h u (u:=picked f) (fun _ => ind_nonneg _))
  | pair h a _ _ _ eq vb _ ih =>
    have i := ih vb (fun _ hv => by
      obtain ⟨q,r⟩ := mem_lfilter _ _ _ hv
      exact w _ (mem_lfilter_of _ _ _ (.tail _ (.tail _ q)) r))
    have k := edgePick h a e w (.head _)
    rw [GramSpace.both,lsum_cons,lsum_cons,eq]
    zlin zadd_le_add i k
  | @tri C B T n x y z h a c u v l _ _ _ _ eq vb _ ih =>
    have j := ih vb (fun _ hv => by
      obtain ⟨q,r⟩ := mem_lfilter _ _ _ hv
      exact w _ (mem_lfilter_of _ _ _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ q)))))) r))
    have k := edgePick h u e w (.head _)
    have p := edgePick a v e w (.tail _ (.tail _ (.head _)))
    have q := edgePick c l e w (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    have r : picked f x + (picked f y + picked f z) ≤ 1+(1+1) :=
      zadd_le_add (ind_le_one _) (zadd_le_add (ind_le_one _) (ind_le_one _))
    rw [eq,GramSpace.both,GramSpace.both,GramSpace.both,lsum_cons,lsum_cons,lsum_cons,lsum_cons,lsum_cons,lsum_cons]
    have h1 : ind (g (radical x y))+(ind (g (invV (radical x y)))+(ind (g (radical y z))+(ind (g (invV (radical y z)))+(ind (g (radical z x))+ind (g (invV (radical z x))))))) ≤ picked f x+(picked f y+picked f z)+3 := by
      zlin zadd_le_add k (zadd_le_add r (zadd_le_add p q))
    zlin zadd_le_add j h1

theorem coldSize (hc : Valid C) (hm : mass C = 57) (sub : Sub B C)
    (s : SupportBounds.Pool B T t) (e : EvenV g) (w : hitsAll (lfilter g T) f) :
    mass (cold C f)+((lfilter g T).length:Int) ≤ 57+3*t+1 := by
  have h := splitMass C f
  unfold focus mass at h
  rw [lfilter_length (litWord f),show (C.length:Int) = 57 from hm] at h
  have q := monoSum hc s.valid sub (u:=picked f) (fun _ => ind_nonneg _)
  rw [lfilter_length]
  change mass (cold C f)+lsum C (picked f) = 57 at h
  zlin zadd_le_add (zadd_le_add (traceSize s.valid s.real e w) q) (zle_of_eq h)
end
end RankCuts
#print axioms RankCuts.edgePick
#print axioms RankCuts.traceSize
#print axioms RankCuts.coldSize

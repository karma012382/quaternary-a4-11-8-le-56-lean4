import QuaternaryA4118.ExtremalBand.Charge
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace ExtremalBand
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace
noncomputable section

variable {C A B : Code} {i j k : Nat} {x y : W} {d b p t m e r : Int}

variable {f g h : W → Int} {l : Int}

def charge (C A : Code) (f g : W → Int) (l : Int) (x : W) :=
  g x - (1+l*f x)*(hits f C x-hits f A x)

def score (C A : Code) (f g : W → Int) (l : Int) (x : W) :=
  2*charge C A f g l x + f x*deg A x - hits f A x

theorem hitsDrop (ha : Valid A) (hx : x ∈ A) (f : W → Int) (y : W) :
    hits f A y = f x*irr x y + hits f (Drop A x) y := by
  unfold hits; rw [sumDrop ha hx,iSym y x]

theorem Demand.hitsNN (a : Demand C f g h) (A : Code) (x : W) : 0 ≤ hits f A x :=
  lsum_nonneg (fun y _ => zmul_nonneg (by rcases a.bit y with r|r <;> rw [r] <;> decide) (iNN x y))

theorem Demand.hitsLe (a : Demand C f g h) (A : Code) (x : W) : hits f A x ≤ deg A x :=
  lsum_le (fun y _ => by
    rcases a.bit y with r|r
    · rw [r]; zlin iNN x y
    rw [r,zone_mul]; exact zle_refl _)

theorem Demand.peelHits (a : Demand C f g h) (hc : Valid C) (pe : Peel 3 C B d b) :
    ∀ x, hits f B x ≤ hits f C x := by
  suffices ∀ {A B d b}, Valid A → Peel 3 A B d b → ∀ x, hits f B x ≤ hits f A x from this hc pe
  intro A B d b ha p
  induction p with
  | stop => exact fun _ => zle_refl _
  | @step A B x d b hx _ _ _ ih =>
    intro y
    rw [hitsDrop ha hx]
    apply zle_trans (ih (isDrop ha x) y)
    rcases a.bit x with r|r
    · rw [r]; exact zle_of_eq (by ring)
    rw [r]; zlin iNN x y

theorem scoreSum (C A : Code) (f g : W → Int) (l : Int) :
    lsum A (score C A f g l) = 2*lsum A (charge C A f g l) := by
  have e : lsum A (hits f A) = lsum A (fun x => f x*deg A x) := by
    unfold hits; rw [lsum_swap]
    apply lsum_congr'; intro x
    unfold deg; rw [← lsum_mul]; exact lsum_congr' (fun _ => by rw [iSym])
  unfold score; rw [lsum_sub,lsum_add,lsum_mul,e]; ring

def absent (C B : Code) (f : W → Int) :=
  lsum C (fun x => 1-f x) - lsum B (fun x => 1-f x)

theorem Demand.step (a : Demand C f g h) (nn : 0 ≤ l) (ha : Valid A) (hx : x ∈ A)
    (sub : Sub A C) (le : ∀ y, hits f A y ≤ hits f C y) (lo : 3 ≤ deg A x) :
    lsum A (charge C A f g l)+(2+2*l)*(1-f x) ≤ deg A x+l*(2+h x)+lsum (Drop A x) (charge C (Drop A x) f g l) := by
  have q : lsum (Drop A x) (charge C A f g l) =
      lsum (Drop A x) (charge C (Drop A x) f g l) +
        f x*(deg A x+l*hits f A x) := by
    rw [rem ha hx,hitsDrop ha hx,zeroSelf,show f x*0+hits f (Drop A x) x = hits f (Drop A x) x by ring]
    unfold deg hits
    rw [← lsum_mul,← lsum_add,← lsum_mul,← lsum_add]
    apply lsum_congr'; intro y
    unfold charge
    rw [hitsDrop ha hx]; ring
  rw [sumDrop ha hx,q]
  unfold charge
  rcases a.bit x with v|v
  · have w := (a.upper x (sub _ hx) v).1
    rw [v]
    have t := zmul_nonneg nn (a.fee x)
    zlin zadd_le_add (zadd_le_add (zadd_le_add w lo) t) (le x)
  obtain ⟨_,r,m⟩ := a.lower x (sub _ hx) v
  rw [v,m]
  zlin zadd_le_add (zmul_le_mul_left nn (zle_trans (le x) r))
    (zmul_nonneg (show 0 ≤ 1+l by zlin zadd_le_add zzero_le_one nn) (zsub_nonneg (le x)))

theorem Demand.peeling (a : Demand C f g h) (nn : 0 ≤ l) (hc : Valid C) (pe : Peel 3 C B d b) :
    21+(2+2*l)*absent C B f ≤ 3*d+b+l*(2*d+2)+lsum B (charge C B f g l) := by
  have u : ∀ {A B d b}, Valid A → Sub A C → (∀ y, hits f A y ≤ hits f C y) →
      Peel 3 A B d b → lsum A (charge C A f g l)+(2+2*l)*absent A B f ≤
        3*d+b+l*(2*d+lsum A h)+lsum B (charge C B f g l) := by
    intro A B d b ha sub le p
    induction p with
    | @stop A _ =>
      unfold absent; zlin zmul_nonneg nn (lsum_nonneg (L:=A) (fun x _ => a.fee x))
    | @step A B x d b hx lo top step ih =>
      have t : ∀ y, hits f (Drop A x) y ≤ hits f C y := by
        intro y
        apply zle_trans _ (le y)
        rw [hitsDrop ha hx]
        rcases a.bit x with r|r
        · rw [r]; exact zle_of_eq (by ring)
        rw [r]; zlin iNN x y
      have v := ih (isDrop ha x) (fun _ p => sub _ (subDrop p)) t
      have ew : absent A B f = 1-f x+absent (Drop A x) B f := by
        unfold absent; rw [sumDrop ha hx]; ring
      rw [ew,sumDrop ha hx h]
      have q := a.step nn ha hx sub le lo (l:=l)
      have k : lsum A (charge C A f g l)+(2+2*l)*(1-f x+(absent (Drop A x) B f)) ≤
          deg A x+l*(2+h x)+(lsum (Drop A x) (charge C (Drop A x) f g l)+(2+2*l)*absent (Drop A x) B f) := by
        zlin q
      refine zle_trans k ?_
      zlin v
  have q := u hc (fun _ x => x) (fun _ => zle_refl _) pe
  rw [a.room,lsum_congr' (f:=charge C C f g l) (g:=g) (fun _ => by unfold charge; ring),a.sum] at q
  exact q

theorem Demand.point (a : Demand C f g h) (nn : 0 ≤ l) (hx : x ∈ C)
    (s : deg B x ≤ 2) (le : hits f B x ≤ hits f C x) : score C B f g l x ≤ 1 := by
  unfold score charge
  rcases a.bit x with z|z
  · rw [z]
    obtain ⟨v,w⟩ := a.upper x hx z
    zlin zadd_le_add (zadd_le_add v w) le
  obtain ⟨v,_,w⟩ := a.lower x hx z
  rw [z,w]
  zlin zadd_le_add (zadd_le_add s v) (zadd_le_add le
    (zmul_le_mul_left (by decide : (0:Int) ≤ 2) (zmul_nonneg nn (zsub_nonneg le))))

end
end ExtremalBand
#print axioms ExtremalBand.hitsDrop
#print axioms ExtremalBand.Demand.hitsNN
#print axioms ExtremalBand.Demand.hitsLe
#print axioms ExtremalBand.Demand.peelHits
#print axioms ExtremalBand.scoreSum
#print axioms ExtremalBand.Demand.step
#print axioms ExtremalBand.Demand.peeling
#print axioms ExtremalBand.Demand.point

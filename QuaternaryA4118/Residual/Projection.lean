import QuaternaryA4118.Residual.Pick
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


variable {E : Code} {P : V → Prop}

theorem countReps (w : Forest C p t m e j) (z : e = 0) (he : Valid E) (sub : Sub C E)
    (h : ∀ x, x ∈ C → Far 8 o x)
    (c : Closed P) (a : Bounded P (p+t+m)) (b : ∀ x, x ∈ C → P (liftW x))
    (l : P v) (f : Norm v q) (y : ∀ x, x ∈ C → Tri (prodV v (liftW x)-prodV (liftW o) (liftW x))) :
    ∃ i, 0 ≤ i ∧ i ≤ deg C o ∧ 3*deg C o ≤ 6*i+hits (rest E) C o ∧ Tri (q+i) := by
  induction w generalizing P v q with
  | nil =>
    have r : Orth v v := by
      rcases orthoOr v v with u|u
      · exact u
      exact False.elim (boundedUnit l u a)
    obtain ⟨n,i⟩ := tsub r f
    exact ⟨0,zle_refl _,zle_refl _,zle_refl _,n,by lin_eq i⟩
  | @cons C B p t m e j d r s k u hc g tail ih =>
    have en := g.nn.2.2.2.1
    have kn := tail.totals.nn.2.2.2.1
    have e0 := zle_antisymm (show e ≤ 0 by zlin zadd_le_add kn (zle_of_eq z)) en
    have k0 := zle_antisymm (show k ≤ 0 by zlin zadd_le_add en (zle_of_eq z)) kn
    obtain ⟨inc,x,hx,per,lo,hi⟩ := pickRep hc he sub g.shape e0 o
    have one := (oneRep hc g.shape e0).1
    rw [show p+d+(t+r)+(m+s) = p+t+m+(d+r+s) by ring,one] at a
    obtain ⟨v',inV,normV,dot⟩ := projectWord c l (b _ hx) f (h _ hx) (y _ hx)
    obtain ⟨i,nn,small,big,tri⟩ := ih k0 (fun _ j => sub _ (inc _ j)) (fun _ j => h _ (inc _ j))
      (cutClosed c _) (a.cut (b _ hx) (unitWord _)) (fun _ j => ⟨b _ (inc _ j),per _ j⟩)
      inV normV (fun x j => by
        obtain ⟨n,l⟩ := tadd (dot _ (per _ j)) (y _ (inc _ j))
        exact ⟨n,by lin_eq l⟩)
    refine ⟨irr o x+i,by zlin zadd_le_add (iNN o x) nn,
      zle_trans (zadd_le_add (zle_refl _) small) lo,by zlin zadd_le_add hi big,?_⟩
    rw [show q+(irr o x+i) = q+irr o x+i by ring]; exact tri

theorem payThree (w : Forest B p t m e j) (z : e = 0) (hb : Valid B)
    (h : ∀ x, x ∈ B → Far 8 o x) (a : Bounded P (p+t+m)) (c : Closed P)
    (b : ∀ x, x ∈ B → P (liftW x)) (l : P (liftW o)) (d : deg B o = 3) :
    3 ≤ hits (rest B) B o := by
  obtain ⟨i,nn,q,r,t⟩ := countReps w z hb (fun _ g => g) h c a b l (unitWord _) (fun _ _ => ⟨0,by ring⟩)
  rw [d] at q r
  have i1 : i ≤ 1 := by
    rcases zle_or_lt i 1 with a|a
    · exact a
    exact False.elim (notTriGap 0 _ (zlt_of_add_one_le (by zlin zadd_one_le_of_lt a))
      (zlt_of_add_one_le (by zlin q)) t)
  zlin zadd_le_add r (zmul_le_mul_left (by decide : (0:Int) ≤ 6) i1)

def Returns (B : Code) :=
  ∀ o, (∀ x, x ∈ B → Far 8 o x) → deg B o = 3 → 3 ≤ hits (rest B) B o

theorem cubic (v : Model C B d b p t m e j D U R T) (z : e = 0)
    (k : (D.length:Int) = 24) (n : 47+3*t ≤ 2*(p+3*t)+1) : Returns B := by
  obtain ⟨hc,F,X,f,len,r,l⟩ := makeFan v.rank.parts
  obtain ⟨y,w⟩ := raySelection l
  have s : SupportBounds.Pool B X t := ⟨hc,r,f.properties.1,f.signed.sep,y,w⟩
  obtain ⟨V,u⟩ := basis X
  have a := f.rank v.rank.gramFrame u.good u.rows
  rw [k] at a
  have dim : (V.length:Int) ≤ 5 :=
    zle_of_mul_le_mul_left (by decide : (0:Int)<2) (by change 2*(V.length:Int) ≤ 2*5; zlin a)
  have sm : Small B := fun _ h => by zlin zadd_one_le_of_lt ((v.trace.stats v.valid).2.2.1 _ h)
  have eq := (zle_antisymm (v.rank.shortUpper (by rw [z]; decide)) v.rank.upper).trans k
  have lb : 5 ≤ (V.length:Int) := by
    rcases zle_or_lt (V.length:Int) 4 with d|d
    · have q := fourSize v.valid v.mass57 v.no (v.trace.stats v.valid).2.1 s sm
        (g:=fun _ => true) (U:=V) (fun _ => rfl) rfl
      rw [trueList] at q
      have j := q u d
      rw [len] at j
      exact False.elim (absurd (show (47:Int) ≤ 39 by zlin zle_trans n j) (by decide))
    exact zadd_one_le_of_lt d
  have inB : ∀ x, x ∈ B → Left V (liftW x) :=
    fun _ h _ i => u.rows _ i _ (fun _ m => s.perp _ m _ h)
  have bound := boundQuotient u.good (fun _ i _ j => u.rows _ i _ (fun _ h =>
    f.properties.2 _ h _ (fun _ h => inB _ h _ j)))
  rw [zle_antisymm dim lb] at bound
  intro x hx g
  exact payThree v.rank.parts z hc hx (P:=Left V) (by rw [eq]; exact bound) (leftClosed _)
    inB (enter v.valid v.mass57 v.no (v.trace.stats v.valid).2.1 s sm u dim
      (by rw [len]; exact n) hx (zle_of_eq g)) g
end
end Residual
#print axioms Residual.countReps
#print axioms Residual.payThree
#print axioms Residual.cubic

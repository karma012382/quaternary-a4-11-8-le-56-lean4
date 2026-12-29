import QuaternaryA4118.ExtremalBand.Flat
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

def FlatBounds (C B : Code) (d b t : Int) : Prop :=
  (∃ i j, Leaf C i j) ∧ 21 ≤ 3*d+b+t ∧ 19 ≤ 5*d+b ∧
  ∀ i j, Leaf C i j → 21+2*absent C B (inside C i) ≤ 3*d+b+t ∧
    19+4*absent C B (inside C i) ≤ 5*d+b

def FourLeft : Prop := At108 fun C B d b p t m e _ _ s T =>
  DimFour s (p+3*t) ∧ 2 ≤ d ∧ Lifted C B d b T ∧ (e = 0 ∨ 3 ≤ m) ∧
  42 ≤ 6*d+2*b+2*t+m ∧ 38 ≤ 10*d+2*b+m ∧
  (cc C = 7 → 13 ≤ d+b+m ∧ 46 ≤ 6*d+2*b+2*t+m ∧ 46 ≤ 10*d+2*b+m) ∧
  (e = 0 → FlatBounds C B d b t)

def LongLeft : Prop := At108 fun C B d b p t _ e _ k s T =>
  Long e k s (p+3*t) T ∧ cc C = 6 ∧ 2 ≤ d ∧ d ≤ 4 ∧ FlatBounds C B d b t ∧
    (d = 2 → 9 ≤ b ∧ S 11 (tip C) ≤ 3 ∧ ∀ i j, Leaf C i j → absent C B (inside C i) = 0)

def SevenLeft : Prop := At108 fun C B d b p t m e j k s T =>
  cc C = 6 ∧ Short C B d b p t m e j k s T ∧ FlatBounds C B d b t ∧
    ∀ i j, Leaf C i j → 2*absent C B (inside C i) ≤ d

theorem getFlat (v : Model C B d b p t m e r D U R T) (g : count C = 108) (u : Border108 C)
    (z : e = 0) : FlatBounds C B d b t := by
  obtain ⟨i,j,a⟩ := getLeaf v.valid v.mass57 v.no g u
  obtain ⟨l,k⟩ := a.flat v.trace v.rank.parts z
  have n := absentNN (f:=inside C i) v.valid v.trace (fun _ => ind_le_one _)
  exact ⟨⟨_,_,a⟩,by zlin zadd_le_add l (zmul_le_mul_left (by decide : (0:Int) ≤ 2) n),
    by zlin zadd_le_add k (zmul_le_mul_left (by decide : (0:Int) ≤ 4) n),
    fun _ _ s => s.flat v.trace v.rank.parts z⟩

theorem four_of_left (rem : FourLeft) : Four108 := by
  intro C B d b p t m e j D U R T v g u c h s
  obtain ⟨l,_,_,k,r⟩ := limits108 v g u h
  refine rem _ _ _ _ _ _ _ _ _ _ _ _ _ v g u c h
    ⟨s,l,allFour v g u c h s.1,fsize v.rank.parts,k,r,?_,getFlat v g u⟩
  intro q
  have p : 13 ≤ d+b+m := by
    rcases zle_or_lt (d+b+m) 12 with b|b
    · exact absurd ((notSevenCols v.valid v.mass57 v.no g u v.trace v.rank.parts h.max b).symm.trans q) (by decide)
    exact zadd_one_le_of_lt b
  have a := top108 v.valid v.mass57 v.no g u
  obtain ⟨x,hx,f,_⟩ := u.2.1
  have w : W2 C = 8 := by
    rcases u.1 with i|i
    · exact absurd (i.1.symm.trans q) (by decide)
    exact i.2
  obtain ⟨i,j,z,b⟩ := a.missed hx f (a.tips7 q w hx f) v.trace l
  obtain ⟨y,t⟩ := z.pressures v.trace v.rank.parts
  exact ⟨p,by zlin zadd_le_add y (zmul_le_mul_left (by decide : (0:Int) ≤ 4) b),
    by zlin zadd_le_add t (zmul_le_mul_left (by decide : (0:Int) ≤ 8) b)⟩

theorem long_of_left (rem : LongLeft) : Long108 := by
  intro C B d b p t m e j D U R T v g u c h s
  obtain ⟨l,_,_,_⟩ := limits108 v g u h
  obtain ⟨s5,L,z,_⟩ := show Long e D.length U.length (p+3*t) T from s
  have a := (h.large (zle_of_eq s5.symm)).1
  have six := notSevenCols v.valid v.mass57 v.no g u v.trace v.rank.parts h.max a
  have f := getFlat v g u z
  have d4 : d ≤ 4 := by
    rcases zle_or_lt d 4 with r|r
    · exact r
    have y := h.total; rw [z] at y
    exact absurd (show (54+1:Int) ≤ 54 by
      zlin zadd_le_add (zadd_le_add L h.b5) (zadd_le_add (zle_of_eq y.symm)
        (zmul_le_mul_left (by decide : (0:Int) ≤ 3) (zadd_one_le_of_lt r)))) (by decide)
  refine rem _ _ _ _ _ _ _ _ _ _ _ _ _ v g u c h ⟨s,six,l,d4,f,?_⟩
  intro hd2
  rw [hd2] at a f
  have b10 : b ≤ 10 := by zlin zadd_le_add a h.nonneg.2.2.2.2.1
  have each : ∀ i j, Leaf C i j → absent C B (inside C i) = 0 := by
    intro i j k
    refine zle_antisymm ?_ (absentNN v.valid v.trace (fun _ => ind_le_one _))
    rcases zle_or_lt (absent C B (inside C i)) 0 with y|y
    · exact y
    exact absurd (show (23:Int) ≤ 20 by
      zlin zadd_le_add (zadd_le_add (f.2.2.2 _ _ k).2 b10) (zmul_le_mul_left (by decide : (0:Int) ≤ 4) (zadd_one_le_of_lt y))) (by decide)
  refine ⟨by zlin f.2.2.1,?_,each⟩
  rcases zle_or_lt (S 11 (tip C)) 3 with y|y
  · exact y
  obtain ⟨x,hx,t,_⟩ := u.2.1
  obtain ⟨i,j,k,b⟩ := (top108 v.valid v.mass57 v.no g u).missed hx t (zadd_one_le_of_lt y) v.trace l
  rw [each _ _ k] at b
  exact absurd b (by decide)

theorem seven_of_left (rem : SevenLeft) : Seven108 := by
  intro C B d b p t m e j D U R T v g u c h s
  obtain ⟨a,r⟩ := s
  have f := getFlat v g u r.2.2.1
  refine rem _ _ _ _ _ _ _ _ _ _ _ _ _ v g u c h ⟨a,r,f,?_⟩
  intro i j z
  have w := (f.2.2.2 _ _ z).1
  obtain ⟨_,_,_,_,eq,tv,_⟩ := r.2.2.2.2.1
  rw [eq,tv] at w
  zlin w

end
end ExtremalBand
#print axioms ExtremalBand.getFlat
#print axioms ExtremalBand.four_of_left
#print axioms ExtremalBand.long_of_left
#print axioms ExtremalBand.seven_of_left

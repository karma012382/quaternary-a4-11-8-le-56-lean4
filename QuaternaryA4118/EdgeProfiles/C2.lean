import QuaternaryA4118.EdgeProfiles.T2
import QuaternaryA4118.EdgeProfiles.Join
set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 50000000
set_option maxRecDepth 20000
namespace EdgeProfiles
open CodeLab AqIV CodeFoundation ColumnLoss LargeCells Peeling GramSpace ExtremalBand
noncomputable section
variable {C A : Code} {i j k b : Nat} {o x : W} {m p n d t w q r z : Int}

theorem close2 (H : Base C o 2) {i0 i1 i2 i3 i4 i5 : Nat}
    (R : Roster C [i0,i1,i2,i3,i4,i5])
    (p0 : Pair C i0 i1)
    (p1 : Pair C i2 i3)
    (p2 : Island C i4)
    (p3 : Island C i5)
    : False := by
  have top := H.toTop
  obtain ⟨f0,m0,l01⟩ := solo top p0.ci p0.cj p0.e
  obtain ⟨f1,m1,l10⟩ := solo top p0.cj p0.ci p0.e.flip
  obtain ⟨f2,m2,l23⟩ := solo top p1.ci p1.cj p1.e
  obtain ⟨f3,m3,l32⟩ := solo top p1.cj p1.ci p1.e.flip
  obtain ⟨f4,m4⟩ := blank p2.ci
  obtain ⟨f5,m5⟩ := blank p3.ci
  have n01 := R.dist.ne p0.ci.1 (.head _)
  have n02 := R.dist.ne p0.ci.1 (.tail _ (.head _))
  have n03 := R.dist.ne p0.ci.1 (.tail _ (.tail _ (.head _)))
  have n04 := R.dist.ne p0.ci.1 (.tail _ (.tail _ (.tail _ (.head _))))
  have n05 := R.dist.ne p0.ci.1 (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have n12 := R.dist.tail.ne p0.cj.1 (.head _)
  have n13 := R.dist.tail.ne p0.cj.1 (.tail _ (.head _))
  have n14 := R.dist.tail.ne p0.cj.1 (.tail _ (.tail _ (.head _)))
  have n15 := R.dist.tail.ne p0.cj.1 (.tail _ (.tail _ (.tail _ (.head _))))
  have n23 := R.dist.tail.tail.ne p1.ci.1 (.head _)
  have n24 := R.dist.tail.tail.ne p1.ci.1 (.tail _ (.head _))
  have n25 := R.dist.tail.tail.ne p1.ci.1 (.tail _ (.tail _ (.head _)))
  have n34 := R.dist.tail.tail.tail.ne p1.cj.1 (.head _)
  have n35 := R.dist.tail.tail.tail.ne p1.cj.1 (.tail _ (.head _))
  have n45 := R.dist.tail.tail.tail.tail.ne p2.ci.1 (.head _)
  have e02 : E C i0 i2 = 0 := by
    apply noE top p0.ci p1.ci; intro a
    exact n12.symm (lone top p0.ci.1 p0.cj.1 p1.ci.1 p0.e p0.di a)
  have l02 := flat top p0.ci p1.ci n02 e02 f0
  have l20 := flat top p1.ci p0.ci n02.symm ((edgeSym C i2 i0).trans e02) f2
  have e03 : E C i0 i3 = 0 := by
    apply noE top p0.ci p1.cj; intro a
    exact n13.symm (lone top p0.ci.1 p0.cj.1 p1.cj.1 p0.e p0.di a)
  have l03 := flat top p0.ci p1.cj n03 e03 f0
  have l30 := flat top p1.cj p0.ci n03.symm ((edgeSym C i3 i0).trans e03) f3
  have e04 : E C i0 i4 = 0 := by
    apply noE top p0.ci p2.ci; intro a
    exact n14.symm (lone top p0.ci.1 p0.cj.1 p2.ci.1 p0.e p0.di a)
  have l04 := flat top p0.ci p2.ci n04 e04 f0
  have l40 := flat top p2.ci p0.ci n04.symm ((edgeSym C i4 i0).trans e04) f4
  have e05 : E C i0 i5 = 0 := by
    apply noE top p0.ci p3.ci; intro a
    exact n15.symm (lone top p0.ci.1 p0.cj.1 p3.ci.1 p0.e p0.di a)
  have l05 := flat top p0.ci p3.ci n05 e05 f0
  have l50 := flat top p3.ci p0.ci n05.symm ((edgeSym C i5 i0).trans e05) f5
  have e12 : E C i1 i2 = 0 := by
    apply noE top p0.cj p1.ci; intro a
    exact n02.symm (lone top p0.cj.1 p0.ci.1 p1.ci.1 p0.e.flip p0.dj a)
  have l12 := flat top p0.cj p1.ci n12 e12 f1
  have l21 := flat top p1.ci p0.cj n12.symm ((edgeSym C i2 i1).trans e12) f2
  have e13 : E C i1 i3 = 0 := by
    apply noE top p0.cj p1.cj; intro a
    exact n03.symm (lone top p0.cj.1 p0.ci.1 p1.cj.1 p0.e.flip p0.dj a)
  have l13 := flat top p0.cj p1.cj n13 e13 f1
  have l31 := flat top p1.cj p0.cj n13.symm ((edgeSym C i3 i1).trans e13) f3
  have e14 : E C i1 i4 = 0 := by
    apply noE top p0.cj p2.ci; intro a
    exact n04.symm (lone top p0.cj.1 p0.ci.1 p2.ci.1 p0.e.flip p0.dj a)
  have l14 := flat top p0.cj p2.ci n14 e14 f1
  have l41 := flat top p2.ci p0.cj n14.symm ((edgeSym C i4 i1).trans e14) f4
  have e15 : E C i1 i5 = 0 := by
    apply noE top p0.cj p3.ci; intro a
    exact n05.symm (lone top p0.cj.1 p0.ci.1 p3.ci.1 p0.e.flip p0.dj a)
  have l15 := flat top p0.cj p3.ci n15 e15 f1
  have l51 := flat top p3.ci p0.cj n15.symm ((edgeSym C i5 i1).trans e15) f5
  have e24 : E C i2 i4 = 0 := by
    apply noE top p1.ci p2.ci; intro a
    exact n34.symm (lone top p1.ci.1 p1.cj.1 p2.ci.1 p1.e p1.di a)
  have l24 := flat top p1.ci p2.ci n24 e24 f2
  have l42 := flat top p2.ci p1.ci n24.symm ((edgeSym C i4 i2).trans e24) f4
  have e25 : E C i2 i5 = 0 := by
    apply noE top p1.ci p3.ci; intro a
    exact n35.symm (lone top p1.ci.1 p1.cj.1 p3.ci.1 p1.e p1.di a)
  have l25 := flat top p1.ci p3.ci n25 e25 f2
  have l52 := flat top p3.ci p1.ci n25.symm ((edgeSym C i5 i2).trans e25) f5
  have e34 : E C i3 i4 = 0 := by
    apply noE top p1.cj p2.ci; intro a
    exact n24.symm (lone top p1.cj.1 p1.ci.1 p2.ci.1 p1.e.flip p1.dj a)
  have l34 := flat top p1.cj p2.ci n34 e34 f3
  have l43 := flat top p2.ci p1.cj n34.symm ((edgeSym C i4 i3).trans e34) f4
  have e35 : E C i3 i5 = 0 := by
    apply noE top p1.cj p3.ci; intro a
    exact n25.symm (lone top p1.cj.1 p1.ci.1 p3.ci.1 p1.e.flip p1.dj a)
  have l35 := flat top p1.cj p3.ci n35 e35 f3
  have l53 := flat top p3.ci p1.cj n35.symm ((edgeSym C i5 i3).trans e35) f5
  have e45 : E C i4 i5 = 0 := by
    apply noE top p2.ci p3.ci; intro a
    have z := arcDegree top p2.ci.1 p3.ci.1 a; rw [p2.di] at z; exact absurd z (by decide)
  have l45 := flat top p2.ci p3.ci n45 e45 f4
  have l54 := flat top p3.ci p2.ci n45.symm ((edgeSym C i5 i4).trans e45) f5
  have income := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (cash (3) (H.first m0 1 (by decide) (by decide)))
      (cash (1) (H.origin m0 p0.di)))
      (cash (3) (H.first m0 2 (by decide) (by decide))))
      (cash (3) (H.first m1 1 (by decide) (by decide))))
      (cash (1) (H.origin m1 p0.dj)))
      (cash (3) (H.first m1 2 (by decide) (by decide))))
      (cash (3) (H.first m2 1 (by decide) (by decide))))
      (cash (1) (H.origin m2 p1.di)))
      (cash (3) (H.first m2 2 (by decide) (by decide))))
      (cash (3) (H.first m3 1 (by decide) (by decide))))
      (cash (1) (H.origin m3 p1.dj)))
      (cash (3) (H.first m3 2 (by decide) (by decide))))
      (cash (1) (H.first m4 1 (by decide) (by decide))))
      (cash (3) (H.origin m4 p2.di)))
      (cash (1) (H.first m5 1 (by decide) (by decide))))
      (cash (3) (H.origin m5 p3.di)))
      (cash (-2) (H.second m0 m1 n01 l01 l10 1 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-3) (H.second m0 m1 n01 l01 l10 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-3) (H.second m0 m1 n01 l01 l10 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-2) (H.second m0 m1 n01 l01 l10 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-2) (H.second m0 m2 n02 l02 l20 1 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-1) (H.second m0 m2 n02 l02 l20 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-1) (H.second m0 m2 n02 l02 l20 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-2) (H.second m0 m2 n02 l02 l20 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-2) (H.second m0 m3 n03 l03 l30 1 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-1) (H.second m0 m3 n03 l03 l30 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-1) (H.second m0 m3 n03 l03 l30 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-2) (H.second m0 m3 n03 l03 l30 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (1) (H.second m0 m4 n04 l04 l40 1 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-1) (H.second m0 m4 n04 l04 l40 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (1) (H.second m0 m5 n05 l05 l50 1 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-1) (H.second m0 m5 n05 l05 l50 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-2) (H.second m1 m2 n12 l12 l21 1 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-1) (H.second m1 m2 n12 l12 l21 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-1) (H.second m1 m2 n12 l12 l21 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-2) (H.second m1 m2 n12 l12 l21 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-2) (H.second m1 m3 n13 l13 l31 1 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-1) (H.second m1 m3 n13 l13 l31 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-1) (H.second m1 m3 n13 l13 l31 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-2) (H.second m1 m3 n13 l13 l31 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (1) (H.second m1 m4 n14 l14 l41 1 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-1) (H.second m1 m4 n14 l14 l41 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (1) (H.second m1 m5 n15 l15 l51 1 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-1) (H.second m1 m5 n15 l15 l51 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-2) (H.second m2 m3 n23 l23 l32 1 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-3) (H.second m2 m3 n23 l23 l32 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-3) (H.second m2 m3 n23 l23 l32 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-2) (H.second m2 m3 n23 l23 l32 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (1) (H.second m2 m4 n24 l24 l42 1 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-1) (H.second m2 m4 n24 l24 l42 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (1) (H.second m2 m5 n25 l25 l52 1 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-1) (H.second m2 m5 n25 l25 l52 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (1) (H.second m3 m4 n34 l34 l43 1 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-1) (H.second m3 m4 n34 l34 l43 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (1) (H.second m3 m5 n35 l35 l53 1 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-1) (H.second m3 m5 n35 l35 l53 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (2) (H.second m4 m5 n45 l45 l54 1 1 (by decide) (by decide) (by decide) (by decide))))
  refine H.finish (fun y => (useAt C i0 1 y)+((useAt C i1 1 y)+((useAt C i2 1 y)+((useAt C i3 1 y)+((useAt C i4 0 y)+((useAt C i5 0 y))))))) 1 218 (fun x => Q2 (readAt i0 f0 x) (readAt i1 f1 x) (readAt i2 f2 x) (readAt i3 f3 x) (readAt i4 f4 x) (readAt i5 f5 x) (amount x o)) income (by decide) ?_
  intro x hx
  have t : labels2 (readAt i0 f0 x) (readAt i1 f1 x) (readAt i2 f2 x) (readAt i3 f3 x) (readAt i4 f4 x) (readAt i5 f5 x) = tx C x := by
    rw [← R.txEq]; unfold labels2; rw [m0.labEq, m1.labEq, m2.labEq, m3.labEq, m4.labEq, m5.labEq]
    simp only [lsum]; ring
  have a0 := H.line hx m0 (by rw [p0.di]; decide) (rowAt top p0.ci (oneS top p0.ci p0.cj p0.di p0.e) (stepH p0.e l10 (by decide) x) (stepY m1 l01 (by decide) x)) 1 (by decide) t
  have a1 := H.line hx m1 (by rw [p0.dj]; decide) (rowAt top p0.cj (oneS top p0.cj p0.ci p0.dj p0.e.flip) (stepH p0.e.flip l01 (by decide) x) (stepY m0 l10 (by decide) x)) 1 (by decide) t
  have a2 := H.line hx m2 (by rw [p1.di]; decide) (rowAt top p1.ci (oneS top p1.ci p1.cj p1.di p1.e) (stepH p1.e l32 (by decide) x) (stepY m3 l23 (by decide) x)) 1 (by decide) t
  have a3 := H.line hx m3 (by rw [p1.dj]; decide) (rowAt top p1.cj (oneS top p1.cj p1.ci p1.dj p1.e.flip) (stepH p1.e.flip l23 (by decide) x) (stepY m2 l32 (by decide) x)) 1 (by decide) t
  have a4 := H.line hx m4 (by rw [p2.di]; decide) (rowAt top p2.ci (noneS top p2.ci p2.di) rfl rfl) 0 (by decide) t
  have a5 := H.line hx m5 (by rw [p3.di]; decide) (rowAt top p3.ci (noneS top p3.ci p3.di) rfl rfl) 0 (by decide) t
  have p := (attach a0 (attach a1 (attach a2 (attach a3 (attach a4 (lastOne a5))))))
  have z := get2 (readAt i0 f0 x) (readAt i1 f1 x) (readAt i2 f2 x) (readAt i3 f3 x) (readAt i4 f4 x) (readAt i5 f5 x) (amount x o) (m0.bound _) (m1.bound _) (m2.bound _) (m3.bound _) (m4.bound _) (m5.bound _) (centerLoss H.hc H.ho H.full hx).2.1
  exact H.localCost hx R p (by decide) z
end
end EdgeProfiles
#print axioms EdgeProfiles.close2

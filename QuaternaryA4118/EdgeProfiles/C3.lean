import QuaternaryA4118.EdgeProfiles.T3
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

theorem close3 (H : Base C o 2) {i0 i1 i2 i3 i4 i5 i6 : Nat}
    (R : Roster C [i0,i1,i2,i3,i4,i5,i6])
    (p0 : Fork C i0 i1 i2)
    (p1 : Pair C i3 i4)
    (p2 : Pair C i5 i6)
    {f0 : Dye} (h0 : Hub C i0 i1 i2 2 f0)
    (dg : 13 ≤ deg C o)
    : False := by
  have top := H.toTop
  obtain ⟨m0,l01,l02⟩ := h0
  obtain ⟨f1,m1,l10⟩ := solo top p0.cj p0.ci p0.e.flip
  obtain ⟨f2,m2,l20⟩ := solo top p0.ck p0.ci p0.u.flip
  obtain ⟨f3,m3,l34⟩ := solo top p1.ci p1.cj p1.e
  obtain ⟨f4,m4,l43⟩ := solo top p1.cj p1.ci p1.e.flip
  obtain ⟨f5,m5,l56⟩ := solo top p2.ci p2.cj p2.e
  obtain ⟨f6,m6,l65⟩ := solo top p2.cj p2.ci p2.e.flip
  have n01 := R.dist.ne p0.ci.1 (.head _)
  have n02 := R.dist.ne p0.ci.1 (.tail _ (.head _))
  have n03 := R.dist.ne p0.ci.1 (.tail _ (.tail _ (.head _)))
  have n04 := R.dist.ne p0.ci.1 (.tail _ (.tail _ (.tail _ (.head _))))
  have n05 := R.dist.ne p0.ci.1 (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have n06 := R.dist.ne p0.ci.1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have n12 := R.dist.tail.ne p0.cj.1 (.head _)
  have n13 := R.dist.tail.ne p0.cj.1 (.tail _ (.head _))
  have n14 := R.dist.tail.ne p0.cj.1 (.tail _ (.tail _ (.head _)))
  have n15 := R.dist.tail.ne p0.cj.1 (.tail _ (.tail _ (.tail _ (.head _))))
  have n16 := R.dist.tail.ne p0.cj.1 (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have n23 := R.dist.tail.tail.ne p0.ck.1 (.head _)
  have n24 := R.dist.tail.tail.ne p0.ck.1 (.tail _ (.head _))
  have n25 := R.dist.tail.tail.ne p0.ck.1 (.tail _ (.tail _ (.head _)))
  have n26 := R.dist.tail.tail.ne p0.ck.1 (.tail _ (.tail _ (.tail _ (.head _))))
  have n34 := R.dist.tail.tail.tail.ne p1.ci.1 (.head _)
  have n35 := R.dist.tail.tail.tail.ne p1.ci.1 (.tail _ (.head _))
  have n36 := R.dist.tail.tail.tail.ne p1.ci.1 (.tail _ (.tail _ (.head _)))
  have n45 := R.dist.tail.tail.tail.tail.ne p1.cj.1 (.head _)
  have n46 := R.dist.tail.tail.tail.tail.ne p1.cj.1 (.tail _ (.head _))
  have n56 := R.dist.tail.tail.tail.tail.tail.ne p2.ci.1 (.head _)
  have e03 : E C i0 i3 = 0 := by
    apply noE top p0.ci p1.ci; intro a
    exact (both top p0.ci.1 p0.cj.1 p0.ck.1 p0.e p0.u p0.ne p0.di p1.ci.1 a).elim n13.symm n23.symm
  have l03 := flat top p0.ci p1.ci n03 e03 f0
  have l30 := flat top p1.ci p0.ci n03.symm ((edgeSym C i3 i0).trans e03) f3
  have e04 : E C i0 i4 = 0 := by
    apply noE top p0.ci p1.cj; intro a
    exact (both top p0.ci.1 p0.cj.1 p0.ck.1 p0.e p0.u p0.ne p0.di p1.cj.1 a).elim n14.symm n24.symm
  have l04 := flat top p0.ci p1.cj n04 e04 f0
  have l40 := flat top p1.cj p0.ci n04.symm ((edgeSym C i4 i0).trans e04) f4
  have e05 : E C i0 i5 = 0 := by
    apply noE top p0.ci p2.ci; intro a
    exact (both top p0.ci.1 p0.cj.1 p0.ck.1 p0.e p0.u p0.ne p0.di p2.ci.1 a).elim n15.symm n25.symm
  have l05 := flat top p0.ci p2.ci n05 e05 f0
  have l50 := flat top p2.ci p0.ci n05.symm ((edgeSym C i5 i0).trans e05) f5
  have e06 : E C i0 i6 = 0 := by
    apply noE top p0.ci p2.cj; intro a
    exact (both top p0.ci.1 p0.cj.1 p0.ck.1 p0.e p0.u p0.ne p0.di p2.cj.1 a).elim n16.symm n26.symm
  have l06 := flat top p0.ci p2.cj n06 e06 f0
  have l60 := flat top p2.cj p0.ci n06.symm ((edgeSym C i6 i0).trans e06) f6
  have e12 : E C i1 i2 = 0 := by
    apply noE top p0.cj p0.ck; intro a
    exact n02.symm (lone top p0.cj.1 p0.ci.1 p0.ck.1 p0.e.flip p0.dj a)
  have l12 := flat top p0.cj p0.ck n12 e12 f1
  have l21 := flat top p0.ck p0.cj n12.symm ((edgeSym C i2 i1).trans e12) f2
  have e35 : E C i3 i5 = 0 := by
    apply noE top p1.ci p2.ci; intro a
    exact n45.symm (lone top p1.ci.1 p1.cj.1 p2.ci.1 p1.e p1.di a)
  have l35 := flat top p1.ci p2.ci n35 e35 f3
  have l53 := flat top p2.ci p1.ci n35.symm ((edgeSym C i5 i3).trans e35) f5
  have e36 : E C i3 i6 = 0 := by
    apply noE top p1.ci p2.cj; intro a
    exact n46.symm (lone top p1.ci.1 p1.cj.1 p2.cj.1 p1.e p1.di a)
  have l36 := flat top p1.ci p2.cj n36 e36 f3
  have l63 := flat top p2.cj p1.ci n36.symm ((edgeSym C i6 i3).trans e36) f6
  have e45 : E C i4 i5 = 0 := by
    apply noE top p1.cj p2.ci; intro a
    exact n35.symm (lone top p1.cj.1 p1.ci.1 p2.ci.1 p1.e.flip p1.dj a)
  have l45 := flat top p1.cj p2.ci n45 e45 f4
  have l54 := flat top p2.ci p1.cj n45.symm ((edgeSym C i5 i4).trans e45) f5
  have e46 : E C i4 i6 = 0 := by
    apply noE top p1.cj p2.cj; intro a
    exact n36.symm (lone top p1.cj.1 p1.ci.1 p2.cj.1 p1.e.flip p1.dj a)
  have l46 := flat top p1.cj p2.cj n46 e46 f4
  have l64 := flat top p2.cj p1.cj n46.symm ((edgeSym C i6 i4).trans e46) f6
  have income := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (cash (92) (H.first m0 1 (by decide) (by decide)))
      (cash (44) (H.first m1 1 (by decide) (by decide))))
      (cash (39) (H.first m3 2 (by decide) (by decide))))
      (cash (39) (H.first m4 2 (by decide) (by decide))))
      (cash (39) (H.first m5 2 (by decide) (by decide))))
      (cash (39) (H.first m6 2 (by decide) (by decide))))
      (cash (-16) (H.second m0 m2 n02 l02 l20 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-1) (H.second m0 m3 n03 l03 l30 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-1) (H.second m0 m4 n04 l04 l40 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-1) (H.second m0 m5 n05 l05 l50 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-1) (H.second m0 m6 n06 l06 l60 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-16) (H.second m1 m2 n12 l12 l21 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-23) (H.second m3 m4 n34 l34 l43 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-10) (H.second m3 m5 n35 l35 l53 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-10) (H.second m3 m6 n36 l36 l63 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-10) (H.second m4 m5 n45 l45 l54 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-10) (H.second m4 m6 n46 l46 l64 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-23) (H.second m5 m6 n56 l56 l65 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (46) (H.origin m1 p0.dj)))
      (cash (44) (H.first m2 1 (by decide) (by decide))))
      (cash (-16) (H.second m0 m1 n01 l01 l10 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-16) (H.second m1 m2 n12 l12 l21 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (46) (H.origin m2 p0.dk)))
      (cash (60) (H.first m3 1 (by decide) (by decide))))
      (cash (-2) (H.second m1 m2 n12 l12 l21 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-32) (H.second m3 m4 n34 l34 l43 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (60) (H.first m4 1 (by decide) (by decide))))
      (cash (-32) (H.second m3 m4 n34 l34 l43 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (60) (H.first m5 1 (by decide) (by decide))))
      (cash (-32) (H.second m5 m6 n56 l56 l65 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (60) (H.first m6 1 (by decide) (by decide))))
      (cash (-32) (H.second m5 m6 n56 l56 l65 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (71) (H.first m0 2 (by decide) (by decide))))
      (cash (-32) (H.second m0 m1 n01 l01 l10 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-32) (H.second m0 m2 n02 l02 l20 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-8) (H.second m0 m3 n03 l03 l30 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-8) (H.second m0 m4 n04 l04 l40 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-8) (H.second m0 m5 n05 l05 l50 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-8) (H.second m0 m6 n06 l06 l60 2 2 (by decide) (by decide) (by decide) (by decide))))
      (H.reward dg 10 (by decide)))
  refine H.finish (fun y => (useAt C i0 1 y)+((useAt C i1 1 y)+((useAt C i2 1 y)+((useAt C i3 1 y)+((useAt C i4 1 y)+((useAt C i5 1 y)+((useAt C i6 1 y)))))))) 32 6993 (fun x => Q3 (readAt i0 f0 x) (readAt i1 f1 x) (readAt i2 f2 x) (readAt i3 f3 x) (readAt i4 f4 x) (readAt i5 f5 x) (readAt i6 f6 x) (amount x o)) income (by decide) ?_
  intro x hx
  have t : labels3 (readAt i0 f0 x) (readAt i1 f1 x) (readAt i2 f2 x) (readAt i3 f3 x) (readAt i4 f4 x) (readAt i5 f5 x) (readAt i6 f6 x) = tx C x := by
    rw [← R.txEq]; unfold labels3; rw [m0.labEq, m1.labEq, m2.labEq, m3.labEq, m4.labEq, m5.labEq, m6.labEq]
    simp only [lsum]; ring
  have a0 := H.line hx m0 (by rw [p0.di]; decide) (rowAt top p0.ci (twoS top p0) (addEq (stepH p0.e l10 (by decide) x) (stepH p0.u l20 (by decide) x)) (addEq (stepY m1 l01 (by decide) x) (stepY m2 l02 (by decide) x))) 1 (by decide) t
  have a1 := H.line hx m1 (by rw [p0.dj]; decide) (rowAt top p0.cj (oneS top p0.cj p0.ci p0.dj p0.e.flip) (stepH p0.e.flip l01 (by decide) x) (stepY m0 l10 (by decide) x)) 1 (by decide) t
  have a2 := H.line hx m2 (by rw [p0.dk]; decide) (rowAt top p0.ck (oneS top p0.ck p0.ci p0.dk p0.u.flip) (stepH p0.u.flip l02 (by decide) x) (stepY m0 l20 (by decide) x)) 1 (by decide) t
  have a3 := H.line hx m3 (by rw [p1.di]; decide) (rowAt top p1.ci (oneS top p1.ci p1.cj p1.di p1.e) (stepH p1.e l43 (by decide) x) (stepY m4 l34 (by decide) x)) 1 (by decide) t
  have a4 := H.line hx m4 (by rw [p1.dj]; decide) (rowAt top p1.cj (oneS top p1.cj p1.ci p1.dj p1.e.flip) (stepH p1.e.flip l34 (by decide) x) (stepY m3 l43 (by decide) x)) 1 (by decide) t
  have a5 := H.line hx m5 (by rw [p2.di]; decide) (rowAt top p2.ci (oneS top p2.ci p2.cj p2.di p2.e) (stepH p2.e l65 (by decide) x) (stepY m6 l56 (by decide) x)) 1 (by decide) t
  have a6 := H.line hx m6 (by rw [p2.dj]; decide) (rowAt top p2.cj (oneS top p2.cj p2.ci p2.dj p2.e.flip) (stepH p2.e.flip l56 (by decide) x) (stepY m5 l65 (by decide) x)) 1 (by decide) t
  have p := (attach a0 (attach a1 (attach a2 (attach a3 (attach a4 (attach a5 (lastOne a6)))))))
  have z := get3 (readAt i0 f0 x) (readAt i1 f1 x) (readAt i2 f2 x) (readAt i3 f3 x) (readAt i4 f4 x) (readAt i5 f5 x) (readAt i6 f6 x) (amount x o) (m0.bound _) (m1.bound _) (m2.bound _) (m3.bound _) (m4.bound _) (m5.bound _) (m6.bound _) (centerLoss H.hc H.ho H.full hx).2.1
  exact H.localCost hx R p (by decide) z
end
end EdgeProfiles
#print axioms EdgeProfiles.close3

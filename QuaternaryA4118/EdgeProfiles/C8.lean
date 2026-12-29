import QuaternaryA4118.EdgeProfiles.T8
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

theorem close8 (H : Base C o 3) {i0 i1 i2 i3 i4 i5 i6 : Nat}
    (R : Roster C [i0,i1,i2,i3,i4,i5,i6])
    (p0 : Fork C i0 i3 i4)
    (p1 : Pair C i1 i5)
    (p2 : Pair C i2 i6)
    {f0 : Dye} (h0 : Hub C i0 i3 i4 2 f0)
    (dg : 13 ≤ deg C o)
    : False := by
  have top := H.toTop
  obtain ⟨m0,l03,l04⟩ := h0
  obtain ⟨f1,m1,l15⟩ := solo top p1.ci p1.cj p1.e
  obtain ⟨f2,m2,l26⟩ := solo top p2.ci p2.cj p2.e
  obtain ⟨f3,m3,l30⟩ := solo top p0.cj p0.ci p0.e.flip
  obtain ⟨f4,m4,l40⟩ := solo top p0.ck p0.ci p0.u.flip
  obtain ⟨f5,m5,l51⟩ := solo top p1.cj p1.ci p1.e.flip
  obtain ⟨f6,m6,l62⟩ := solo top p2.cj p2.ci p2.e.flip
  have n01 := R.dist.ne p0.ci.1 (.head _)
  have n02 := R.dist.ne p0.ci.1 (.tail _ (.head _))
  have n03 := R.dist.ne p0.ci.1 (.tail _ (.tail _ (.head _)))
  have n04 := R.dist.ne p0.ci.1 (.tail _ (.tail _ (.tail _ (.head _))))
  have n05 := R.dist.ne p0.ci.1 (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have n06 := R.dist.ne p0.ci.1 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have n12 := R.dist.tail.ne p1.ci.1 (.head _)
  have n13 := R.dist.tail.ne p1.ci.1 (.tail _ (.head _))
  have n14 := R.dist.tail.ne p1.ci.1 (.tail _ (.tail _ (.head _)))
  have n15 := R.dist.tail.ne p1.ci.1 (.tail _ (.tail _ (.tail _ (.head _))))
  have n16 := R.dist.tail.ne p1.ci.1 (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have n23 := R.dist.tail.tail.ne p2.ci.1 (.head _)
  have n24 := R.dist.tail.tail.ne p2.ci.1 (.tail _ (.head _))
  have n25 := R.dist.tail.tail.ne p2.ci.1 (.tail _ (.tail _ (.head _)))
  have n26 := R.dist.tail.tail.ne p2.ci.1 (.tail _ (.tail _ (.tail _ (.head _))))
  have n34 := R.dist.tail.tail.tail.ne p0.cj.1 (.head _)
  have n35 := R.dist.tail.tail.tail.ne p0.cj.1 (.tail _ (.head _))
  have n36 := R.dist.tail.tail.tail.ne p0.cj.1 (.tail _ (.tail _ (.head _)))
  have n45 := R.dist.tail.tail.tail.tail.ne p0.ck.1 (.head _)
  have n46 := R.dist.tail.tail.tail.tail.ne p0.ck.1 (.tail _ (.head _))
  have n56 := R.dist.tail.tail.tail.tail.tail.ne p1.cj.1 (.head _)
  have e01 : E C i0 i1 = 0 := by
    apply noE top p0.ci p1.ci; intro a
    exact (both top p0.ci.1 p0.cj.1 p0.ck.1 p0.e p0.u p0.ne p0.di p1.ci.1 a).elim n13 n14
  have l01 := flat top p0.ci p1.ci n01 e01 f0
  have l10 := flat top p1.ci p0.ci n01.symm ((edgeSym C i1 i0).trans e01) f1
  have e02 : E C i0 i2 = 0 := by
    apply noE top p0.ci p2.ci; intro a
    exact (both top p0.ci.1 p0.cj.1 p0.ck.1 p0.e p0.u p0.ne p0.di p2.ci.1 a).elim n23 n24
  have l02 := flat top p0.ci p2.ci n02 e02 f0
  have l20 := flat top p2.ci p0.ci n02.symm ((edgeSym C i2 i0).trans e02) f2
  have e05 : E C i0 i5 = 0 := by
    apply noE top p0.ci p1.cj; intro a
    exact (both top p0.ci.1 p0.cj.1 p0.ck.1 p0.e p0.u p0.ne p0.di p1.cj.1 a).elim n35.symm n45.symm
  have l05 := flat top p0.ci p1.cj n05 e05 f0
  have l50 := flat top p1.cj p0.ci n05.symm ((edgeSym C i5 i0).trans e05) f5
  have e06 : E C i0 i6 = 0 := by
    apply noE top p0.ci p2.cj; intro a
    exact (both top p0.ci.1 p0.cj.1 p0.ck.1 p0.e p0.u p0.ne p0.di p2.cj.1 a).elim n36.symm n46.symm
  have l06 := flat top p0.ci p2.cj n06 e06 f0
  have l60 := flat top p2.cj p0.ci n06.symm ((edgeSym C i6 i0).trans e06) f6
  have e12 : E C i1 i2 = 0 := by
    apply noE top p1.ci p2.ci; intro a
    exact n25 (lone top p1.ci.1 p1.cj.1 p2.ci.1 p1.e p1.di a)
  have l12 := flat top p1.ci p2.ci n12 e12 f1
  have l21 := flat top p2.ci p1.ci n12.symm ((edgeSym C i2 i1).trans e12) f2
  have e13 : E C i1 i3 = 0 := by
    apply noE top p1.ci p0.cj; intro a
    exact n35 (lone top p1.ci.1 p1.cj.1 p0.cj.1 p1.e p1.di a)
  have l13 := flat top p1.ci p0.cj n13 e13 f1
  have l31 := flat top p0.cj p1.ci n13.symm ((edgeSym C i3 i1).trans e13) f3
  have e14 : E C i1 i4 = 0 := by
    apply noE top p1.ci p0.ck; intro a
    exact n45 (lone top p1.ci.1 p1.cj.1 p0.ck.1 p1.e p1.di a)
  have l14 := flat top p1.ci p0.ck n14 e14 f1
  have l41 := flat top p0.ck p1.ci n14.symm ((edgeSym C i4 i1).trans e14) f4
  have e16 : E C i1 i6 = 0 := by
    apply noE top p1.ci p2.cj; intro a
    exact n56.symm (lone top p1.ci.1 p1.cj.1 p2.cj.1 p1.e p1.di a)
  have l16 := flat top p1.ci p2.cj n16 e16 f1
  have l61 := flat top p2.cj p1.ci n16.symm ((edgeSym C i6 i1).trans e16) f6
  have e23 : E C i2 i3 = 0 := by
    apply noE top p2.ci p0.cj; intro a
    exact n36 (lone top p2.ci.1 p2.cj.1 p0.cj.1 p2.e p2.di a)
  have l23 := flat top p2.ci p0.cj n23 e23 f2
  have l32 := flat top p0.cj p2.ci n23.symm ((edgeSym C i3 i2).trans e23) f3
  have e24 : E C i2 i4 = 0 := by
    apply noE top p2.ci p0.ck; intro a
    exact n46 (lone top p2.ci.1 p2.cj.1 p0.ck.1 p2.e p2.di a)
  have l24 := flat top p2.ci p0.ck n24 e24 f2
  have l42 := flat top p0.ck p2.ci n24.symm ((edgeSym C i4 i2).trans e24) f4
  have e25 : E C i2 i5 = 0 := by
    apply noE top p2.ci p1.cj; intro a
    exact n56 (lone top p2.ci.1 p2.cj.1 p1.cj.1 p2.e p2.di a)
  have l25 := flat top p2.ci p1.cj n25 e25 f2
  have l52 := flat top p1.cj p2.ci n25.symm ((edgeSym C i5 i2).trans e25) f5
  have e34 : E C i3 i4 = 0 := by
    apply noE top p0.cj p0.ck; intro a
    exact n04.symm (lone top p0.cj.1 p0.ci.1 p0.ck.1 p0.e.flip p0.dj a)
  have l34 := flat top p0.cj p0.ck n34 e34 f3
  have l43 := flat top p0.ck p0.cj n34.symm ((edgeSym C i4 i3).trans e34) f4
  have e35 : E C i3 i5 = 0 := by
    apply noE top p0.cj p1.cj; intro a
    exact n05.symm (lone top p0.cj.1 p0.ci.1 p1.cj.1 p0.e.flip p0.dj a)
  have l35 := flat top p0.cj p1.cj n35 e35 f3
  have l53 := flat top p1.cj p0.cj n35.symm ((edgeSym C i5 i3).trans e35) f5
  have e36 : E C i3 i6 = 0 := by
    apply noE top p0.cj p2.cj; intro a
    exact n06.symm (lone top p0.cj.1 p0.ci.1 p2.cj.1 p0.e.flip p0.dj a)
  have l36 := flat top p0.cj p2.cj n36 e36 f3
  have l63 := flat top p2.cj p0.cj n36.symm ((edgeSym C i6 i3).trans e36) f6
  have e45 : E C i4 i5 = 0 := by
    apply noE top p0.ck p1.cj; intro a
    exact n05.symm (lone top p0.ck.1 p0.ci.1 p1.cj.1 p0.u.flip p0.dk a)
  have l45 := flat top p0.ck p1.cj n45 e45 f4
  have l54 := flat top p1.cj p0.ck n45.symm ((edgeSym C i5 i4).trans e45) f5
  have e46 : E C i4 i6 = 0 := by
    apply noE top p0.ck p2.cj; intro a
    exact n06.symm (lone top p0.ck.1 p0.ci.1 p2.cj.1 p0.u.flip p0.dk a)
  have l46 := flat top p0.ck p2.cj n46 e46 f4
  have l64 := flat top p2.cj p0.ck n46.symm ((edgeSym C i6 i4).trans e46) f6
  have e56 : E C i5 i6 = 0 := by
    apply noE top p1.cj p2.cj; intro a
    exact n16.symm (lone top p1.cj.1 p1.ci.1 p2.cj.1 p1.e.flip p1.dj a)
  have l56 := flat top p1.cj p2.cj n56 e56 f5
  have l65 := flat top p2.cj p1.cj n56.symm ((edgeSym C i6 i5).trans e56) f6
  have income := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (cash (203) (H.first m0 1 (by decide) (by decide)))
      (cash (131) (H.first m1 1 (by decide) (by decide))))
      (cash (131) (H.first m2 1 (by decide) (by decide))))
      (cash (40) (H.first m3 2 (by decide) (by decide))))
      (cash (40) (H.first m4 2 (by decide) (by decide))))
      (cash (57) (H.first m5 2 (by decide) (by decide))))
      (cash (57) (H.first m6 2 (by decide) (by decide))))
      (cash (-20) (H.second m0 m3 n03 l03 l30 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-20) (H.second m0 m4 n04 l04 l40 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-13) (H.second m0 m5 n05 l05 l50 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-13) (H.second m0 m6 n06 l06 l60 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (88) (H.second m1 m2 n12 l12 l21 1 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-15) (H.second m1 m3 n13 l13 l31 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-15) (H.second m1 m4 n14 l14 l41 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-16) (H.second m1 m5 n15 l15 l51 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-14) (H.second m1 m6 n16 l16 l61 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-15) (H.second m2 m3 n23 l23 l32 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-15) (H.second m2 m4 n24 l24 l42 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-14) (H.second m2 m5 n25 l25 l52 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-16) (H.second m2 m6 n26 l26 l62 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-19) (H.second m3 m4 n34 l34 l43 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-7) (H.second m3 m5 n35 l35 l53 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-7) (H.second m3 m6 n36 l36 l63 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-7) (H.second m4 m5 n45 l45 l54 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-7) (H.second m4 m6 n46 l46 l64 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-26) (H.second m5 m6 n56 l56 l65 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (144) (H.first m2 2 (by decide) (by decide))))
      (cash (41) (H.first m6 1 (by decide) (by decide))))
      (cash (-28) (H.second m0 m2 n02 l02 l20 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (40) (H.second m0 m6 n06 l06 l60 1 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-27) (H.second m1 m2 n12 l12 l21 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (46) (H.second m1 m6 n16 l16 l61 1 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-12) (H.second m2 m3 n23 l23 l32 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-12) (H.second m2 m4 n24 l24 l42 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-36) (H.second m2 m5 n25 l25 l52 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-82) (H.second m2 m6 n26 l26 l62 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-15) (H.second m3 m6 n36 l36 l63 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-15) (H.second m4 m6 n46 l46 l64 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-11) (H.second m5 m6 n56 l56 l65 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-36) (H.second m2 m6 n26 l26 l62 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-4) (H.origin m0 p0.di)))
      (cash (144) (H.first m1 2 (by decide) (by decide))))
      (cash (41) (H.first m5 1 (by decide) (by decide))))
      (cash (-28) (H.second m0 m1 n01 l01 l10 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (40) (H.second m0 m5 n05 l05 l50 1 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-27) (H.second m1 m2 n12 l12 l21 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-12) (H.second m1 m3 n13 l13 l31 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-12) (H.second m1 m4 n14 l14 l41 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-82) (H.second m1 m5 n15 l15 l51 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-36) (H.second m1 m6 n16 l16 l61 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (46) (H.second m2 m5 n25 l25 l52 1 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-15) (H.second m3 m5 n35 l35 l53 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-15) (H.second m4 m5 n45 l45 l54 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-11) (H.second m5 m6 n56 l56 l65 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-36) (H.second m1 m5 n15 l15 l51 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (43) (H.first m3 1 (by decide) (by decide))))
      (cash (96) (H.second m0 m3 n03 l03 l30 1 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-65) (H.second m1 m2 n12 l12 l21 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-20) (H.second m1 m3 n13 l13 l31 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-20) (H.second m2 m3 n23 l23 l32 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-15) (H.second m3 m4 n34 l34 l43 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-13) (H.second m3 m5 n35 l35 l53 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-13) (H.second m3 m6 n36 l36 l63 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (74) (H.origin m3 p0.dj)))
      (cash (43) (H.first m4 1 (by decide) (by decide))))
      (cash (96) (H.second m0 m4 n04 l04 l40 1 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-20) (H.second m1 m4 n14 l14 l41 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-20) (H.second m2 m4 n24 l24 l42 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-15) (H.second m3 m4 n34 l34 l43 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-13) (H.second m4 m5 n45 l45 l54 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-13) (H.second m4 m6 n46 l46 l64 1 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (74) (H.origin m4 p0.dk)))
      (cash (-18) (H.second m1 m6 n16 l16 l61 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-18) (H.second m2 m5 n25 l25 l52 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-14) (H.origin m5 p1.dj)))
      (cash (-14) (H.origin m6 p2.dj)))
      (cash (200) (H.first m0 2 (by decide) (by decide))))
      (cash (-20) (H.second m0 m1 n01 l01 l10 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-20) (H.second m0 m2 n02 l02 l20 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-12) (H.second m0 m3 n03 l03 l30 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-12) (H.second m0 m4 n04 l04 l40 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-32) (H.second m0 m5 n05 l05 l50 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-32) (H.second m0 m6 n06 l06 l60 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-40) (H.second m0 m2 n02 l02 l20 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (-81) (H.second m0 m3 n03 l03 l30 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (44) (H.second m1 m3 n13 l13 l31 1 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-81) (H.second m0 m4 n04 l04 l40 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (44) (H.second m1 m4 n14 l14 l41 1 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-17) (H.second m0 m5 n05 l05 l50 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (108) (H.second m1 m5 n15 l15 l51 1 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-17) (H.second m0 m6 n06 l06 l60 2 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (-40) (H.second m0 m1 n01 l01 l10 2 2 (by decide) (by decide) (by decide) (by decide))))
      (cash (44) (H.second m2 m3 n23 l23 l32 1 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (44) (H.second m2 m4 n24 l24 l42 1 1 (by decide) (by decide) (by decide) (by decide))))
      (cash (108) (H.second m2 m6 n26 l26 l62 1 1 (by decide) (by decide) (by decide) (by decide))))
      (H.reward dg 31 (by decide)))
  refine H.finish (fun y => (useAt C i0 0 y)+((useAt C i1 0 y)+((useAt C i2 0 y)+((useAt C i3 1 y)+((useAt C i4 1 y)+((useAt C i5 1 y)+((useAt C i6 1 y)))))))) 64 13998 (fun x => Q8 (readAt i0 f0 x) (readAt i1 f1 x) (readAt i2 f2 x) (readAt i3 f3 x) (readAt i4 f4 x) (readAt i5 f5 x) (readAt i6 f6 x) (amount x o)) income (by decide) ?_
  intro x hx
  have t : labels8 (readAt i0 f0 x) (readAt i1 f1 x) (readAt i2 f2 x) (readAt i3 f3 x) (readAt i4 f4 x) (readAt i5 f5 x) (readAt i6 f6 x) = tx C x := by
    rw [← R.txEq]; unfold labels8; rw [m0.labEq, m1.labEq, m2.labEq, m3.labEq, m4.labEq, m5.labEq, m6.labEq]
    simp only [lsum]; ring
  have a0 := H.line hx m0 (by rw [p0.di]; decide) (rowAt top p0.ci (twoS top p0) (addEq (stepH p0.e l30 (by decide) x) (stepH p0.u l40 (by decide) x)) (addEq (stepY m3 l03 (by decide) x) (stepY m4 l04 (by decide) x))) 0 (by decide) t
  have a1 := H.line hx m1 (by rw [p1.di]; decide) (rowAt top p1.ci (oneS top p1.ci p1.cj p1.di p1.e) (stepH p1.e l51 (by decide) x) (stepY m5 l15 (by decide) x)) 0 (by decide) t
  have a2 := H.line hx m2 (by rw [p2.di]; decide) (rowAt top p2.ci (oneS top p2.ci p2.cj p2.di p2.e) (stepH p2.e l62 (by decide) x) (stepY m6 l26 (by decide) x)) 0 (by decide) t
  have a3 := H.line hx m3 (by rw [p0.dj]; decide) (rowAt top p0.cj (oneS top p0.cj p0.ci p0.dj p0.e.flip) (stepH p0.e.flip l03 (by decide) x) (stepY m0 l30 (by decide) x)) 1 (by decide) t
  have a4 := H.line hx m4 (by rw [p0.dk]; decide) (rowAt top p0.ck (oneS top p0.ck p0.ci p0.dk p0.u.flip) (stepH p0.u.flip l04 (by decide) x) (stepY m0 l40 (by decide) x)) 1 (by decide) t
  have a5 := H.line hx m5 (by rw [p1.dj]; decide) (rowAt top p1.cj (oneS top p1.cj p1.ci p1.dj p1.e.flip) (stepH p1.e.flip l15 (by decide) x) (stepY m1 l51 (by decide) x)) 1 (by decide) t
  have a6 := H.line hx m6 (by rw [p2.dj]; decide) (rowAt top p2.cj (oneS top p2.cj p2.ci p2.dj p2.e.flip) (stepH p2.e.flip l26 (by decide) x) (stepY m2 l62 (by decide) x)) 1 (by decide) t
  have p := (attach a0 (attach a1 (attach a2 (attach a3 (attach a4 (attach a5 (lastOne a6)))))))
  have z := get8 (readAt i0 f0 x) (readAt i1 f1 x) (readAt i2 f2 x) (readAt i3 f3 x) (readAt i4 f4 x) (readAt i5 f5 x) (readAt i6 f6 x) (amount x o) (m0.bound _) (m1.bound _) (m2.bound _) (m3.bound _) (m4.bound _) (m5.bound _) (m6.bound _) (centerLoss H.hc H.ho H.full hx).2.1
  exact H.localCost hx R p (by decide) z
end
end EdgeProfiles
#print axioms EdgeProfiles.close8

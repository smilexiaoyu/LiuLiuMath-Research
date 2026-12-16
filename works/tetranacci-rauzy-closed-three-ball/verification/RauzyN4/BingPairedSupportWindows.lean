import RauzyN4.BingCompactRimPatch

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingPairedSupportWindows

open BingRadialSuccessor (E)
open BingCompactRimPatch (D slack CompactPatch Model)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000

/-- Two incomparable support disks, together with their common inner disk and
the full intersection on which the two restrictions overlap. -/
structure PairWindow (W P K A B₀ B₁ : Set E) : Prop where
  core : CompactPatch W P K A
  left : CompactPatch W P A B₀
  right : CompactPatch W P A B₁
  left_not_right : ¬ B₀ ⊆ B₁
  right_not_left : ¬ B₁ ⊆ B₀
  overlap : CompactPatch W P A (B₀ ∩ B₁)

private theorem continuous_slack : Continuous slack :=
  continuous_fst.min (continuous_snd.min ((continuous_const.sub continuous_fst).sub continuous_snd))

private theorem strict_inside {z : BingCompactRimPatch.Plane} (hz : 0 < slack z) : z ∈ interior D := by
  have sub : {w : BingCompactRimPatch.Plane | 0 < slack w} ⊆ D := by
    intro w hw
    change 0 < min w.1 (min w.2 (1-w.1-w.2)) at hw
    obtain ⟨h₁,h₂,h₃⟩ := lt_min_iff.mp hw |>.imp_right lt_min_iff.mp
    exact ⟨h₁.le,h₂.le,by linarith⟩
  exact interior_maximal sub (isOpen_lt continuous_const continuous_slack) hz

/-- The compact pair in strict triangle coordinates lies in the interior of a full
two-dimensional polytope cut out inside the prescribed coordinate ball. -/
private theorem planar_patch {K : Set BingCompactRimPatch.Plane} (hc : IsCompact K) (hne : K.Nonempty)
    (strict : ∀ z ∈ K, 0 < slack z) {c : BingCompactRimPatch.Plane} {r : ℝ} (bound : K ⊆ ball c r) :
    ∃ B : Set BingCompactRimPatch.Plane, IsHPolytope B ∧ IsPLBall 2 B ∧ K ⊆ interior B ∧
      (∀ z ∈ B, 0 < slack z) ∧ B ⊆ closedBall c r := by
  obtain ⟨v,hv,hmin⟩ := hc.exists_isMinOn hne continuous_slack.continuousOn
  let a := slack v / 2
  have ha : 0 < a := half_pos (strict v hv)
  let A : Set BingCompactRimPatch.Plane := {z | a ≤ z.1 ∧ a ≤ z.2 ∧ z.1 + z.2 ≤ 1-a}
  have hA : IsHPolytope A := by
    have box := (isHPolytope_Icc (a := a) (b := 1)).prod (isHPolytope_Icc (a := a) (b := 1))
    have cut := box.inter_affine_le (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).toAffineMap (1-a)
    convert cut using 1
    ext z
    change (a ≤ z.1 ∧ a ≤ z.2 ∧ z.1 + z.2 ≤ 1-a) ↔
      ((a ≤ z.1 ∧ z.1 ≤ 1) ∧ a ≤ z.2 ∧ z.2 ≤ 1) ∧ z.1 + z.2 ≤ 1-a
    constructor
    · rintro ⟨h,k,l⟩
      exact ⟨⟨⟨h,by linarith⟩,k,by linarith⟩,l⟩
    · rintro ⟨⟨⟨h,_⟩,k,_⟩,l⟩
      exact ⟨h,k,l⟩
  have hCB : IsHPolytope (closedBall c r) := by
    rw [← closedBall_prod_same c.1 c.2 r,Real.closedBall_eq_Icc,Real.closedBall_eq_Icc]
    exact isHPolytope_Icc.prod isHPolytope_Icc
  let B := A ∩ closedBall c r
  have hB : IsHPolytope B := hA.inter hCB
  have inner : K ⊆ interior B := by
    have sub : {z : BingCompactRimPatch.Plane | a < slack z} ∩ ball c r ⊆ B := by
      intro z hz
      have lt : a < min z.1 (min z.2 (1-z.1-z.2)) := hz.1
      obtain ⟨u,v,w⟩ := lt_min_iff.mp lt |>.imp_right lt_min_iff.mp
      exact ⟨⟨u.le,v.le,by linarith⟩,ball_subset_closedBall hz.2⟩
    intro z hz
    apply interior_maximal sub ((isOpen_lt continuous_const continuous_slack).inter isOpen_ball)
    exact ⟨(half_lt_self (strict v hv)).trans_le ((isMinOn_iff.mp hmin) z hz),bound hz⟩
  have ballB : IsPLBall 2 B := by
    simpa [Module.finrank_prod] using hB.isPLBall (hne.mono inner)
  refine ⟨B,hB,ballB,inner,?_,inter_subset_right⟩
  intro z hz
  obtain ⟨u,v,w⟩ := hz.1
  exact lt_min (ha.trans_le u) (lt_min (ha.trans_le v) (by linarith))

/-- A polygon strictly inside the coordinate triangle transports together
with its interior and polygonal boundary. -/
private theorem transport {W P X : Set E} (m : Model W P) (xs : X ⊆ W)
    (xn : X.Nonempty) {B : Set BingCompactRimPatch.Plane} (hp : IsHPolytope B) (bD : B ⊆ interior D)
    (inner : m.g '' X ⊆ interior B) : CompactPatch W P X (m.F '' B) := by
  have bD' := bD.trans interior_subset
  have hmap := m.hF.restrict hp.isPolyhedron bD'
  have hball : IsPLBall 2 B := by
    simpa [Module.finrank_prod] using hp.isPLBall ((xn.image m.g).mono inner)
  obtain ⟨q,hq⟩ := hball
  have chart := hq.trans hmap
  have bnd : (m.F ∘ q) '' stdSimplexBoundary 2 = m.F '' frontier B := by
    rw [image_comp,hq.image_stdSimplexBoundary_eq_frontier_real_prod]
  have df : frontier D ⊆ D := isHPolytope_coordinate_triangle.isCompact.isClosed.frontier_subset
  have bf : frontier B ⊆ B := hp.isCompact.isClosed.frontier_subset
  have actual : IsPLBall 2 (m.F '' B) := ⟨m.F ∘ q,chart⟩
  refine ⟨actual,actual.isPolyhedron.isCompact,(image_mono bD').trans m.hF.image_eq.subset,?_,
    ⟨m.F ∘ q,chart,?_⟩⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ ho
    obtain ⟨v,hv,he⟩ := m.perimeter.symm.subset ho
    have eq := m.hF.bijOn.injOn (df hv) (bD' hu) he
    exact hv.2 (eq.symm ▸ bD hu)
  · rw [bnd]
    intro x hx
    have hxi := inner (mem_image_of_mem m.g hx)
    have inv := m.left_inv (xs hx)
    refine ⟨⟨m.g x,interior_subset hxi,inv⟩,?_⟩
    rintro ⟨v,hv,he⟩
    have eq := m.hF.bijOn.injOn (bD' (bf hv)) (m.hg.bijOn.mapsTo (xs hx)) (he.trans inv.symm)
    exact hv.2 (eq.symm ▸ hxi)

/-- Clip opposite caps of a convex polygon beyond the extrema of its compact
core. Their full intersection still contains the core in its planar interior. -/
private theorem clip_caps {A Z : Set BingCompactRimPatch.Plane} (hc : IsCompact A) (hne : A.Nonempty)
    (hz : IsHPolytope Z) (inside : A ⊆ interior Z) :
    ∃ L R : Set BingCompactRimPatch.Plane, IsHPolytope L ∧ IsHPolytope R ∧
      L ⊆ Z ∧ R ⊆ Z ∧ A ⊆ interior L ∧ A ⊆ interior R ∧ ¬ L ⊆ R ∧ ¬ R ⊆ L := by
  obtain ⟨u,hu,hmin⟩ := hc.exists_isMinOn hne (continuous_fst (X := ℝ) (Y := ℝ)).continuousOn
  obtain ⟨v,hv,hmax⟩ := hc.exists_isMaxOn hne (continuous_fst (X := ℝ) (Y := ℝ)).continuousOn
  obtain ⟨s,hs,bs⟩ := Metric.isOpen_iff.mp isOpen_interior u (inside hu)
  obtain ⟨t,ht,bt⟩ := Metric.isOpen_iff.mp isOpen_interior v (inside hv)
  let a := u.1 - s/4
  let b := v.1 + t/4
  let L : Set BingCompactRimPatch.Plane := Z ∩ {z | z.1 ≤ b}
  let R : Set BingCompactRimPatch.Plane := Z ∩ {z | a ≤ z.1}
  let fstA : BingCompactRimPatch.Plane →ᵃ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ℝ).toAffineMap
  have hL : IsHPolytope L := hz.inter_affine_le fstA b
  have hR : IsHPolytope R := by
    change IsHPolytope (Z ∩ {z | a ≤ fstA z})
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_le_neg_iff] using
      hz.inter_affine_le (-fstA) (-a)
  have leftInner : A ⊆ interior L := by
    have sub : interior Z ∩ {z : BingCompactRimPatch.Plane | z.1 < b} ⊆ L :=
      fun z h => ⟨interior_subset h.1, (show z.1 < b from h.2).le⟩
    intro z h
    apply interior_maximal sub (isOpen_interior.inter (isOpen_lt continuous_fst continuous_const))
    exact ⟨inside h, ((isMaxOn_iff.mp hmax) z h).trans_lt (by dsimp [b]; linarith)⟩
  have rightInner : A ⊆ interior R := by
    have sub : interior Z ∩ {z : BingCompactRimPatch.Plane | a < z.1} ⊆ R :=
      fun z h => ⟨interior_subset h.1, (show a < z.1 from h.2).le⟩
    intro z h
    apply interior_maximal sub (isOpen_interior.inter (isOpen_lt continuous_const continuous_fst))
    exact ⟨inside h, lt_of_lt_of_le (by dsimp [a]; linarith : a < u.1) ((isMinOn_iff.mp hmin) z h)⟩
  have uv : u.1 ≤ v.1 := (isMinOn_iff.mp hmin) v hv
  have leftPt : (u.1 - s/2,u.2) ∈ Z := by
    apply interior_subset (bs ?_)
    change dist (u.1 - s/2,u.2) (u.1,u.2) < s
    rw [dist_prod_same_right, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have rightPt : (v.1 + t/2,v.2) ∈ Z := by
    apply interior_subset (bt ?_)
    change dist (v.1 + t/2,v.2) (v.1,v.2) < t
    rw [dist_prod_same_right, Real.dist_eq, abs_lt]
    constructor <;> linarith
  refine ⟨L,R,hL,hR,inter_subset_left,inter_subset_left,leftInner,rightInner,?_,?_⟩
  · intro sub
    have hl : (u.1-s/2,u.2) ∈ L := ⟨leftPt,by change u.1 - s/2 ≤ v.1 + t/4; linarith⟩
    have hh : u.1 - s/4 ≤ u.1 - s/2 := (sub hl).2
    linarith
  · intro sub
    have hr : (v.1+t/2,v.2) ∈ R := ⟨rightPt,by change u.1 - s/4 ≤ v.1 + t/2; linarith⟩
    have hh : v.1 + t/2 ≤ v.1 + t/4 := (sub hr).2
    linarith

private theorem paired_in_ball {W P K : Set E} (m : Model W P)
    (hc : IsCompact K) (hne : K.Nonempty) (within : K ⊆ W \ P) {c : BingCompactRimPatch.Plane} {r : ℝ}
    (hr : 0 < r) (bound : m.g '' K ⊆ ball c (r/2)) :
    ∃ A L R : Set E, PairWindow W P K A L R ∧
      L ⊆ m.F '' (closedBall c r ∩ D) ∧ R ⊆ m.F '' (closedBall c r ∩ D) := by
  have ks := within.trans sdiff_subset
  have kc := hc.image_of_continuousOn (m.hg.isPiecewiseAffineOn.continuousOn.mono ks)
  have strict : ∀ z ∈ m.g '' K, 0 < slack z := by
    rintro z ⟨x,hx,rfl⟩
    exact m.strict x (within hx)
  obtain ⟨A,hA,_,ki,aStrict,ab⟩ := planar_patch kc (hne.image m.g) strict bound
  have an := (hne.image m.g).mono (ki.trans interior_subset)
  have aInnerBall : A ⊆ ball c r :=
    ab.trans (closedBall_subset_ball (half_lt_self hr))
  obtain ⟨Z,hZ,_,az,zStrict,zb⟩ := planar_patch hA.isCompact an aStrict aInnerBall
  obtain ⟨L,R,hL,hR,lz,rz,al,ar,nlr,nrl⟩ := clip_caps hA.isCompact an hZ az
  have zd : Z ⊆ interior D := fun _ hz => strict_inside (zStrict _ hz)
  have ad : A ⊆ interior D := fun _ ha => strict_inside (aStrict _ ha)
  have ld := lz.trans zd
  have rd := rz.trans zd
  have aW := (image_mono (ad.trans interior_subset) (f := m.F)).trans m.hF.image_eq.subset
  have ga : m.g '' (m.F '' A) ⊆ A := by
    rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
    rwa [m.right_inv ((ad.trans interior_subset) hu)]
  have ij := m.hF.bijOn.injOn
  have ld' := ld.trans interior_subset
  have rd' := rd.trans interior_subset
  have capImage := ij.image_inter ld' rd'
  have ai : A ⊆ interior (L ∩ R) := by
    rw [interior_inter]
    exact subset_inter al ar
  have hO := transport m aW (an.image m.F) (hL.inter hR) (inter_subset_left.trans ld) (ga.trans ai)
  rw [capImage] at hO
  have sz : Z ⊆ closedBall c r ∩ D := subset_inter zb (zd.trans interior_subset)
  exact ⟨m.F '' A, m.F '' L, m.F '' R,
    ⟨transport m ks hne hA ad ki,
      transport m aW (an.image m.F) hL ld (ga.trans al),
      transport m aW (an.image m.F) hR rd (ga.trans ar),
      fun hs => nlr ((ij.image_subset_image_iff ld' rd').mp hs),
      fun hs => nrl ((ij.image_subset_image_iff rd' ld').mp hs), hO⟩,
    image_mono (lz.trans sz), image_mono (rz.trans sz)⟩

/-- Every nonempty compact set off the fixed perimeter has two incomparable
polygonal support windows with a common disk core. -/
theorem pair_window {W P K : Set E} (m : Model W P) (hc : IsCompact K)
    (hne : K.Nonempty) (within : K ⊆ W \ P) :
    ∃ A L R : Set E, PairWindow W P K A L R := by
  have kc := hc.image_of_continuousOn
    (m.hg.isPiecewiseAffineOn.continuousOn.mono (within.trans sdiff_subset))
  obtain ⟨r,br⟩ := kc.isBounded.subset_ball (0 : BingCompactRimPatch.Plane)
  obtain ⟨x,hx⟩ := hne.image m.g
  have hr := (dist_nonneg (x := x) (y := (0 : BingCompactRimPatch.Plane))).trans_lt (mem_ball.mp (br hx))
  obtain ⟨A,L,R,p,_,_⟩ := paired_in_ball m hc hne within (show 0 < r+r by linarith)
    (c := (0 : BingCompactRimPatch.Plane)) (by simpa only [add_self_div_two] using br)
  exact ⟨A,L,R,p⟩

/-- A single face-dependent modulus works for every compact core. Both disks
simultaneously have small physical and pulled-back diameter. -/
theorem small_pair_window_radius {W P : Set E} (m : Model W P) (hcW : IsCompact W)
    (H : E ≃ₜ E) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ K : Set E, IsCompact K → K.Nonempty → K ⊆ W \ P → diam K < δ →
      ∃ A L R : Set E, PairWindow W P K A L R ∧
        diam L < ε ∧ diam (H.symm '' L) < ε ∧ diam R < ε ∧ diam (H.symm '' R) < ε := by
  have hcD : IsCompact D := isHPolytope_coordinate_triangle.isCompact
  have cF := m.hF.isPiecewiseAffineOn.continuousOn
  obtain ⟨u,hu,mu⟩ := Metric.uniformContinuousOn_iff.mp
    (hcD.uniformContinuousOn_of_continuous cF) (ε/2) (half_pos he)
  obtain ⟨v,hv,mv⟩ := Metric.uniformContinuousOn_iff.mp
    (hcD.uniformContinuousOn_of_continuous (H.symm.continuous.comp_continuousOn cF)) (ε/2) (half_pos he)
  let r := min u v / 3
  have hr : 0 < r := div_pos (lt_min hu hv) (by norm_num)
  obtain ⟨δ,hd,mg⟩ := Metric.uniformContinuousOn_iff.mp
    (hcW.uniformContinuousOn_of_continuous m.hg.isPiecewiseAffineOn.continuousOn) (r/2) (half_pos hr)
  refine ⟨δ,hd,?_⟩
  intro K hc hne inside size
  obtain ⟨x,hx⟩ := hne
  have bound : m.g '' K ⊆ ball (m.g x) (r/2) := by
    rintro _ ⟨y,hy,rfl⟩
    exact mg y (inside hy).1 x (inside hx).1 ((dist_le_diam_of_mem hc.isBounded hy hx).trans_lt size)
  obtain ⟨A,L,R,p,lb,rb⟩ := paired_in_ball m hc ⟨x,hx⟩ inside hr bound
  have pair {a b : BingCompactRimPatch.Plane} (ha : a ∈ closedBall (m.g x) r) (hb : b ∈ closedBall (m.g x) r) :
      dist a b < min u v := by
    have d := dist_triangle_right a b (m.g x)
    have ea := mem_closedBall.mp ha
    have eb := mem_closedBall.mp hb
    dsimp [r] at ea eb hr
    linarith
  have bounds (B : Set E) (sub : B ⊆ m.F '' (closedBall (m.g x) r ∩ D)) :
      diam B < ε ∧ diam (H.symm '' B) < ε := by
    have estimates (y : E) (hy : y ∈ B) (z : E) (hz : z ∈ B) :
        dist y z < ε/2 ∧ dist (H.symm y) (H.symm z) < ε/2 := by
      obtain ⟨a,⟨ha,haD⟩,rfl⟩ := sub hy
      obtain ⟨b,⟨hb,hbD⟩,rfl⟩ := sub hz
      exact ⟨mu a haD b hbD ((pair ha hb).trans_le (min_le_left _ _)),
        mv a haD b hbD ((pair ha hb).trans_le (min_le_right _ _))⟩
    refine ⟨(diam_le_of_forall_dist_le (half_pos he).le
      (fun y hy z hz => (estimates y hy z hz).1.le)).trans_lt (half_lt_self he),?_⟩
    apply lt_of_le_of_lt (diam_le_of_forall_dist_le (half_pos he).le _) (half_lt_self he)
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    exact (estimates a ha b hb).2.le
  exact ⟨A,L,R,p,(bounds L lb).1,(bounds L lb).2,(bounds R rb).1,(bounds R rb).2⟩

end RauzyN4.BingPairedSupportWindows

import RauzyN4.BingFiniteRelativePush
import RauzyN4.BingOriginalSmallSphereFilling
import Mathlib.Tactic

/-!
Independent research continuation beyond the adopted B14 57-module scope.
NOT NATIVE VERIFIED. This source does not change that scope or its gates.

The actual finite face/costar induction now constructs the entire three-
dimensional push. Vertices, paths, disks and three-balls are produced in
order from the original sphere embedding and original small-circle filling.
No pushed skeleton, compatible cell maps, sphere fillers, framing, collar,
or singular regular neighborhood is an extra input to the public theorem.

Four dimension-dependent error levels prevent error accumulation with the
number of simplices. Full attaching boundaries are fixed exactly, including
the complete two-sphere boundary of every genuine tetrahedral face. An
actual closed fixed subset is converted to a fixed subcomplex by the existing
source-subdivision construction, which works in arbitrary finite dimension.

The output is a continuous relative approximation into the chosen original
side. It is not asserted to be embedded, PL, degree one, or an ambient map.
-/

noncomputable section
open Set Topology Metric Classical
open DifferentialGeometry.Topology.SimplicialComplex
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap unitInterval

namespace RauzyN4.BingFiniteThreeRelativePush

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Y : Type*} [MetricSpace Y]

private abbrev Hull (s : Finset E) : Set E := convexHull ℝ (s : Set E)

private theorem space_mono {K L : Geometry.SimplicialComplex ℝ E}
    (hKL : K.faces ⊆ L.faces) : K.space ⊆ L.space := by
  classical
  intro x hx
  obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
  exact L.convexHull_subset_space (hKL hs) hxs

private def restrictedMap (g : E → Y) (A : Set E) (hg : ContinuousOn g A) : C(A, Y) :=
  ⟨A.domRestrict g, continuousOn_iff_continuous_domRestrict.mp hg⟩

/- Every point of the attaching boundary is in an actual proper face.
The strict inclusion is needed for the dimension-dependent error bound. -/
private theorem exists_proper_face_at
    (K : Geometry.SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)
    {x : E} (hxs : x ∈ Hull s) (hxL : x ∈ (geometricFaceCostar K s).space) :
    ∃ t : Finset E, t ∈ (geometricFaceCostar K s).faces ∧ t ⊂ s ∧ x ∈ Hull t := by
  classical
  obtain ⟨u, hu, hxu⟩ := (geometricFaceCostar K s).mem_space_iff.mp hxL
  let t := s ∩ u
  have hxt : x ∈ Hull t := by
    classical
    simpa only [Hull, t, Finset.coe_inter] using
      K.inter_subset_convexHull hs hu.1 ⟨hxs, hxu⟩
  have htne : t.Nonempty := by
    classical
    have hne : (convexHull ℝ (t : Set E)).Nonempty := ⟨x, hxt⟩
    simpa using (convexHull_nonempty_iff.mp hne)
  have hst : ¬s ⊆ t := fun h => hu.2 (h.trans Finset.inter_subset_right)
  exact ⟨t, ⟨K.down_closed hs Finset.inter_subset_left htne, hst⟩,
    ⟨Finset.inter_subset_left, hst⟩, hxt⟩

/- If a face is not in the fixed subcomplex, its intersection with that
subcomplex is part of the actual attaching boundary. K may itself be a
subcomplex of the original R, which is essential in the face induction. -/
private theorem mem_costar_of_fixed_intersection
    (R K A : Geometry.SimplicialComplex ℝ E)
    (hKR : K.faces ⊆ R.faces) (hAR : A.faces ⊆ R.faces)
    {s : Finset E} (hs : s ∈ K.faces) (hsA : s ∉ A.faces)
    {x : E} (hxs : x ∈ Hull s) (hxA : x ∈ A.space) :
    x ∈ (geometricFaceCostar K s).space := by
  classical
  obtain ⟨u, hu, hxu⟩ := A.mem_space_iff.mp hxA
  let t := s ∩ u
  have hxt : x ∈ Hull t := by
    classical
    simpa only [Hull, t, Finset.coe_inter] using
      R.inter_subset_convexHull (hKR hs) (hAR hu) ⟨hxs, hxu⟩
  have htne : t.Nonempty := by
    classical
    have hne : (convexHull ℝ (t : Set E)).Nonempty := ⟨x, hxt⟩
    simpa using (convexHull_nonempty_iff.mp hne)
  have hst : ¬s ⊆ t := by
    classical
    intro h
    exact hsA (A.down_closed hu (h.trans Finset.inter_subset_right)
      (K.nonempty_of_mem_faces hs))
  exact (geometricFaceCostar K s).convexHull_subset_space
    ⟨K.down_closed hs Finset.inter_subset_left htne, hst⟩ hxt

/- These charts concern only the source simplex. They assert no PL
property of the target sphere or of the pushed map. -/
private def faceChart
    (K : Geometry.SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)
    {m : ℕ} (hm : s.card = m) : stdSimplex ℝ (Fin m) ≃ₜ Hull s :=
  (DifferentialGeometry.Simplex.reindexHomeomorph
    (Fintype.equivFinOfCardEq (by simpa using hm)).symm).trans
      (geometricFaceHomeomorphism K hs)

private theorem faceChart_mem_costar_iff
    (K : Geometry.SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)
    {m : ℕ} (hm : s.card = m) (z : stdSimplex ℝ (Fin m)) :
    (faceChart K hs hm z).val ∈ (geometricFaceCostar K s).space ↔
      z ∈ DifferentialGeometry.Simplex.boundary (Fin m) := by
  classical
  change DifferentialGeometry.Simplex.vertexMap (fun i : s => (i : E))
    (DifferentialGeometry.Simplex.reindexHomeomorph
      (Fintype.equivFinOfCardEq (by simpa using hm)).symm z) ∈
        (geometricFaceCostar K s).space ↔ _
  rw [vertexMap_mem_geometricFaceCostar_iff K hs,
    DifferentialGeometry.Simplex.reindexHomeomorph_mem_boundary]

private theorem interval_simplex_boundary_iff (t : unitInterval) :
    stdSimplexHomeomorphUnitInterval.symm t ∈
        DifferentialGeometry.Simplex.boundary (Fin 2) ↔ t = 0 ∨ t = 1 := by
  classical
  change (∃ i : Fin 2, (![1 - (t : ℝ), (t : ℝ)] : Fin 2 → ℝ) i = 0) ↔ _
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · right
      apply Subtype.ext
      change (t : ℝ) = 1
      change 1 - (t : ℝ) = 0 at hi
      linarith
    · left
      apply Subtype.ext
      exact hi
  · rintro (rfl | rfl)
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩

private def edgeChart
    (K : Geometry.SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)
    (hm : s.card = 2) : unitInterval ≃ₜ Hull s :=
  stdSimplexHomeomorphUnitInterval.symm.trans (faceChart K hs hm)

private theorem edgeChart_mem_costar_iff
    (K : Geometry.SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)
    (hm : s.card = 2) (t : unitInterval) :
    (edgeChart K hs hm t).val ∈ (geometricFaceCostar K s).space ↔ t = 0 ∨ t = 1 := by
  classical
  exact (faceChart_mem_costar_iff K hs hm
    (stdSimplexHomeomorphUnitInterval.symm t)).trans (interval_simplex_boundary_iff t)

private def complexCoordinates : (Fin 2 → ℝ) ≃L[ℝ] ℂ :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])

private def simplexDisk : stdSimplex ℝ (Fin 3) ≃ₜ PathDisk.Disk :=
  BingSimplexNormedBall.stdSimplexNormedBallHomeomorph complexCoordinates

private def diskChart
    (K : Geometry.SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)
    (hm : s.card = 3) : PathDisk.Disk ≃ₜ Hull s :=
  simplexDisk.symm.trans (faceChart K hs hm)

private theorem diskChart_mem_costar_iff
    (K : Geometry.SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)
    (hm : s.card = 3) (z : PathDisk.Disk) :
    (diskChart K hs hm z).val ∈ (geometricFaceCostar K s).space ↔
      z.val ∈ Metric.sphere (0 : ℂ) 1 := by
  classical
  rw [show diskChart K hs hm z = faceChart K hs hm (simplexDisk.symm z) by rfl,
    faceChart_mem_costar_iff]
  have h := BingSimplexNormedBall.stdSimplexNormedBallHomeomorph_mem_sphere_iff
    complexCoordinates (simplexDisk.symm z)
  change (simplexDisk (simplexDisk.symm z)).val ∈ Metric.sphere (0 : ℂ) 1 ↔ _ at h
  rw [simplexDisk.apply_symm_apply] at h
  exact h.symm


private abbrev Sphere3 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
private abbrev Ball3 := ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)

private def euclideanCoordinates : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm

private def simplexBall : stdSimplex ℝ (Fin 4) ≃ₜ Ball3 :=
  BingSimplexNormedBall.stdSimplexNormedBallHomeomorph euclideanCoordinates

private def ballChart
    (K : Geometry.SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)
    (hm : s.card = 4) : Ball3 ≃ₜ Hull s :=
  simplexBall.symm.trans (faceChart K hs hm)

private theorem ballChart_mem_costar_iff
    (K : Geometry.SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)
    (hm : s.card = 4) (z : Ball3) :
    (ballChart K hs hm z).val ∈ (geometricFaceCostar K s).space ↔
      z.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  classical
  rw [show ballChart K hs hm z = faceChart K hs hm (simplexBall.symm z) by rfl,
    faceChart_mem_costar_iff]
  have h := BingSimplexNormedBall.stdSimplexNormedBallHomeomorph_mem_sphere_iff
    euclideanCoordinates (simplexBall.symm z)
  change (simplexBall (simplexBall.symm z)).val ∈
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ _ at h
  rw [simplexBall.apply_symm_apply] at h
  exact h.symm

/- The error depends on the dimension, not the number of attached faces. -/
private def errorBound (sigma d tau epsilon : ℝ) (k : ℕ) : ℝ :=
  if k ≤ 1 then sigma else if k ≤ 2 then d / 4 else if k ≤ 3 then tau / 4 else epsilon

private theorem errorBound_pos {sigma d tau epsilon : ℝ}
    (hs : 0 < sigma) (hd : 0 < d) (ht : 0 < tau) (he : 0 < epsilon) (k : ℕ) :
    0 < errorBound sigma d tau epsilon k := by
  classical
  unfold errorBound
  split_ifs <;> positivity

private theorem errorBound_mono {sigma d tau epsilon : ℝ}
    (hsd : sigma ≤ d / 4) (hdt : d / 4 ≤ tau / 4) (hte : tau / 4 ≤ epsilon) :
    Monotone (errorBound sigma d tau epsilon) := by
  classical
  intro i j hij
  unfold errorBound
  split_ifs <;> first | omega | linarith

/- Binary pasting uses the accepted subtype-valued continuous-map API.
It preserves the entire old map on the costar, not just its vertices. -/
private theorem paste_face
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {s : Finset E} (hs : s ∈ K.facets)
    (h : C((geometricFaceCostar K s).space, Y)) (f : C(Hull s, Y))
    (hagree : ∀ (x : Hull s) (hx : x.val ∈ (geometricFaceCostar K s).space),
      h ⟨x.val, hx⟩ = f x) :
    ∃ F : C(K.space, Y),
      (∀ x : (geometricFaceCostar K s).space,
        F ⟨x.val, space_mono (geometricFaceCostar_le K s) x.property⟩ = h x) ∧
      (∀ x : Hull s, F ⟨x.val, K.convexHull_subset_space hs.1 x.property⟩ = f x) := by
  classical
  have hA : IsClosed (geometricFaceCostar K s).space :=
    (isCompact_geometricSpace (geometricFaceCostar K s)).isClosed
  have hB : IsClosed (Hull s) := (s.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hfg : ∀ (x : E) (hx : x ∈ (geometricFaceCostar K s).space) (hx' : x ∈ Hull s),
      h ⟨x, hx⟩ = f ⟨x, hx'⟩ := fun x hx hx' => hagree ⟨x, hx'⟩ hx
  let H := ClosedPasting.union (geometricFaceCostar K s).space (Hull s) hA hB h f hfg
  let e : K.space ≃ₜ ↥((geometricFaceCostar K s).space ∪ Hull s) :=
    Homeomorph.setCongr (space_geometricFaceCostar_union K s hs)
  let F : C(K.space, Y) := H.comp ⟨e, e.continuous⟩
  refine ⟨F, ?_, ?_⟩
  · intro x
    change H ⟨x.val, Or.inl x.property⟩ = h x
    exact ClosedPasting.union_left (geometricFaceCostar K s).space (Hull s) hA hB h f hfg x
  · intro x
    change H ⟨x.val, Or.inr x.property⟩ = f x
    exact ClosedPasting.union_right (geometricFaceCostar K s).space (Hull s) hA hB h f hfg x

/- Actual extensions over vertices, edges, triangles and tetrahedra. -/
private theorem exists_face_push
    (K : Geometry.SimplicialComplex ℝ E) {s : Finset E}
    (hs : s ∈ K.faces) (hcard : s.card ≤ 4)
    (g : E → Y) {U : Set Y}
    {epsilon tau d rho : ℝ} (hepsilon : 0 < epsilon) (htau : 0 < tau)
    (hd : 0 < d) (hrho : 0 < rho)
    (hte : tau ≤ epsilon / 8) (hdt : d ≤ tau / 8) (hrd : rho ≤ d / 8)
    (hgcl : MapsTo g (Hull s) (closure U))
    (hosc : ∀ x ∈ Hull s, ∀ y ∈ Hull s, dist (g x) (g y) < rho / 8)
    (hpath : ∀ p ∈ g '' Hull s, ∀ x y : Y,
      x ∈ U ∩ ball p rho → y ∈ U ∩ ball p rho →
        JoinedIn (U ∩ ball p (d / 8)) x y)
    (hfill : ∀ p : Y, ∀ gamma : C(PathDisk.Sphere, Y),
      range gamma ⊆ U ∩ ball p d →
        ∃ F : C(PathDisk.Disk, Y),
          F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = gamma ∧
          range F ⊆ U ∩ ball p (tau / 8))
    (hfillThree : ∀ p : Y, ∀ gamma : C(Sphere3, Y),
      range gamma ⊆ U ∩ ball p tau →
        ∃ F : C(Ball3, Y),
          F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = gamma ∧
          range F ⊆ U ∩ ball p (epsilon / 8))
    (h : C((geometricFaceCostar K s).space, Y)) (hhU : range h ⊆ U)
    (hhnear : ∀ (x : Hull s) (hx : x.val ∈ (geometricFaceCostar K s).space),
      dist (h ⟨x.val, hx⟩) (g x.val) <
        errorBound (rho / 8) d tau epsilon (s.card - 1)) :
    ∃ f : C(Hull s, Y), range f ⊆ U ∧
      (∀ (x : Hull s) (hx : x.val ∈ (geometricFaceCostar K s).space),
        f x = h ⟨x.val, hx⟩) ∧
      (∀ x : Hull s, dist (f x) (g x.val) < errorBound (rho / 8) d tau epsilon s.card) := by
  classical
  have hspos : 0 < s.card := Finset.card_pos.mpr (K.nonempty_of_mem_faces hs)
  have hcases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
  rcases hcases with h1 | h2 | h3 | h4
  · obtain ⟨v, hsv⟩ := Finset.card_eq_one.mp h1
    have hv : v ∈ Hull s := by simp [hsv, Hull]
    obtain ⟨y, hyU, hgy⟩ := Metric.mem_closure_iff.mp (hgcl hv) (rho / 8) (by positivity)
    let f : C(Hull s, Y) := ContinuousMap.const _ y
    refine ⟨f, ?_, ?_, ?_⟩
    · rintro z ⟨x, rfl⟩
      exact hyU
    · intro x hx
      obtain ⟨t, ht, hts, -⟩ := exists_proper_face_at K hs x.property hx
      have htpos := Finset.card_pos.mpr ((geometricFaceCostar K s).nonempty_of_mem_faces ht)
      have htlt := Finset.card_lt_card hts
      omega
    · intro x
      have hx : x.val = v := by simpa [Hull, hsv] using x.property
      simpa [f, errorBound, h1, hx, dist_comm] using hgy
  · let e := edgeChart K hs h2
    have h0 : (e 0).val ∈ (geometricFaceCostar K s).space :=
      (edgeChart_mem_costar_iff K hs h2 0).mpr (Or.inl rfl)
    have h1 : (e 1).val ∈ (geometricFaceCostar K s).space :=
      (edgeChart_mem_costar_iff K hs h2 1).mpr (Or.inr rfl)
    let y0 := h ⟨(e 0).val, h0⟩
    let y1 := h ⟨(e 1).val, h1⟩
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
    have hvHull : v ∈ Hull s := subset_convexHull ℝ _ hv
    have h0near : dist y0 (g (e 0).val) < rho / 8 := by
      classical
      simpa [h2, errorBound] using hhnear (e 0) h0
    have h1near : dist y1 (g (e 1).val) < rho / 8 := by
      classical
      simpa [h2, errorBound] using hhnear (e 1) h1
    have hy0 : y0 ∈ U ∩ ball (g v) rho := by
      classical
      refine ⟨hhU (mem_range_self _), mem_ball.mpr ?_⟩
      have ho := hosc (e 0).val (e 0).property v hvHull
      have ht := dist_triangle y0 (g (e 0).val) (g v)
      linarith
    have hy1 : y1 ∈ U ∩ ball (g v) rho := by
      classical
      refine ⟨hhU (mem_range_self _), mem_ball.mpr ?_⟩
      have ho := hosc (e 1).val (e 1).property v hvHull
      have ht := dist_triangle y1 (g (e 1).val) (g v)
      linarith
    have hj := hpath (g v) (mem_image_of_mem g hvHull) y0 y1 hy0 hy1
    let q : Path y0 y1 := hj.somePath
    let f : C(Hull s, Y) := q.toContinuousMap.comp ⟨e.symm, e.symm.continuous⟩
    have hfrange : ∀ x : Hull s, f x ∈ U ∩ ball (g v) (d / 8) :=
      fun x => hj.somePath_mem (e.symm x)
    refine ⟨f, ?_, ?_, ?_⟩
    · rintro z ⟨x, rfl⟩
      exact (hfrange x).1
    · intro x hx
      have hends : e.symm x = 0 ∨ e.symm x = 1 := by
        classical
        apply (edgeChart_mem_costar_iff K hs h2 (e.symm x)).mp
        simpa only [e, Homeomorph.apply_symm_apply] using hx
      rcases hends with hzero | hone
      · have hx0 : x = e 0 := by
          classical
          apply e.symm.injective
          simpa only [Homeomorph.symm_apply_apply] using hzero
        subst x
        change q (e.symm (e 0)) = _
        rw [e.symm_apply_apply, q.source]
      · have hx1 : x = e 1 := by
          classical
          apply e.symm.injective
          simpa only [Homeomorph.symm_apply_apply] using hone
        subst x
        change q (e.symm (e 1)) = _
        rw [e.symm_apply_apply, q.target]
    · intro x
      have hnew := mem_ball.mp (hfrange x).2
      have hold := hosc v hvHull x.val x.property
      have htri := dist_triangle (f x) (g v) (g x.val)
      have hn : dist (f x) (g x.val) < d / 4 := by linarith
      simpa [h2, errorBound] using hn
  · let e := diskChart K hs h3
    let bmap : C(PathDisk.Sphere, (geometricFaceCostar K s).space) :=
      ⟨fun z => ⟨(e (ContinuousMap.inclusion Metric.sphere_subset_closedBall z)).val,
        (diskChart_mem_costar_iff K hs h3 _).mpr z.property⟩,
        ((continuous_subtype_val.comp e.continuous).comp
          (ContinuousMap.inclusion Metric.sphere_subset_closedBall).continuous).subtype_mk _⟩
    let gamma : C(PathDisk.Sphere, Y) := h.comp bmap
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
    have hvHull : v ∈ Hull s := subset_convexHull ℝ _ hv
    have hgamma : range gamma ⊆ U ∩ ball (g v) d := by
      classical
      rintro z ⟨a, rfl⟩
      refine ⟨hhU (mem_range_self _), mem_ball.mpr ?_⟩
      let x := e (ContinuousMap.inclusion Metric.sphere_subset_closedBall a)
      have hxL : x.val ∈ (geometricFaceCostar K s).space := (bmap a).property
      have hn : dist (h ⟨x.val, hxL⟩) (g x.val) < d / 4 := by
        classical
        simpa [h3, errorBound] using hhnear x hxL
      have ho := hosc x.val x.property v hvHull
      have ht := dist_triangle (h ⟨x.val, hxL⟩) (g x.val) (g v)
      change dist (h ⟨x.val, hxL⟩) (g v) < d
      linarith
    obtain ⟨G, hGtrace, hGrange⟩ := hfill (g v) gamma hgamma
    let f : C(Hull s, Y) := G.comp ⟨e.symm, e.symm.continuous⟩
    refine ⟨f, ?_, ?_, ?_⟩
    · rintro z ⟨x, rfl⟩
      exact (hGrange (mem_range_self (e.symm x))).1
    · intro x hx
      have hcircle : (e.symm x).val ∈ Metric.sphere (0 : ℂ) 1 := by
        classical
        apply (diskChart_mem_costar_iff K hs h3 (e.symm x)).mp
        simpa only [e, Homeomorph.apply_symm_apply] using hx
      let z : PathDisk.Sphere := ⟨(e.symm x).val, hcircle⟩
      have hz : ContinuousMap.inclusion Metric.sphere_subset_closedBall z = e.symm x :=
        Subtype.ext rfl
      have htr := congrArg (fun k : C(PathDisk.Sphere, Y) => k z) hGtrace
      change G (ContinuousMap.inclusion Metric.sphere_subset_closedBall z) =
        h (bmap z) at htr
      change G (e.symm x) = h ⟨x.val, hx⟩
      rw [← hz, htr]
      congr 1
      apply Subtype.ext
      change (e (ContinuousMap.inclusion Metric.sphere_subset_closedBall z)).val = x.val
      rw [hz, e.apply_symm_apply]
    · intro x
      have hnew := mem_ball.mp (hGrange (mem_range_self (e.symm x))).2
      have hold := hosc v hvHull x.val x.property
      have htri := dist_triangle (f x) (g v) (g x.val)
      change dist (f x) (g v) < tau / 8 at hnew
      have hn : dist (f x) (g x.val) < tau / 4 := by linarith
      simpa [h3, errorBound] using hn

  · let e := ballChart K hs h4
    let bmap : C(Sphere3, (geometricFaceCostar K s).space) :=
      ⟨fun z => ⟨(e (ContinuousMap.inclusion Metric.sphere_subset_closedBall z)).val,
        (ballChart_mem_costar_iff K hs h4 _).mpr z.property⟩,
        ((continuous_subtype_val.comp e.continuous).comp
          (ContinuousMap.inclusion Metric.sphere_subset_closedBall).continuous).subtype_mk _⟩
    let gamma : C(Sphere3, Y) := h.comp bmap
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
    have hvHull : v ∈ Hull s := subset_convexHull ℝ _ hv
    have hgamma : range gamma ⊆ U ∩ ball (g v) tau := by
      classical
      rintro z ⟨a, rfl⟩
      refine ⟨hhU (mem_range_self _), mem_ball.mpr ?_⟩
      let x := e (ContinuousMap.inclusion Metric.sphere_subset_closedBall a)
      have hxL : x.val ∈ (geometricFaceCostar K s).space := (bmap a).property
      have hn : dist (h ⟨x.val, hxL⟩) (g x.val) < tau / 4 := by
        classical
        simpa [h4, errorBound] using hhnear x hxL
      have ho := hosc x.val x.property v hvHull
      have ht := dist_triangle (h ⟨x.val, hxL⟩) (g x.val) (g v)
      change dist (h ⟨x.val, hxL⟩) (g v) < tau
      linarith
    obtain ⟨G, hGtrace, hGrange⟩ := hfillThree (g v) gamma hgamma
    let f : C(Hull s, Y) := G.comp ⟨e.symm, e.symm.continuous⟩
    refine ⟨f, ?_, ?_, ?_⟩
    · rintro z ⟨x, rfl⟩
      exact (hGrange (mem_range_self (e.symm x))).1
    · intro x hx
      have hsphereBoundary : (e.symm x).val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
        classical
        apply (ballChart_mem_costar_iff K hs h4 (e.symm x)).mp
        simpa only [e, Homeomorph.apply_symm_apply] using hx
      let z : Sphere3 := ⟨(e.symm x).val, hsphereBoundary⟩
      have hz : ContinuousMap.inclusion Metric.sphere_subset_closedBall z = e.symm x :=
        Subtype.ext rfl
      have htr := congrArg (fun k : C(Sphere3, Y) => k z) hGtrace
      change G (ContinuousMap.inclusion Metric.sphere_subset_closedBall z) =
        h (bmap z) at htr
      change G (e.symm x) = h ⟨x.val, hx⟩
      rw [← hz, htr]
      congr 1
      apply Subtype.ext
      change (e (ContinuousMap.inclusion Metric.sphere_subset_closedBall z)).val = x.val
      rw [hz, e.apply_symm_apply]
    · intro x
      have hnew := mem_ball.mp (hGrange (mem_range_self (e.symm x))).2
      have hold := hosc v hvHull x.val x.property
      have htri := dist_triangle (f x) (g v) (g x.val)
      change dist (f x) (g v) < epsilon / 8 at hnew
      have hn : dist (f x) (g x.val) < epsilon := by linarith
      simpa [h4, errorBound] using hn

/- Complete finite 0/1/2/3 assembly with a per-dimension invariant. -/
private theorem relative_push_of_fine_finite_complex
    (R A : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (hAR : A.faces ⊆ R.faces) (hdim : ∀ s ∈ R.faces, s.card ≤ 4)
    (g : E → Y) (hg : ContinuousOn g R.space) {U : Set Y}
    (hgcl : MapsTo g R.space (closure U)) (hgA : MapsTo g A.space U)
    {epsilon tau d rho : ℝ} (hepsilon : 0 < epsilon) (htau : 0 < tau)
    (hd : 0 < d) (hrho : 0 < rho)
    (hte : tau ≤ epsilon / 8) (hdt : d ≤ tau / 8) (hrd : rho ≤ d / 8)
    (hosc : ∀ s ∈ R.faces, ∀ x ∈ Hull s, ∀ y ∈ Hull s,
      dist (g x) (g y) < rho / 8)
    (hpath : ∀ p ∈ g '' R.space, ∀ x y : Y,
      x ∈ U ∩ ball p rho → y ∈ U ∩ ball p rho →
        JoinedIn (U ∩ ball p (d / 8)) x y)
    (hfill : ∀ p : Y, ∀ gamma : C(PathDisk.Sphere, Y),
      range gamma ⊆ U ∩ ball p d →
        ∃ F : C(PathDisk.Disk, Y),
          F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = gamma ∧
          range F ⊆ U ∩ ball p (tau / 8))
    (hfillThree : ∀ p : Y, ∀ gamma : C(Sphere3, Y),
      range gamma ⊆ U ∩ ball p tau →
        ∃ F : C(Ball3, Y),
          F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = gamma ∧
          range F ⊆ U ∩ ball p (epsilon / 8)) :
    ∃ F : C(R.space, Y), range F ⊆ U ∧
      (∀ x : R.space, x.val ∈ A.space → F x = g x.val) ∧
      (∀ x : R.space, dist (F x) (g x.val) < epsilon) := by
  classical
  have hbudget := errorBound_mono (sigma := rho / 8) (d := d) (tau := tau) (epsilon := epsilon)
    (by linarith) (by linarith) (by linarith)
  let P (K : Geometry.SimplicialComplex ℝ E) : Prop :=
    K.faces ⊆ R.faces →
      ∃ F : C(K.space, Y), range F ⊆ U ∧
        (∀ x : K.space, x.val ∈ A.space → F x = g x.val) ∧
        (∀ (s : Finset E) (hs : s ∈ K.faces), ∀ x : Hull s,
          dist (F ⟨x.val, K.convexHull_subset_space hs x.property⟩) (g x.val) <
            errorBound (rho / 8) d tau epsilon s.card)
  have hmain : P R := by
    classical
    apply finite_geometricFace_induction P ?_ ?_ R
    · intro K hEmpty hKR
      let F : C(K.space, Y) := ContinuousMap.const _ (g 0)
      have hempty : ∀ x : K.space, False := by
        classical
        intro x
        obtain ⟨s, hs, -⟩ := K.mem_space_iff.mp x.property
        simpa only [hEmpty, Set.notMem_empty] using hs
      refine ⟨F, ?_, ?_, ?_⟩
      · rintro y ⟨x, rfl⟩
        exact (hempty x).elim
      · intro x _
        exact (hempty x).elim
      · intro s hs x
        exact (hempty ⟨x.val, K.convexHull_subset_space hs x.property⟩).elim
    · intro K _ s hs ih hKR
      let L := geometricFaceCostar K s
      have hLK : L.faces ⊆ K.faces := geometricFaceCostar_le K s
      have hLR : L.faces ⊆ R.faces := hLK.trans hKR
      obtain ⟨h, hhU, hhfix, hhnear⟩ := ih hLR
      have hcell : ∃ f : C(Hull s, Y), range f ⊆ U ∧
          (∀ (x : Hull s) (hx : x.val ∈ L.space), f x = h ⟨x.val, hx⟩) ∧
          (∀ x : Hull s, dist (f x) (g x.val) < errorBound (rho / 8) d tau epsilon s.card) ∧
          (∀ x : Hull s, x.val ∈ A.space → f x = g x.val) := by
        classical
        by_cases hsA : s ∈ A.faces
        · let f := restrictedMap g (Hull s)
            (hg.mono (R.convexHull_subset_space (hKR hs.1)))
          refine ⟨f, ?_, ?_, ?_, ?_⟩
          · rintro y ⟨x, rfl⟩
            exact hgA (A.convexHull_subset_space hsA x.property)
          · intro x hx
            exact (hhfix ⟨x.val, hx⟩ (A.convexHull_subset_space hsA x.property)).symm
          · intro x
            change dist (g x.val) (g x.val) < _
            simpa only [dist_self] using errorBound_pos (by positivity) hd htau hepsilon s.card
          · intro x _
            rfl
        · have hbound : ∀ (x : Hull s) (hx : x.val ∈ L.space),
              dist (h ⟨x.val, hx⟩) (g x.val) <
                errorBound (rho / 8) d tau epsilon (s.card - 1) := by
            classical
            intro x hx
            obtain ⟨t, ht, hts, hxt⟩ := exists_proper_face_at K hs.1 x.property hx
            have hn := hhnear t ht ⟨x.val, hxt⟩
            have hlt := Finset.card_lt_card hts
            have hle : t.card ≤ s.card - 1 := by omega
            exact hn.trans_le (hbudget hle)
          obtain ⟨f, hfU, hftrace, hfnear⟩ := exists_face_push K hs.1 (hdim s (hKR hs.1))
            g hepsilon htau hd hrho hte hdt hrd
            (hgcl.mono_left (R.convexHull_subset_space (hKR hs.1)))
            (hosc s (hKR hs.1))
            (fun p hp => hpath p ((image_mono (R.convexHull_subset_space (hKR hs.1))) hp))
            hfill hfillThree h hhU hbound
          refine ⟨f, hfU, hftrace, hfnear, ?_⟩
          intro x hxA
          have hxL := mem_costar_of_fixed_intersection R K A hKR hAR hs.1 hsA x.property hxA
          exact (hftrace x hxL).trans (hhfix ⟨x.val, hxL⟩ hxA)
      obtain ⟨f, hfU, hftrace, hfnear, hffix⟩ := hcell
      obtain ⟨F, hFleft, hFright⟩ := paste_face K hs h f (fun x hx => (hftrace x hx).symm)
      refine ⟨F, ?_, ?_, ?_⟩
      · rintro y ⟨x, rfl⟩
        have hx := (space_geometricFaceCostar_union K s hs).subset x.property
        rcases hx with hxL | hxs
        · rw [hFleft ⟨x.val, hxL⟩]
          exact hhU (mem_range_self _)
        · rw [hFright ⟨x.val, hxs⟩]
          exact hfU (mem_range_self _)
      · intro x hxA
        have hx := (space_geometricFaceCostar_union K s hs).subset x.property
        rcases hx with hxL | hxs
        · exact (hFleft ⟨x.val, hxL⟩).trans (hhfix ⟨x.val, hxL⟩ hxA)
        · exact (hFright ⟨x.val, hxs⟩).trans (hffix ⟨x.val, hxs⟩ hxA)
      · intro t ht x
        by_cases hts : t = s
        · subst t
          rw [hFright x]
          exact hfnear x
        · have htL : t ∈ L.faces :=
            ⟨ht, fun hst => hts (hs.2 ht hst).symm⟩
          rw [hFleft ⟨x.val, L.convexHull_subset_space htL x.property⟩]
          exact hhnear t htL x
  obtain ⟨F, hFU, hFfix, hFnear⟩ := hmain (Subset.refl _)
  refine ⟨F, hFU, hFfix, ?_⟩
  intro x
  obtain ⟨s, hs, hxs⟩ := R.mem_space_iff.mp x.property
  have hn := hFnear s hs ⟨x.val, hxs⟩
  have hle := hbudget (hdim s hs)
  have h4 : errorBound (rho / 8) d tau epsilon 4 = epsilon := by simp [errorBound]
  rw [h4] at hle
  exact hn.trans_le hle

/- Actual mesh refinement removes every fine-cell hypothesis. -/
private theorem relative_push_of_finite_three_complex
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hAK : A.faces ⊆ K.faces) (hdim : ∀ s ∈ K.faces, s.card ≤ 4)
    (g : E → Y) (hg : ContinuousOn g K.space) {U : Set Y}
    (hgcl : MapsTo g K.space (closure U)) (hgA : MapsTo g A.space U)
    (hpath : ∀ eta : ℝ, 0 < eta →
      ∃ delta : ℝ, 0 < delta ∧ delta ≤ eta ∧
        ∀ p ∈ g '' K.space, ∀ x y : Y,
          x ∈ U ∩ ball p delta → y ∈ U ∩ ball p delta →
            JoinedIn (U ∩ ball p eta) x y)
    (hfill : BingCircleControl.SmallCircleFilling U)
    (hfillThree : ∀ eta : ℝ, 0 < eta →
      ∃ delta : ℝ, 0 < delta ∧ delta ≤ eta ∧
        ∀ p : Y, ∀ gamma : C(Sphere3, Y),
          range gamma ⊆ U ∩ ball p delta →
            ∃ F : C(Ball3, Y),
              F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = gamma ∧
              range F ⊆ U ∩ ball p eta)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ F : C(K.space, Y), range F ⊆ U ∧
      (∀ x : K.space, x.val ∈ A.space → F x = g x.val) ∧
      (∀ x : K.space, dist (F x) (g x.val) < epsilon) := by
  classical
  obtain ⟨tau, htau, hte, hballThree⟩ :=
    hfillThree (epsilon / 8) (by positivity)
  obtain ⟨d, hd, hdt, hballfill⟩ :=
    BingCircleControl.uniform_ball_filling hfill (tau / 8) (by positivity)
  obtain ⟨rho, hrho, hrd, hjoin⟩ := hpath (d / 8) (by positivity)
  have hcompact := isCompact_geometricSpace K
  obtain ⟨eta, heta, hcont⟩ := Metric.uniformContinuousOn_iff.mp
    (hcompact.uniformContinuousOn_of_continuous hg) (rho / 8) (by positivity)
  obtain ⟨R, hR, hRfin, hRcard, hRdiam⟩ := exists_isSubdivision_diam_lt K hdim heta
  letI : Finite R.faces := hRfin.to_subtype
  let B := restrict R A.space
  have hBR : B.faces ⊆ R.faces := restrict_faces_subset R A.space
  have hBA : B.space = A.space := (hR.restrict A hAK).space_eq
  have hRg : ContinuousOn g R.space := hg.mono hR.space_eq.subset
  have hRcl : MapsTo g R.space (closure U) := hgcl.mono_left hR.space_eq.subset
  have hBg : MapsTo g B.space U := hgA.mono_left hBA.subset
  have hosc : ∀ s ∈ R.faces, ∀ x ∈ Hull s, ∀ y ∈ Hull s,
      dist (g x) (g y) < rho / 8 := by
    classical
    intro s hs x hx y hy
    apply hcont x (hR.space_eq.subset (R.convexHull_subset_space hs hx))
      y (hR.space_eq.subset (R.convexHull_subset_space hs hy))
    exact (dist_le_diam_of_mem (s.finite_toSet.isCompact_convexHull ℝ).isBounded hx hy).trans_lt
      (hRdiam s hs)
  obtain ⟨F, hFU, hFfix, hFnear⟩ := relative_push_of_fine_finite_complex R B hBR hRcard
    g hRg hRcl hBg hepsilon htau hd hrho hte hdt hrd hosc
    (fun p hp => hjoin p ((image_mono hR.space_eq.subset) hp)) hballfill hballThree
  let e : K.space ≃ₜ R.space := Homeomorph.setCongr hR.space_eq.symm
  refine ⟨F.comp ⟨e, e.continuous⟩, ?_, ?_, ?_⟩
  · rintro y ⟨x, rfl⟩
    exact hFU (mem_range_self (e x))
  · intro x hx
    exact hFfix (e x) (hBA.symm.subset hx)
  · intro x
    exact hFnear (e x)

/- The actual closed fixed subset is made into a fixed subcomplex. -/
private theorem relative_push_of_closed_fixed_set
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hdim : ∀ s ∈ K.faces, s.card ≤ 4)
    (g : E → Y) (hg : ContinuousOn g K.space) {U : Set Y} (hU : IsOpen U)
    (hgcl : MapsTo g K.space (closure U))
    (B : Set E) (hB : IsClosed B) (hBK : B ⊆ K.space) (hgB : MapsTo g B U)
    (hpath : ∀ eta : ℝ, 0 < eta →
      ∃ delta : ℝ, 0 < delta ∧ delta ≤ eta ∧
        ∀ p ∈ g '' K.space, ∀ x y : Y,
          x ∈ U ∩ ball p delta → y ∈ U ∩ ball p delta →
            JoinedIn (U ∩ ball p eta) x y)
    (hfill : BingCircleControl.SmallCircleFilling U)
    (hfillThree : ∀ eta : ℝ, 0 < eta →
      ∃ delta : ℝ, 0 < delta ∧ delta ≤ eta ∧
        ∀ p : Y, ∀ gamma : C(Sphere3, Y),
          range gamma ⊆ U ∩ ball p delta →
            ∃ F : C(Ball3, Y),
              F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = gamma ∧
              range F ⊆ U ∩ ball p eta)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ F : C(K.space, Y), range F ⊆ U ∧
      (∀ x : K.space, x.val ∈ B → F x = g x.val) ∧
      (∀ x : K.space, dist (F x) (g x.val) < epsilon) := by
  classical
  obtain ⟨R, A, hR, hRfin, hAR, hBA, hgA⟩ :=
    BingFiniteRelativePush.exists_subdivision_fixed_subcomplex K g hg hU B hB hBK hgB
  letI : Finite R.faces := hRfin.to_subtype
  have hRdim : ∀ s ∈ R.faces, s.card ≤ 4 := by
    intro s hs
    obtain ⟨t, ht, hst⟩ := hR.exists_face_subset hs
    exact ((R.indep hs).card_le_card_of_subset_affineSpan
      ((subset_convexHull ℝ _).trans (hst.trans (convexHull_subset_affineSpan _)))).trans
        (hdim t ht)
  have hpathR : ∀ eta : ℝ, 0 < eta →
      ∃ delta : ℝ, 0 < delta ∧ delta ≤ eta ∧
        ∀ p ∈ g '' R.space, ∀ x y : Y,
          x ∈ U ∩ ball p delta → y ∈ U ∩ ball p delta →
            JoinedIn (U ∩ ball p eta) x y := by
    classical
    intro eta heta
    obtain ⟨delta, hd, hde, hj⟩ := hpath eta heta
    exact ⟨delta, hd, hde, fun p hp => hj p ((image_mono hR.space_eq.subset) hp)⟩
  obtain ⟨F, hFU, hFfix, hFnear⟩ := relative_push_of_finite_three_complex R A hAR hRdim
    g (hg.mono hR.space_eq.subset) (hgcl.mono_left hR.space_eq.subset) hgA
    hpathR hfill hfillThree hepsilon
  let e : K.space ≃ₜ R.space := Homeomorph.setCongr hR.space_eq.symm
  refine ⟨F.comp ⟨e, e.continuous⟩, ?_, ?_, ?_⟩
  · rintro y ⟨x, rfl⟩
    exact hFU (mem_range_self (e x))
  · intro x hxB
    exact hFfix (e x) (hBA hxB)
  · intro x
    exact hFnear (e x)

/-- Original-input relative push for any actual finite three-dimensional complex.
All target paths, disks and three-balls are constructed internally. -/
theorem sphere_component_relative_push_of_closed_fixed_set
    (e : C(BingSourceSquareCut.SourceSphere, BingEuclideanSphereChart.Space3))
    (he : IsEmbedding e) (a : BingEuclideanSphereChart.Space3)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hdim : ∀ s ∈ K.faces, s.card ≤ 4)
    (g : E → BingEuclideanSphereChart.Space3) (hg : ContinuousOn g K.space)
    (hgcl : MapsTo g K.space (closure (connectedComponentIn (range e)ᶜ a)))
    (B : Set E) (hB : IsClosed B) (hBK : B ⊆ K.space)
    (hgB : MapsTo g B (connectedComponentIn (range e)ᶜ a))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ F : C(K.space, BingEuclideanSphereChart.Space3),
      range F ⊆ connectedComponentIn (range e)ᶜ a ∧
      (∀ x : K.space, x.val ∈ B → F x = g x.val) ∧
      (∀ x : K.space, dist (F x) (g x.val) < epsilon) := by
  classical
  have hComplOpen : IsOpen (range e)ᶜ :=
    (isCompact_range e.continuous).isClosed.isOpen_compl
  have hUOpen : IsOpen (connectedComponentIn (range e)ᶜ a) := hComplOpen.connectedComponentIn
  refine relative_push_of_closed_fixed_set K hdim g hg hUOpen hgcl B hB hBK hgB ?_
    (BingCircleControl.component_small_circle_filling hfill a) ?_ hepsilon
  · intro eta heta
    obtain ⟨delta, hdelta, hde, hjoin⟩ :=
      BingEuclideanSphereChart.exists_uniform_small_component_paths_near_compact e he
        (g '' K.space) ((isCompact_geometricSpace K).image_of_continuousOn hg) heta
    refine ⟨delta, hdelta, hde, ?_⟩
    intro p hp x y hx hy
    have hj := hjoin p hp a x y ⟨hx.2, hx.1⟩ ⟨hy.2, hy.1⟩
    exact hj.mono (by intro z hz; exact ⟨hz.2, hz.1⟩)
  · intro eta heta
    obtain ⟨delta, hd, hde, hfillSphere⟩ :=
      BingOriginalSmallSphereFilling.exists_uniform_component_ball_sphere_filling
        e he hfill heta
    exact ⟨delta, hd, hde, fun p gamma hgamma => hfillSphere p a gamma hgamma⟩

end RauzyN4.BingFiniteThreeRelativePush

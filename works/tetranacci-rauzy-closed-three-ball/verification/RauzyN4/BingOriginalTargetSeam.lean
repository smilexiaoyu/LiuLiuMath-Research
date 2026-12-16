import RauzyN4.BingActualSphereSimplicialMap
import DifferentialGeometry.Topology.PiecewiseLinear.PLImage
import Mathlib.Order.Interval.Set.Infinite

noncomputable section
open Set Metric Topology
open scoped ContinuousMap BigOperators
open DifferentialGeometry.Topology.PiecewiseLinear
open RauzyN4.BingOriginalSphereRetraction RauzyN4.BingOriginalFineSideFaces
open RauzyN4.BingR148PullbackFaces RauzyN4.BingActualSphereSimplicialMap

namespace RauzyN4.BingOriginalTargetSeam

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

abbrev CrossCoordinates := Fin 3 → ℝ
abbrev Circle := ↥(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)

/-- The original tetrahedral coordinate, expressed on any transported subdivision. -/
def heightCoordinate : SourceSpace →ₗ[ℝ] ℝ :=
  LinearMap.proj (0 : Fin 4)

def height (A : AdjacentFaces) : C(S2, ℝ) where
  toFun q := heightCoordinate ((parameter A.R A.subdivision).symm q).val
  continuous_toFun := (continuous_apply (0 : Fin 4)).comp
    (continuous_subtype_val.comp (parameter A.R A.subdivision).symm.continuous)

@[simp] theorem height_parameter (A : AdjacentFaces) (x : A.R.space) :
    height A (parameter A.R A.subdivision x) = x.val 0 := by
  change heightCoordinate ((parameter A.R A.subdivision).symm (parameter A.R A.subdivision x)).val = _
  rw [Homeomorph.symm_apply_apply]
  rfl

def level (A : AdjacentFaces) (t : ℝ) : Set S2 := {q | height A q = t}

def band (A : AdjacentFaces) (l u : ℝ) : Set S2 := {q | height A q ∈ Icc l u}

def low (A : AdjacentFaces) (t : ℝ) : Set S2 := {q | height A q ≤ t}

def high (A : AdjacentFaces) (t : ℝ) : Set S2 := {q | t ≤ height A q}

theorem low_union_high (A : AdjacentFaces) (t : ℝ) : low A t ∪ high A t = univ := by
  ext q
  exact ⟨fun _ => mem_univ _, fun _ => le_total (height A q) t⟩

theorem low_inter_high (A : AdjacentFaces) (t : ℝ) : low A t ∩ high A t = level A t := by
  ext q
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

theorem level_isClosed (A : AdjacentFaces) (t : ℝ) : IsClosed (level A t) :=
  isClosed_eq (height A).continuous continuous_const

theorem band_isClosed (A : AdjacentFaces) (l u : ℝ) : IsClosed (band A l u) :=
  isClosed_Icc.preimage (height A).continuous

theorem low_isClosed (A : AdjacentFaces) (t : ℝ) : IsClosed (low A t) :=
  isClosed_le (height A).continuous continuous_const

theorem high_isClosed (A : AdjacentFaces) (t : ℝ) : IsClosed (high A t) :=
  isClosed_le continuous_const (height A).continuous

theorem space_eq_stdBoundary (A : AdjacentFaces) : A.R.space = stdSimplexBoundary 3 :=
  A.subdivision.space_eq.trans (simplexBoundary_stdVertices_space 2)

/-- A level and a closed interval around it miss every vertex of the same
finite target triangulation. Both sides of the interval have fixed large regions. -/
structure Seam (A : AdjacentFaces) where
  l : ℝ
  t : ℝ
  u : ℝ
  lower : 1 / 3 < l
  l_lt : l < t
  t_lt : t < u
  upper : u < 2 / 3
  avoids : ∀ w ∈ A.R.vertices, heightCoordinate w ∉ Icc l u

theorem exists_seam (A : AdjacentFaces) : Nonempty (Seam A) := by
  have hfinite : A.R.vertices.Finite :=
    Set.Finite.preimage Finset.singleton_injective.injOn A.facesFinite
  let V : Set ℝ := heightCoordinate '' A.R.vertices
  have hV : V.Finite := hfinite.image heightCoordinate
  obtain ⟨t, ht, htV⟩ := (Set.Ioo_infinite (show (1 : ℝ) / 3 < 2 / 3 by norm_num)).exists_notMem_finite hV
  have hU : IsOpen (Ioo ((1 : ℝ) / 3) (2 / 3) \ V) := isOpen_Ioo.sdiff hV.isClosed
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hU.mem_nhds (show t ∈ Ioo ((1 : ℝ) / 3) (2 / 3) \ V from ⟨ht, htV⟩))
  have hb {x : ℝ} (hx : x ∈ Icc (t-r) (t+r)) : x ∈ closedBall t r := by
    rw [mem_closedBall, Real.dist_eq, abs_le]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hl := (hball (hb (left_mem_Icc.mpr (show t-r ≤ t+r by linarith)))).1.1
  have hu := (hball (hb (right_mem_Icc.mpr (show t-r ≤ t+r by linarith)))).1.2
  exact ⟨⟨t-r, t, t+r, hl, by linarith, by linarith, hu, fun w hw hx =>
    (hball (hb hx)).2 (mem_image_of_mem heightCoordinate hw)⟩⟩

theorem Seam.regular {A : AdjacentFaces} (T : Seam A) :
    ∀ w ∈ A.R.vertices, heightCoordinate w ≠ T.t := by
  intro w hw he
  exact T.avoids w hw (he.symm ▸ ⟨T.l_lt.le, T.t_lt.le⟩)

private theorem standard_vertex_mem (i : Fin 4) :
    (Pi.single i (1 : ℝ) : SourceSpace) ∈ stdSimplexBoundary 3 := by
  classical
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro j
    by_cases h : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne h]
  · simpa only [Finset.mem_univ, if_true] using
      (Finset.sum_pi_single' i (1 : ℝ) (Finset.univ : Finset (Fin 4)))
  · obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨j, by rw [Pi.single_eq_of_ne hj]⟩

/-- The first and second original tetrahedron vertices give fixed opposite
height values, independently of refinement. -/
def pole (A : AdjacentFaces) (i : Fin 4) : S2 :=
  parameter A.R A.subdivision ⟨Pi.single i 1, (space_eq_stdBoundary A).symm.subset (standard_vertex_mem i)⟩

theorem pole_height_high (A : AdjacentFaces) : height A (pole A 0) = 1 := by
  simp [pole]

theorem pole_height_low (A : AdjacentFaces) : height A (pole A 1) = 0 := by
  simp [pole]

theorem poles_separated {A : AdjacentFaces} (T : Seam A) :
    height A (pole A 1) < T.l ∧ T.u < height A (pole A 0) := by
  rw [pole_height_low, pole_height_high]
  exact ⟨lt_trans (by norm_num) T.lower, T.upper.trans (by norm_num)⟩

private def tailLinear (t : ℝ) : CrossCoordinates →ₗ[ℝ] SourceSpace where
  toFun y := Fin.cons 0 ((1-t) • y)
  map_add' x y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp
  map_smul' c y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [mul_left_comm]

/-- One full horizontal section of the tetrahedral model. -/
def lift (t : ℝ) : CrossCoordinates →ᵃ[ℝ] SourceSpace where
  toFun y := Fin.cons t ((1-t) • y)
  linear := tailLinear t
  map_vadd' y v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [tailLinear]
    · simp [tailLinear]

@[simp] theorem lift_zero (t : ℝ) (y : CrossCoordinates) : lift t y 0 = t := by
  change Fin.cons (α := fun _ : Fin 4 => ℝ) t ((1-t) • y) 0 = t
  simp

@[simp] theorem lift_succ (t : ℝ) (y : CrossCoordinates) (i : Fin 3) :
    lift t y i.succ = (1-t) * y i := by
  change Fin.cons (α := fun _ : Fin 4 => ℝ) t ((1-t) • y) i.succ = _
  simp

def normalizedTail (x : SourceSpace) : CrossCoordinates :=
  fun i => x i.succ / (1 - x 0)

theorem normalizedTail_lift {t : ℝ} (ht : t < 1) (y : CrossCoordinates) :
    normalizedTail (lift t y) = y := by
  funext i
  simp only [normalizedTail, lift_zero, lift_succ]
  field_simp [(sub_pos.mpr ht).ne']

theorem lift_normalizedTail {x : SourceSpace} (hx : x 0 < 1) :
    lift (x 0) (normalizedTail x) = x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact lift_zero _ _
  · rw [lift_succ, normalizedTail]
    field_simp [(sub_pos.mpr hx).ne']

theorem lift_mem_stdBoundary {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    {y : CrossCoordinates} (hy : y ∈ stdSimplexBoundary 2) :
    lift t y ∈ stdSimplexBoundary 3 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [lift_zero]
      exact ht
    · rw [lift_succ]
      exact mul_nonneg (sub_nonneg.mpr ht') (hy.1.1 j)
  · rw [Fin.sum_univ_succ, lift_zero]
    simp only [lift_succ, ← Finset.mul_sum, hy.1.2, mul_one]
    ring
  · obtain ⟨i, hi⟩ := hy.2
    exact ⟨i.succ, by simp [hi]⟩

theorem normalizedTail_mem_stdBoundary {x : SourceSpace} (hx : x ∈ stdSimplexBoundary 3)
    (h0 : 0 < x 0) (h1 : x 0 < 1) : normalizedTail x ∈ stdSimplexBoundary 2 := by
  refine ⟨⟨fun i => div_nonneg (hx.1.1 i.succ) (sub_pos.mpr h1).le, ?_⟩, ?_⟩
  · have hh := hx.1.2
    rw [Fin.sum_univ_succ] at hh
    have he : ∑ i : Fin 3, x i.succ = 1 - x 0 := by linarith
    change (∑ i : Fin 3, x i.succ / (1 - x 0)) = 1
    rw [← Finset.sum_div, he, div_self (sub_pos.mpr h1).ne']
  · obtain ⟨i, hi⟩ := hx.2
    refine (Fin.cases (motive := fun j : Fin 4 => x j = 0 →
      ∃ k : Fin 3, normalizedTail x k = 0) ?_ (fun j hj => ?_) i) hi
    · intro hj
      exact (h0.ne' hj).elim
    · exact ⟨j, by simp [normalizedTail, hj]⟩

def levelModel (A : AdjacentFaces) (t : ℝ) : Set SourceSpace :=
  A.R.space ∩ {x | x 0 = t}

theorem lift_image (A : AdjacentFaces) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    lift t '' stdSimplexBoundary 2 = levelModel A t := by
  apply Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨(space_eq_stdBoundary A).symm.subset (lift_mem_stdBoundary h0.le h1.le hy), lift_zero _ _⟩
  · intro x hx
    have ht : x 0 = t := hx.2
    have hx0 : 0 < x 0 := ht.symm ▸ h0
    have hx1 : x 0 < 1 := ht.symm ▸ h1
    exact ⟨normalizedTail x, normalizedTail_mem_stdBoundary ((space_eq_stdBoundary A).subset hx.1) hx0 hx1,
      by rw [← ht, lift_normalizedTail hx1]⟩

theorem lift_isPLHomeomorphOn (A : AdjacentFaces) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    IsPLHomeomorphOn (lift t) (stdSimplexBoundary 2) (levelModel A t) := by
  have hcircle : IsPLSphere 1 (stdSimplexBoundary 2) :=
    simplexBoundary_stdVertices_space 1 ▸ isPLSphere_simplexBoundary_std 1
  have hpoly := hcircle.isPolyhedron
  have hp := (isPiecewiseAffineOn_of_affine (lift t) isOpen_univ).mono_of_isPolyhedron hpoly (subset_univ _)
  have him := lift_image A h0 h1
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hpoly hp
    ⟨fun _ hx => him.subset (mem_image_of_mem (lift t) hx),
      fun x _ y _ h => by
        simpa only [normalizedTail_lift h1] using congrArg normalizedTail h,
      him.symm.subset⟩

theorem levelModel_isPLSphere (A : AdjacentFaces) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    IsPLSphere 1 (levelModel A t) := by
  have hbase : IsPLSphere 1 (stdSimplexBoundary 2) :=
    simplexBoundary_stdVertices_space 1 ▸ isPLSphere_simplexBoundary_std 1
  exact hbase.of_isPLHomeomorphOn (lift_isPLHomeomorphOn A h0 h1)

/-- The literal Euclidean R148 target level is the transport of the model level
by the established parameter sphere. -/
def levelTransport (A : AdjacentFaces) (t : ℝ) : levelModel A t ≃ₜ level A t where
  toFun x := ⟨parameter A.R A.subdivision ⟨x.val, x.property.1⟩,
    (height_parameter A _).trans x.property.2⟩
  invFun q := ⟨((parameter A.R A.subdivision).symm q.val).val,
    ⟨((parameter A.R A.subdivision).symm q.val).property, q.property⟩⟩
  left_inv x := by
    apply Subtype.ext
    change ((parameter A.R A.subdivision).symm (parameter A.R A.subdivision ⟨x.val, x.property.1⟩)).val = x.val
    rw [Homeomorph.symm_apply_apply]
  right_inv q := by
    apply Subtype.ext
    exact (parameter A.R A.subdivision).apply_symm_apply q.val
  continuous_toFun := ((parameter A.R A.subdivision).continuous.comp
    (continuous_subtype_val.subtype_mk _)).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp
    ((parameter A.R A.subdivision).symm.continuous.comp continuous_subtype_val)).subtype_mk _

private def triangleBoundaryHomeomorph :
    stdSimplexBoundary 2 ≃ₜ DifferentialGeometry.Simplex.boundary (Fin 3) where
  toFun x := ⟨⟨x.val, x.property.1⟩, x.property.2⟩
  invFun x := ⟨x.val.val, x.val.property, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

def triangleBoundaryCircle : stdSimplexBoundary 2 ≃ₜ Circle :=
  triangleBoundaryHomeomorph.trans
    (BingSimplexNormedBall.stdSimplexNormedBoundarySphereHomeomorph (EuclideanSpace.equiv (Fin 2) ℝ).symm)

def levelHomeomorphCircle (A : AdjacentFaces) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    level A t ≃ₜ Circle :=
  (levelTransport A t).symm.trans ((lift_isPLHomeomorphOn A h0 h1).homeomorph.symm.trans triangleBoundaryCircle)

/-- Use the original R148 circle parameter for the whole target seam. -/
def levelHomeomorphLoopCircle (A : AdjacentFaces) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    level A t ≃ₜ AddCircle (1 : ℝ) :=
  (levelHomeomorphCircle A h0 h1).trans R148AlternatingMirroredMeshes.unitCircleParameterHomeomorph.symm

theorem level_embedded_circle (A : AdjacentFaces) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ∃ f : C(Circle, S2), IsEmbedding f ∧ range f = level A t := by
  let h := (levelHomeomorphCircle A h0 h1).symm
  refine ⟨⟨fun x => (h x).val, continuous_subtype_val.comp h.continuous⟩,
    IsEmbedding.subtypeVal.comp h.isEmbedding, ?_⟩
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact (h x).property
  · intro hy
    obtain ⟨x, hx⟩ := h.surjective ⟨y, hy⟩
    exact ⟨x, congrArg Subtype.val hx⟩

/-- The entire circle in the original Euclidean embedding, with the same
parameter as the model section. -/
theorem level_embedded_original_boundary (A : AdjacentFaces) {t : ℝ}
    (h0 : 0 < t) (h1 : t < 1) :
    ∃ f : C(Circle, E), IsEmbedding f ∧ range f = e '' level A t := by
  obtain ⟨g, hg, hr⟩ := level_embedded_circle A h0 h1
  refine ⟨e.comp g,
    R148ActualEuclideanBoundarySphere.boundaryEmbedding_isClosedEmbedding.isEmbedding.comp hg, ?_⟩
  change range (e ∘ g) = e '' level A t
  rw [Set.range_comp, hr]

theorem Seam.embedded_original_circle {A : AdjacentFaces} (T : Seam A) :
    ∃ f : C(Circle, E), IsEmbedding f ∧ range f = e '' level A T.t :=
  level_embedded_original_boundary A (by linarith [T.lower, T.l_lt])
    (by linarith [T.t_lt, T.upper])

/-- Across the entire cut interval the normalized tail is a single coherent
circle parameter. The band has both closed ends. -/
def bandHomeomorph (A : AdjacentFaces) {l u : ℝ} (hl : 0 < l) (hu : u < 1) :
    (↥(Icc l u) × ↥(stdSimplexBoundary 2)) ≃ₜ band A l u := by
  let X := ↥(Icc l u) × ↥(stdSimplexBoundary 2)
  let p := parameter A.R A.subdivision
  let f (z : X) : A.R.space := ⟨lift z.1.val z.2.val,
    (space_eq_stdBoundary A).symm.subset
      (lift_mem_stdBoundary (hl.trans_le z.1.property.1).le
        (z.1.property.2.trans_lt hu).le z.2.property)⟩
  let b (q : band A l u) := p.symm q.val
  have hb0 (q : band A l u) : 0 < (b q).val 0 := hl.trans_le q.property.1
  have hb1 (q : band A l u) : (b q).val 0 < 1 := q.property.2.trans_lt hu
  have hfheight (z : X) : height A (p (f z)) = z.1.val :=
    (height_parameter A (f z)).trans (lift_zero _ _)
  have hfband (z : X) : (p ∘ f) z ∈ band A l u := by
    change height A (p (f z)) ∈ Icc l u
    rw [hfheight z]
    exact z.1.property
  have hbIcc (q : band A l u) : (b q).val 0 ∈ Icc l u := q.property
  have hbTail (q : band A l u) : normalizedTail (b q).val ∈ stdSimplexBoundary 2 :=
    normalizedTail_mem_stdBoundary ((space_eq_stdBoundary A).subset (b q).property) (hb0 q) (hb1 q)
  have hc : Continuous (fun z : X => z.1.val) := continuous_subtype_val.comp continuous_fst
  have hd (i : Fin 3) : Continuous (fun z : X => z.2.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [lift_zero] using hc
    · have hn : Continuous (fun z : X => (1 : ℝ) - z.1.val) := continuous_const.sub hc
      change Continuous (fun z : X => lift z.1.val z.2.val j.succ)
      simp only [lift_succ]
      exact hn.mul (hd j)
  have hb : Continuous b := p.symm.continuous.comp continuous_subtype_val
  have he (i : Fin 4) : Continuous (fun q : band A l u => (b q).val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp hb)
  refine
    { toFun := fun z => ⟨p (f z), hfband z⟩
      invFun := fun q => (⟨(b q).val 0, hbIcc q⟩, ⟨normalizedTail (b q).val, hbTail q⟩)
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := (p.continuous.comp hf).subtype_mk hfband
      continuous_invFun := ?_ }
  · intro z
    apply Prod.ext
    · apply Subtype.ext
      change (p.symm (p (f z))).val 0 = z.1.val
      rw [Homeomorph.symm_apply_apply]
      exact lift_zero _ _
    · apply Subtype.ext
      change normalizedTail (p.symm (p (f z))).val = z.2.val
      rw [Homeomorph.symm_apply_apply]
      exact normalizedTail_lift (z.1.property.2.trans_lt hu) z.2.val
  · intro q
    apply Subtype.ext
    calc
      _ = p (b q) := congrArg p (Subtype.ext (lift_normalizedTail (hb1 q)))
      _ = q.val := p.apply_symm_apply _
  · have hn : Continuous (fun q : band A l u => normalizedTail (b q).val) := by
      apply continuous_pi
      intro i
      exact (he i.succ).div (continuous_const.sub (he 0))
        (fun q => (sub_pos.mpr (hb1 q)).ne')
    exact ((he 0).subtype_mk hbIcc).prodMk (hn.subtype_mk hbTail)

def bandHomeomorphCircle (A : AdjacentFaces) {l u : ℝ} (hl : 0 < l) (hu : u < 1) :
    (↥(Icc l u) × Circle) ≃ₜ band A l u :=
  ((Homeomorph.refl _).prodCongr triangleBoundaryCircle.symm).trans (bandHomeomorph A hl hu)

theorem level_subset_band (A : AdjacentFaces) {l t u : ℝ} (hl : l ≤ t) (hu : t ≤ u) :
    level A t ⊆ band A l u := by
  intro x hx
  change height A x = t at hx
  change height A x ∈ Icc l u
  rw [hx]
  exact ⟨hl, hu⟩

theorem Seam.band_model {A : AdjacentFaces} (T : Seam A) :
    Nonempty ((↥(Icc T.l T.u) × Circle) ≃ₜ band A T.l T.u) :=
  ⟨bandHomeomorphCircle A (by linarith [T.lower]) (by linarith [T.upper])⟩

/-- The target height is the same original barycentric coordinate for every
choice of fine subdivision. -/
def originalHeight : C(S2, ℝ) where
  toFun q := heightCoordinate (BingSphereSidePush.standardSphereComplexHomeomorph.symm q).val
  continuous_toFun := (continuous_apply (0 : Fin 4)).comp
    (continuous_subtype_val.comp BingSphereSidePush.standardSphereComplexHomeomorph.symm.continuous)

theorem height_eq_original (A : AdjacentFaces) (q : S2) :
    height A q = originalHeight q := by
  obtain ⟨x, rfl⟩ := (parameter A.R A.subdivision).surjective q
  rw [height_parameter]
  change x.val 0 = (BingSphereSidePush.standardSphereComplexHomeomorph.symm
    (BingSphereSidePush.standardSphereComplexHomeomorph (Homeomorph.setCongr A.subdivision.space_eq x))).val 0
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- Physical distance on the original boundary controls its fixed model height
uniformly, independently of the mesh chosen for either approximation. -/
theorem physical_height_modulus {α : ℝ} (hα : 0 < α) :
    ∃ η > 0, ∀ (A : AdjacentFaces) (p q : S2), dist (e p) (e q) < η →
      dist (height A p) (height A q) < α := by
  let : CompactSpace ↥(range e) :=
    isCompact_iff_compactSpace.mp (isCompact_range e.continuous)
  let H : ↥(range e) → ℝ := originalHeight ∘ boundaryChart.symm
  have hH : UniformContinuous H :=
    CompactSpace.uniformContinuous_of_continuous (originalHeight.continuous.comp boundaryChart.symm.continuous)
  obtain ⟨η, hη, h⟩ := Metric.uniformContinuous_iff.mp hH α hα
  refine ⟨η, hη, fun A p q hp => ?_⟩
  rw [height_eq_original A p, height_eq_original A q]
  have hnear : dist (boundaryChart p) (boundaryChart q) < η := hp
  have hdist := h hnear
  change dist (originalHeight (boundaryChart.symm (boundaryChart p)))
    (originalHeight (boundaryChart.symm (boundaryChart q))) < α at hdist
  simpa only [Homeomorph.symm_apply_apply] using hdist

section Pullback

variable {δ : ℝ} {s : Stage δ} {A : AdjacentFaces} {g : C(s.P.space, S2)}
variable (D : Approximation s A g)

/-- One continuous piecewise affine height on the complete inner sphere. -/
def scalar (x : E) : ℝ := heightCoordinate (simplicialMap D.R D.φ x)

theorem height_q (x : s.P.space) : height A (D.q x) = scalar D x.val :=
  height_parameter A (D.Q x)

theorem pullback_level (t : ℝ) :
    D.q ⁻¹' level A t = (Subtype.val : s.P.space → E) ⁻¹' {x | scalar D x = t} := by
  ext x
  change height A (D.q x) = t ↔ scalar D x.val = t
  rw [height_q D x]

theorem pullback_band (l u : ℝ) :
    D.q ⁻¹' band A l u = (Subtype.val : s.P.space → E) ⁻¹' {x | scalar D x ∈ Icc l u} := by
  ext x
  change height A (D.q x) ∈ Icc l u ↔ scalar D x.val ∈ Icc l u
  rw [height_q D x]

theorem scalar_affine_on_face {u : Finset E} (hu : u ∈ D.R.faces) :
    ∃ f : E →ᵃ[ℝ] ℝ, EqOn (scalar D) f (convexHull ℝ (u : Set E)) := by
  obtain ⟨f, hf⟩ := exists_affineMap_eqOn_simplicialMap D.R D.φ hu
  exact ⟨heightCoordinate.toAffineMap.comp f, fun x hx => congrArg heightCoordinate (hf hx)⟩

theorem scalar_avoids_band (T : Seam A) :
    ∀ v ∈ D.R.vertices, scalar D v ∉ Icc T.l T.u := by
  intro v hv
  have h := (D.vertexMap ⟨v, hv⟩).property
  change heightCoordinate (simplicialMap D.R D.φ v) ∉ Icc T.l T.u
  rw [simplicialMap_vertex D.R D.φ hv]
  exact T.avoids _ h

theorem scalar_avoids_vertices (T : Seam A) :
    ∀ v ∈ D.R.vertices, scalar D v ≠ T.t := by
  intro v hv ht
  exact scalar_avoids_band D T v hv (ht.symm ▸ ⟨T.l_lt.le, T.t_lt.le⟩)

theorem comparison_height (t : unitInterval) (x : s.P.space) :
    height A (D.comparison (t,x)) =
      (1 - (t : ℝ)) * height A (g x) + (t : ℝ) * scalar D x.val := by
  change height A (parameter A.R A.subdivision (D.coordTrack (t,x))) = _
  rw [height_parameter]
  change AffineMap.lineMap (targetCoordinates A g x).val (D.Q x).val (t : ℝ) 0 = _
  rw [AffineMap.lineMap_apply_module]
  rfl

end Pullback

/-- The already paid Hausdorff density and the physical simplicial error give
actual points strictly on both outer sides of the band. -/
theorem scalar_both_sides_if_paid {δ ε η : ℝ} {s : Stage δ} {A : AdjacentFaces}
    (D : Approximation s A s.label) (T : Seam A)
    (hmod : ∀ p q : S2, dist (e p) (e q) < η → dist (height A p) (height A q) < 1 / 3)
    (hnear : ∀ x : s.P.space, dist (e (D.q x)) (e (s.label x)) < ε)
    (hbudget : 2 * δ + ε ≤ η) :
    ∃ (x y : s.P.space), scalar D x.val < T.l ∧ T.u < scalar D y.val := by
  have near_pole (i : Fin 4) :
      ∃ x : s.P.space, dist (height A (pole A i)) (scalar D x.val) < 1 / 3 := by
    obtain ⟨p, hp, h₀⟩ := s.boundary_near (pole A i)
    let x : s.P.space := ⟨p, hp⟩
    have h₁ : dist p (e (s.label x)) < δ := by rw [dist_comm]; exact s.label_small x
    have h₂ : dist (e (s.label x)) (e (D.q x)) < ε := by rw [dist_comm]; exact hnear x
    have hdist := dist_triangle4 (e (pole A i)) p (e (s.label x)) (e (D.q x))
    refine ⟨x, ?_⟩
    rw [← height_q D x]
    exact hmod _ _ (by linarith)
  obtain ⟨x, hx⟩ := near_pole 1
  obtain ⟨y, hy⟩ := near_pole 0
  rw [pole_height_low, Real.dist_eq, abs_lt] at hx
  rw [pole_height_high, Real.dist_eq, abs_lt] at hy
  exact ⟨x, y, by linarith [hx.1, T.lower], by linarith [hy.2, T.upper]⟩

end RauzyN4.BingOriginalTargetSeam

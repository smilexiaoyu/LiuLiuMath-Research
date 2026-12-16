import RauzyN4.DiskSeamCoordinates
import RauzyN4.AnnularDoubleModel

/-!
An actual crossing in the derived Euclidean ball is expressed in the
actual combinatorial atlas of the closed double.  The transition is
constructed from the given coordinate map, the literal copy inclusion,
and a vertex chart.  Its source and image are open by continuity and
invariance of domain.  No transition chart or charted crossing is an
input.
-/
noncomputable section
open Set Topology Classical
open scoped Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.CoordinateAtlasCrossing
open AnnularDoubleModel

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

local notation "E3" => EuclideanSpace ℝ (Fin 3)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance : DecidableEq E := Classical.decEq _
local instance : DecidableEq (E × E × ℝ) := Classical.decEq _

private abbrev copySet (K : Geometry.SimplicialComplex ℝ E) (A : Set E) :
    Set (double 3 K).space := Subtype.val ⁻¹' (inclusion K '' A)

/-- General actual-ball transport.  Only the crossing point needs to
be in the interior of the coordinate ball; the second whole surface
may extend outside that ball. -/
theorem exists_actual_atlas_crossing
    (K N : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite N.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hNK : N.space ⊆ K.space)
    {P : Set E3} {φ : E → E3} (hφ : IsPLHomeomorphOn φ N.space P)
    {A B : Set E} (hAN : A ⊆ N.space) (hBK : B ⊆ K.space)
    {x : E} (hxN : x ∈ N.space) (hxint : φ x ∈ interior P)
    (hcross : HasPLCrossingAt (φ '' A) (φ '' (N.space ∩ B)) (φ x)) :
    letI := combinatorialChartedSpace (double 3 K)
      (isCombinatorialManifold_double_succ_succ K hK)
    ∀ y : (double 3 K).space, (y : E × E × ℝ) = inclusion K x →
      ∃ e ∈ atlas E3 (double 3 K).space, y ∈ e.source ∧
        HasPLCrossingAt (e '' (copySet K A ∩ e.source))
          (e '' (copySet K B ∩ e.source)) (e y) := by
  let _ := combinatorialChartedSpace (double 3 K)
    (isCombinatorialManifold_double_succ_succ K hK)
  intro y hy
  let L := double 3 K
  have hL : IsCombinatorialManifold 3 L := isCombinatorialManifold_double_succ_succ K hK
  let e := chartAt E3 y
  have he : e ∈ atlas E3 L.space := chart_mem_atlas E3 y
  have hye : y ∈ e.source := mem_chart_source E3 y
  obtain ⟨p, hp, hpe⟩ := mem_combinatorialChartedSpace_atlas L hL he
  let eb : (E × E × ℝ) → E3 :=
    fun z => if hz : z ∈ L.space then e ⟨z, hz⟩ else 0
  have hebval (z : L.space) : eb (z : E × E × ℝ) = e z := by
    dsimp only [eb]
    exact dif_pos z.property
  have hebPA : IsPiecewiseAffineOn eb (Subtype.val '' e.source) := by
    dsimp only [eb]
    rw [hpe]
    exact isPiecewiseAffineOn_vertexChart L hp (hL.isPLSphere_link hp)
  have hesPA : IsPiecewiseAffineOn (fun w => ((e.symm w : L.space) : E × E × ℝ))
      e.target := by
    rw [hpe]
    exact isPiecewiseAffineOn_vertexChart_symm L hp (hL.isPLSphere_link hp)
  let inv : E3 → E := Function.invFunOn φ N.space
  let j : E3 → E × E × ℝ := inclusion K ∘ inv
  have hι := inclusion_isPLHomeomorphOn K
  have hιN : IsPLHomeomorphOn (inclusion K) N.space (inclusion K '' N.space) :=
    hι.restrict (isPolyhedron_space N) hNK
  have hj : IsPLHomeomorphOn j P (inclusion K '' N.space) := hφ.symm.trans hιN
  have hjL : MapsTo j P L.space :=
    (inclusion_mapsTo_double K).comp (fun z hz => hNK (hφ.symm.bijOn.mapsTo hz))
  have hjx : j (φ x) = (y : E × E × ℝ) := by
    change inclusion K (Function.invFunOn φ N.space (φ x)) = _
    rw [hφ.bijOn.invOn_invFunOn.1 hxN, hy]
  obtain ⟨O, hO, hOsrc⟩ := isOpen_induced_iff.mp e.open_source
  let U : Set E3 := interior P ∩ j ⁻¹' O
  have hUP : U ⊆ P := inter_subset_left.trans interior_subset
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hjc : ContinuousAt j z := hj.isPiecewiseAffineOn.continuousOn.continuousAt
      (mem_interior_iff_mem_nhds.mp hz.1)
    exact Filter.inter_mem (isOpen_interior.mem_nhds hz.1) (hjc (hO.mem_nhds hz.2))
  have hxU : φ x ∈ U := by
    refine ⟨hxint, ?_⟩
    change j (φ x) ∈ O
    rw [hjx]
    have h := hye
    rw [← hOsrc] at h
    exact h
  have hmemU (z : E3) (hz : z ∈ U) :
      ∃ q : L.space, (q : E × E × ℝ) = j z ∧ q ∈ e.source := by
    let q : L.space := ⟨j z, hjL (hUP hz)⟩
    refine ⟨q, rfl, ?_⟩
    rw [← hOsrc]
    exact hz.2
  let f : E3 → E3 := eb ∘ j
  have hfPA : IsPiecewiseAffineOn f U := by
    have hh := (hebPA.comp hj.isPiecewiseAffineOn).inter_of_isOpen hU
    have hs : U ⊆ P ∩ j ⁻¹' (Subtype.val '' e.source) := by
      intro z hz
      obtain ⟨q, hq, hqs⟩ := hmemU z hz
      exact ⟨hUP hz, q, hqs, hq⟩
    rw [inter_eq_right.mpr hs] at hh
    exact hh
  have hfinj : InjOn f U := by
    intro a ha b hb hab
    obtain ⟨qa, hqa, hqas⟩ := hmemU a ha
    obtain ⟨qb, hqb, hqbs⟩ := hmemU b hb
    have heq : e qa = e qb := by
      rw [← hebval qa, ← hebval qb, hqa, hqb]
      exact hab
    exact hj.bijOn.injOn (hUP ha) (hUP hb)
      (hqa.symm.trans ((congrArg Subtype.val (e.injOn hqas hqbs heq)).trans hqb))
  let V := f '' U
  have hV : IsOpen V := invariance_of_domain_isOpen_image_of_finrank_eq
    (by simp) hU hfPA.continuousOn hfinj
  have hfval (z : E3) (hz : z ∈ U) (q : L.space)
      (hq : (q : E × E × ℝ) = j z) : f z = e q := by
    change eb (j z) = e q
    rw [← hq, hebval q]
  have hVsub : V ⊆ e.target ∩
      (fun w => ((e.symm w : L.space) : E × E × ℝ)) ⁻¹' (inclusion K '' N.space) := by
    rintro w ⟨z, hz, rfl⟩
    obtain ⟨q, hq, hqs⟩ := hmemU z hz
    rw [hfval z hz q hq]
    refine ⟨e.map_source hqs, ?_⟩
    change ((e.symm (e q) : L.space) : E × E × ℝ) ∈ inclusion K '' N.space
    rw [e.left_inv hqs, hq]
    exact hj.bijOn.mapsTo (hUP hz)
  have hfInvPA : IsPiecewiseAffineOn (Function.invFunOn f U) V := by
    have hh := (hj.symm.isPiecewiseAffineOn.comp hesPA).inter_of_isOpen hV
    rw [inter_eq_right.mpr hVsub] at hh
    refine hh.congr fun w hw => ?_
    obtain ⟨z, hz, rfl⟩ := hw
    obtain ⟨q, hq, hqs⟩ := hmemU z hz
    have hfInv : Function.invFunOn f U (f z) = z :=
      hfinj.bijOn_image.invOn_invFunOn.1 hz
    rw [hfInv]
    change z = Function.invFunOn j P ((e.symm (f z) : L.space) : E × E × ℝ)
    rw [hfval z hz q hq, e.left_inv hqs, hq,
      hj.bijOn.invOn_invFunOn.1 (hUP hz)]
  have hf : IsPLHomeomorphOn f U V := ⟨hfinj.bijOn_image, hfPA, hfInvPA⟩
  have hfx : f (φ x) = e y := by
    change eb (j (φ x)) = e y
    rw [hjx, hebval y]
  have htarget (T : Set E) (hTK : T ⊆ K.space) :
      ∀ᶠ w in 𝓝 (f (φ x)),
        w ∈ f '' (U ∩ φ '' (N.space ∩ T)) ↔
          w ∈ e '' (copySet K T ∩ e.source) := by
    filter_upwards [hV.mem_nhds (mem_image_of_mem f hxU)] with w hw
    obtain ⟨z, hz, hzw⟩ := hw
    obtain ⟨q, hq, hqs⟩ := hmemU z hz
    have hqval : (q : E × E × ℝ) = inclusion K (inv z) := hq
    have hzinv : inv z ∈ N.space := hφ.symm.bijOn.mapsTo (hUP hz)
    have hφinv : φ (inv z) = z := hφ.bijOn.invOn_invFunOn.2 (hUP hz)
    have heqw : e q = w := (hfval z hz q hq).symm.trans hzw
    constructor
    · rintro ⟨v, ⟨hvU, a, ha, hav⟩, hvw⟩
      have hvz : v = z := hfinj hvU hz (hvw.trans hzw.symm)
      have hai : a = inv z := hφ.bijOn.injOn ha.1 hzinv
        (hav.trans (hvz.trans hφinv.symm))
      refine ⟨q, ⟨?_, hqs⟩, heqw⟩
      exact ⟨inv z, hai ▸ ha.2, hqval.symm⟩
    · rintro ⟨q', ⟨⟨a, ha, haq'⟩, hq's⟩, hq'w⟩
      have hsame : q' = q := e.injOn hq's hqs (hq'w.trans heqw.symm)
      have hai : a = inv z := hι.bijOn.injOn (hTK ha) (hNK hzinv)
        (haq'.trans ((congrArg Subtype.val hsame).trans hqval))
      exact ⟨z, ⟨hz, inv z, ⟨hzinv, hai ▸ ha⟩, hφinv⟩, hzw⟩
  have hNA : N.space ∩ A = A := inter_eq_right.mpr hAN
  have hAevent : ∀ᶠ w in 𝓝 (f (φ x)),
      w ∈ f '' (U ∩ φ '' A) ↔ w ∈ e '' (copySet K A ∩ e.source) := by
    simpa only [hNA] using htarget A (hAN.trans hNK)
  have hc : HasPLCrossingAt (f '' (U ∩ φ '' A))
      (f '' (U ∩ φ '' (N.space ∩ B))) (f (φ x)) :=
    hcross.image_openPartialHomeomorph (hf.toOpenPartialHomeomorph hU hV) hfPA hxU
  have hc' := hc.congr hAevent (htarget B hBK)
  rw [hfx] at hc'
  exact ⟨e, he, hye, hc'⟩

/-- The actual seam-coordinate data supply the second local image and
the whole original carrier inclusions used by the general transport. -/
theorem from_actual_coordinates
    (K F : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite F.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hFK : F.space ⊆ K.space)
    {Q A : Set E} (C : DiskSeamCoordinates.Data K F Q)
    (hAN : A ⊆ C.neighborhood.space) {x : E} (hxN : x ∈ C.neighborhood.space)
    (hxint : C.chart x ∈ interior C.model)
    (hcross : HasPLCrossingAt (C.chart '' A) C.modelSeam.space (C.chart x)) :
    letI := combinatorialChartedSpace (double 3 K)
      (isCombinatorialManifold_double_succ_succ K hK)
    ∀ y : (double 3 K).space, (y : E × E × ℝ) = inclusion K x →
      ∃ e ∈ atlas E3 (double 3 K).space, y ∈ e.source ∧
        HasPLCrossingAt (e '' (copySet K A ∩ e.source))
          (e '' (copySet K F.space ∩ e.source)) (e y) := by
  letI : Finite C.neighborhood.faces := C.neighborhood_finite.to_subtype
  have hcross' : HasPLCrossingAt (C.chart '' A)
      (C.chart '' (C.neighborhood.space ∩ F.space)) (C.chart x) := by
    rw [C.trace_eq, ← C.modelSeam_space]
    exact hcross
  exact exists_actual_atlas_crossing K C.neighborhood hK C.neighborhood_subset
    C.chart_pl hAN hFK hxN hxint hcross'

end RauzyN4.CoordinateAtlasCrossing

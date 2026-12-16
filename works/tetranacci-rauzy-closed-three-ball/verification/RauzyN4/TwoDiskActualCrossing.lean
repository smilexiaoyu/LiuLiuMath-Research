import RauzyN4.FiniteSurfaceMap

/-!
An actual crossing of the two embedded target sheets produces the
normal double-crossing data of their actual common finite source.
The two small PL sheets and the whole nearby fiber condition are
constructed internally from compactness, injectivity and the given
raw target crossing.  No marked chart or source normalizer is input.
-/

noncomputable section
open Set Topology Classical Filter
open scoped Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.TwoDiskActualCrossing
open AnnularNormalization

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

universe u
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Three" => EuclideanSpace ℝ (Fin 3)

variable {M : Type u} [TopologicalSpace M] [ChartedSpace Three M]
  [T2Space M] [HasGroupoid M (plGroupoid 3)]

theorem double_crossing_of_two_embedded_components
    (D : FiniteSurfaceMap M) {P₀ P₁ : Set Plane}
    (hdom : D.domain = P₀ ∪ P₁) (hdis : Disjoint P₀ P₁)
    (hinj₀ : InjOn (⇑D) P₀) (hinj₁ : InjOn (⇑D) P₁)
    {e : OpenPartialHomeomorph M Three} (he : e ∈ atlas Three M)
    {y : M} (hye : y ∈ e.source)
    (hy₀ : y ∈ (⇑D) '' interior P₀) (hy₁ : y ∈ (⇑D) '' interior P₁)
    (hcross : HasPLCrossingAt
      (e '' ((⇑D) '' P₀ ∩ e.source)) (e '' ((⇑D) '' P₁ ∩ e.source)) (e y)) :
    HasPLDoubleCrossingAt (e ∘ ⇑D) (D.domain ∩ (⇑D) ⁻¹' e.source) (e y) := by
  classical
  have hP₀D : P₀ ⊆ D.domain := subset_union_left.trans hdom.symm.subset
  have hP₁D : P₁ ⊆ D.domain := subset_union_right.trans hdom.symm.subset
  obtain ⟨a, ha, hay⟩ := hy₀
  obtain ⟨b, hb, hby⟩ := hy₁
  have ha₀ : a ∈ P₀ := interior_subset ha
  have hb₁ : b ∈ P₁ := interior_subset hb
  have haD : a ∈ D.domain := hP₀D ha₀
  have hbD : b ∈ D.domain := hP₁D hb₁
  have small (P : Set Plane) (hPD : P ⊆ D.domain) (x : Plane)
      (hx : x ∈ interior P) (hxy : D x = y) :
      ∃ A : Set Plane, IsPolyhedron A ∧ A ⊆ P ∧ A ⊆ (⇑D) ⁻¹' e.source ∧ A ∈ 𝓝 x := by
    have hxD : x ∈ D.domain := hPD (interior_subset hx)
    have hDn : D.domain ∈ 𝓝 x := Filter.mem_of_superset
      (mem_interior_iff_mem_nhds.mp hx) hPD
    have hcont : ContinuousAt (⇑D) x := (D.continuousOn x hxD).continuousAt hDn
    have hn : interior P ∩ (⇑D) ⁻¹' e.source ∈ 𝓝 x :=
      Filter.inter_mem (isOpen_interior.mem_nhds hx)
        (hcont.preimage_mem_nhds (hxy.symm ▸ e.open_source.mem_nhds hye))
    obtain ⟨Z, hZ, hZcard, -, hZU, hZn⟩ :=
      exists_affineIndependent_openSimplex_subset (n := 1) (by simp) x hn
    have hZball : IsPLBall 2 (convexHull ℝ (Z : Set Plane)) :=
      isPLBall_convexHull_of_affineIndependent Z hZ hZcard
    exact ⟨convexHull ℝ (Z : Set Plane), hZball.isPolyhedron,
      fun z hz => interior_subset (hZU hz).1, fun z hz => (hZU hz).2, hZn⟩
  obtain ⟨A, hA, hA₀, hAs, hAn⟩ := small P₀ hP₀D a ha hay
  obtain ⟨B, hB, hB₁, hBs, hBn⟩ := small P₁ hP₁D b hb hby
  have haA : a ∈ A := mem_of_mem_nhds hAn
  have hbB : b ∈ B := mem_of_mem_nhds hBn
  have hAD : A ⊆ D.domain := hA₀.trans hP₀D
  have hBD : B ⊆ D.domain := hB₁.trans hP₁D
  have hAB : Disjoint A B := hdis.mono hA₀ hB₁
  have hfiber : D.domain ∩ (⇑D) ⁻¹' {y} = {a, b} := by
    apply Subset.antisymm
    · rintro x ⟨hx, hxy⟩
      rcases hdom.subset hx with hx₀ | hx₁
      · exact Or.inl (hinj₀ hx₀ ha₀ (hxy.trans hay.symm))
      · exact Or.inr (hinj₁ hx₁ hb₁ (hxy.trans hby.symm))
    · rintro x (rfl | rfl)
      · exact ⟨haD, hay⟩
      · exact ⟨hbD, hby⟩
  have hcover : ∀ᶠ z in 𝓝 y, D.domain ∩ (⇑D) ⁻¹' {z} ⊆ A ∪ B :=
    eventually_preimage_subset_union_of_fiber_eq_pair (⇑D)
      D.domainData.isPolyhedron.isCompact D.continuousOn hfiber
      (mem_nhdsWithin_of_mem_nhds hAn) (mem_nhdsWithin_of_mem_nhds hBn)
  have hcover' : ∀ᶠ z in 𝓝 (e y), D.domain ∩ (⇑D) ⁻¹' {e.symm z} ⊆ A ∪ B := by
    have h₀ : ∀ᶠ z in 𝓝 (e.symm (e y)), D.domain ∩ (⇑D) ⁻¹' {z} ⊆ A ∪ B := by
      simpa only [e.left_inv hye] using hcover
    exact (e.continuousAt_symm (e.map_source hye)).tendsto.eventually h₀
  have hchartCover : ∀ᶠ z in 𝓝 (e y),
      (D.domain ∩ (⇑D) ⁻¹' e.source) ∩ (e ∘ ⇑D) ⁻¹' {z} ⊆ A ∪ B := by
    filter_upwards [hcover', e.open_target.mem_nhds (e.map_source hye)] with z hz hzt
    rintro x ⟨hx, hxz⟩
    have hval : D x = e.symm z := e.injOn hx.2 (e.map_target hzt)
      (hxz.trans (e.right_inv hzt).symm)
    exact hz ⟨hx.1, hval⟩
  have hnear₀ : ∀ᶠ z in 𝓝 (e y),
      z ∈ e '' ((⇑D) '' P₀ ∩ e.source) ↔ z ∈ (e ∘ ⇑D) '' A := by
    filter_upwards [hchartCover] with z hz
    constructor
    · rintro ⟨w, ⟨⟨x, hx₀, hxw⟩, hws⟩, hwz⟩
      have hxsrc : D x ∈ e.source := hxw.symm ▸ hws
      have hxe : (e ∘ ⇑D) x = z := (congrArg e hxw).trans hwz
      have hxA : x ∈ A := (hz ⟨⟨hP₀D hx₀, hxsrc⟩, hxe⟩).resolve_right
        (fun hxB => disjoint_left.mp hdis hx₀ (hB₁ hxB))
      exact ⟨x, hxA, hxe⟩
    · rintro ⟨x, hx, hxz⟩
      exact ⟨D x, ⟨mem_image_of_mem (⇑D) (hA₀ hx), hAs hx⟩, hxz⟩
  have hnear₁ : ∀ᶠ z in 𝓝 (e y),
      z ∈ e '' ((⇑D) '' P₁ ∩ e.source) ↔ z ∈ (e ∘ ⇑D) '' B := by
    filter_upwards [hchartCover] with z hz
    constructor
    · rintro ⟨w, ⟨⟨x, hx₁, hxw⟩, hws⟩, hwz⟩
      have hxsrc : D x ∈ e.source := hxw.symm ▸ hws
      have hxe : (e ∘ ⇑D) x = z := (congrArg e hxw).trans hwz
      have hxB : x ∈ B := (hz ⟨⟨hP₁D hx₁, hxsrc⟩, hxe⟩).resolve_left
        (fun hxA => disjoint_left.mp hdis (hA₀ hxA) hx₁)
      exact ⟨x, hxB, hxe⟩
    · rintro ⟨x, hx, hxz⟩
      exact ⟨D x, ⟨mem_image_of_mem (⇑D) (hB₁ hx), hBs hx⟩, hxz⟩
  have hemax : e ∈ (plGroupoid 3).maximalAtlas M :=
    StructureGroupoid.subset_maximalAtlas _ he
  have hinjA : InjOn (e ∘ ⇑D) A := fun x hx z hz h =>
    hinj₀ (hA₀ hx) (hA₀ hz) (e.injOn (hAs hx) (hAs hz) h)
  have hinjB : InjOn (e ∘ ⇑D) B := fun x hx z hz h =>
    hinj₁ (hB₁ hx) (hB₁ hz) (e.injOn (hBs hx) (hBs hz) h)
  have hfA : IsPLHomeomorphOn (e ∘ ⇑D) A ((e ∘ ⇑D) '' A) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hA
      (D.isPiecewiseAffineOn_chart_comp hemax hA hAD hAs) hinjA.bijOn_image
  have hfB : IsPLHomeomorphOn (e ∘ ⇑D) B ((e ∘ ⇑D) '' B) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hB
      (D.isPiecewiseAffineOn_chart_comp hemax hB hBD hBs) hinjB.bijOn_image
  exact ⟨a, b, A, B, haA, hbB, congrArg e hay, congrArg e hby,
    (fun x hx => ⟨hAD hx, hAs hx⟩), (fun x hx => ⟨hBD hx, hBs hx⟩), hAB,
    mem_nhdsWithin_of_mem_nhds hAn, mem_nhdsWithin_of_mem_nhds hBn,
    hfA, hfB, hcross.congr hnear₀ hnear₁, hchartCover⟩

end RauzyN4.TwoDiskActualCrossing

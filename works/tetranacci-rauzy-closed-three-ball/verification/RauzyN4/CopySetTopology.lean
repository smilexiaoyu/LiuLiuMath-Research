import RauzyN4.SeamPatchOpenRegion

/-! Exact topology of subsets of the literal second copy in the
closed double, and transport of actual image germs through a chart. -/

noncomputable section
open Set Topology Classical Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.CopySetTopology
open AnnularDoubleModel SeamPatchOpenRegion

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem copySet_mono (N : Geometry.SimplicialComplex ℝ E)
    {A B : Set E} (h : A ⊆ B) : copySet N A ⊆ copySet N B :=
  preimage_mono (image_mono h)

theorem mem_copySet_iff
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    {A : Set E} (hAN : A ⊆ N.space) {x : E} (hxN : x ∈ N.space)
    {y : (double 3 N).space} (hy : (y : E × E × ℝ) = inclusion N x) :
    y ∈ copySet N A ↔ x ∈ A := by
  constructor
  · rintro ⟨a, ha, hay⟩
    have hax : a = x := (inclusion_isPLHomeomorphOn N).bijOn.injOn
      (hAN ha) hxN (hay.trans hy)
    exact hax ▸ ha
  · intro hx
    exact ⟨x, hx, hy.symm⟩

theorem copySet_inter
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    {A B : Set E} (hAN : A ⊆ N.space) (hBN : B ⊆ N.space) :
    copySet N (A ∩ B) = copySet N A ∩ copySet N B := by
  apply Subset.antisymm
  · rintro y ⟨a, ⟨ha, hb⟩, hay⟩
    exact ⟨⟨a, ha, hay⟩, ⟨a, hb, hay⟩⟩
  · rintro y ⟨⟨a, ha, hay⟩, ⟨b, hb, hby⟩⟩
    have hab : a = b := (inclusion_isPLHomeomorphOn N).bijOn.injOn
      (hAN ha) (hBN hb) (hay.trans hby.symm)
    exact ⟨a, ⟨ha, hab.symm ▸ hb⟩, hay⟩

theorem copySet_subset_iff
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    {A B : Set E} (hAN : A ⊆ N.space) (hBN : B ⊆ N.space) :
    copySet N A ⊆ copySet N B ↔ A ⊆ B := by
  constructor
  · intro h x hx
    let y : (double 3 N).space := ⟨inclusion N x, inclusion_mapsTo_double N (hAN hx)⟩
    exact (mem_copySet_iff N hBN (hAN hx) (y := y) rfl).mp (h ⟨x, hx, rfl⟩)
  · exact copySet_mono N

theorem copySet_eq_iff
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    {A B : Set E} (hAN : A ⊆ N.space) (hBN : B ⊆ N.space) :
    copySet N A = copySet N B ↔ A = B := by
  constructor
  · intro h
    exact Subset.antisymm ((copySet_subset_iff N hAN hBN).mp h.subset)
      ((copySet_subset_iff N hBN hAN).mp h.symm.subset)
  · intro h
    rw [h]

theorem copySet_disjoint_iff
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    {A B : Set E} (hAN : A ⊆ N.space) (hBN : B ⊆ N.space) :
    Disjoint (copySet N A) (copySet N B) ↔ Disjoint A B := by
  constructor
  · intro h
    apply disjoint_left.mpr
    intro x hxA hxB
    let y : (double 3 N).space := ⟨inclusion N x, inclusion_mapsTo_double N (hAN hxA)⟩
    have hyA : y ∈ copySet N A := ⟨x, hxA, rfl⟩
    have hyB : y ∈ copySet N B := ⟨x, hxB, rfl⟩
    exact disjoint_left.mp h hyA hyB
  · intro h
    apply disjoint_left.mpr
    rintro y ⟨a, ha, hay⟩ ⟨b, hb, hby⟩
    have hab : a = b := (inclusion_isPLHomeomorphOn N).bijOn.injOn
      (hAN ha) (hBN hb) (hay.trans hby.symm)
    exact disjoint_left.mp h ha (hab.symm ▸ hb)

theorem isClopen_pullback_copySet
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    {A B : Set E} (hAN : A ⊆ N.space) (hBN : B ⊆ N.space)
    (h : IsClopen (((↑) : copySet N A → (double 3 N).space) ⁻¹' copySet N B)) :
    IsClopen (((↑) : A → E) ⁻¹' B) := by
  let j : A → copySet N A := fun x =>
    ⟨⟨inclusion N x, inclusion_mapsTo_double N (hAN x.property)⟩, ⟨x, x.property, rfl⟩⟩
  have hc : Continuous (fun x : A => inclusion N x) :=
    continuousOn_iff_continuous_domRestrict.mp
      ((inclusion_isPLHomeomorphOn N).isPiecewiseAffineOn.continuousOn.mono hAN)
  have hj : Continuous j := (hc.subtype_mk _).subtype_mk _
  have heq : j ⁻¹' (((↑) : copySet N A → (double 3 N).space) ⁻¹' copySet N B) =
      (((↑) : A → E) ⁻¹' B) := by
    ext x
    exact mem_copySet_iff N hBN (hAN x.property) rfl
  rw [← heq]
  exact h.preimage hj

section Charts

variable {M H : Type*} [TopologicalSpace M] [TopologicalSpace H]

theorem chart_image_germ
    (e : OpenPartialHomeomorph M H) {y : M} (hy : y ∈ e.source)
    {A B : Set M} (h : ∀ᶠ z in 𝓝 y, z ∈ A ↔ z ∈ B) :
    ∀ᶠ z in 𝓝 (e y),
      z ∈ e '' (A ∩ e.source) ↔ z ∈ e '' (B ∩ e.source) := by
  have h' : ∀ᶠ z in 𝓝 (e y), e.symm z ∈ A ↔ e.symm z ∈ B := by
    have h₀ : ∀ᶠ z in 𝓝 (e.symm (e y)), z ∈ A ↔ z ∈ B := by
      simpa only [e.left_inv hy] using h
    exact (e.continuousAt_symm (e.map_source hy)).tendsto.eventually h₀
  have himage (T : Set M) {z : H} (hz : z ∈ e.target) :
      z ∈ e '' (T ∩ e.source) ↔ e.symm z ∈ T := by
    constructor
    · rintro ⟨w, ⟨hwT, hws⟩, hwz⟩
      have heq : w = e.symm z := e.injOn hws (e.map_target hz)
        (hwz.trans (e.right_inv hz).symm)
      exact heq ▸ hwT
    · intro hzT
      exact ⟨e.symm z, ⟨hzT, e.map_target hz⟩, e.right_inv hz⟩
  filter_upwards [h', e.open_target.mem_nhds (e.map_source hy)] with z hz hzt
  exact (himage A hzt).trans (hz.trans (himage B hzt).symm)

end Charts

end RauzyN4.CopySetTopology

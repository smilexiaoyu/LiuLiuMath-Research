import RauzyN4.BingBarycentricThreeColorCores
import RauzyN4.BingFiniteColoredCompactOpenSeparation
import RauzyN4.BingTwoCoordinateMetricControl
import DifferentialGeometry.Topology.PiecewiseLinear.LinkDimension

/-!
Research candidate; native elaboration and foundation audit are pending.

An embedded finite PL two-sphere supplies a finite cover of its entire
image by compact cores in exactly three available colors. Same-color
cores have disjoint ambient open neighborhoods; all these neighborhoods
are small in both specified ambient coordinates.

The proof constructs the subdivision from an actual metric open cover.
The vendor closed-star subdivision theorem pays the finite Lebesgue
number and small mesh. The three-color core theorem then constructs
continuous barycentric coordinates and pays the same-color separation.
-/

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingEmbeddedPLSphereThreeColorCover

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000

/-- Produce an actual finite three-color ambient working cover from an
embedding of a finite PL two-sphere, at any positive coordinate scale. -/
theorem exists_three_color_compact_open_cover
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type*} [NormedAddCommGroup X]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLSphere 2 K.space)
    (e : C(K.space, X)) (he : IsEmbedding e) (h : X ≃ₜ X)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ (n : ℕ) (color : Fin n → Fin 3) (C U : Fin n → Set X),
      (∀ i, IsCompact (C i) ∧ C i ⊆ range e ∧ C i ⊆ U i ∧
        IsOpen (U i) ∧ Metric.diam (U i) < epsilon ∧
        Metric.diam (h.symm '' U i) < epsilon ∧
        ∀ x ∈ U i, ∀ y ∈ U i,
          dist x y < epsilon ∧ dist (h.symm x) (h.symm y) < epsilon) ∧
      range e = ⋃ i, C i ∧
      ∀ i j, i ≠ j → color i = color j → Disjoint (U i) (U j) := by
  classical
  have hsmall (q : K.space) : ∃ V : Set X,
      IsOpen V ∧ e q ∈ V ∧ V ⊆ univ ∧
      ∀ P : Set X, P ⊆ V →
        Metric.diam P < epsilon ∧ Metric.diam (h.symm '' P) < epsilon :=
    BingTwoCoordinateMetricControl.exists_open_neighborhood_controlling_two_diameters
      h isOpen_univ (mem_univ (e q)) hepsilon
  choose Omega hOmega hpoint _hOmegaUniv hdiam using hsmall
  let f : E → X := fun x => if hx : x ∈ K.space then e ⟨x, hx⟩ else 0
  have hfval (x : K.space) : f x.val = e x := by
    simp only [f, dif_pos x.property]
  have hres : K.space.domRestrict f = e := by
    funext x
    exact hfval x
  have hf : ContinuousOn f K.space := by
    rw [continuousOn_iff_continuous_domRestrict, hres]
    exact e.continuous
  let W : K.space → Set E := fun q => f ⁻¹' Omega q
  have hW (q : K.space) : IsOpen ((Subtype.val : K.space → E) ⁻¹' W q) := by
    have heq : (Subtype.val : K.space → E) ⁻¹' W q = e ⁻¹' Omega q := by
      ext x
      change f x.val ∈ Omega q ↔ e x ∈ Omega q
      rw [hfval]
    rw [heq]
    exact (hOmega q).preimage e.continuous
  have hWcover : K.space ⊆ ⋃ q, W q := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    change f x ∈ Omega ⟨x, hx⟩
    rw [hfval ⟨x, hx⟩]
    exact hpoint ⟨x, hx⟩
  obtain ⟨R, hR, hRfinite, hstars⟩ :=
    exists_isSubdivision_closedStars_subset_cover K W hW hWcover
  letI : Finite R.faces := hRfinite.to_subtype
  have hRsphere : IsPLSphere 2 R.space := hR.space_eq.symm ▸ hK
  have hRcard : ∀ s ∈ R.faces, s.card ≤ 3 :=
    fun s hs => card_le_of_isPLSphere R hRsphere hs
  obtain ⟨color, A, O, hA, hcover, hdis⟩ :=
    BingBarycentricThreeColorCores.exists_three_color_compact_cores_subordinate_to_closed_stars
      R hRcard
  have hselect : ∀ s : R.faces, ∃ q : K.space,
      (⋃ v ∈ s.val, closedStar R v) ⊆ W q :=
    fun s => hstars s.val s.property
  choose q hq using hselect
  have hAK (s : R.faces) : A s ⊆ K.space :=
    (hA s).2.1.trans hR.space_eq.subset
  let C : R.faces → Set X := fun s => f '' A s
  have hCcompact (s : R.faces) : IsCompact (C s) :=
    (hA s).1.image_of_continuousOn (hf.mono (hAK s))
  have hCrange (s : R.faces) : C s ⊆ range e := by
    rintro y ⟨x, hx, rfl⟩
    exact ⟨⟨x, hAK s hx⟩, (hfval ⟨x, hAK s hx⟩).symm⟩
  have hCOmega (s : R.faces) : C s ⊆ Omega (q s) := by
    rintro y ⟨x, hx, rfl⟩
    exact hq s ((hA s).2.2.2.2.2 ((hA s).2.2.1 hx))
  have hCdis (s t : R.faces) (hne : s ≠ t) (hc : color s = color t) :
      Disjoint (C s) (C t) := by
    apply disjoint_left.mpr
    rintro y ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
    have habE : e ⟨a, hAK s ha⟩ = e ⟨b, hAK t hb⟩ := by
      rw [← hfval ⟨a, hAK s ha⟩, ← hfval ⟨b, hAK t hb⟩]
      exact hba.symm
    have hab : a = b :=
      congrArg (Subtype.val : K.space → E) (he.injective habE)
    subst b
    exact disjoint_left.mp (hdis s t hne hc) ((hA s).2.2.1 ha) ((hA t).2.2.1 hb)
  obtain ⟨U, hUopen, hCU, hUOmega, hUdis⟩ :=
    BingFiniteColoredCompactOpenSeparation.exists_same_color_disjoint_open_refinement
      color C hCcompact hCdis (fun s => Omega (q s)) (fun s => hOmega (q s)) hCOmega
  have hpairs (s : R.faces) (x : X) (hx : x ∈ U s) (y : X) (hy : y ∈ U s) :
      dist x y < epsilon ∧ dist (h.symm x) (h.symm y) < epsilon := by
    have hpairU : ({x, y} : Set X) ⊆ U s := by
      rintro z (rfl | rfl)
      · exact hx
      · exact hy
    have hd := hdiam (q s) ({x, y} : Set X) (hpairU.trans (hUOmega s))
    simpa only [image_insert_eq, image_singleton, Metric.diam_pair] using hd
  have hCcover : range e = ⋃ s, C s := by
    apply Subset.antisymm
    · rintro y ⟨x, rfl⟩
      have hxR : x.val ∈ R.space := hR.space_eq.symm.subset x.property
      rw [hcover] at hxR
      obtain ⟨s, hs⟩ := mem_iUnion.mp hxR
      exact mem_iUnion.mpr ⟨s, x.val, hs, hfval x⟩
    · intro y hy
      obtain ⟨s, hs⟩ := mem_iUnion.mp hy
      exact hCrange s hs
  letI : Fintype R.faces := Fintype.ofFinite R.faces
  let enum : Fin (Fintype.card R.faces) ≃ R.faces := (Fintype.equivFin R.faces).symm
  refine ⟨Fintype.card R.faces, color ∘ enum, C ∘ enum, U ∘ enum, ?_, ?_, ?_⟩
  · intro i
    have hd := hdiam (q (enum i)) (U (enum i)) (hUOmega (enum i))
    exact ⟨hCcompact (enum i), hCrange (enum i), hCU (enum i), hUopen (enum i),
      hd.1, hd.2, hpairs (enum i)⟩
  · rw [hCcover]
    ext x
    constructor
    · intro hx
      obtain ⟨s, hs⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨enum.symm s, by simpa only [Function.comp_apply,
        Equiv.apply_symm_apply] using hs⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨enum i, hi⟩
  · intro i j hij hc
    exact hUdis (enum i) (enum j) (fun heq => hij (enum.injective heq)) hc

end RauzyN4.BingEmbeddedPLSphereThreeColorCover

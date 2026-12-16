import RauzyN4.BingClosedCellSuccessor
import DifferentialGeometry.Topology.PiecewiseLinear.PolytopeSection
import DifferentialGeometry.Topology.PiecewiseLinear.SphericalDiskComplement
import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition
import DifferentialGeometry.Topology.SlabBoundary

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingBisectedTerminalCells
set_option autoImplicit false
set_option Elab.async false

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Tri := Fin 3 → ℝ

/-- An affine section through an interior point of a convex body has exactly
the ambient body's interior as its relative interior in the section plane. -/
theorem interior_section_preimage {P : Set E} (hP : Convex ℝ P)
    (e : Plane →ᵃ[ℝ] E) {a : Plane} (ha : e a ∈ interior P) :
    interior (e ⁻¹' P) = e ⁻¹' interior P := by
  refine Subset.antisymm ?_ (preimage_interior_subset_interior_preimage
    e.continuous_of_finiteDimensional)
  intro y hy
  have h := AffineMap.lineMap_apply_one (k := ℝ) a y
  obtain ⟨t, ht1, ht⟩ := AffineMap.lineMap_continuous.tendsto' _ _ h |>.eventually_mem
    (mem_interior_iff_mem_nhds.mp hy) |>.exists_gt
  apply hP.openSegment_interior_self_subset_interior ha (show e (AffineMap.lineMap a y t) ∈ P from ht)
  rw [← image_openSegment]
  refine ⟨y,?_,rfl⟩
  nth_rw 1 [← AffineMap.lineMap_apply_zero (k := ℝ) a y, ← image_openSegment]
  exact ⟨1, Ioo_subset_openSegment ⟨zero_lt_one,ht1⟩,h⟩

theorem affine_section_chart {P : Set E} (hP : IsHPolytope P)
    (L : E →L[ℝ] ℝ) (p : E) (hp : p ∈ interior P)
    (e : Plane →ᵃ[ℝ] E) (π : E →ₗ[ℝ] Plane) (he : Function.LeftInverse π e)
    (hfix : ∀ x, e (π x) = x ↔ L x = L p) (hlevel : ∀ y, L (e y) = L p) :
    IsPLBall 2 (e ⁻¹' P) ∧
    IsPLHomeomorphOn e (e ⁻¹' P) (P ∩ {x | L x = L p}) ∧
    e '' frontier (e ⁻¹' P) = frontier P ∩ {x | L x = L p} := by
  have hpp := (hfix p).mpr rfl
  have hQ := hP.preimage_affineMap_of_injective e he.injective
  have hI := interior_section_preimage hP.convex e (hpp.symm ▸ hp : e (π p) ∈ interior P)
  have hi : π p ∈ interior (e ⁻¹' P) := by
    rw [hI]
    change e (π p) ∈ interior P
    rw [hpp]
    exact hp
  refine ⟨by simpa using hQ.isPLBall ⟨_,hi⟩, ?_, ?_⟩
  · apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hQ.isPolyhedron
      ((isPiecewiseAffineOn_of_affine e isOpen_univ).mono_of_isPolyhedron hQ.isPolyhedron (subset_univ _))
    exact ⟨fun y hy => ⟨hy,hlevel y⟩,he.injective.injOn,fun x hx =>
      ⟨π x,by change e (π x) ∈ P; rw [(hfix x).mpr hx.2]; exact hx.1,(hfix x).mpr hx.2⟩⟩
  · rw [frontier,hQ.isCompact.isClosed.closure_eq,hI,frontier,hP.isCompact.isClosed.closure_eq]
    apply Subset.antisymm
    · rintro _ ⟨y,hy,rfl⟩
      exact ⟨hy,hlevel _⟩
    · intro x hx
      obtain ⟨hx,hℓ⟩ := hx
      have heq := (hfix x).mpr hℓ
      refine ⟨π x,?_,heq⟩
      change e (π x) ∈ P ∧ e (π x) ∉ interior P
      rw [heq]
      exact hx

theorem isPLBall_lower_cut {P : Set E} (hP : IsHPolytope P)
    (L : E →L[ℝ] ℝ) (hL : L ≠ 0) {p : E} (hp : p ∈ interior P) :
    IsPLBall 3 (P ∩ L ⁻¹' Iic (L p)) := by
  have hLin : L.toLinearMap ≠ 0 := fun h => hL (by ext x; exact LinearMap.congr_fun h x)
  have ho : IsOpenMap L := L.toLinearMap.isOpenMap_of_finiteDimensional (LinearMap.surjective hLin)
  have hev : ∀ᶠ u in 𝓝 (L p), u ∈ L '' interior P :=
    (ho _ isOpen_interior).mem_nhds (mem_image_of_mem L hp)
  obtain ⟨u,hu,hu'⟩ := hev.exists_lt
  obtain ⟨x,hx,rfl⟩ := hu'
  have hi : x ∈ interior (P ∩ L ⁻¹' Iic (L p)) := by
    rw [interior_inter, ← ho.preimage_interior_eq_interior_preimage L.continuous, interior_Iic]
    exact ⟨hx,hu⟩
  have hcut := hP.inter_affine_le L.toLinearMap.toAffineMap (L p)
  have eq : P ∩ {x | L.toLinearMap.toAffineMap x ≤ L p} = P ∩ L ⁻¹' Iic (L p) := by
    ext y
    rfl
  rw [eq] at hcut
  simpa only [finrank_euclideanSpace,Fintype.card_fin] using hcut.isPLBall ⟨x,hi⟩

/-- In the cut ball's boundary sphere the flat section is a disk. Its closed
complement is the whole curved cap, and the two disks have the same rim. -/
theorem cap_chart {P : Set E} (hP : IsHPolytope P)
    (L : E →L[ℝ] ℝ) (hL : L ≠ 0) {p : E} (hp : p ∈ interior P)
    {q : Tri → E} (hq : IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) (P ∩ {x | L x = L p}))
    (hqJ : q '' stdSimplexBoundary 2 = frontier P ∩ {x | L x = L p}) :
    ∃ r : Tri → E, IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) (frontier P ∩ L ⁻¹' Iic (L p)) ∧
      r '' stdSimplexBoundary 2 = frontier P ∩ {x | L x = L p} := by
  let D := P ∩ {x | L x = L p}
  let V := P ∩ L ⁻¹' Iic (L p)
  have hb := isPLBall_lower_cut hP L hL hp
  have hS : IsPLSphere 2 (frontier V) := hb.isPLSphere_frontier
  have hfr : frontier V = (frontier P ∩ L ⁻¹' Iic (L p)) ∪ D :=
    frontier_inter_preimage_Iic_of_ne_zero hP.isCompact.isClosed L hL _
  have hDS : D ⊆ frontier V := hfr.symm ▸ subset_union_right
  have hD : IsPLBall 2 D := ⟨q,hq⟩
  have heq : closure (frontier V \ D) = frontier P ∩ L ⁻¹' Iic (L p) := by
    rw [hS.closure_sdiff_eq_sdiff_image_stdSimplexBoundary hq hDS,hqJ,hfr]
    ext x
    simp only [D,mem_inter_iff,mem_union,mem_preimage,mem_Iic,mem_ofPred_eq,mem_sdiff]
    by_cases h : L x = L p
    · simp [h]
      tauto
    · tauto
  obtain ⟨r,hr⟩ := hS.isPLBall_closure_sdiff hD hDS
  have hrJ := hS.image_stdSimplexBoundary_complement hD hDS hr
  rw [heq] at hr hrJ
  refine ⟨r,hr,hrJ.trans ?_⟩
  ext x
  constructor
  · exact fun hx => ⟨hx.1.1,hx.2.2⟩
  · exact fun hx => ⟨⟨hx.1,hx.2.le⟩,hP.isCompact.isClosed.frontier_subset hx.1,hx.2⟩

end RauzyN4.BingBisectedTerminalCells

import RauzyN4.WalledDiskPrism
import RauzyN4.SetPrismProductTopology

/-!
The exact topological products of the actual marked spanning-disk
prism.  The square-to-disk homeomorphism and the outer cut's closed
side, cover and two-end trace are internal.  The horizontal products
commute pointwise with their original inclusions into the carrier.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.WalledDiskPrismTopology

open WalledSurfaceCobordism WalledDiskPrism

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

local instance : DecidableEq E3 := Classical.decEq _

variable {D : WalledSurfaceCobordism.Data} {A : Set E3} {γ : ℝ → E3}
  {B : WalledArcBoundary.Data D A γ} {Q : WalledArcDiskMarking.Data D B}

def squareHomeomorph (Q : WalledArcDiskMarking.Data D B) :
    (unitInterval × unitInterval) ≃ₜ Disk :=
  (Homeomorph.Set.prod I I).symm.trans (square_parameter Q).homeomorph

def normalProduct (P : WalledDiskPrism.Data Q) : (Disk × unitInterval) ≃ₜ
    (((↑) : D.carrier.space → E3) ⁻¹' P.outer.neighborhood.space) :=
  SetPrismProductTopology.productWithinHomeomorph P.normal_product P.normal_subset

def earlyProduct (P : WalledDiskPrism.Data Q) : (unitInterval × unitInterval) ≃ₜ
    (((↑) : D.early.space → E3) ⁻¹' P.earlyRegion) :=
  SetPrismProductTopology.productWithinHomeomorph P.early_product P.early_subset

def lateProduct (P : WalledDiskPrism.Data Q) : (unitInterval × unitInterval) ≃ₜ
    (((↑) : D.late.space → E3) ⁻¹' P.lateRegion) :=
  SetPrismProductTopology.productWithinHomeomorph P.late_product P.late_subset

def normalComplement (P : WalledDiskPrism.Data Q) : Set D.carrier.space :=
  ((↑) : D.carrier.space → E3) ⁻¹' P.outer.remainder.space

def earlyComplement (P : WalledDiskPrism.Data Q) : Set D.early.space :=
  ((↑) : D.early.space → E3) ⁻¹' P.outer.remainder.space

def lateComplement (P : WalledDiskPrism.Data Q) : Set D.late.space :=
  ((↑) : D.late.space → E3) ⁻¹' P.outer.remainder.space

theorem normal_complement_closed (P : WalledDiskPrism.Data Q) : IsClosed (normalComplement P) := by
  letI : Finite P.outer.remainder.faces := P.outer.finite_remainder.to_subtype
  exact (isPolyhedron_space P.outer.remainder).isClosed.preimage continuous_subtype_val

theorem early_complement_closed (P : WalledDiskPrism.Data Q) : IsClosed (earlyComplement P) := by
  letI : Finite P.outer.remainder.faces := P.outer.finite_remainder.to_subtype
  exact (isPolyhedron_space P.outer.remainder).isClosed.preimage continuous_subtype_val

theorem late_complement_closed (P : WalledDiskPrism.Data Q) : IsClosed (lateComplement P) := by
  letI : Finite P.outer.remainder.faces := P.outer.finite_remainder.to_subtype
  exact (isPolyhedron_space P.outer.remainder).isClosed.preimage continuous_subtype_val

theorem normal_complement_cover (P : WalledDiskPrism.Data Q) :
    normalComplement P ∪ (((↑) : D.carrier.space → E3) ⁻¹' P.outer.neighborhood.space) = univ := by
  apply Subset.antisymm (subset_univ _)
  intro x _
  rcases P.outer.cover.symm.subset x.property with hW | hR
  · exact Or.inr hW
  · exact Or.inl hR

private theorem cap0_eq_image (P : WalledDiskPrism.Data Q) :
    P.outer.cap0 = P.normalMap '' (Disk ×ˢ {(0 : ℝ)}) := by
  have hmap (x : Fin 3 → ℝ) (hx : x ∈ Disk) :
      P.normalMap (x, 0) = P.outer.cap0Map x := by
    change P.outer.prismMap (x, 2 * 0 - 1) = _
    rw [show (2 : ℝ) * 0 - 1 = -1 by ring]
    exact (P.outer.cap0_parameter x hx).symm
  apply Subset.antisymm
  · intro x hx
    obtain ⟨z, hz, hzx⟩ := P.outer.cap0_product.bijOn.surjOn hx
    exact ⟨(z, 0), ⟨hz, rfl⟩, (hmap z hz).trans hzx⟩
  · rintro x ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
    have ht0 : t = 0 := ht
    rw [ht0, hmap z hz]
    exact P.outer.cap0_product.bijOn.mapsTo hz

private theorem cap1_eq_image (P : WalledDiskPrism.Data Q) :
    P.outer.cap1 = P.normalMap '' (Disk ×ˢ {(1 : ℝ)}) := by
  have hmap (x : Fin 3 → ℝ) (hx : x ∈ Disk) :
      P.normalMap (x, 1) = P.outer.cap1Map x := by
    change P.outer.prismMap (x, 2 * 1 - 1) = _
    rw [show (2 : ℝ) * 1 - 1 = 1 by ring]
    exact (P.outer.cap1_parameter x hx).symm
  apply Subset.antisymm
  · intro x hx
    obtain ⟨z, hz, hzx⟩ := P.outer.cap1_product.bijOn.surjOn hx
    exact ⟨(z, 1), ⟨hz, rfl⟩, (hmap z hz).trans hzx⟩
  · rintro x ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
    have ht1 : t = 1 := ht
    rw [ht1, hmap z hz]
    exact P.outer.cap1_product.bijOn.mapsTo hz

theorem outer_seam (P : WalledDiskPrism.Data Q) :
    P.outer.neighborhood.space ∩ P.outer.remainder.space =
      P.normalMap '' (Disk ×ˢ ({0, 1} : Set ℝ)) := by
  rw [P.outer.seam, cap0_eq_image P, cap1_eq_image P,
    ← image_union, ← prod_union, singleton_union]

theorem normal_mem_remainder_iff (P : WalledDiskPrism.Data Q)
    {x : Fin 3 → ℝ} (hx : x ∈ Disk) {t : ℝ} (ht : t ∈ I) :
    P.normalMap (x, t) ∈ P.outer.remainder.space ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro hR
    obtain ⟨p, hp, he⟩ := (outer_seam P).subset
      ⟨P.normal_product.bijOn.mapsTo ⟨hx, ht⟩, hR⟩
    have hpI : p.2 ∈ I := by
      rcases hp.2 with h0 | h1
      · exact (show p.2 = 0 from h0).symm ▸ (by norm_num : (0 : ℝ) ∈ I)
      · exact (show p.2 = 1 from h1).symm ▸ (by norm_num : (1 : ℝ) ∈ I)
    have hpt : p = (x, t) := P.normal_product.bijOn.injOn ⟨hp.1, hpI⟩ ⟨hx, ht⟩ he
    have hends : p.2 = 0 ∨ p.2 = 1 := hp.2
    rw [hpt] at hends
    exact hends
  · intro h
    exact ((outer_seam P).symm.subset ⟨(x, t), ⟨hx, h⟩, rfl⟩).2

theorem normal_complement_ends (P : WalledDiskPrism.Data Q) (p : Disk × unitInterval) :
    (normalProduct P p : D.carrier.space) ∈ normalComplement P ↔ p.2 = 0 ∨ p.2 = 1 := by
  change P.normalMap (p.1.val, p.2.val) ∈ P.outer.remainder.space ↔ _
  rw [normal_mem_remainder_iff P p.1.property p.2.property]
  constructor
  · exact fun h => h.elim (fun h => Or.inl (Subtype.ext h)) (fun h => Or.inr (Subtype.ext h))
  · exact fun h => h.elim (fun h => Or.inl (congrArg Subtype.val h))
      (fun h => Or.inr (congrArg Subtype.val h))

theorem early_product_commutes (P : WalledDiskPrism.Data Q) (p : unitInterval × unitInterval) :
    ContinuousMap.inclusion D.early_subset (earlyProduct P p) =
      (normalProduct P (squareHomeomorph Q (p.1, 0), p.2) : D.carrier.space) := by
  apply Subtype.ext
  exact (P.cube_early p.1.property p.2.property).symm

theorem late_product_commutes (P : WalledDiskPrism.Data Q) (p : unitInterval × unitInterval) :
    ContinuousMap.inclusion D.late_subset (lateProduct P p) =
      (normalProduct P (squareHomeomorph Q (p.1, 1), p.2) : D.carrier.space) := by
  apply Subtype.ext
  exact (P.cube_late p.1.property p.2.property).symm

theorem early_complement_ends (P : WalledDiskPrism.Data Q) (p : unitInterval × unitInterval) :
    (earlyProduct P p : D.early.space) ∈ earlyComplement P ↔ p.2 = 0 ∨ p.2 = 1 := by
  have h := normal_complement_ends P (squareHomeomorph Q (p.1, 0), p.2)
  rw [← early_product_commutes P p] at h
  exact h

theorem late_complement_ends (P : WalledDiskPrism.Data Q) (p : unitInterval × unitInterval) :
    (lateProduct P p : D.late.space) ∈ lateComplement P ↔ p.2 = 0 ∨ p.2 = 1 := by
  have h := normal_complement_ends P (squareHomeomorph Q (p.1, 1), p.2)
  rw [← late_product_commutes P p] at h
  exact h

/-- The geometric face-trace equality transfers the actual whole
outer cover to the original early face. -/
theorem early_complement_cover (P : WalledDiskPrism.Data Q)
    (htrace : P.outer.neighborhood.space ∩ D.early.space = P.earlyRegion) :
    earlyComplement P ∪ (((↑) : D.early.space → E3) ⁻¹' P.earlyRegion) = univ := by
  apply Subset.antisymm (subset_univ _)
  intro x _
  rcases P.outer.cover.symm.subset (D.early_subset x.property) with hW | hR
  · exact Or.inr (htrace.subset ⟨hW, x.property⟩)
  · exact Or.inl hR

theorem late_complement_cover (P : WalledDiskPrism.Data Q)
    (htrace : P.outer.neighborhood.space ∩ D.late.space = P.lateRegion) :
    lateComplement P ∪ (((↑) : D.late.space → E3) ⁻¹' P.lateRegion) = univ := by
  apply Subset.antisymm (subset_univ _)
  intro x _
  rcases P.outer.cover.symm.subset (D.late_subset x.property) with hW | hR
  · exact Or.inr (htrace.subset ⟨hW, x.property⟩)
  · exact Or.inl hR

theorem early_product_trace (P : WalledDiskPrism.Data Q)
    (htrace : P.outer.neighborhood.space ∩ D.early.space = P.earlyRegion) :
    (ContinuousMap.inclusion D.early_subset) ⁻¹'
        (((↑) : D.carrier.space → E3) ⁻¹' P.outer.neighborhood.space) =
      ((↑) : D.early.space → E3) ⁻¹' P.earlyRegion := by
  ext x
  exact ⟨fun hx => htrace.subset ⟨hx, x.property⟩,
    fun hx => (htrace.symm.subset hx).1⟩

end RauzyN4.WalledDiskPrismTopology

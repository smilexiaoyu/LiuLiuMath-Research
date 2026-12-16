import RauzyN4.WalledDiskQuarterCut
import RauzyN4.WalledDiskPrismTopology
import RauzyN4.WalledDiskCutFillings
import RauzyN4.AnnularCutConnectedness

/-!
All topological cut sides are identified pointwise with the same
actual finite quarter-cut carriers.  The connected late cut joins
the two actual disk seam faces and thereby connects the actual 3D
remainder.  Sphere fillings remain in that same remainder.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.WalledDiskCutTopology

open WalledSurfaceCobordism WalledDiskPrism WalledDiskPrismTopology
open AnnularPrismClosedCut

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

local instance : DecidableEq E3 := Classical.decEq _

variable {D : WalledSurfaceCobordism.Data} {A : Set E3} {γ : ℝ → E3}
  {B : WalledArcBoundary.Data D A γ} {Q : WalledArcDiskMarking.Data D B}
  {P : WalledDiskPrism.Data Q}

theorem outer_early_trace (P : WalledDiskPrism.Data Q) :
    P.outer.neighborhood.space ∩ D.early.space = P.earlyRegion := by
  have h := P.normalBand_inter_early (T := I) (Subset.refl I)
  rw [P.normal_product.image_eq] at h
  exact h

theorem outer_late_trace (P : WalledDiskPrism.Data Q) :
    P.outer.neighborhood.space ∩ D.late.space = P.lateRegion := by
  have h := P.normalBand_inter_late (T := I) (Subset.refl I)
  rw [P.normal_product.image_eq] at h
  exact h

namespace Data

variable (G : WalledDiskQuarterCut.Data P)

theorem early_remainder_preimage :
    ((↑) : D.early.space → E3) ⁻¹' G.earlyCut.remainder.space =
      (band (earlyProduct P) (1 / 4) (3 / 4))ᶜ := by
  exact SetPrismProductTopology.preimage_actual_remainder P.early_product P.early_subset
    G.earlyCut.remainder_space (early_complement_closed P)
    (early_complement_cover P (outer_early_trace P)) (early_complement_ends P)
    (by norm_num) (by norm_num) (by norm_num)

theorem late_remainder_preimage :
    ((↑) : D.late.space → E3) ⁻¹' G.lateCut.remainder.space =
      (band (lateProduct P) (1 / 4) (3 / 4))ᶜ := by
  exact SetPrismProductTopology.preimage_actual_remainder P.late_product P.late_subset
    G.lateCut.remainder_space (late_complement_closed P)
    (late_complement_cover P (outer_late_trace P)) (late_complement_ends P)
    (by norm_num) (by norm_num) (by norm_num)

theorem remainder_preimage :
    ((↑) : D.carrier.space → E3) ⁻¹' G.cut.remainder.space =
      (band (normalProduct P) (1 / 4) (3 / 4))ᶜ := by
  letI : CompactSpace Disk :=
    isCompact_iff_compactSpace.mp (isPLBall_stdSimplex 2).isPolyhedron.isCompact
  have hR := G.cut.remainder_space
  rw [G.neighborhood_space] at hR
  exact SetPrismProductTopology.preimage_actual_remainder P.normal_product P.normal_subset
    hR (normal_complement_closed P) (normal_complement_cover P) (normal_complement_ends P)
    (by norm_num) (by norm_num) (by norm_num)

def earlyRemainderHomeomorph : G.earlyCut.remainder.space ≃ₜ
    ↥((band (earlyProduct P) (1 / 4) (3 / 4))ᶜ) :=
  (ClosedCutCarrierIdentification.subspaceHomeomorph G.earlyCut.remainder_subset).trans
    (Homeomorph.setCongr (early_remainder_preimage G))

def lateRemainderHomeomorph : G.lateCut.remainder.space ≃ₜ
    ↥((band (lateProduct P) (1 / 4) (3 / 4))ᶜ) :=
  (ClosedCutCarrierIdentification.subspaceHomeomorph G.lateCut.remainder_subset).trans
    (Homeomorph.setCongr (late_remainder_preimage G))

def remainderHomeomorph : G.cut.remainder.space ≃ₜ
    ↥((band (normalProduct P) (1 / 4) (3 / 4))ᶜ) :=
  (ClosedCutCarrierIdentification.subspaceHomeomorph G.cut.remainder_subset).trans
    (Homeomorph.setCongr (remainder_preimage G))

/-- The actual late horizontal remainder supplies a bridge between
the two disk seam faces of this exact 3D cut. -/
theorem carrier_connected : IsConnected G.cut.remainder.space := by
  letI : Finite G.cut.remainder.faces := G.cut.finite_remainder.to_subtype
  letI : Finite G.cut.neighborhood.faces := G.cut.finite_neighborhood.to_subtype
  let L := P.normalMap '' (Disk ×ˢ {(1 / 4 : ℝ)})
  let R := P.normalMap '' (Disk ×ˢ {(3 / 4 : ℝ)})
  have hconn (t : ℝ) (ht : t ∈ I) : IsConnected (P.normalMap '' (Disk ×ˢ {t})) :=
    ((isPLBall_stdSimplex 2).isConnected.prod isConnected_singleton).image P.normalMap
      (P.normal_product.isPiecewiseAffineOn.continuousOn.mono
        (by intro p hp; exact ⟨hp.1, (show p.2 = t from hp.2).symm ▸ ht⟩))
  have hseam : G.cut.neighborhood.space ∩ G.cut.remainder.space = L ∪ R := by
    rw [G.seam]
    change P.normalMap '' (Disk ×ˢ ({1 / 4, 3 / 4} : Set ℝ)) = _
    rw [← singleton_union, prod_union, image_union]
  have hLR : L ⊆ G.cut.remainder.space :=
    fun _ hx => (hseam.symm.subset (Or.inl hx)).2
  have hRR : R ⊆ G.cut.remainder.space :=
    fun _ hx => (hseam.symm.subset (Or.inr hx)).2
  let ξ := squareParameter Q (0, 1)
  have hξ : ξ ∈ Disk := (square_parameter Q).bijOn.mapsTo ⟨by norm_num, by norm_num⟩
  have hpoint (t : ℝ) (ht : t ∈ ({1 / 4, 3 / 4} : Set ℝ)) :
      P.normalMap (ξ, t) ∈ G.lateCut.remainder.space := by
    have htI : t ∈ I := SurfaceProperArcBandCut.band_subset_interval
      (SurfaceProperArcBandCut.ends_subset_band ht)
    have he : P.normalMap (ξ, t) = P.lateNormal (0, t) :=
      P.cube_late (by norm_num) htI
    rw [he]
    exact (G.lateCut.seam_eq.symm.subset
      ⟨(0, t), ⟨by norm_num, ht⟩, rfl⟩).2
  apply AnnularCutConnectedness.isConnected_remainder_of_connected_bridge
    D.connected.isPreconnected (isPolyhedron_space G.cut.remainder).isClosed
    (isPolyhedron_space G.cut.neighborhood).isClosed
    ((union_comm _ _).trans G.cut.union_eq)
    (fun x hx => hseam.subset ⟨hx.2, hx.1⟩)
    (hconn (1 / 4) (by norm_num)) (hconn (3 / 4) (by norm_num))
    G.lateCut.connected hLR hRR G.late_subset
  · exact ⟨P.normalMap (ξ, 1 / 4),
      ⟨(ξ, 1 / 4), ⟨hξ, rfl⟩, rfl⟩, hpoint (1 / 4) (Or.inl rfl)⟩
  · exact ⟨P.normalMap (ξ, 3 / 4), hpoint (3 / 4) (Or.inr rfl),
      ⟨(ξ, 3 / 4), ⟨hξ, rfl⟩, rfl⟩⟩

theorem fillings :
    ∀ S : Set E3, IsPLSphere 2 S → S ⊆ interior G.cut.remainder.space →
      ∃ B : Set E3, IsPLBall 3 B ∧ frontier B = S ∧ B ⊆ interior G.cut.remainder.space := by
  letI : Finite G.source.faces := G.finite_source.to_subtype
  exact WalledDiskCutFillings.actual_fillings D G.source G.source_ball G.cut G.normal_proper
    (by norm_num) (by norm_num) (by norm_num)

end Data
end RauzyN4.WalledDiskCutTopology

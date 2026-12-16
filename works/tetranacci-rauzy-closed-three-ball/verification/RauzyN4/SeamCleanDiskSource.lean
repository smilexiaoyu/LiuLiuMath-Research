import RauzyN4.SeamCleanDiskPatch
import RauzyN4.TwoDiskSourcePair

/-!
The clean seam patch and the current actual embedded disk produce a
single finite two-disk source, together with the actual paired disks
needed by the clean-cap factory.  The entire first replacement disk
maps onto the originally selected innermost seam disk, literally.
Neither a paired source nor an interior-position hypothesis is given
to the constructor.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.SeamCleanDiskSource

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

structure Data {K : Geometry.SimplicialComplex ℝ E} {Q : Set E} {C : Set (Set E)}
    (T : SeamCleanDiskPatch.Data K Q C) where
  source : TwoDiskPlanarSource.Data T.neighborhood.space Q
  pair : TwoDiskSourcePair.Data source T.circle
  first_image : source.map '' pair.firstDisk = T.disk

theorem exists_actual_source
    {K : Geometry.SimplicialComplex ℝ E} {Q : Set E} {C : Set (Set E)}
    (T : SeamCleanDiskPatch.Data K Q C) {b : (Fin 3 → ℝ) → E}
    (hb : IsPLHomeomorphOn b (stdSimplex ℝ (Fin 3)) Q)
    (hboundary : Disjoint T.circle (b '' stdSimplexBoundary 2)) :
    Nonempty (Data T) := by
  classical
  obtain ⟨S⟩ := TwoDiskPlanarSource.exists_actual_source
    T.neighborhood_ball (show IsPLBall 2 Q from ⟨b, hb⟩)
  let e : Plane → Plane := Function.invFunOn T.map T.plane.space ∘ S.map
  have he : IsPLHomeomorphOn e S.first T.plane.space :=
    S.first_product.trans T.product.symm
  have heval (x : Plane) (hx : x ∈ S.first) : T.map (e x) = S.map x :=
    T.product.bijOn.invOn_invFunOn.2 (S.first_product.bijOn.mapsTo hx)
  have hinterior : S.first ∩ S.map ⁻¹' T.disk ⊆ interior S.first := by
    rintro x ⟨hx, hxR⟩
    have hexR : T.map (e x) ∈ T.disk := by
      rw [heval x hx]
      exact hxR
    have hex : e x ∈ interior T.plane.space := T.preimage_interior
      ⟨he.bijOn.mapsTo hx, hexR⟩
    apply (mem_interior_iff_notMem_frontier hx).mpr
    intro hxfr
    have hf := he.image_frontier rfl S.first_ball.isPolyhedron.isClosed
      T.plane_ball.isPolyhedron.isClosed
    exact (hf.subset (mem_image_of_mem e hxfr)).2 hex
  obtain ⟨P, hP⟩ := TwoDiskSourcePair.exists_actual_pair_with_image S
    T.disk_product T.disk_subset T.rim hinterior hb hboundary T.neighborhood_clean
  exact ⟨⟨S, P, hP⟩⟩

end RauzyN4.SeamCleanDiskSource

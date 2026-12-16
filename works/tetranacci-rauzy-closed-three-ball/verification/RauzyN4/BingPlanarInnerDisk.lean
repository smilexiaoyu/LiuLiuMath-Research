import RauzyN4.ReturningCrosscutSource
import RauzyN4.AnnulusBandUniqueness

/-!
Produce an actual inner PL disk from an interior PL circle in a PL disk.
The only imports are accepted native modules.  The planar coordinate and
frontier APIs are already used by ReturningCrosscutSource; the nested-disk
containment API is already used by the accepted AnnularInnermostDisk.

This file does not import PLDiskCircleComplement, LoopTheoremDiskCircleStep,
or JordanDiskPasting.  Its disk-complement argument reconstructs the planar
closed-set decomposition from the already accepted planar APIs.  Native
compilation and the recursive dependency audit are performed by the parent
checkpoint writer; this local draft has not itself been compiled.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingPlanarInnerDisk

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- An actual planar model of the given PL disk, including its entire
original parameterized rim.  The planar coordinates are produced by the
accepted polygonal Schoenflies coordinate theorem. -/
theorem exists_planar_model_of_disk {Δ : Set E}
    {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) Δ) :
    ∃ (Pl : Set Plane) (ρ : Plane → E),
      IsPLBall 2 Pl ∧ IsPLHomeomorphOn ρ Pl Δ ∧
      ρ '' frontier Pl = r '' stdSimplexBoundary 2 := by
  obtain ⟨J, σ, hJ, hσ⟩ :=
    exists_planar_coordinates_of_isPLBall_two (show IsPLBall 2 Δ from ⟨r, hr⟩)
  let Pl := closure (Schoenflies.inside J)
  let ρ := Function.invFunOn σ Δ
  have hPl : IsPLBall 2 Pl := isPLBall_closure_inside_of_isPLSphere_one hJ
  have hρ : IsPLHomeomorphOn ρ Pl Δ := hσ.symm
  have hrim : r '' stdSimplexBoundary 2 ⊆ Δ :=
    (image_mono (fun _ hx => hx.1)).trans hr.image_eq.subset
  have hσrim : σ '' (r '' stdSimplexBoundary 2) = frontier Pl := by
    rw [← image_comp]
    exact (hr.trans hσ).image_stdSimplexBoundary
  refine ⟨Pl, ρ, hPl, hρ, ?_⟩
  rw [← hσrim, ← image_comp]
  exact (show EqOn (ρ ∘ σ) id (r '' stdSimplexBoundary 2) from
    fun _ hx => hσ.bijOn.invOn_invFunOn.1 (hrim hx)).image_eq.trans (image_id _)

/-- The actual planar filling of an interior PL circle is contained in
the disk's interior.  The filling is constructed, not assumed as input. -/
theorem closure_inside_subset_interior_of_circle
    {P J : Set Plane} (hP : IsPLBall 2 P) (hJ : IsPLSphere 1 J)
    (hJP : J ⊆ interior P) :
    closure (Schoenflies.inside J) ⊆ interior P := by
  have hQ : IsPLBall 2 (closure (Schoenflies.inside J)) :=
    isPLBall_closure_inside_of_isPLSphere_one hJ
  have hfront : frontier (closure (Schoenflies.inside J)) = J :=
    frontier_closure_inside_of_isPLSphere_one hJ
  exact isPLBall_subset_interior_of_frontier_subset_interior hQ hP
    (hfront.symm ▸ hJP)

/-- A PL circle disjoint from the complete old rim cuts off an actual
inner PL disk.  The closed remainder is a polyhedron, the two pieces cover
the original disk, and their intersection is exactly the new circle. -/
theorem exists_disk_complement_of_circle {Δ J : Set E}
    {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) Δ)
    (hJ : IsPLSphere 1 J) (hJΔ : J ⊆ Δ)
    (hJbd : Disjoint J (r '' stdSimplexBoundary 2)) :
    ∃ (R Q : Set E) (q : (Fin 3 → ℝ) → E),
      IsPolyhedron R ∧ IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) Q ∧
      R ∪ Q = Δ ∧ R ∩ Q = J ∧
      q '' stdSimplexBoundary 2 = J ∧ r '' stdSimplexBoundary 2 ⊆ R := by
  obtain ⟨Pl, ρ, hPl, hρ, hρb⟩ := exists_planar_model_of_disk hr
  let σ := Function.invFunOn ρ Pl
  have hσ : IsPLHomeomorphOn σ Δ Pl := hρ.symm
  have hρσ : ∀ y ∈ Δ, ρ (σ y) = y :=
    fun y hy => hρ.bijOn.invOn_invFunOn.2 hy
  have hρinj := hρ.bijOn.injOn
  have hPlcl := hPl.isPolyhedron.isClosed
  have hfrPl : frontier Pl ⊆ Pl := hPlcl.frontier_subset
  have hJp : IsPLSphere 1 (σ '' J) :=
    hJ.of_isPLHomeomorphOn (hσ.restrict hJ.isPolyhedron hJΔ)
  have hJint : σ '' J ⊆ interior Pl := by
    rintro _ ⟨y, hy, rfl⟩
    have hyPl := hσ.bijOn.mapsTo (hJΔ hy)
    apply (mem_interior_iff_notMem_frontier hyPl).mpr
    intro hyfr
    have hybd : y ∈ r '' stdSimplexBoundary 2 := by
      rw [← hρb]
      exact ⟨σ y, hyfr, hρσ y (hJΔ hy)⟩
    exact disjoint_left.mp hJbd hy hybd
  have hρJ : ρ '' (σ '' J) = J := by
    rw [image_image]
    exact (image_congr fun y hy => hρσ y (hJΔ hy)).trans (image_id' J)
  let Qp := closure (Schoenflies.inside (σ '' J))
  have hQp : IsPLBall 2 Qp := isPLBall_closure_inside_of_isPLSphere_one hJp
  have hQint : Qp ⊆ interior Pl :=
    closure_inside_subset_interior_of_circle hPl hJp hJint
  have hQPl : Qp ⊆ Pl := hQint.trans interior_subset
  have hfrQ : frontier Qp = σ '' J :=
    frontier_closure_inside_of_isPLSphere_one hJp
  have hQcl : IsClosed Qp := isClosed_closure
  let Rp := closure (Pl \ Qp)
  have hRPl : Rp ⊆ Pl := closure_minimal sdiff_subset hPlcl
  have hRint : Disjoint Rp (interior Qp) :=
    ((disjoint_left.mpr fun x hx hx' => hx'.2 (interior_subset hx)).closure_right
      isOpen_interior).symm
  have hRQ : Rp ∩ Qp = σ '' J := by
    apply Subset.antisymm
    · rintro x ⟨hxR, hxQ⟩
      rw [← hfrQ]
      exact ⟨subset_closure hxQ, fun hxi => disjoint_left.mp hRint hxR hxi⟩
    · intro x hx
      have hxfr : x ∈ frontier Qp := hfrQ.symm ▸ hx
      refine ⟨?_, hQcl.frontier_subset hxfr⟩
      rw [mem_closure_iff]
      intro U hU hxU
      have hU' : U ∩ interior Pl ∈ nhds x :=
        Filter.inter_mem (hU.mem_nhds hxU) (isOpen_interior.mem_nhds (hJint hx))
      obtain ⟨z, ⟨hzU, hzP⟩, hzQ⟩ :=
        mem_closure_iff_nhds.mp (frontier_eq_closure_inter_closure.subset hxfr).2 _ hU'
      exact ⟨z, hzU, interior_subset hzP, hzQ⟩
  have hcover : Rp ∪ Qp = Pl := by
    apply Subset.antisymm (union_subset hRPl hQPl)
    intro x hx
    by_cases hxQ : x ∈ Qp
    · exact Or.inr hxQ
    · exact Or.inl (subset_closure ⟨hx, hxQ⟩)
  have hfrR : frontier Pl ⊆ Rp := fun x hx => subset_closure
    ⟨hfrPl hx, fun hxQ => disjoint_left.mp disjoint_interior_frontier (hQint hxQ) hx⟩
  have hRp : IsPolyhedron Rp := hPl.isPolyhedron.closure_sdiff hQp.isPolyhedron
  obtain ⟨q, hq⟩ := id hQp
  refine ⟨ρ '' Rp, ρ '' Qp, ρ ∘ q,
    hRp.image_of_isPiecewiseAffineOn
      (hρ.isPiecewiseAffineOn.mono_of_isPolyhedron hRp hRPl) (hρinj.mono hRPl),
    hq.trans (hρ.restrict hQp.isPolyhedron hQPl), ?_, ?_, ?_, ?_⟩
  · rw [← image_union, hcover, hρ.image_eq]
  · rw [← hρinj.image_inter hRPl hQPl, hRQ, hρJ]
  · rw [image_comp, hq.image_stdSimplexBoundary_eq_frontier (n := 1), hfrQ, hρJ]
  · rw [← hρb]
    exact image_mono hfrR

end RauzyN4.BingPlanarInnerDisk

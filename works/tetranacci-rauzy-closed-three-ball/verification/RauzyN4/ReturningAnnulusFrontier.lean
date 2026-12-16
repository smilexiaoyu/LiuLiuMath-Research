import RauzyN4.ReturningArcAnnularMap

/-!
The actual planar punctured source has exactly the two prescribed
boundary circles.  This is pure source geometry.  It supplies the
ambient frontier used by the charted tube's relative properness proof.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ReturningAnnulusFrontier

open RauzyN4.ReturningAnnulusSource

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem frontier_punctured_disk {D B : Set Plane}
    (hD : IsPLBall 2 D) (hB : IsPLBall 2 B) (hBD : B ⊆ interior D) :
    frontier (D \ interior B) = frontier D ∪ frontier B := by
  have hY : IsClosed (D \ interior B) := hD.isPolyhedron.isClosed.sdiff isOpen_interior
  have hint : interior (D \ interior B) = interior D \ B := by
    rw [sdiff_eq, interior_inter, interior_compl, IsPLBall.closure_interior (n := 1) hB]
    rfl
  rw [hY.frontier_eq, hint, hD.isPolyhedron.isClosed.frontier_eq,
    hB.isPolyhedron.isClosed.frontier_eq]
  ext x
  constructor
  · rintro ⟨⟨hxD, hxBi⟩, hxi⟩
    by_cases hxDi : x ∈ interior D
    · refine Or.inr ⟨?_, hxBi⟩
      by_contra hxB
      exact hxi ⟨hxDi, hxB⟩
    · exact Or.inl ⟨hxD, hxDi⟩
  · rintro (⟨hxD, hxDi⟩ | ⟨hxB, hxBi⟩)
    · exact ⟨⟨hxD, fun hxBi => hxDi (hBD (interior_subset hxBi))⟩, fun h => hxDi h.1⟩
    · exact ⟨⟨interior_subset (hBD hxB), hxBi⟩, fun h => h.2 hxB⟩

private theorem source_difference : annulus = capped \ (top \ late) := by
  ext z
  constructor
  · intro hz
    exact ⟨Or.inr hz, fun h => h.2 ⟨hz.1, h.1.2⟩⟩
  · rintro ⟨hzt | hza, hn⟩
    · have hzl : z ∈ late := by
        by_contra h
        exact hn ⟨hzt, h⟩
      refine ⟨hzl.1, ?_⟩
      rw [hzl.2]
      exact ⟨zero_le_one, le_rfl⟩
    · exact hza

theorem frontier_eq_end_images
    {D P : Set Plane} (hD : IsPLBall 2 D) {ψ : Source → Plane}
    (hψcap : IsPLHomeomorphOn ψ capped D)
    (hψ : IsPLHomeomorphOn ψ annulus P)
    (hearly : ψ '' early = frontier D) :
    frontier P = ψ '' (early ∪ late) := by
  let B := ψ '' top
  have htop : IsPLBall 2 top :=
    (isPLBall_stdSimplex 2).of_isPLHomeomorphOn
      ((isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_prod_const (1 : ℝ))
  have hψtop : IsPLHomeomorphOn ψ top B :=
    hψcap.restrict htop.isPolyhedron subset_union_left
  have hB : IsPLBall 2 B := htop.of_isPLHomeomorphOn hψtop
  have hBD : B ⊆ interior D := by
    rintro x ⟨p, hp, rfl⟩
    have hxD := hψcap.bijOn.mapsTo (Or.inl hp : p ∈ capped)
    apply (mem_interior_iff_notMem_frontier hxD).mpr
    intro hxf
    obtain ⟨q, hq, hqp⟩ := hearly.symm.subset hxf
    have hqann : q ∈ annulus := by
      refine ⟨hq.1, ?_⟩
      rw [hq.2]
      exact ⟨le_rfl, zero_le_one⟩
    have hqp' : q = p := hψcap.bijOn.injOn (Or.inr hqann) (Or.inl hp) hqp
    have hp0 : p.2 = 0 := by rw [← hqp']; exact hq.2
    exact zero_ne_one (hp0.symm.trans hp.2)
  have hprod : IsPLHomeomorphOn (fun x : Fin 3 → ℝ => (x, (1 : ℝ)))
      (stdSimplex ℝ (Fin 3)) top :=
    (isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_prod_const 1
  have hprodCircle : (fun x : Fin 3 → ℝ => (x, (1 : ℝ))) '' stdSimplexBoundary 2 = late := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, rfl⟩
    · rintro ⟨hp, ht⟩
      exact ⟨p.1, hp, Prod.ext rfl ht.symm⟩
  have hBfront : frontier B = ψ '' late := by
    rw [← (hprod.trans hψtop).image_stdSimplexBoundary, image_comp, hprodCircle]
  have hlateTop : late ⊆ top := fun p hp => ⟨hp.1.1, hp.2⟩
  have hψdiff : ψ '' (top \ late) = B \ ψ '' late := by
    rw [(hψcap.bijOn.injOn.mono (subset_union_left : top ⊆ capped)).image_sdiff_subset hlateTop]
  have hP : P = D \ interior B := by
    rw [← hψ.image_eq, source_difference,
      hψcap.bijOn.injOn.image_sdiff_subset
        (sdiff_subset.trans (subset_union_left : top ⊆ capped)),
      hψcap.image_eq, hψdiff, ← hBfront, self_sdiff_frontier]
  rw [hP, frontier_punctured_disk hD hB hBD, hBfront, ← hearly, image_union]

end RauzyN4.ReturningAnnulusFrontier

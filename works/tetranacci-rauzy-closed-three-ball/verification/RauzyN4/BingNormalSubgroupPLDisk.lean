import RauzyN4.PinnedLoopCompatible
import Mathlib.Tactic

/-!
Independent later-phase research, 2026-11-17. Pending exact paid-declaration
probe, native elaboration and recursive audit. No current scope change.

This exposes the arbitrary-normal-subgroup content of the actual replayed
normal-system proof. The caller supplies ordinary PL singular-disk data in
an orientable combinatorial three-manifold, an actual boundary-neighborhood
loop, and a normal subgroup avoided by that loop. The actual normal system,
orientable cover reduction, buffered descending induction and embedded disk
are all produced inside the proof. The output retains the same subgroup at
the same original basepoint and the full proper-boundary trace.

This is a general strengthened disk theorem, not an original-Bing-input
annulus producer. In particular a nonzero ambient-homology meridian cannot
also be assumed to bound a disk in a manifold inside that same complement.
-/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap Classical

namespace RauzyN4.BingNormalSubgroupPLDisk

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

/-- An actual PL singular disk whose boundary avoids a specified normal
subgroup produces an actual proper embedded PL disk whose boundary still
avoids that same subgroup at the same original basepoint. The geometric
normal system and the complete loop-theorem induction are internal. -/
theorem exists_proper_pl_disk_avoiding_normal_subgroup_of_pl_fill
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hor : IsOrientable 3 K)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsPLBall 2 P)
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : IsPiecewiseAffineOn f P)
    (hmap : MapsTo f P K.space)
    (hboundary : MapsTo f (frontier P) (boundaryComplex 3 K).space)
    {V : Set E} (hV : V ∈ 𝓝ˢ[(boundaryComplex 3 K).space] (f '' frontier P))
    (boundaryParam : loopCircle ≃ₜ frontier P) (gamma : freeLoop V)
    (hgamma : ∀ theta, (gamma theta : E) = f (boundaryParam theta))
    (N : Subgroup (FundamentalGroup V (gamma 0))) [N.Normal]
    (havoid : ¬conjugacyClassMeets
      (normalSystemLoopConjugacyClass (gamma 0) gamma (Path.refl (gamma 0))) N) :
    ∃ (Q : Set (EuclideanSpace ℝ (Fin 2))) (g : EuclideanSpace ℝ (Fin 2) → E)
      (delta : freeLoop V) (connector : Path (gamma 0) (delta 0)),
      IsPLBall 2 Q ∧ IsPLBall 2 (g '' Q) ∧
      IsPLHomeomorphOn g Q (g '' Q) ∧ MapsTo g Q K.space ∧
      Q ∩ g ⁻¹' (boundaryComplex 3 K).space = frontier Q ∧
      g '' Q ∩ (boundaryComplex 3 K).space = g '' frontier Q ∧
      range (fun theta => (delta theta : E)) = g '' frontier Q ∧
      ¬conjugacyClassMeets
        (normalSystemLoopConjugacyClass (gamma 0) delta connector) N := by
  classical
  obtain ⟨S, hsource, hsubdiv, _, _, _, hproperS, hSB,
      beta, hbase, hbeta, _, hNcomap⟩ :=
    exists_normalSystem_of_isPiecewiseAffineOn
      K hK hP hf hmap hboundary hV boundaryParam gamma hgamma N havoid
  have hSK : S.manifoldComplex.space ⊆ K.space := by
    rw [S.manifold_space]
    exact (derivedNeighborhood_space_subset S.ambientComplex S.imageComplex).trans
      hsubdiv.space_eq.subset
  have hBK : S.boundaryNeighborhood.space ⊆ (boundaryComplex 3 K).space :=
    fun z hz => (hSB hz).1
  have hproper : S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
      frontier S.sourceComplex.space :=
    hproperS.trans (congrArg frontier hsource.symm)
  have horS : S.IsOrientableManifold :=
    S.isOrientableManifold_of_isSubdivision hK hsubdiv hor
  have hdisk : Nonempty (NormalSystem.EmbeddedDisk S) :=
    exists_embeddedDisk_of_stallings_induction_general_orientable_buffered
      orientableCoverReductionStatement
      (lemmaTwoBufferedOrientableStatement_of_generalPosition_of_descentStepOrientable
        generalPositionInDoubleBuffered descentStepOrientableStatement)
      S horS hproper
  let D : NormalSystem.EmbeddedDisk S := Classical.choice hdisk
  obtain ⟨delta, connector, hdeltaRange, hdeltaAvoid⟩ :=
    D.exists_boundaryLoop_of_comap beta hbeta hbase N hNcomap
  have hpre : D.domain ∩ D.map ⁻¹' (boundaryComplex 3 K).space = frontier D.domain :=
    D.preimage_boundaryComplex_eq K hK hSK hBK
  have hinter : D.map '' D.domain ∩ (boundaryComplex 3 K).space =
      D.map '' frontier D.domain := by
    rw [← image_inter_preimage, hpre]
  exact ⟨D.domain, D.map, delta, connector, D.isPLBall_domain, D.isPLBall_image,
    D.isPLHomeomorphOn, D.mapsTo.mono_right hSK, hpre, hinter, hdeltaRange, hdeltaAvoid⟩

end RauzyN4.BingNormalSubgroupPLDisk

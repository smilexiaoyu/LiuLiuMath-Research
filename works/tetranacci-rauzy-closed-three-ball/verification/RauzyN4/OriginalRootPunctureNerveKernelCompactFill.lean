import RauzyN4.OriginalRootPunctureCompactSmallFill
import RauzyN4.OriginalRootPunctureNerveToSingularH1

/-! A finite hit- or avoiding-nerve H1 class whose actual punctured-root
realization is zero has a literal relation-cycle representative, a genuine
singular two-chain filling it, one compact carrier, one finite original
avoiding-coface cover of that carrier, and a sufficiently subdivided fill
small for that SAME cover. This packages the input for eventual kernel
killing; it does not yet turn the small fill into finer nerve triangles. -/
noncomputable section
open Set Filter Topology Metric CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry
open RauzyN4.DowkerOne
open RauzyN4.Coloured.Common.OriginalLC1
set_option maxHeartbeats 8000000

structure HitNerveKernelCompactFill
    (r : Fin 12) (x : rootContact r) (n : ℕ)
    (a : hitSimplicialH1 r x n) where
  representative : HitRelationCycles r x n
  representative_class : Submodule.Quotient.mk representative = a
  singular_null :
    integralSingularCycleClass 0 (Puncture r x)
      (hitCycleMap r x n representative) = 0
  fillData : NullH1CompactAvoidingFill
    (hitCycleMap r x n representative)

namespace HitNerveKernelCompactFill
variable {r : Fin 12} {x : rootContact r} {n : ℕ}
variable {a : hitSimplicialH1 r x n}

theorem actual_fill_boundary
    (D : HitNerveKernelCompactFill r x n a) :
    (integralSingularChains (Puncture r x)).d 2 1 D.fillData.fill =
      (hitCycleMap r x n D.representative).val :=
  D.fillData.fill_boundary_chain

theorem exists_actual_small_fill
    (D : HitNerveKernelCompactFill r x n a) :
    ∃ N : ℕ, ∀ k ≥ N,
      integralSingularSubdivisionIterate 2 k D.fillData.fill ∈
        integralSingularSmallChains 2
          D.fillData.carrierData.ambientOpenSet ∧
      (integralSingularChains (Puncture r x)).d 2 1
          (integralSingularSubdivisionIterate 2 k D.fillData.fill) =
        integralSingularSubdivisionIterate 1 k
          (hitCycleMap r x n D.representative).val :=
  D.fillData.exists_actual_small_fill

theorem compact_carrier_is_covered_by_avoiding_original_cofaces
    (D : HitNerveKernelCompactFill r x n a) :
    D.fillData.carrierData.carrier ⊆
      ⋃ B ∈ D.fillData.carrierData.coverData.labels,
        punctureOpenLabel r x
          (16 * D.fillData.carrierData.coverData.depth) B ∧
    ∀ B ∈ D.fillData.carrierData.coverData.labels,
      x ∉ RootCovers.envelope r
        (16 * D.fillData.carrierData.coverData.depth) B :=
  ⟨D.fillData.carrierData.coverData.cover,
    D.fillData.carrierData.coverData.avoid⟩

end HitNerveKernelCompactFill

theorem hitNerveKernelCompactFill_nonempty
    (r : Fin 12) (x : rootContact r) (n : ℕ)
    (a : hitSimplicialH1 r x n)
    (ha : hitNerveToSingularH1 r x n a = 0) :
    Nonempty (HitNerveKernelCompactFill r x n a) := by
  obtain ⟨z,hz⟩ :=
    (DowkerOne.cycleBoundaries (HitRelation r x n)).mkQ_surjective a
  have hzero : integralSingularCycleClass 0 (Puncture r x)
      (hitCycleMap r x n z) = 0 := by
    calc
      integralSingularCycleClass 0 (Puncture r x) (hitCycleMap r x n z) =
          hitSimplicialH1ToPuncture r x n (Submodule.Quotient.mk z) := by
        symm
        exact hitSimplicialH1ToPuncture_mk r x n z
      _ = hitSimplicialH1ToPuncture r x n a :=
        congrArg (fun q => hitSimplicialH1ToPuncture r x n q) hz
      _ = 0 := ha
  exact ⟨⟨z,hz,hzero,nullH1CompactAvoidingFill _ hzero⟩⟩

noncomputable def hitNerveKernelCompactFill
    (r : Fin 12) (x : rootContact r) (n : ℕ)
    (a : hitSimplicialH1 r x n)
    (ha : hitNerveToSingularH1 r x n a = 0) :
    HitNerveKernelCompactFill r x n a :=
  Classical.choice (hitNerveKernelCompactFill_nonempty r x n a ha)

structure AvoidingNerveKernelCompactFill
    (r : Fin 12) (x : rootContact r) (n : ℕ)
    (a : avoidingSimplicialH1 r x n) where
  hitData : HitNerveKernelCompactFill r x n
    (originalAvoidingHitH1Equiv r x n a)

theorem avoidingNerveKernelCompactFill_nonempty
    (r : Fin 12) (x : rootContact r) (n : ℕ)
    (a : avoidingSimplicialH1 r x n)
    (ha : avoidingNerveToSingularH1 r x n a = 0) :
    Nonempty (AvoidingNerveKernelCompactFill r x n a) := by
  have hh : hitNerveToSingularH1 r x n
      (originalAvoidingHitH1Equiv r x n a) = 0 := by
    exact ha
  exact ⟨⟨hitNerveKernelCompactFill r x n _ hh⟩⟩

noncomputable def avoidingNerveKernelCompactFill
    (r : Fin 12) (x : rootContact r) (n : ℕ)
    (a : avoidingSimplicialH1 r x n)
    (ha : avoidingNerveToSingularH1 r x n a = 0) :
    AvoidingNerveKernelCompactFill r x n a :=
  Classical.choice (avoidingNerveKernelCompactFill_nonempty r x n a ha)

end RauzyN4.PunctureGeometry

import RauzyN4.R148CyclicLoopCircle
import RauzyN4.R148TwoScaleProtectedSeed
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Homotopy

/-! Genuine essential embedded circles in every original neighborhood. The
entire carrier contracts in the same original region after the center is put
back. Thus the nonzero deleted-region class is a protected local winding
class, not an unrelated ambient cycle. This does not yet identify a disk. -/
noncomputable section
open Set Topology Filter
open DifferentialGeometry.Topology
namespace RauzyN4.R148BoundaryEssentialCircles
open R148ProtectedFreeLoops R148ProtectedLoopCompactness R148LoopOscillationEnergy
open R148BoundaryProtectedMinimizer R148ProtectedCyclicReduction R148CyclicLoopCircle
open R148TwoScaleProtectedSeed
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {X : Type} [MetricSpace X]

theorem loopClass_zero_of_constant (g : ClosedLoop X) (h : ∀ t : I, g.val t = g.val 0) :
    loopClass g = 0 := by
  have he : toCircle g = ContinuousMap.const loopCircle (g.val 0) := by
    ext z
    obtain ⟨t,rfl⟩ := unitInterval_to_loopCircle_surjective z
    exact (toCircle_coe g t).trans (h t)
  rw [loopClass,he,integralSingularHomologyMap_const 1 one_ne_zero]
  rfl

/-- Same-image circle factorization is literal and continuous. It is not a
claim that every arbitrary loop image is a circle. -/
theorem circle_factors_same_image (g : ClosedLoop X) (j : C(loopCircle,X))
    (hj : IsClosedEmbedding j) (himage : range j = range g.val) :
    ∃ q : C(loopCircle,loopCircle), j.comp q = toCircle g := by
  let E := hj.isEmbedding.toHomeomorph
  have hmem (t : loopCircle) : toCircle g t ∈ range j := by
    obtain ⟨u,rfl⟩ := unitInterval_to_loopCircle_surjective t
    rw [himage,toCircle_coe]
    exact ⟨u,rfl⟩
  let u : C(loopCircle,range j) :=
    ⟨fun t => ⟨toCircle g t,hmem t⟩,(toCircle g).continuous.subtype_mk _⟩
  refine ⟨(E.symm : C(_, _)).comp u,?_⟩
  ext t
  exact congrArg Subtype.val (E.apply_symm_apply (u t))

/-- The nonzero actual class of the variational loop forces the induced map
of the SAME embedded circle to be nonzero. No generator convention is hidden. -/
theorem embedded_circle_map_nonzero {K O : Set BoundarySpace} (hKO : K ⊆ O)
    (g : ClosedLoop K) (hg : realizedClass hKO g ≠ 0)
    (j : C(loopCircle,K)) (hj : IsClosedEmbedding j) (himage : range j = range g.val) :
    integralSingularHomologyMap 1 ((carrierInclusion hKO).comp j) ≠ 0 := by
  obtain ⟨q,hq⟩ := circle_factors_same_image g j hj himage
  have he : realizedClass hKO g =
      integralSingularHomologyMap 1 ((carrierInclusion hKO).comp j)
        (integralSingularHomologyMap 1 q circleClass) := by
    rw [realizedClass,loopClass_map,loopClass,← hq,
      integralSingularHomologyMap_comp,integralSingularHomologyMap_comp]
    rfl
  intro hz
  rw [hz,LinearMap.zero_apply] at he
  exact hg he

/-- Every actual point/neighborhood admits a true circle embedding that is
homologically essential in the deleted region yet nullhomotopic in that SAME
region with the center restored. All seeds and minimizers are constructed. -/
theorem exists_original_essential_embedded_circle (p : BoundarySpace)
    (O : Set BoundarySpace) (hO : O ∈ 𝓝 p) :
    ∃ (U : Set BoundarySpace) (j : C(loopCircle,(U \ {p} : Set BoundarySpace))),
      IsOpen U ∧ p ∈ U ∧ U ⊆ O ∧ U ≠ univ ∧ IsClosedEmbedding j ∧
      integralSingularHomologyMap 1 j ≠ 0 ∧
      ((ContinuousMap.inclusion (show U \ {p} ⊆ U from sdiff_subset)).comp j).Nullhomotopic := by
  obtain ⟨D,hD⟩ := exists_two_scale_protected_seed p O hO
  obtain ⟨M,g,_,hg,hn,hmin⟩ := exists_least_oscillation_loop D.carrier_compact
    (D.region_open.sdiff isClosed_singleton) D.carrier_in D.initial D.nonzero
  have hc : CyclicNonReturning g := minimizer_cyclic D.carrier_in M g hg hn hmin
  have hx : ∃ t : I, g.val 0 ≠ g.val t := by
    by_contra h
    push_neg at h
    have hz : loopClass g = 0 := loopClass_zero_of_constant g (fun t => (h t).symm)
    apply hn
    rw [realizedClass,loopClass_map,hz,map_zero]
  obtain ⟨t,ht⟩ := hx
  obtain ⟨j,hj,himage⟩ := cyclic_loop_image_circle g hc t ht
  let J := (carrierInclusion D.carrier_in).comp j
  have hJ : IsClosedEmbedding J :=
    IsClosedEmbedding.of_continuous_injective_isClosedMap J.continuous
      (by
        intro a b h
        apply hj.injective
        apply Subtype.ext
        exact congrArg (fun x : (D.region \ {p} : Set BoundarySpace) => x.val) h) J.continuous.isClosedMap
  have hJnull : ((ContinuousMap.inclusion (show D.region \ {p} ⊆ D.region from sdiff_subset)).comp J).Nullhomotopic := by
    have he : ((ContinuousMap.inclusion (show D.region \ {p} ⊆ D.region from sdiff_subset)).comp J) =
        (carrierInclusion (D.carrier_in.trans sdiff_subset)).comp j := by ext t; rfl
    rw [he]
    exact hD.comp_left j
  exact ⟨D.region,J,D.region_open,D.center_mem,D.region_subset,D.region_proper,hJ,
    embedded_circle_map_nonzero D.carrier_in g hn j hj himage,hJnull⟩

/-- Both homology conclusions refer to actual inclusions of the same circle;
restoring the deleted point kills the whole induced H1 map. -/
theorem exists_original_circle_nonzero_then_zero (p : BoundarySpace)
    (O : Set BoundarySpace) (hO : O ∈ 𝓝 p) :
    ∃ (U : Set BoundarySpace) (j : C(loopCircle,(U \ {p} : Set BoundarySpace))),
      IsOpen U ∧ p ∈ U ∧ U ⊆ O ∧ IsClosedEmbedding j ∧
      integralSingularHomologyMap 1 j ≠ 0 ∧
      integralSingularHomologyMap 1
        ((ContinuousMap.inclusion (show U \ {p} ⊆ U from sdiff_subset)).comp j) = 0 := by
  obtain ⟨U,j,hU,hp,hUO,_,hj,hn,hh⟩ := exists_original_essential_embedded_circle p O hO
  exact ⟨U,j,hU,hp,hUO,hj,hn,integralSingularHomologyMap_nullhomotopic 1 one_ne_zero hh⟩


/-- Explicit original BoundarySpace embedding, not only an embedding into
its punctured open subtype. -/
theorem original_boundary_circle_embedding (U : Set BoundarySpace) (p : BoundarySpace)
    (j : C(loopCircle,(U \ {p} : Set BoundarySpace))) (hj : IsClosedEmbedding j) :
    IsClosedEmbedding ((singularSubspaceInclusion (U \ {p})).comp j) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap
    ((singularSubspaceInclusion (U \ {p})).comp j).continuous
    (Subtype.val_injective.comp hj.injective)
    ((singularSubspaceInclusion (U \ {p})).comp j).continuous.isClosedMap

/-- Geometric and integer conclusions are simultaneously tied to the very
same original circle, actual point, and actual open region. -/
theorem exists_original_boundary_essential_jordan_curve (p : BoundarySpace)
    (O : Set BoundarySpace) (hO : O ∈ 𝓝 p) :
    ∃ (U : Set BoundarySpace) (j : C(loopCircle,(U \ {p} : Set BoundarySpace))),
      IsOpen U ∧ p ∈ U ∧ U ⊆ O ∧ U ≠ univ ∧
      IsClosedEmbedding ((singularSubspaceInclusion (U \ {p})).comp j) ∧
      range ((singularSubspaceInclusion (U \ {p})).comp j) ⊆ O \ {p} ∧
      integralSingularHomologyMap 1 j ≠ 0 ∧
      ((ContinuousMap.inclusion (show U \ {p} ⊆ U from sdiff_subset)).comp j).Nullhomotopic := by
  obtain ⟨U,j,hU,hp,hUO,hpr,hj,hn,hh⟩ := exists_original_essential_embedded_circle p O hO
  refine ⟨U,j,hU,hp,hUO,hpr,original_boundary_circle_embedding U p j hj,?_,hn,hh⟩
  rintro _ ⟨t,rfl⟩
  exact ⟨hUO (j t).property.1,(j t).property.2⟩

end RauzyN4.R148BoundaryEssentialCircles

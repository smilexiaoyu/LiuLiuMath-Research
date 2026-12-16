import RauzyN4.OriginalBiPLGenerator
import RauzyN4.FinitePLNetworkKernel

/-! The kernel is that of the literal OLD-BI network inclusion into its
fixed ORIGINAL end. Its factor faithfulness, PL paths, and compact capture
are all produced by the original geometric construction. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalBiNetworkKernel
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalLayerPolyhedron OriginalClosedSideGeometry
open OriginalIncompressibleEndSurfaces
open OriginalTwoSidedReduction OriginalBiPLGenerator
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
variable {C D : EndSurfaceCore O hO p} {i : Index O} {b : coordinateCarrier C D i}

theorem relation_kernel_free (d : Reduction C D i b) (hp : p ∉ O)
    (R : Realization d) (x : R.carrier) :
    IsFreeGroup (FundamentalGroup.map (ContinuousMap.inclusion R.inside) x).ker := by
  letI : Finite (ConnectedComponents d.data.terminal.carrier) :=
    finite_connectedComponents_space d.data.terminal.complex
  obtain ⟨nf⟩ := FinitePLNetwork.finite_paths_normal_form (pieceSet d) (pieceInside d)
    (base d) d.data.anchors R.connectors R.loops (piece_polyhedron d)
    R.connectors_PL R.loops_PL
  exact FinitePLNetworkKernel.actual_kernel_free nf R.inside
    (pieces_disjoint d) (pieceInside d) (piece_injective d hp) x

def originalCarrier (d : Reduction C D i b) (R : Realization d) : Set SphereThree :=
  coordinateChart p '' R.carrier

def originalInside (d : Reduction C D i b) (R : Realization d) :
    originalCarrier d R ⊆ closedEndBranch C i := by
  rintro x ⟨y, hy, rfl⟩
  exact Realization.inside d R hy

def originalInclusion (d : Reduction C D i b) (R : Realization d) :
    C(originalCarrier d R, closedEndBranch C i) :=
  ContinuousMap.inclusion (originalInside d R)

/-- Both conclusions concern the same literal original-sphere inclusion,
at every original point. The comparison uses the actual chart maps and
their actual induced homomorphisms, not an unrelated group isomorphism. -/
theorem original_surjective_and_free (d : Reduction C D i b) (hp : p ∉ O)
    (R : Realization d) (x : originalCarrier d R) :
    Function.Surjective (FundamentalGroup.map (originalInclusion d R) x) ∧
    IsFreeGroup (FundamentalGroup.map (originalInclusion d R) x).ker := by
  let e : R.carrier ≃ₜ originalCarrier d R :=
    (coordinateChart_open p).isEmbedding.homeomorphImage R.carrier
  obtain ⟨y, rfl⟩ := e.surjective x
  let j : C(R.carrier, originalCarrier d R) := ⟨e, e.continuous⟩
  let c : C(R.carrier, endCoordinates C i) := ContinuousMap.inclusion (Realization.inside d R)
  let a := FundamentalGroup.map j y
  let f := FundamentalGroup.map (originalInclusion d R) (j y)
  let g := FundamentalGroup.map c y
  let t := FundamentalGroup.map (toOriginalEnd C i) (c y)
  have ha : Function.Bijective a :=
    bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
      e.symm.toHomotopyEquiv j (fun z => e.symm_apply_apply z) y
  have ht : Function.Bijective t := toOriginalEnd_pi1_bijective C hp i _
  have triangle : f.comp a = t.comp g := by
    apply MonoidHom.ext
    intro u
    induction u using Path.Homotopic.Quotient.ind with
    | mk q => rfl
  constructor
  · intro z
    obtain ⟨v, hv⟩ := ht.2 z
    obtain ⟨u, hu⟩ := all_basepoints_generate d R y v
    refine ⟨a u, ?_⟩
    change f (a u) = z
    change g u = v at hu
    exact (DFunLike.congr_fun triangle u).trans ((congrArg t hu).trans hv)
  · letI : IsFreeGroup g.ker := relation_kernel_free d hp R y
    let eG := MulEquiv.ofBijective a ha
    apply FreeKernelTransport.of_injective_detector eG.symm.toMonoidHom f g eG.symm.injective
    intro z hz
    apply ht.1
    have he := DFunLike.congr_fun triangle (eG.symm z)
    change f (a (eG.symm z)) = t (g (eG.symm z)) at he
    have hback : a (eG.symm z) = z := eG.apply_symm_apply z
    exact he.symm.trans ((congrArg f hback).trans (hz.trans (map_one t).symm))

theorem exists_later_generator
    (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree) (hp : p ∉ O)
    (m n : ℕ) (hmn : m < n) (i : Index O)
    (hcap : OriginalEndPi1Goal.LayerCapture
      (sequence O hO p hp m) (sequence O hO p hp n) i)
    (b : coordinateCarrier (sequence O hO p hp m) (sequence O hO p hp n) i) :
    ∃ d : Reduction (sequence O hO p hp m) (sequence O hO p hp n) i b,
      ∃ k : ℕ, n ≤ k ∧ m < k ∧ ∃ R : Realization d,
        R.carrier ⊆ coordinateCarrier (sequence O hO p hp m) (sequence O hO p hp k) i ∧
        ∀ x : R.carrier,
          Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion R.inside) x) ∧
          IsFreeGroup (FundamentalGroup.map (ContinuousMap.inclusion R.inside) x).ker := by
  obtain ⟨d⟩ := OriginalTwoSidedReduction.produce
    (sequence O hO p hp m) (sequence O hO p hp n) hp
    (OriginalLayerExhaustion.strict_nested O hO p hp hmn) i hcap b
  obtain ⟨k, hnk, hmk, R, hRW⟩ :=
    exists_realization_in_later_layer O hO p hp m n i b d
  exact ⟨d, k, hnk, hmk, R, hRW, fun x =>
    ⟨all_basepoints_generate d R x, relation_kernel_free d hp R x⟩⟩

end RauzyN4.OriginalBiNetworkKernel

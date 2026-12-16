import RauzyN4.R148FiniteCrosscutInsertion
import RauzyN4.R148OpenPunctureCyclicImage
import RauzyN4.R148TwoScaleProtectedSeed

/-!
Choose the open filling buffer, a genuine inner Cell, and an actual essential
loop before ANY current refinement is supplied.  Every later compact carrier
in the protected open annulus has a nullhomotopic WHOLE filling inclusion.
This avoids cancellation of filling classes after embedded-circle extraction.
No finite seam approximation, finite circle partition, mesh, or chart is
assumed or concluded here.
-/

noncomputable section
open Set Topology Filter CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology

namespace RauzyN4.R148FixedProtectedBuffers

open R148FiniteJordanProtection R148ProtectedFreeLoops
open R148BoundaryProtectedMinimizer R148BoundaryLocalWindingNaturality
open R148TwoScaleProtectedSeed R148OpenPunctureCyclicImage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

/-- All these choices precede an arbitrary finite current tree.  The loop's
class is measured in the actual punctured filling region, not its carrier. -/
structure FixedProtectedBuffer (p : BoundarySpace) (O : Set BoundarySpace) where
  region : Set BoundarySpace
  region_open : IsOpen region
  center_region : p ∈ region
  region_subset : region ⊆ O
  region_proper : region ≠ univ
  buffer : Set BoundarySpace
  buffer_open : IsOpen buffer
  center_buffer : p ∈ buffer
  buffer_subset : buffer ⊆ region
  filling : (ContinuousMap.inclusion buffer_subset).Homotopic
    (ContinuousMap.const buffer (⟨p,center_region⟩ : region))
  inner : Cell
  center_inner : p ∈ inner.inside
  inner_closed_buffer : inner.closed ⊆ buffer
  protected_deleted : buffer \ inner.closed ⊆ region \ {p}
  seed : ClosedLoop (buffer \ inner.closed : Set BoundarySpace)
  seed_nonzero : loopClass (map (carrierInclusion protected_deleted) seed) ≠ 0

namespace FixedProtectedBuffer

def protectedOpen {p : BoundarySpace} {O : Set BoundarySpace}
    (B : FixedProtectedBuffer p O) : Set BoundarySpace := B.buffer \ B.inner.closed

theorem protectedOpen_isOpen {p : BoundarySpace} {O : Set BoundarySpace}
    (B : FixedProtectedBuffer p O) : IsOpen B.protectedOpen :=
  B.buffer_open.sdiff B.inner.closed_isClosed

theorem center_not_mem_protectedOpen {p : BoundarySpace} {O : Set BoundarySpace}
    (B : FixedProtectedBuffer p O) : p ∉ B.protectedOpen :=
  fun hp => hp.2 (subset_closure B.center_inner)

/-- The contraction applies to each entire future carrier.  A nullhomotopy
of just the designated loop would not suffice for a later extracted circle. -/
theorem whole_carrier_filling_nullhomotopic {p : BoundarySpace}
    {O K : Set BoundarySpace} (B : FixedProtectedBuffer p O)
    (hK : K ⊆ B.protectedOpen) :
    (carrierInclusion (hK.trans (sdiff_subset.trans B.buffer_subset)) :
      C(K,B.region)).Nullhomotopic := by
  have hnull : (ContinuousMap.inclusion B.buffer_subset).Nullhomotopic :=
    ⟨⟨p,B.center_region⟩,B.filling⟩
  have hh := hnull.comp_left (carrierInclusion (hK.trans sdiff_subset))
  have he : (ContinuousMap.inclusion B.buffer_subset).comp
      (carrierInclusion (hK.trans sdiff_subset)) =
      carrierInclusion (hK.trans (sdiff_subset.trans B.buffer_subset)) := by
    ext x
    rfl
  rwa [he] at hh

end FixedProtectedBuffer

/-- An actual protected seed and a complete inner Cell can be fixed inside
ANY supplied point neighborhood, without reference to an existing tree. -/
theorem exists_fixed_protected_buffer (p : BoundarySpace)
    (O : Set BoundarySpace) (hO : O ∈ 𝓝 p) :
    Nonempty (FixedProtectedBuffer p O) := by
  letI := boundarySpace_locallyPathConnectedSpace
  obtain ⟨U,hU,hpU,_,hUO,hproper,_,_⟩ :=
    exists_small_nonseparating_winding_domain p O hO
  obtain ⟨V,hV,hpV,hVU,hhom⟩ := exists_open_inclusion_homotopy U hU ⟨p,hpU⟩
  obtain ⟨A,⟨hA,hpA,hAc⟩,hAV⟩ :=
    (isOpen_isPathConnected_basis p).mem_iff.mp (hV.mem_nhds hpV)
  have hAU : A ⊆ U := hAV.trans hVU
  have hApr : A ≠ univ :=
    fun he => hproper (eq_univ_of_forall fun x => hAU (he.symm ▸ mem_univ x))
  obtain ⟨a,γ,hγ,_⟩ := exists_original_winding_loop A hA hAc.isConnected hApr ⟨p,hpA⟩
  let f : C(unitInterval,BoundarySpace) :=
    (singularSubspaceInclusion (A \ {p})).comp γ.toContinuousMap
  let K : Set BoundarySpace := range f
  have hK : IsCompact K := isCompact_range f.continuous
  have hKA : K ⊆ A \ {p} := by
    rintro _ ⟨t,rfl⟩
    exact (γ t).property
  have hpK : p ∉ K := fun hp => (hKA hp).2 (mem_singleton p)
  have hVK : IsOpen (V \ K) := hV.sdiff hK.isClosed
  obtain ⟨D,hpD,hDVK⟩ := exists_small_cell p (V \ K) (hVK.mem_nhds ⟨hpV,hpK⟩)
  have hHU : V \ D.closed ⊆ U \ {p} := by
    intro x hx
    refine ⟨hVU hx.1,?_⟩
    intro he
    have hxp : x = p := mem_singleton_iff.mp he
    exact hx.2 (hxp.symm ▸ subset_closure hpD)
  have hfH (t : unitInterval) : f t ∈ V \ D.closed := by
    refine ⟨hAV (γ t).property.1,?_⟩
    intro htD
    exact (hDVK htD).2 (mem_range_self t)
  let seed : ClosedLoop (V \ D.closed : Set BoundarySpace) := ⟨{
    toFun t := ⟨f t,hfH t⟩
    continuous_toFun := f.continuous.subtype_mk _ },by
      apply Subtype.ext
      exact congrArg (fun x : (A \ {p} : Set BoundarySpace) => x.val)
        (γ.source.trans γ.target.symm)⟩
  let k := ContinuousMap.inclusion
    (show A \ {p} ⊆ U \ {p} from fun _ hx => ⟨hAU hx.1,hx.2⟩)
  have he : map (carrierInclusion hHU) seed = map k (ofPath γ) := by
    apply Subtype.ext
    ext t
    rfl
  have hn : loopClass (map (carrierInclusion hHU) seed) ≠ 0 := by
    rw [he,loopClass_map,loopClass_ofPath]
    exact winding_survives_set_difference hA hU hAU hproper ⟨p,hpA⟩ a γ hγ
  exact ⟨⟨U,hU,hpU,hUO,hproper,V,hV,hpV,hVU,hhom,
    D,hpD,fun x hx => (hDVK hx).1,hHU,seed,hn⟩⟩

end RauzyN4.R148FixedProtectedBuffers

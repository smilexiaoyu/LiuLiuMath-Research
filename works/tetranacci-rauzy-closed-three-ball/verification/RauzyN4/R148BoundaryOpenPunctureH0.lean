import RauzyN4.R148ActualOpenLocalHomology
import DifferentialGeometry.Topology.SphereSeparation.ReducedH0

/-! No finite set separates any connected open domain of the actual boundary.
The pair sequence first proves invertibility of the ACTUAL deleted-point
H0 inclusion. The actual singular H0/path-component comparison then gives
paths, not merely equality of formal ranks. No surface chart is assumed. -/
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
namespace RauzyN4.R148BoundaryOpenPunctureH0
open R148ActualOpenLocalHomology
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Integral H0 detects exactly one actual path component, even when
nonemptiness of the source was not supplied as a separate assumption. -/
theorem pathConnectedSpace_of_integerH0Iso (X : TopCat.{0})
    (e : IntegerHomology.homology X 0 ≅ IntegerHomology.coefficients) :
    PathConnectedSpace X := by
  let E := (DifferentialGeometry.Topology.SphereSeparation.singularH0FinsuppIso X).symm ≪≫ e
  have hr : Module.rank ℤ (ZerothHomotopy X →₀ ℤ) = 1 := by
    simpa using E.toLinearEquiv.lift_rank_eq
  have hc : Cardinal.mk (ZerothHomotopy X) = 1 := by simpa using hr
  obtain ⟨f⟩ := Cardinal.mk_eq_nat_iff.mp hc
  apply pathConnectedSpace_iff_zerothHomotopy.mpr
  exact ⟨⟨f.symm 0⟩, f.injective.subsingleton⟩

/-- The unchanged singleton-complement inclusion in every actual open set. -/
def punctureInclusion (U : Set BoundarySpace) (p : U) (n : ℕ) :
    IntegerHomology.homology (TopCat.of ({p}ᶜ : Set U)) n ⟶
      IntegerHomology.homology (TopCat.of U) n :=
  IntegerHomology.homologyMap (IntegerHomology.inclusion (TopCat.of U) ({p}ᶜ : Set U)) n

/-- Relative H1=0 forbids merging previously distinct path components. -/
theorem punctureInclusionH0_mono (U : Set BoundarySpace) (hU : IsOpen U) (p : U) :
    Mono (punctureInclusion U p 0) := by
  have hs := IntegerHomology.pairSequence_shortExact (TopCat.of U) ({p}ᶜ : Set U)
  exact (hs.homology_exact₁ 1 0 (by simp)).mono_g
    ((actualOpenLocalHomology_isZero U hU p 1 (by decide)).eq_zero_of_src _)

/-- Relative H0=0 says every old path component is still hit. -/
theorem punctureInclusionH0_epi (U : Set BoundarySpace) (hU : IsOpen U) (p : U) :
    Epi (punctureInclusion U p 0) := by
  have hs := IntegerHomology.pairSequence_shortExact (TopCat.of U) ({p}ᶜ : Set U)
  exact (hs.homology_exact₂ 0).epi_f
    ((actualOpenLocalHomology_isZero U hU p 0 (by decide)).eq_zero_of_tgt _)

theorem punctureInclusionH0_isIso (U : Set BoundarySpace) (hU : IsOpen U) (p : U) :
    IsIso (punctureInclusion U p 0) := by
  letI := punctureInclusionH0_mono U hU p
  letI := punctureInclusionH0_epi U hU p
  exact isIso_of_mono_of_epi _

/-- Every connected open domain remains path connected after deleting p. -/
theorem openPuncture_pathConnectedSpace (U : Set BoundarySpace) (hU : IsOpen U)
    (hUc : _root_.IsConnected U) (p : U) : PathConnectedSpace ({p}ᶜ : Set U) := by
  letI := boundarySpace_locallyPathConnectedSpace
  letI : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp
    (hU.isConnected_iff_isPathConnected.mp hUc)
  letI := punctureInclusionH0_isIso U hU p
  exact pathConnectedSpace_of_integerH0Iso _
    (asIso (punctureInclusion U p 0) ≪≫ IntegerHomology.zeroIso (TopCat.of U))

/-- The subtype formulation is transported through the actual inclusion. -/
theorem openDomain_delete_point (U : Set BoundarySpace) (hU : IsOpen U)
    (hUc : _root_.IsConnected U) (p : BoundarySpace) : IsPathConnected (U \ {p}) := by
  letI := boundarySpace_locallyPathConnectedSpace
  by_cases hp : p ∈ U
  · let q : U := ⟨p,hp⟩
    letI := openPuncture_pathConnectedSpace U hU hUc q
    have hc : IsPathConnected ({q}ᶜ : Set U) :=
      isPathConnected_iff_pathConnectedSpace.mpr inferInstance
    have he : Subtype.val '' ({q}ᶜ : Set U) = U \ {p} := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨y.property, fun h => hy (Subtype.ext h)⟩
      · rintro ⟨hx,hxp⟩
        exact ⟨⟨x,hx⟩, fun h => hxp (congrArg (fun z : U => z.val) h), rfl⟩
    rw [← he]
    exact hc.image continuous_subtype_val
  · have he : U \ {p} = U := by
      ext x
      simp only [mem_sdiff, mem_singleton_iff]
      exact ⟨And.left, fun hx => ⟨hx, fun h => hp (h ▸ hx)⟩⟩
    rw [he]
    exact hU.isConnected_iff_isPathConnected.mp hUc

/-- This is a statement about the whole deleted open set, not a nerve. -/
theorem openDomain_delete_finite (U : Set BoundarySpace) (hU : IsOpen U)
    (hUc : _root_.IsConnected U) (F : Finset BoundarySpace) :
    IsPathConnected (U \ (F : Set BoundarySpace)) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    letI := boundarySpace_locallyPathConnectedSpace
    simpa using hU.isConnected_iff_isPathConnected.mp hUc
  | @insert p F hp ih =>
    have hopen : IsOpen (U \ (F : Set BoundarySpace)) :=
      hU.sdiff F.finite_toSet.isClosed
    have h := openDomain_delete_point _ hopen ih.isConnected p
    have he : (U \ (F : Set BoundarySpace)) \ {p} =
        U \ ((insert p F : Finset BoundarySpace) : Set BoundarySpace) := by
      ext x
      simp only [mem_sdiff, Finset.mem_coe, Finset.mem_insert, mem_singleton_iff]
      tauto
    rwa [he] at h

/-- Any specified endpoints in the deleted domain have an actual path
which misses ALL the specified finite obstacles. -/
theorem openDomain_avoiding_finite_paths (U : Set BoundarySpace) (hU : IsOpen U)
    (hUc : _root_.IsConnected U) (F : Finset BoundarySpace)
    (a b : BoundarySpace) (ha : a ∈ U \ (F : Set BoundarySpace))
    (hb : b ∈ U \ (F : Set BoundarySpace)) :
    JoinedIn (U \ (F : Set BoundarySpace)) a b :=
  (openDomain_delete_finite U hU hUc F).joinedIn a ha b hb

end RauzyN4.R148BoundaryOpenPunctureH0

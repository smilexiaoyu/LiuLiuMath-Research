import RauzyN4.TerminalCollarNeighborhoodEquivalence
import RauzyN4.CapturedClosedCover
import RauzyN4.FinitePathCarrierGroups
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
An actual collared closed cover absorbs a side whose boundary inclusion
is a fundamental-group isomorphism.  No injectivity of the other boundary
map is assumed.  The proof constructs the same collar open cover, proves
its right overlap map bijective, applies actual based van Kampen, and
returns to the literal left closed side through the actual deformation
retraction.
-/

noncomputable section
open Set Topology CategoryTheory
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.CollaredClosedCoverEquivalence

open TerminalCollarPrimitives TerminalCollarNeighborhoodEquivalence

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

universe u

private theorem mapOfEq_rfl {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) (x : A) :
    FundamentalGroup.mapOfEq f (rfl : f x = f x) = FundamentalGroup.map f x := by
  ext g
  rw [FundamentalGroup.mapOfEq_apply]
  exact eq_of_heq (Path.Homotopic.Quotient.cast_heq rfl rfl)

private theorem map_comp_hom {A B C : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (f : C(A, B)) (g : C(B, C)) (x : A) :
    FundamentalGroup.map (g.comp f) x =
      (FundamentalGroup.map g (f x)).comp (FundamentalGroup.map f x) := by
  ext a
  induction a using Path.Homotopic.Quotient.ind with
  | mk p => rfl

private theorem middle_bijective {A B C D : Type*}
    (a : A → B) (b : B → C) (c : C → D)
    (ha : Function.Bijective a) (hc : Function.Bijective c)
    (hall : Function.Bijective (fun x => c (b (a x)))) :
    Function.Bijective b := by
  constructor
  · intro x y hxy
    obtain ⟨x', rfl⟩ := ha.2 x
    obtain ⟨y', rfl⟩ := ha.2 y
    exact congrArg a (hall.1 (congrArg c hxy))
  · intro y
    obtain ⟨x, hx⟩ := hall.2 (c y)
    exact ⟨a x, hc.1 hx⟩

private theorem surjective_at_other_basepoint {A B : Type u}
    [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) {x y : A} (r : Path x y)
    (h : Function.Surjective (FundamentalGroup.map f x)) :
    Function.Surjective (FundamentalGroup.map f y) := by
  intro g
  obtain ⟨v, hv⟩ := h (fundamentalGroupChangeBasepoint (r.map f.continuous) g)
  refine ⟨(fundamentalGroupChangeBasepoint r).symm v, ?_⟩
  apply (fundamentalGroupChangeBasepoint (r.map f.continuous)).injective
  rw [fundamentalGroupChangeBasepoint_map, MulEquiv.apply_symm_apply, hv]

/-- Direct use of the actual based van Kampen pushout.  An isomorphism
from the overlap to the right side makes the left ambient map an
isomorphism, without a left-overlap injectivity premise. -/
theorem open_cover_left_bijective {X : Type u} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    [PathConnectedSpace U] [PathConnectedSpace V]
    [PathConnectedSpace (↑(U ∩ V))] (z : ↑(U ∩ V))
    (hR : Function.Bijective (FundamentalGroup.map (interToRight U V) z)) :
    Function.Bijective
      (FundamentalGroup.map (subsetToAmbient U) (interToLeft U V z)) := by
  have hR' : Function.Bijective (fundamentalGroupInterToRight U V z.val z.property) := by
    change Function.Bijective (FundamentalGroup.mapOfEq (interToRight U V)
      (rfl : interToRight U V z = interToRight U V z))
    rw [mapOfEq_rfl]
    exact hR
  letI : IsIso (fundamentalGroupInterToRight U V z.val z.property) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hR'
  have hp := fundamentalGroup_isPushout U V hU hV hcover z.val z.property
  letI : IsIso (fundamentalGroupLeftToAmbient U z.val z.property.1) :=
    hp.isIso_inl_of_isIso
  have hL := ConcreteCategory.bijective_of_isIso
    (fundamentalGroupLeftToAmbient U z.val z.property.1)
  change Function.Bijective (FundamentalGroup.mapOfEq (subsetToAmbient U)
    (rfl : subsetToAmbient U (interToLeft U V z) =
      subsetToAmbient U (interToLeft U V z))) at hL
  rwa [mapOfEq_rfl] at hL

/-- The conclusion concerns the original literal inclusion `P → X` at
every actual point of `P`.  Every collar-neighbourhood comparison and the
based pushout are constructed in this proof. -/
theorem left_bijective_of_right_boundary_bijective
    {X S : Type u} [TopologicalSpace X] [TopologicalSpace S]
    [PathConnectedSpace S] {e : S → X} (c : ThreeManifold.TwoSidedCollar e)
    {P Q : Set X}
    (hcover : P ∪ Q = univ) (hmeet : P ∩ Q = Set.range e)
    (hPcl : closure (P \ Q) = P) (hQcl : closure (Q \ P) = Q)
    (hPconn : IsPathConnected P) (hQconn : IsPathConnected Q)
    (hright : ∀ s : S, Function.Bijective (FundamentalGroup.map
      (domainBoundaryInclusion c (hmeet.symm.subset.trans inter_subset_right)) s)) :
    ∀ x : P, Function.Bijective (FundamentalGroup.map (subsetToAmbient P) x) := by
  classical
  have hP : IsClosed P := hPcl ▸ isClosed_closure
  have hQ : IsClosed Q := hQcl ▸ isClosed_closure
  have hQP : Q ∪ P = univ := (union_comm Q P).trans hcover
  have hPf : frontier P = Set.range e :=
    (frontier_eq_inter_of_closure_sdiff_eq hcover hPcl hQcl).trans hmeet
  have hQf : frontier Q = Set.range e :=
    (frontier_eq_inter_of_closure_sdiff_eq hQP hQcl hPcl).trans
      ((inter_comm Q P).trans hmeet)
  obtain ⟨d, _, hdP, hdQ, hUV, hUVinter⟩ :=
    TerminalCollaredCover.exists_open_cover_of_closed_cover c hcover hmeet hPcl hQcl
  let U := domainNeighborhood d P
  let V := domainNeighborhood d.reverse Q
  let j : d.range ≃ₜ ↑(U ∩ V) := (Homeomorph.setCongr hUVinter).symm
  let z : C(S, ↑(U ∩ V)) :=
    (⟨j, j.continuous⟩ : C(d.range, ↑(U ∩ V))).comp (zeroSection d)
  have hz (s : S) : (z s).val = e s := zeroSection_coe d s
  let ep : ↑(U ∩ V) ≃ₕ S := j.symm.toHomotopyEquiv.trans (rangeHomotopyEquiv d)
  have hzinv : Function.LeftInverse ep z := by
    intro s
    change rangeHomotopyEquiv d (j.symm (j (zeroSection d s))) = s
    rw [j.symm_apply_apply, rangeHomotopyEquiv_zeroSection]
  let r := domainRetraction d.reverse hdQ
  have hQcomp : r.comp ((interToRight U V).comp z) =
      domainBoundaryInclusion c (hmeet.symm.subset.trans inter_subset_right) := by
    apply ContinuousMap.ext
    intro s
    have hfix := domainRetraction_leftInverse d.reverse hQ hQf.subset hdQ
      (domainBoundaryInclusion c (hmeet.symm.subset.trans inter_subset_right) s)
    exact (congrArg r (Subtype.ext (hz s))).trans hfix
  letI : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp
    (CapturedCollarHelpers.neighborhood_pathConnected d hP hPf.subset
      (hmeet.symm.subset.trans inter_subset_left) hPconn)
  letI : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.mp
    (CapturedCollarHelpers.neighborhood_pathConnected d.reverse hQ hQf.subset
      (hmeet.symm.subset.trans inter_subset_right) hQconn)
  letI : PathConnectedSpace d.range := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_range d.isOpenEmbedding_toFun.continuous)
  letI : PathConnectedSpace (↑(U ∩ V)) :=
    j.surjective.pathConnectedSpace j.continuous
  let s : S := Classical.arbitrary S
  have hzbij : Function.Bijective (FundamentalGroup.map z s) :=
    bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse ep z hzinv s
  have hrbij : Function.Bijective
      (FundamentalGroup.map r (interToRight U V (z s))) :=
    domainRetraction_pi1_bijective d.reverse hQ hQf.subset hdQ _
  have htotal : Function.Bijective
      (FundamentalGroup.map (r.comp ((interToRight U V).comp z)) s) := by
    rw [hQcomp]
    exact hright s
  rw [map_comp_hom, map_comp_hom] at htotal
  have hiV : Function.Bijective (FundamentalGroup.map (interToRight U V) (z s)) :=
    middle_bijective (FundamentalGroup.map z s)
      (FundamentalGroup.map (interToRight U V) (z s))
      (FundamentalGroup.map r (interToRight U V (z s))) hzbij hrbij htotal
  have hUbij := open_cover_left_bijective U V
    (isOpen_domainNeighborhood d P) (isOpen_domainNeighborhood d.reverse Q)
    hUV (z s) hiV
  let jP := domainInclusion d hP hPf.subset
  have hjP : (subsetToAmbient U).comp jP = subsetToAmbient P := by
    ext x
    rfl
  intro x
  let q : Path (interToLeft U V (z s)) (jP x) := PathConnectedSpace.somePath _ _
  have hu : Function.Bijective (FundamentalGroup.map (subsetToAmbient U) (jP x)) :=
    ⟨InjectiveOpenCoverGluing.injective_map_at_path_target (subsetToAmbient U) q hUbij.1,
      surjective_at_other_basepoint (subsetToAmbient U) q hUbij.2⟩
  rw [← hjP, map_comp_hom]
  exact hu.comp (domainInclusion_pi1_bijective d hP hPf.subset hdP x)

end RauzyN4.CollaredClosedCoverEquivalence

import RauzyN4.AnnularTwoComponentExponent
import RauzyN4.TerminalCollarNeighborhoodEquivalence
import RauzyN4.CapturedClosedCover
import RauzyN4.CollarPositivePush

/-!
The actual homotopies needed to exclude a separating early cut.
A collared closed side is first reached by the actual collar retraction
and is then pushed into its own interior by the actual positive-time
collar push.  Thus the resulting source-piece homotopy avoids the core
circle, rather than ending on a closed side which still contains it.

The final theorem internally constructs the source connected-overlap
open cover and both piece homotopies, then applies the actual target
integral exponent obstruction.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.AnnularSeparatingCollarObstruction

open TerminalCollarPrimitives TerminalCollarNeighborhoodEquivalence
open AnnularTwoComponentCover

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

universe u

variable {B S X : Type u} [TopologicalSpace B] [TopologicalSpace S]
  [TopologicalSpace X] [CompactSpace B] [T2Space S]
  {e : B → S} (c : ThreeManifold.TwoSidedCollar e)

include c

/-- An actual open collar enlargement deforms into the interior of
its actual closed side.  Only the image of that interior must lie in
the prescribed target set. -/
theorem exists_piece_homotopy_into_target
    {P : Set S} (hP : IsClosed P) (hfront : frontier P ⊆ range e)
    (hside : ∀ p : B × ℝ, c.toFun p ∈ P ↔ p.2 ≤ 0)
    (f : C(S, X)) (T : Set X) (hf : MapsTo f (interior P) T) :
    ∃ (g : C(domainNeighborhood c P, X))
      (H : (f.comp (subsetToAmbient (domainNeighborhood c P))).Homotopy g),
      MapsTo g univ T := by
  let r := domainRetraction c hside
  let j := domainInclusion c hP hfront
  let incN : C(domainNeighborhood c P, S) := subsetToAmbient (domainNeighborhood c P)
  let incP : C(P, S) := subsetToAmbient P
  let inward := CollarPositivePush.inwardMap c hfront hside
  let endpoint : C(P, P) :=
    ⟨fun x => inward (1, x), inward.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let push : (ContinuousMap.id P).Homotopy endpoint :=
    { toFun := inward
      continuous_toFun := inward.continuous
      map_zero_left := CollarPositivePush.inwardMap_zero c hfront hside
      map_one_left := fun _ => rfl }
  let g : C(domainNeighborhood c P, X) := ((f.comp incP).comp endpoint).comp r
  have hstart : (f.comp incN).Homotopic ((f.comp incP).comp r) := by
    have h := (ContinuousMap.Homotopic.refl (f.comp incN)).comp
      (domainHomotopyEquiv c hP hfront hside).left_inv.symm
    exact h
  have hpush : ((f.comp incP).comp r).Homotopic g :=
    ((ContinuousMap.Homotopic.refl (f.comp incP)).comp
      (show (ContinuousMap.id P).Homotopic endpoint from ⟨push⟩)).comp
        (ContinuousMap.Homotopic.refl r)
  obtain ⟨H⟩ := hstart.trans hpush
  refine ⟨g, H, ?_⟩
  intro x _
  change f (inward (1, r x) : P) ∈ T
  apply hf
  exact CollarPositivePush.inwardMap_positive c hfront hside 1 (by norm_num) (r x)

/-- A genuinely separating collared source circle is incompatible with
whole-space fundamental-group surjectivity onto a target having an
actual connected cut side and two overlap components.

Only geometric containment of the two source side interiors in the
target cut-open set is required.  Both actual open-piece homotopies
and the connected-overlap source van Kampen input are constructed here. -/
theorem not_surjective_of_actual_separating_collared_cover
    [PathConnectedSpace B]
    (D : Data X)
    (pU : Path (D.pointU false) (D.pointU true))
    (pV : Path (D.pointV false) (D.pointV true))
    {P Q : Set S}
    (hcover : P ∪ Q = univ) (hmeet : P ∩ Q = range e)
    (hPcl : closure (P \ Q) = P) (hQcl : closure (Q \ P) = Q)
    (hPconn : IsPathConnected P) (hQconn : IsPathConnected Q)
    (f : C(S, X)) (hfP : MapsTo f (interior P) D.U)
    (hfQ : MapsTo f (interior Q) D.U) (s : B) :
    ¬ Function.Surjective (FundamentalGroup.map f (e s)) := by
  have hP : IsClosed P := hPcl ▸ isClosed_closure
  have hQ : IsClosed Q := hQcl ▸ isClosed_closure
  have hQP : Q ∪ P = univ := (union_comm Q P).trans hcover
  have hPf : frontier P = range e :=
    (frontier_eq_inter_of_closure_sdiff_eq hcover hPcl hQcl).trans hmeet
  have hQf : frontier Q = range e :=
    (frontier_eq_inter_of_closure_sdiff_eq hQP hQcl hPcl).trans
      ((inter_comm Q P).trans hmeet)
  obtain ⟨d, _, hdP, hdQ, hUV, hUVinter⟩ :=
    TerminalCollaredCover.exists_open_cover_of_closed_cover c hcover hmeet hPcl hQcl
  let U := domainNeighborhood d P
  let V := domainNeighborhood d.reverse Q
  let j : d.range ≃ₜ ↥(U ∩ V) := (Homeomorph.setCongr hUVinter).symm
  letI : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp
    (CapturedCollarHelpers.neighborhood_pathConnected d hP hPf.subset
      (hmeet.symm.subset.trans inter_subset_left) hPconn)
  letI : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.mp
    (CapturedCollarHelpers.neighborhood_pathConnected d.reverse hQ hQf.subset
      (hmeet.symm.subset.trans inter_subset_right) hQconn)
  letI : PathConnectedSpace d.range := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_range d.isOpenEmbedding_toFun.continuous)
  letI : PathConnectedSpace ↥(U ∩ V) :=
    j.surjective.pathConnectedSpace j.continuous
  obtain ⟨gU, HU, hgU⟩ := exists_piece_homotopy_into_target d hP hPf.subset hdP f D.U hfP
  obtain ⟨gV, HV, hgV⟩ := exists_piece_homotopy_into_target d.reverse hQ hQf.subset hdQ f D.U hfQ
  have hx : e s ∈ U ∩ V := by
    rw [hUVinter]
    exact ⟨(s, 0), d.zero_eq s⟩
  exact IntegralExponent.not_surjective_of_connected_cover_deforms_into_left D pU pV
    U V (isOpen_domainNeighborhood d P) (isOpen_domainNeighborhood d.reverse Q) hUV
    (e s) hx f gU HU hgU gV HV hgV

/-- The geometric support premise can be supplied just on the actual
complement of the source core circle.  Interior-side containment is
then proved from the actual frontier identities. -/
theorem not_surjective_of_separating_core_complement
    [PathConnectedSpace B]
    (D : Data X)
    (pU : Path (D.pointU false) (D.pointU true))
    (pV : Path (D.pointV false) (D.pointV true))
    {P Q : Set S}
    (hcover : P ∪ Q = univ) (hmeet : P ∩ Q = range e)
    (hPcl : closure (P \ Q) = P) (hQcl : closure (Q \ P) = Q)
    (hPconn : IsPathConnected P) (hQconn : IsPathConnected Q)
    (f : C(S, X)) (hf : MapsTo f (range e)ᶜ D.U) (s : B) :
    ¬ Function.Surjective (FundamentalGroup.map f (e s)) := by
  have hPf : frontier P = range e :=
    (frontier_eq_inter_of_closure_sdiff_eq hcover hPcl hQcl).trans hmeet
  have hQP : Q ∪ P = univ := (union_comm Q P).trans hcover
  have hQf : frontier Q = range e :=
    (frontier_eq_inter_of_closure_sdiff_eq hQP hQcl hPcl).trans
      ((inter_comm Q P).trans hmeet)
  apply not_surjective_of_actual_separating_collared_cover c D pU pV
    hcover hmeet hPcl hQcl hPconn hQconn f _ _ s
  · intro x hx
    apply hf
    intro he
    have hfront : x ∈ frontier P := hPf.symm ▸ he
    exact hfront.2 hx
  · intro x hx
    apply hf
    intro he
    have hfront : x ∈ frontier Q := hQf.symm ▸ he
    exact hfront.2 hx

/-- For an actual proper annulus cut, the exact early trace says that
the target annulus core has precisely this source circle as preimage.
If the target cut-open set contains the complement of that annulus,
all source support premises are paid by these literal set identities. -/
theorem not_surjective_of_separating_exact_core_trace
    [PathConnectedSpace B]
    (D : Data X)
    (pU : Path (D.pointU false) (D.pointU true))
    (pV : Path (D.pointV false) (D.pointV true))
    {P Q : Set S}
    (hcover : P ∪ Q = univ) (hmeet : P ∩ Q = range e)
    (hPcl : closure (P \ Q) = P) (hQcl : closure (Q \ P) = Q)
    (hPconn : IsPathConnected P) (hQconn : IsPathConnected Q)
    (f : C(S, X)) (A : Set X) (htrace : f ⁻¹' A = range e)
    (hcut : Aᶜ ⊆ D.U) (s : B) :
    ¬ Function.Surjective (FundamentalGroup.map f (e s)) := by
  apply not_surjective_of_separating_core_complement c D pU pV
    hcover hmeet hPcl hQcl hPconn hQconn f _ s
  intro x hx
  apply hcut
  intro hA
  apply hx
  rw [← htrace]
  exact hA

end RauzyN4.AnnularSeparatingCollarObstruction

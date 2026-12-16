import RauzyN4.AnnularVanKampen
import RauzyN4.TerminalCollarNeighborhoodEquivalence
import RauzyN4.CapturedClosedCover

/-!
A connected seam detected in both actual closed sides is detected in
 their actual union.  The collar enlargement, its actual overlap,
 both homotopy equivalences, and the amalgam normal-form injections
 are constructed in this file.
-/

noncomputable section
open Set Topology Classical CategoryTheory
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.CollaredAmalgamInjection

open TerminalCollarPrimitives TerminalCollarNeighborhoodEquivalence
open AnnularVanKampen

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

universe u

private theorem mapOfEq_rfl {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    (f : C(S, T)) (x : S) :
    FundamentalGroup.mapOfEq f (rfl : f x = f x) = FundamentalGroup.map f x := by
  apply MonoidHom.ext
  intro p
  simp only [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  rfl

private theorem map_comp {S T U : Type*}
    [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace U]
    (f : C(S, T)) (g : C(T, U)) (x : S) :
    (FundamentalGroup.map g (f x)).comp (FundamentalGroup.map f x) =
      FundamentalGroup.map (g.comp f) x := by
  apply MonoidHom.ext
  intro p
  change Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.map p f) g = Path.Homotopic.Quotient.map p (g.comp f)
  rw [← Path.Homotopic.Quotient.map_comp]

private theorem homeomorph_bijective {S T : Type u}
    [TopologicalSpace S] [TopologicalSpace T] (e : S ≃ₜ T) (x : S) :
    Function.Bijective (FundamentalGroup.map (⟨e, e.continuous⟩ : C(S, T)) x) := by
  have h := fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    e.toHomotopyEquiv x (e x) rfl
  rw [mapOfEq_rfl] at h
  exact h

/-- Actual factor injection for a connected open cover. -/
theorem left_inclusion_injective_of_actual_open_cover
    {X : Type u} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (x : X) (hx : x ∈ U ∩ V)
    [PathConnectedSpace U] [PathConnectedSpace V] [PathConnectedSpace ↥(U ∩ V)]
    (hL : Function.Injective
      (FundamentalGroup.map (interToLeft U V) (overlapBasepoint U V x hx)))
    (hR : Function.Injective
      (FundamentalGroup.map (interToRight U V) (overlapBasepoint U V x hx))) :
    Function.Injective
      (FundamentalGroup.map (subsetToAmbient U) (leftBasepoint U x hx.1)) := by
  have hφ : ∀ i, Function.Injective (AnnularVanKampen.fundamentalGroupAmalgamation U V x hx i) := by
    intro i
    cases i
    · intro a b hab
      apply hL
      simpa only [AnnularVanKampen.fundamentalGroupAmalgamation, fundamentalGroupInterToLeft,
        GrpCat.hom_ofHom, mapOfEq_rfl, AnnularVanKampen.fundamentalGroupFactor,
        interToLeft, overlapBasepoint, leftBasepoint, ContinuousMap.coe_mk] using hab
    · intro a b hab
      apply hR
      simpa only [AnnularVanKampen.fundamentalGroupAmalgamation, fundamentalGroupInterToRight,
        GrpCat.hom_ofHom, mapOfEq_rfl, AnnularVanKampen.fundamentalGroupFactor,
        interToRight, overlapBasepoint, rightBasepoint, ContinuousMap.coe_mk] using hab
  let e := AnnularVanKampen.fundamentalGroupEquivAmalgamatedProduct U V hU hV hcover x hx
  have h := e.injective.comp (Monoid.PushoutI.of_injective hφ false)
  change Function.Injective (e.toMonoidHom.comp
    (AnnularVanKampen.fundamentalGroupAmalgamatedProductLeft U V x hx).hom) at h
  rw [AnnularVanKampen.fundamentalGroupEquivAmalgamatedProduct_comp_left] at h
  intro a b hab
  apply h
  simpa only [fundamentalGroupLeftToAmbient, GrpCat.hom_ofHom, mapOfEq_rfl,
    subsetToAmbient, leftBasepoint, ContinuousMap.coe_mk] using hab

private theorem injective_after_surjective_source
    {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (j : C(A, B)) (f : C(B, C)) (a : A)
    (hj : Function.Surjective (FundamentalGroup.map j a))
    (hfj : Function.Injective (FundamentalGroup.map (f.comp j) a)) :
    Function.Injective (FundamentalGroup.map f (j a)) := by
  rw [← map_comp] at hfj
  intro x y hxy
  obtain ⟨x', rfl⟩ := hj x
  obtain ⟨y', rfl⟩ := hj y
  exact congrArg (FundamentalGroup.map j a) (hfj hxy)

/-- The same seam's literal inclusion in the original space is
injective once its two actual closed-side inclusions are injective.
No fundamental-group presentation of the union is an input. -/
theorem seam_injective_of_actual_closed_sides
    {B X : Type u} [TopologicalSpace B] [TopologicalSpace X]
    [CompactSpace B] [PathConnectedSpace B] [T2Space X]
    {e : B → X} (c : ThreeManifold.TwoSidedCollar e)
    {P Q : Set X} (hcover : P ∪ Q = univ) (hmeet : P ∩ Q = range e)
    (hPcl : closure (P \ Q) = P) (hQcl : closure (Q \ P) = Q)
    (hPconn : IsPathConnected P) (hQconn : IsPathConnected Q)
    (sP : C(B, P)) (sQ : C(B, Q))
    (hsP : ∀ b, (sP b : X) = e b) (hsQ : ∀ b, (sQ b : X) = e b)
    (b : B) (hiP : Function.Injective (FundamentalGroup.map sP b))
    (hiQ : Function.Injective (FundamentalGroup.map sQ b)) :
    Function.Injective (FundamentalGroup.map ((subsetToAmbient P).comp sP) b) := by
  have hP : IsClosed P := hPcl ▸ isClosed_closure
  have hQ : IsClosed Q := hQcl ▸ isClosed_closure
  have hQP : Q ∪ P = univ := (union_comm Q P).trans hcover
  have hPf : frontier P = range e :=
    (frontier_eq_inter_of_closure_sdiff_eq hcover hPcl hQcl).trans hmeet
  have hQf : frontier Q = range e :=
    (frontier_eq_inter_of_closure_sdiff_eq hQP hQcl hPcl).trans
      ((inter_comm Q P).trans hmeet)
  obtain ⟨d, _, hdP, hdQ, hUV, hmeetUV⟩ :=
    TerminalCollaredCover.exists_open_cover_of_closed_cover c hcover hmeet hPcl hQcl
  let U := domainNeighborhood d P
  let V := domainNeighborhood d.reverse Q
  let ec : d.range ≃ₜ ↥(U ∩ V) := (Homeomorph.setCongr hmeetUV).symm
  let j : C(B, ↥(U ∩ V)) := (⟨ec, ec.continuous⟩ : C(_, _)).comp (zeroSection d)
  have hjval (a : B) : (j a : X) = e a := zeroSection_coe d a
  letI : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp
    (CapturedCollarHelpers.neighborhood_pathConnected d hP hPf.subset
      (hmeet.symm.subset.trans inter_subset_left) hPconn)
  letI : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.mp
    (CapturedCollarHelpers.neighborhood_pathConnected d.reverse hQ hQf.subset
      (hmeet.symm.subset.trans inter_subset_right) hQconn)
  letI : PathConnectedSpace d.range := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_range d.isOpenEmbedding_toFun.continuous)
  letI : PathConnectedSpace ↥(U ∩ V) := ec.surjective.pathConnectedSpace ec.continuous
  have hj : Function.Bijective (FundamentalGroup.map j b) := by
    rw [show j = (⟨ec, ec.continuous⟩ : C(_, _)).comp (zeroSection d) from rfl,
      ← map_comp]
    exact (homeomorph_bijective ec (zeroSection d b)).comp
      (bijective_fundamentalGroup_map_zeroSection d b)
  let pU := domainInclusion d hP hPf.subset
  let pV := domainInclusion d.reverse hQ hQf.subset
  have hleft : (interToLeft U V).comp j = pU.comp sP := by
    apply ContinuousMap.ext
    intro a
    apply Subtype.ext
    exact (hjval a).trans (hsP a).symm
  have hright : (interToRight U V).comp j = pV.comp sQ := by
    apply ContinuousMap.ext
    intro a
    apply Subtype.ext
    exact (hjval a).trans (hsQ a).symm
  have hLj : Function.Injective (FundamentalGroup.map ((interToLeft U V).comp j) b) := by
    rw [hleft, ← map_comp]
    exact (domainInclusion_pi1_bijective d hP hPf.subset hdP (sP b)).1.comp hiP
  have hRj : Function.Injective (FundamentalGroup.map ((interToRight U V).comp j) b) := by
    rw [hright, ← map_comp]
    exact (domainInclusion_pi1_bijective d.reverse hQ hQf.subset hdQ (sQ b)).1.comp hiQ
  have hL := injective_after_surjective_source j (interToLeft U V) b hj.2 hLj
  have hR := injective_after_surjective_source j (interToRight U V) b hj.2 hRj
  have hx : e b ∈ U ∩ V := (hjval b) ▸ (j b).property
  have hjpoint : j b = overlapBasepoint U V (e b) hx := Subtype.ext (hjval b)
  rw [hjpoint] at hL hR
  have hUinj := left_inclusion_injective_of_actual_open_cover U V
    (isOpen_domainNeighborhood d P) (isOpen_domainNeighborhood d.reverse Q)
    hUV (e b) hx hL hR
  have hpoint : pU (sP b) = leftBasepoint U (e b) hx.1 := Subtype.ext (hsP b)
  rw [← hpoint] at hUinj
  have hp := hUinj.comp
    ((domainInclusion_pi1_bijective d hP hPf.subset hdP (sP b)).1.comp hiP)
  change Function.Injective
    ((FundamentalGroup.map (subsetToAmbient U) (pU (sP b))).comp
      ((FundamentalGroup.map pU (sP b)).comp (FundamentalGroup.map sP b))) at hp
  rw [← MonoidHom.comp_assoc, map_comp, map_comp] at hp
  exact hp

end RauzyN4.CollaredAmalgamInjection

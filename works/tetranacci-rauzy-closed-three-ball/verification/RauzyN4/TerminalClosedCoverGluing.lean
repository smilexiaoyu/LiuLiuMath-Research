import RauzyN4.TerminalCollaredCover
import RauzyN4.DisconnectedOpenCoverGluing
import RauzyN4.InjectiveOpenCoverGluing

/-! Injectivity for an actual collared closed cover with an arbitrary interface.

All boundary components are retained.  Each arbitrary overlap point is joined
inside its actual collar fiber to the zero section, preserving the original
maps and basepoints throughout the based-fundamental-group comparisons.
-/

noncomputable section
open Set
open scoped ContinuousMap
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.VanKampen
open RauzyN4.TerminalCollarPrimitives

namespace RauzyN4.TerminalCollaredCover

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

universe u
variable {X : Type u} [TopologicalSpace X]

theorem injective_of_collared_closed_cover
    {S : Type u} [TopologicalSpace S] {e : S → X}
    (c : ThreeManifold.TwoSidedCollar e)
    {P Q : Set X}
    (hcover : P ∪ Q = univ) (hmeet : P ∩ Q = Set.range e)
    (hPcl : closure (P \ Q) = P) (hQcl : closure (Q \ P) = Q)
    (hleft : ∀ s : S, Function.Injective (FundamentalGroup.map
      ((domainBoundaryInclusion c) (hmeet.symm.subset.trans inter_subset_left)) s))
    (hright : ∀ s : S, Function.Injective (FundamentalGroup.map
      ((domainBoundaryInclusion c) (hmeet.symm.subset.trans inter_subset_right)) s)) :
    (∀ b : P, Function.Injective (FundamentalGroup.map (subsetToAmbient P) b)) ∧
      (∀ b : Q, Function.Injective (FundamentalGroup.map (subsetToAmbient Q) b)) := by
  have hP : IsClosed P := hPcl ▸ isClosed_closure
  have hQ : IsClosed Q := hQcl ▸ isClosed_closure
  have hQP : Q ∪ P = univ := (union_comm Q P).trans hcover
  have hPf : frontier P = Set.range e :=
    (frontier_eq_inter_of_closure_sdiff_eq hcover hPcl hQcl).trans hmeet
  have hQf : frontier Q = Set.range e :=
    (frontier_eq_inter_of_closure_sdiff_eq hQP hQcl hPcl).trans
      ((inter_comm Q P).trans hmeet)
  obtain ⟨d, _, hdP, hdrQ, hUV, hUVinter⟩ :=
    exists_open_cover_of_closed_cover c hcover hmeet hPcl hQcl
  let U := (domainNeighborhood d) P
  let V := (domainNeighborhood d.reverse) Q
  have hU : IsOpen U := (isOpen_domainNeighborhood d) P
  have hV : IsOpen V := (isOpen_domainNeighborhood d.reverse) Q
  let j : d.range ≃ₜ ↑(U ∩ V) := (Homeomorph.setCongr hUVinter).symm
  let z : C(S, ↑(U ∩ V)) :=
    (⟨j, j.continuous⟩ : C(d.range, ↑(U ∩ V))).comp (zeroSection d)
  have hz (x : S) : (z x).val = e x := (zeroSection_coe d) x
  let ep : ↑(U ∩ V) ≃ₕ S := j.symm.toHomotopyEquiv.trans (rangeHomotopyEquiv d)
  have hzinv : Function.LeftInverse ep z := by
    intro x
    change (rangeHomotopyEquiv d) (j.symm (j ((zeroSection d) x))) = x
    rw [j.symm_apply_apply, (rangeHomotopyEquiv_zeroSection d)]
  have hPcomp : ((domainRetraction d) hdP).comp ((interToLeft U V).comp z) =
      (domainBoundaryInclusion c) (hmeet.symm.subset.trans inter_subset_left) := by
    apply ContinuousMap.ext
    intro x
    have hfix := (domainRetraction_leftInverse d) hP hPf.subset hdP
      ((domainBoundaryInclusion c) (hmeet.symm.subset.trans inter_subset_left) x)
    exact (congrArg ((domainRetraction d) hdP) (Subtype.ext (hz x))).trans hfix
  have hQcomp : ((domainRetraction d.reverse) hdrQ).comp ((interToRight U V).comp z) =
      (domainBoundaryInclusion c) (hmeet.symm.subset.trans inter_subset_right) := by
    apply ContinuousMap.ext
    intro x
    have hfix := (domainRetraction_leftInverse d.reverse) hQ hQf.subset hdrQ
      ((domainBoundaryInclusion c) (hmeet.symm.subset.trans inter_subset_right) x)
    exact (congrArg ((domainRetraction d.reverse) hdrQ) (Subtype.ext (hz x))).trans hfix
  have transfer (s : S) {Y Z : Set X}
      (i : C(↑(U ∩ V), Y)) (r : C(Y, Z)) (f : C(S, Z))
      (hf : r.comp (i.comp z) = f)
      (hi : Function.Injective (FundamentalGroup.map f s)) :
      Function.Injective (FundamentalGroup.map i (z s)) := by
    have hzbij := bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse ep z hzinv s
    apply (injective_iff_map_eq_one _).mpr
    intro q hq
    obtain ⟨a, ha⟩ := hzbij.2 q
    have han : FundamentalGroup.map f s a = 1 := by
      rw [← hf]
      change Path.Homotopic.Quotient.map a _ = .refl _
      rw [Path.Homotopic.Quotient.map_comp, Path.Homotopic.Quotient.map_comp]
      change FundamentalGroup.map r _
        (FundamentalGroup.map i (z s) (FundamentalGroup.map z s a)) = 1
      rw [ha, hq, map_one]
    have haone : a = 1 := hi (han.trans (map_one _).symm)
    exact ha.symm.trans (haone ▸ map_one _)
  have hreach (y : ↑(U ∩ V)) : ∃ s : S, Nonempty (Path (z s) y) := by
    let w := j.symm y
    let q := d.homeomorphRange.symm w
    let s := q.1
    let pr : Path (0 : ℝ) q.2 := PathConnectedSpace.somePath 0 q.2
    refine ⟨s, ⟨{
      toFun := fun t => j (d.homeomorphRange (s, pr t))
      continuous_toFun := j.continuous.comp
        (d.homeomorphRange.continuous.comp (continuous_const.prodMk pr.continuous))
      source' := ?_
      target' := ?_
    }⟩⟩
    · rw [pr.source]
      rfl
    · rw [pr.target]
      change j (d.homeomorphRange (d.homeomorphRange.symm (j.symm y))) = y
      rw [d.homeomorphRange.apply_symm_apply, j.apply_symm_apply]
  have hUL (y : ↑(U ∩ V)) :
      Function.Injective (FundamentalGroup.map (interToLeft U V) y) := by
    obtain ⟨s, ⟨p⟩⟩ := hreach y
    exact InjectiveOpenCoverGluing.injective_map_at_path_target (interToLeft U V) p
      (transfer s (interToLeft U V) ((domainRetraction d) hdP) _ hPcomp (hleft s))
  have hVR (y : ↑(U ∩ V)) :
      Function.Injective (FundamentalGroup.map (interToRight U V) y) := by
    obtain ⟨s, ⟨p⟩⟩ := hreach y
    exact InjectiveOpenCoverGluing.injective_map_at_path_target (interToRight U V) p
      (transfer s (interToRight U V) ((domainRetraction d.reverse) hdrQ) _ hQcomp (hright s))
  constructor
  · intro b
    let i := (domainInclusion d) hP hPf.subset
    have hi := injective_fundamentalGroup_map_of_leftInverse i
      ((domainRetraction d) hdP) ((domainRetraction_leftInverse d) hP hPf.subset hdP) b
    have hA := DisconnectedOpenCoverGluing.injective_left U V hUL hVR hU hV hUV (i b)
    have hcomp := hA.comp hi
    intro p q hpq
    apply hcomp
    change (Path.Homotopic.Quotient.map p i).map (subsetToAmbient U) =
      (Path.Homotopic.Quotient.map q i).map (subsetToAmbient U)
    rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]
    exact hpq
  · intro b
    let i := (domainInclusion d.reverse) hQ hQf.subset
    have hi := injective_fundamentalGroup_map_of_leftInverse i
      ((domainRetraction d.reverse) hdrQ)
      ((domainRetraction_leftInverse d.reverse) hQ hQf.subset hdrQ) b
    have hA := DisconnectedOpenCoverGluing.injective_right U V hUL hVR hU hV hUV (i b)
    have hcomp := hA.comp hi
    intro p q hpq
    apply hcomp
    change (Path.Homotopic.Quotient.map p i).map (subsetToAmbient V) =
      (Path.Homotopic.Quotient.map q i).map (subsetToAmbient V)
    rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]
    exact hpq

end RauzyN4.TerminalCollaredCover

import RauzyN4.AnnularActualClosedCutInjection
import RauzyN4.NonseparatingPrismCover

/-!
An actual cut-side detector suffices to pay the HNN edge injections.
This direction is needed for surface arguments: the new boundary
circles can be detected inside the cut even before the original core
circle is known to be essential in the uncut surface.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.CollaredSeamInjection

open AnnularPrismClosedCut AnnularTwoComponentCover

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

universe u v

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

private theorem homotopyEquiv_bijective {S T : Type*}
    [TopologicalSpace S] [TopologicalSpace T] (e : S ≃ₕ T) (x : S) :
    Function.Bijective (FundamentalGroup.map e.toFun x) := by
  have h := fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv e x (e x) rfl
  rw [mapOfEq_rfl] at h
  exact h

private theorem map_injective_at_joined_point
    {S T : Type u} [TopologicalSpace S] [TopologicalSpace T]
    (f : C(S, T)) {x y : S} (p : Path x y)
    (hx : Function.Injective (FundamentalGroup.map f x)) :
    Function.Injective (FundamentalGroup.map f y) := by
  intro a b hab
  apply (fundamentalGroupChangeBasepoint p).injective
  apply hx
  rw [← fundamentalGroupChangeBasepoint_map f p a,
    ← fundamentalGroupChangeBasepoint_map f p b]
  exact congrArg (fundamentalGroupChangeBasepoint (p.map f.continuous)) hab

/-- The seam's injection is used in the actual closed side.  Its
inclusion into the whole space is a conclusion later, not an input. -/
theorem left_edge_injective_of_closed_seam
    {A : Type v} {X : Type u} [TopologicalSpace A] [TopologicalSpace X]
    {e : Bool × A → X} (c : ThreeManifold.TwoSidedCollar e)
    {a0 : A} {P Q : Set X} (d : AnnularCollaredClosedCover.Data c a0 P Q)
    (s : Bool → C(A, P)) (hs : ∀ i a, (s i a : X) = e (i, a))
    (hinj : ∀ i a, Function.Injective (FundamentalGroup.map (s i) a))
    (pU : Path (d.cover.pointU false) (d.cover.pointU true)) (i : Bool) :
    Function.Injective (d.cover.leftEdgeMap pU i) := by
  let D := d.cover
  let z := AnnularCollaredClosedCover.zeroSection d.collar i
  let ec : AnnularCollaredClosedCover.component d.collar i ≃ₜ D.component i :=
    Homeomorph.setCongr (d.component_set i).symm
  let j : C(A, D.component i) := (⟨ec, ec.continuous⟩ : C(_, _)).comp z
  have hjcoe (a : A) : (j a : X) = e (i, a) :=
    AnnularCollaredClosedCover.zeroSection_coe d.collar i a
  have hjpoint : j a0 = D.point i := Subtype.ext ((hjcoe a0).trans (d.point_value i).symm)
  have hj : Function.Bijective (FundamentalGroup.map j a0) := by
    rw [show j = (⟨ec, ec.continuous⟩ : C(_, _)).comp z from rfl, ← map_comp]
    exact (homotopyEquiv_bijective ec.toHomotopyEquiv (z a0)).comp
      (AnnularCollaredClosedCover.zeroSection_pi1_bijective d.collar i a0)
  have hcomm : (D.componentToU i).comp j = d.left_equiv.invFun.comp (s i) := by
    apply ContinuousMap.ext
    intro a
    apply Subtype.ext
    change (j a : X) = (d.left_equiv.invFun (s i a) : X)
    have hi := d.left_equiv_inverse (s i a)
    change (d.left_equiv.invFun (s i a) : X) = (s i a : X) at hi
    exact (hjcoe a).trans ((hs i a).symm.trans hi.symm)
  have hcomp : Function.Injective
      (FundamentalGroup.map (d.left_equiv.invFun.comp (s i)) a0) := by
    rw [← map_comp]
    exact (homotopyEquiv_bijective d.left_equiv.symm (s i a0)).1.comp (hinj i a0)
  rw [← hcomm, ← map_comp] at hcomp
  have hcomponent : Function.Injective
      (FundamentalGroup.map (D.componentToU i) (D.point i)) := by
    rw [← hjpoint]
    intro a b hab
    obtain ⟨a', rfl⟩ := hj.2 a
    obtain ⟨b', rfl⟩ := hj.2 b
    exact congrArg (FundamentalGroup.map j a0) (hcomp hab)
  exact (conjugationHom_bijective (D.leftSpoke pU i)).1.comp hcomponent

section Product

variable {A : Type v} {X : Type u} [TopologicalSpace A] [TopologicalSpace X]
  {W : Set X} (e : (A × unitInterval) ≃ₜ W)

/-- The two literal new boundary levels in the closed quarter cut. -/
def cutSeam (i : Bool) : C(A, ↥((band e (1 / 4) (3 / 4))ᶜ)) where
  toFun a := ⟨AnnularPrismHalfCollars.seam e (i, a), by
    change (e (a, AnnularPrismHalfCollars.seamTime i) : X) ∉ band e (1 / 4) (3 / 4)
    rw [mem_band]
    cases i <;> norm_num [AnnularPrismHalfCollars.seamTime_false,
      AnnularPrismHalfCollars.seamTime_true]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous (fun a : A =>
      (e (a, AnnularPrismHalfCollars.seamTime i) : X))
    exact (continuous_subtype_val.comp e.continuous).comp
      (continuous_id.prodMk continuous_const)

/-- Boundary detection in the actual cut implies that the same cut
includes injectively in the original space.  All covers and edge
conditions are constructed from the actual product neighborhood. -/
theorem closed_cut_inclusion_injective_of_cut_seams_and_connected_cut
    [CompactSpace A] [PathConnectedSpace A] [T2Space X] (a0 : A)
    {C : Set X} (hC : IsClosed C) (hCut : IsPathConnected (band e (1 / 4) (3 / 4))ᶜ)
    (hcover : C ∪ W = univ)
    (hends : ∀ p : A × unitInterval, (e p : X) ∈ C ↔ p.2 = 0 ∨ p.2 = 1)
    (hseams : ∀ i a, Function.Injective (FundamentalGroup.map (cutSeam e i) a)) :
    ∀ x : ↥((band e (1 / 4) (3 / 4))ᶜ),
      Function.Injective (FundamentalGroup.map
        (subsetToAmbient ((band e (1 / 4) (3 / 4))ᶜ)) x) := by
  obtain ⟨d, hU, hV, hcomponents⟩ :=
    NonseparatingPrismCover.exists_actual_cover_of_cut_connected e a0 hC hCut hcover hends
  let D := d.cover
  letI := D.connectedU
  letI := D.connectedV
  let pU := PathConnectedSpace.somePath (D.pointU false) (D.pointU true)
  let pV := PathConnectedSpace.somePath (D.pointV false) (D.pointV true)
  have hL : ∀ i, Function.Injective (D.leftEdgeMap pU i) := fun i =>
    left_edge_injective_of_closed_seam (AnnularPrismHalfCollars.collar e hC hcover hends)
      d (cutSeam e) (fun _ _ => rfl) hseams pU i
  have hR : ∀ i, Function.Bijective (D.rightEdgeMap pV i) :=
    AnnularActualPrismRightEdges.right_edge_bijective_of_actual_band_sets e D hV hcomponents pV
  have hinj := AnnularActualClosedCutInjection.ambient_left_injective_of_actual_edges
    D pU pV hL hR
  have hopen : ∀ x : D.U, Function.Injective
      (FundamentalGroup.map (subsetToAmbient D.U) x) := by
    intro x
    exact map_injective_at_joined_point (subsetToAmbient D.U)
      (PathConnectedSpace.somePath (D.pointU false) x) hinj
  have hcomm : (subsetToAmbient D.U).comp d.left_equiv.invFun =
      subsetToAmbient ((band e (1 / 4) (3 / 4))ᶜ) := by
    apply ContinuousMap.ext
    intro x
    exact d.left_equiv_inverse x
  intro x
  have h := (hopen (d.left_equiv.invFun x)).comp
    (homotopyEquiv_bijective d.left_equiv.symm x).1
  change Function.Injective
    ((FundamentalGroup.map (subsetToAmbient D.U) (d.left_equiv.invFun x)).comp
      (FundamentalGroup.map d.left_equiv.invFun x)) at h
  rw [map_comp] at h
  exact Eq.mp (congrArg
    (fun k : C(↥((band e (1 / 4) (3 / 4))ᶜ), X) =>
      Function.Injective (FundamentalGroup.map k x)) hcomm) h

theorem closed_cut_inclusion_injective_of_cut_seams
    [CompactSpace A] [PathConnectedSpace A] [T2Space X] (a0 : A)
    {C : Set X} (hC : IsClosed C) (hCpath : IsPathConnected C)
    (hcover : C ∪ W = univ)
    (hends : ∀ p : A × unitInterval, (e p : X) ∈ C ↔ p.2 = 0 ∨ p.2 = 1)
    (hseams : ∀ i a, Function.Injective (FundamentalGroup.map (cutSeam e i) a)) :
    ∀ x : ↥((band e (1 / 4) (3 / 4))ᶜ),
      Function.Injective (FundamentalGroup.map
        (subsetToAmbient ((band e (1 / 4) (3 / 4))ᶜ)) x) := by
  apply closed_cut_inclusion_injective_of_cut_seams_and_connected_cut e a0 hC
    (AnnularPrismClosedCut.isPathConnected_remainder e hCpath hcover hends
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (3 : ℝ) / 4 ≤ 1)
      (by norm_num : (1 : ℝ) / 4 ≤ 3 / 4)) hcover hends hseams

/-- The nonseparating version has no previously proved injection of
the original circle and no outer-remainder connectedness hypothesis. -/
theorem closed_cut_inclusion_injective_of_nonseparating_core
    [CompactSpace A] [PathConnectedSpace A] [T2Space X] (a0 : A)
    {C : Set X} (hC : IsClosed C) (hcover : C ∪ W = univ)
    (hends : ∀ p : A × unitInterval, (e p : X) ∈ C ↔ p.2 = 0 ∨ p.2 = 1)
    (hcore : IsPathConnected (level e (1 / 2))ᶜ)
    (hseams : ∀ i a, Function.Injective (FundamentalGroup.map (cutSeam e i) a)) :
    ∀ x : ↥((band e (1 / 4) (3 / 4))ᶜ),
      Function.Injective (FundamentalGroup.map
        (subsetToAmbient ((band e (1 / 4) (3 / 4))ᶜ)) x) :=
  closed_cut_inclusion_injective_of_cut_seams_and_connected_cut e a0 hC
    (NonseparatingPrismCover.cut_pathConnected_of_core_complement e hC hcover hends hcore)
    hcover hends hseams

/-- In particular, the same original product-level circles are
essential in the whole space, obtained without assuming that fact. -/
theorem seam_level_injective_of_cut_seams
    [CompactSpace A] [PathConnectedSpace A] [T2Space X] (a0 : A)
    {C : Set X} (hC : IsClosed C) (hCpath : IsPathConnected C)
    (hcover : C ∪ W = univ)
    (hends : ∀ p : A × unitInterval, (e p : X) ∈ C ↔ p.2 = 0 ∨ p.2 = 1)
    (hseams : ∀ i a, Function.Injective (FundamentalGroup.map (cutSeam e i) a))
    (i : Bool) (a : A) :
    Function.Injective (FundamentalGroup.map
      (AnnularPrismBandMaps.levelMap e (AnnularPrismHalfCollars.seamTime i)) a) := by
  have h := (closed_cut_inclusion_injective_of_cut_seams
    e a0 hC hCpath hcover hends hseams (cutSeam e i a)).comp (hseams i a)
  change Function.Injective
    ((FundamentalGroup.map (subsetToAmbient ((band e (1 / 4) (3 / 4))ᶜ))
      (cutSeam e i a)).comp (FundamentalGroup.map (cutSeam e i) a)) at h
  rw [map_comp] at h
  exact h

end Product
end RauzyN4.CollaredSeamInjection

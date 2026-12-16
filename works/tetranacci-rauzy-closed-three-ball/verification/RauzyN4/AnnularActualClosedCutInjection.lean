import RauzyN4.AnnularActualPrismRightEdges
import RauzyN4.AnnularActualPrismLeftEdges
import RauzyN4.AnnularTopologicalHNN
import RauzyN4.AnnularOpenCoverDescent

/-!
The literal closed cut of a surface retains its fundamental group
injectively when the original cut circle is detected in the original
surface.  This is proved from the actual two-component cover and HNN
normal form.  The resulting injection then preserves incompressibility
of the actual cut surface in an actual cut target.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.AnnularActualClosedCutInjection

open AnnularPrismClosedCut AnnularTwoComponentCover

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

universe u v

private theorem map_comp_eq {S T U : Type*}
    [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace U]
    (f : C(S, T)) (g : C(T, U)) (x : S) :
    (FundamentalGroup.map g (f x)).comp (FundamentalGroup.map f x) =
      FundamentalGroup.map (g.comp f) x := by
  apply MonoidHom.ext
  intro p
  change Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.map p f) g = Path.Homotopic.Quotient.map p (g.comp f)
  rw [← Path.Homotopic.Quotient.map_comp]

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

/-- The base-group normal form is applied to the actual whole-space
van Kampen homomorphism, not an assumed presentation. -/
theorem ambient_left_injective_of_actual_edges
    {X : Type u} [TopologicalSpace X] (D : Data X)
    (pU : Path (D.pointU false) (D.pointU true))
    (pV : Path (D.pointV false) (D.pointV true))
    (hL : ∀ i, Function.Injective (D.leftEdgeMap pU i))
    (hR : ∀ i, Function.Bijective (D.rightEdgeMap pV i)) :
    Function.Injective D.ambientLeftMap := by
  intro a b hab
  apply HNNExtension.of_injective (φ := TopologicalHNN.associatedEquiv D pU pV hL hR)
  have h := congrArg (TopologicalHNN.fromAmbient D pU pV hL hR) hab
  simpa only [TopologicalHNN.fromAmbient_left] using h

/-- A detected original circle pays injection of the actual closed
surface cut into its original surface, at every actual point. -/
theorem closed_cut_inclusion_injective_of_actual_product
    {A : Type v} {X : Type u} [TopologicalSpace A] [TopologicalSpace X]
    [CompactSpace A] [PathConnectedSpace A] [T2Space X]
    {W : Set X} (e : (A × unitInterval) ≃ₜ W) (a0 : A)
    {C : Set X} (hC : IsClosed C) (hCpath : IsPathConnected C)
    (hcover : C ∪ W = univ)
    (hends : ∀ p : A × unitInterval, (e p : X) ∈ C ↔ p.2 = 0 ∨ p.2 = 1)
    (t : unitInterval)
    (hdet : ∀ a : A, Function.Injective
      (FundamentalGroup.map (AnnularPrismBandMaps.levelMap e t) a)) :
    ∀ x : ↥((band e (1 / 4) (3 / 4))ᶜ),
      Function.Injective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥((band e (1 / 4) (3 / 4))ᶜ), X)) x) := by
  obtain ⟨d, hU, hV, hcomponents⟩ :=
    AnnularActualPrismCover.exists_actual_two_component_cover e a0 hC hCpath hcover hends
  let D := d.cover
  letI := D.connectedU
  letI := D.connectedV
  let pU := PathConnectedSpace.somePath (D.pointU false) (D.pointU true)
  let pV := PathConnectedSpace.somePath (D.pointV false) (D.pointV true)
  have hL : ∀ i, Function.Injective (D.leftEdgeMap pU i) :=
    AnnularActualPrismLeftEdges.left_edges_injective_of_actual_level
      e D hcomponents t hdet pU
  have hR : ∀ i, Function.Bijective (D.rightEdgeMap pV i) :=
    AnnularActualPrismRightEdges.right_edge_bijective_of_actual_band_sets
      e D hV hcomponents pV
  have hinj := ambient_left_injective_of_actual_edges D pU pV hL hR
  have hopen : ∀ x : D.U, Function.Injective
      (FundamentalGroup.map (subsetToAmbient D.U) x) := by
    intro x
    exact map_injective_at_joined_point (subsetToAmbient D.U)
      (PathConnectedSpace.somePath (D.pointU false) x) hinj
  let P := (band e (1 / 4) (3 / 4))ᶜ
  let ι : C(P, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcomm : (subsetToAmbient D.U).comp d.left_equiv.invFun = ι := by
    apply ContinuousMap.ext
    intro x
    exact d.left_equiv_inverse x
  intro x
  have he := fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    d.left_equiv.symm x (d.left_equiv.invFun x) rfl
  change Function.Bijective (FundamentalGroup.mapOfEq d.left_equiv.invFun rfl) at he
  have hmaps : FundamentalGroup.mapOfEq d.left_equiv.invFun rfl =
      FundamentalGroup.map d.left_equiv.invFun x := by
    apply MonoidHom.ext
    intro p
    exact eq_of_heq (fundamentalGroup_mapOfEq_heq_map
      d.left_equiv.invFun x (d.left_equiv.invFun x) rfl p)
  rw [hmaps] at he
  have h := (hopen (d.left_equiv.invFun x)).comp he.1
  change Function.Injective
    ((FundamentalGroup.map (subsetToAmbient D.U) (d.left_equiv.invFun x)).comp
      (FundamentalGroup.map d.left_equiv.invFun x)) at h
  rw [map_comp_eq] at h
  exact Eq.mp (congrArg (fun k : C(P, X) =>
    Function.Injective (FundamentalGroup.map k x)) hcomm) h

/-- Original incompressibility and the internally proved source-cut
injection retain incompressibility in the actual target cut.  No
injection of the target cut into its original space is needed. -/
theorem restriction_injective_of_cut_inclusion_injective
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {P : Set X} {Q : Set Y} (hf : MapsTo f P Q)
    (x : P)
    (hcut : Function.Injective (FundamentalGroup.map (subsetToAmbient P) x))
    (horiginal : Function.Injective (FundamentalGroup.map f (x : X))) :
    Function.Injective (FundamentalGroup.map (AnnularVanKampen.restrictMap f P Q hf) x) := by
  let g := AnnularVanKampen.restrictMap f P Q hf
  have hcomm : (subsetToAmbient Q).comp g = f.comp (subsetToAmbient P) := by
    apply ContinuousMap.ext
    intro y
    rfl
  have hfull : Function.Injective (FundamentalGroup.map (f.comp (subsetToAmbient P)) x) :=
    Eq.mp (congrArg (fun m : FundamentalGroup P x →*
        FundamentalGroup Y (f ((subsetToAmbient P) x)) => Function.Injective m)
      (map_comp_eq (subsetToAmbient P) f x)) (horiginal.comp hcut)
  have hactual : Function.Injective
      (FundamentalGroup.map ((subsetToAmbient Q).comp g) x) :=
    Eq.mp (congrArg (fun k : C(P, Y) =>
      Function.Injective (FundamentalGroup.map k x)) hcomm.symm) hfull
  have h : Function.Injective
      ((FundamentalGroup.map (subsetToAmbient Q) (g x)).comp
        (FundamentalGroup.map g x)) :=
    Eq.mp (congrArg (fun m : FundamentalGroup P x →*
        FundamentalGroup Y ((subsetToAmbient Q) (g x)) => Function.Injective m)
      (map_comp_eq g (subsetToAmbient Q) x).symm) hactual
  intro a b hab
  exact h (congrArg (FundamentalGroup.map (subsetToAmbient Q) (g x)) hab)

end RauzyN4.AnnularActualClosedCutInjection

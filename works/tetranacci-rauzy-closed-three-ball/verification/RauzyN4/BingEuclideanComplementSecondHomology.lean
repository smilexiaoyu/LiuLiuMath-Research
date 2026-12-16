import RauzyN4.BingCompactConnectedComplementHomology
import RauzyN4.BingEuclideanSphereChart
import RauzyN4.FiniteClosedPasting
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Homotopy
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Tactic

/-!
Independent research continuation, 2026-11-17. NOT NATIVE VERIFIED.
This file is separate from the currently compiling B14 scope.

An actual closed connected unbounded Euclidean set has complement with zero
integral second singular homology. Its compactification is the closure of
its image under the concrete stereographic embedding. Unboundedness proves
that this closure contains the omitted pole, and closedness gives the exact
preimage equality needed for a genuine homeomorphism of complements.

The second theorem constructs a continuous retraction onto each component
of an open locally connected set. Functoriality, applied to the identity
composite of the inclusion and retraction, transfers actual homology
vanishing to the component. No component homology certificate is assumed.
-/

noncomputable section
open Set Topology Metric
open DifferentialGeometry.Topology
open scoped ContinuousMap

namespace RauzyN4.BingEuclideanComplementSecondHomology

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

universe u

abbrev Space3 := EuclideanSpace ℝ (Fin 3)

/-- The true complement of an actual closed, connected, unbounded set in
E³ has zero integral second homology. The compactification and complement
homeomorphism are constructed inside the proof. -/
theorem complement_second_homology_subsingleton_of_closed_connected_unbounded
    (M : Set Space3) (hMc : IsClosed M) (hMconn : IsConnected M)
    (hMunbounded : ¬ Bornology.IsBounded M) :
    Subsingleton (integralSingularHomology 2 ↥(Mᶜ)) := by
  classical
  let K := closure (BingEuclideanSphereChart.embed '' M)
  have hK : IsCompact K := isClosed_closure.isCompact
  have hKconn : IsConnected K :=
    (hMconn.image _ BingEuclideanSphereChart.embed.continuous.continuousOn).closure
  have hpole : BingEuclideanSphereChart.northPole ∈ K := by
    by_contra hpole
    have hKr : K ⊆ range BingEuclideanSphereChart.embed := by
      intro z hz
      rw [BingEuclideanSphereChart.embed_range]
      change z ≠ BingEuclideanSphereChart.northPole
      intro hzpole
      exact hpole (hzpole ▸ hz)
    have hcompact : IsCompact (BingEuclideanSphereChart.unembed '' K) :=
      hK.image_of_continuousOn
        (BingEuclideanSphereChart.unembed_continuousOn.mono hKr)
    apply hMunbounded
    apply hcompact.isBounded.subset
    intro x hx
    exact ⟨BingEuclideanSphereChart.embed x,
      subset_closure ⟨x, hx, rfl⟩, BingEuclideanSphereChart.unembed_embed x⟩
  have hpre : BingEuclideanSphereChart.embed ⁻¹' K = M :=
    (BingEuclideanSphereChart.embed_isOpenEmbedding.isEmbedding.closure_eq_preimage_closure_image
      M).symm.trans hMc.closure_eq
  have hmem (x : Space3) : BingEuclideanSphereChart.embed x ∈ K ↔ x ∈ M := by
    change x ∈ BingEuclideanSphereChart.embed ⁻¹' K ↔ x ∈ M
    rw [hpre]
  have hKr (z : ↥(Kᶜ)) : z.val ∈ range BingEuclideanSphereChart.embed := by
    rw [BingEuclideanSphereChart.embed_range]
    change z.val ≠ BingEuclideanSphereChart.northPole
    intro hzpole
    exact z.property (hzpole.symm ▸ hpole)
  have hback (z : ↥(Kᶜ)) : BingEuclideanSphereChart.unembed z ∈ Mᶜ := by
    intro hzM
    have hzK := (hmem (BingEuclideanSphereChart.unembed z)).mpr hzM
    rw [BingEuclideanSphereChart.embed_unembed (hKr z)] at hzK
    exact z.property hzK
  let ec : ↥(Mᶜ) ≃ₜ ↥(Kᶜ) :=
    { toFun := fun x => ⟨BingEuclideanSphereChart.embed x,
        fun hxK => x.property ((hmem x).mp hxK)⟩
      invFun := fun z => ⟨BingEuclideanSphereChart.unembed z, hback z⟩
      left_inv := fun x => Subtype.ext (BingEuclideanSphereChart.unembed_embed x)
      right_inv := fun z => Subtype.ext (BingEuclideanSphereChart.embed_unembed (hKr z))
      continuous_toFun :=
        (BingEuclideanSphereChart.embed.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (BingEuclideanSphereChart.unembed_continuousOn.comp_continuous
          continuous_subtype_val hKr).subtype_mk _ }
  have hzero :=
    BingCompactConnectedComplementHomology.sphere3_complement_second_homology_subsingleton
      K hK hKconn
  let heq := integralSingularHomologyHomotopyEquiv 2 ec.toHomotopyEquiv
  exact ⟨fun a b => heq.injective (hzero.elim _ _)⟩

/-- Each actual component of an open locally connected set inherits its
homology vanishing through an explicit continuous retraction. The map is
the identity on the component and constant on its open-and-closed complement. -/
theorem component_homology_subsingleton_of_open
    {X : Type u} [TopologicalSpace X] [LocallyConnectedSpace X]
    (O : Set X) (hOo : IsOpen O) (x : X) (hx : x ∈ O) (n : ℕ)
    (hH : Subsingleton (integralSingularHomology n O)) :
    Subsingleton (integralSingularHomology n (connectedComponentIn O x)) := by
  classical
  let U := connectedComponentIn O x
  let A : Set O := Subtype.val ⁻¹' U
  have hAeq : A = connectedComponent (⟨x, hx⟩ : O) := by
    ext z
    change z.val ∈ connectedComponentIn O x ↔ z ∈ connectedComponent (⟨x, hx⟩ : O)
    rw [connectedComponentIn_eq_image hx]
    constructor
    · rintro ⟨w, hw, hwz⟩
      exact (Subtype.ext hwz : w = z) ▸ hw
    · intro hz
      exact ⟨z, hz, rfl⟩
  have hAc : IsClosed A := by
    rw [hAeq]
    exact isClosed_connectedComponent
  have hAo : IsOpen A :=
    hOo.connectedComponentIn.preimage continuous_subtype_val
  let f : C(A, U) :=
    { toFun := fun z => ⟨z.val.val, z.property⟩
      continuous_toFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let g : C(↥(Aᶜ), U) := ContinuousMap.const _ ⟨x, mem_connectedComponentIn hx⟩
  have hagree : ∀ z (hzA : z ∈ A) (hzAc : z ∈ Aᶜ), f ⟨z, hzA⟩ = g ⟨z, hzAc⟩ := by
    intro z hzA hzAc
    exact False.elim (hzAc hzA)
  let P := ClosedPasting.union A Aᶜ hAc hAo.isClosed_compl f g hagree
  let k : C(O, ↥(A ∪ Aᶜ)) :=
    { toFun := fun z => ⟨z, by simp⟩
      continuous_toFun := continuous_id.subtype_mk (fun z : O => by simp) }
  let R : C(O, U) := P.comp k
  let j : C(U, O) :=
    ⟨Set.inclusion (connectedComponentIn_subset O x), continuous_inclusion _⟩
  have hRj : R.comp j = ContinuousMap.id U := by
    apply ContinuousMap.ext
    intro z
    change P ⟨j z, Or.inl z.property⟩ = f ⟨j z, z.property⟩
    exact ClosedPasting.union_left A Aᶜ hAc hAo.isClosed_compl
      f g hagree ⟨j z, z.property⟩
  have hzero (a : integralSingularHomology n U) : a = 0 := by
    have ha : integralSingularHomologyMap n j a = 0 := hH.elim _ _
    have h := LinearMap.congr_fun (integralSingularHomologyMap_comp n j R) a
    rw [hRj, integralSingularHomologyMap_id] at h
    simpa only [LinearMap.comp_apply, LinearMap.id_apply, ha, map_zero] using h
  exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩

end RauzyN4.BingEuclideanComplementSecondHomology

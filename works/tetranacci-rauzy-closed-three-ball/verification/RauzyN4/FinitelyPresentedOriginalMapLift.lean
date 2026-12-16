import Mathlib.GroupTheory.FinitelyPresentedGroup
import RauzyN4.OriginalEndLayerKernel
import RauzyN4.OriginalEndLayerGenerators

/-! A finitely presented SOURCE can be lifted to one actual later original
layer. The end group is not assumed finitely presented. This realizes any
finite-presentation approximation to the end without asserting that the
approximation is injective, or that the end itself has a finite presentation. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.FinitelyPresentedOriginalMapLift
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- Lift a map from a finitely presented group, using finite relation capture
in the same source system. No finite presentation of the target is needed. -/
theorem finitely_presented_map_lifts
    {G H P : Type*} [Group G] [Group H] [Group P]
    [Group.IsFinitelyPresented P]
    {J : Type*} {F : J → Type*} [∀ j, Group (F j)]
    (q0 : G →* H) (hq0 : Function.Surjective q0)
    (m : ∀ j, G →* F j) (q : ∀ j, F j →* H)
    (hc : ∀ j x, q j (m j x) = q0 x)
    (hkill : ∀ S : Set G, S.Finite → S ⊆ q0.ker → ∃ j, ∀ x ∈ S, m j x = 1)
    (f : P →* H) :
    ∃ j, ∃ s : P →* F j, (q j).comp s = f := by
  obtain ⟨n, φ, hφ, hφN⟩ := (inferInstance : Group.IsFinitelyPresented P).out
  have hgens (a : Fin n) : ∃ g : G, q0 g = f (φ (FreeGroup.of a)) := hq0 _
  choose g hg using hgens
  let ψ : FreeGroup (Fin n) →* G := FreeGroup.lift g
  have hψ : q0.comp ψ = f.comp φ := by
    apply FreeGroup.lift.symm.injective
    funext a
    change q0 (ψ (FreeGroup.of a)) = f (φ (FreeGroup.of a))
    rw [show ψ (FreeGroup.of a) = g a from FreeGroup.lift_apply_of]
    exact hg a
  obtain ⟨R, hR, hRN⟩ := hφN
  have hRker : R ⊆ φ.ker := hRN ▸ Subgroup.subset_normalClosure
  have hSker : ψ '' R ⊆ q0.ker := by
    rintro x ⟨r, hr, rfl⟩
    change q0 (ψ r) = 1
    have hh := DFunLike.congr_fun hψ r
    change q0 (ψ r) = f (φ r) at hh
    exact hh.trans ((congrArg f (hRker hr)).trans f.map_one)
  obtain ⟨j, hj⟩ := hkill (ψ '' R) (hR.image ψ) hSker
  let u : FreeGroup (Fin n) →* F j := (m j).comp ψ
  have hker : φ.ker ≤ u.ker := by
    rw [← hRN]
    exact Subgroup.normalClosure_le_normal (fun r hr => hj _ ⟨r, hr, rfl⟩)
  let s : P →* F j := φ.liftOfSurjective hφ ⟨u, hker⟩
  have hs (w : FreeGroup (Fin n)) : s (φ w) = u w := by
    exact φ.liftOfRightInverse_comp_apply (Function.surjInv hφ)
      (Function.rightInverse_surjInv hφ) ⟨u, hker⟩ w
  refine ⟨j, s, ?_⟩
  ext y
  obtain ⟨w, rfl⟩ := hφ y
  change q j (s (φ w)) = f (φ w)
  rw [hs]
  exact (hc j (ψ w)).trans (DFunLike.congr_fun hψ w)

open SphericalCoreDomains OriginalPLSurfaceCore OriginalComplementComponents
open OriginalSurfaceCoreExhaustion OriginalIncompressibleEndSurfaces
open OriginalLayerExhaustion OriginalLayerMaps OriginalEndLayerKernel OriginalEndPi1Goal

/-- The abstract lift is realized in a literal later layer of the same
original end. The commuting equation uses the actual inclusion map. -/
theorem original_map_lifts
    (O : Set SphereThree) (hO : ControlledDomain O)
    (p : SphereThree) (hp : p ∉ O) (m n : ℕ) (i : Index O)
    (b : layer O hO p hp m n i)
    (hcap : LayerCapture (core O hO p hp m) (core O hO p hp n) i)
    {P : Type*} [Group P] [Group.IsFinitelyPresented P]
    (f : P →* FundamentalGroup (closedEndBranch (core O hO p hp m) i)
      (layerToBranch (core O hO p hp m) (core O hO p hp n) i b)) :
    ∃ k : ℕ, ∃ hnk : n ≤ k,
      ∃ s : P →* FundamentalGroup (layer O hO p hp m k i)
        (laterLayerInclusion O hO p hp m hnk i b),
      (FundamentalGroup.map
        (layerToBranch (core O hO p hp m) (core O hO p hp k) i)
        (laterLayerInclusion O hO p hp m hnk i b)).comp s = f := by
  let J := {k : ℕ // n ≤ k}
  let F (k : J) := FundamentalGroup (layer O hO p hp m k.val i)
    (laterLayerInclusion O hO p hp m k.property i b)
  let trans (k : J) := transitionMap O hO p hp m n i b k.val k.property
  let out (k : J) := FundamentalGroup.map
    (layerToBranch (core O hO p hp m) (core O hO p hp k.val) i)
    (laterLayerInclusion O hO p hp m k.property i b)
  have kill : ∀ S : Set (FundamentalGroup (layer O hO p hp m n i) b),
      S.Finite → S ⊆ (branchMap O hO p hp m n i b).ker →
      ∃ k : J, ∀ x ∈ S, trans k x = 1 := by
    intro S hS hSK
    obtain ⟨k, hnk, hk⟩ := finite_kernel_batch O hO p hp m n i b S hS hSK
    exact ⟨⟨k, hnk⟩, hk⟩
  obtain ⟨k, s, hs⟩ := finitely_presented_map_lifts
    (F := F) (branchMap O hO p hp m n i b) (hcap b) trans out
    (fun k x => actual_map_naturality O hO p hp m n i b k.val k.property x)
    kill f
  exact ⟨k.val, k.property, s, hs⟩

/-- The capture premise is produced once for all actual end labels, all
later source layers and all their original basepoints. -/
theorem original_uniform_map_lifts
    (O : Set SphereThree) (hO : ControlledDomain O)
    (p : SphereThree) (hp : p ∉ O) (m : ℕ) :
    ∃ N : ℕ, m < N ∧ ∀ n : ℕ, N ≤ n → ∀ i : Index O,
      ∀ b : layer O hO p hp m n i,
      ∀ (P : Type) [Group P] [Group.IsFinitelyPresented P],
      ∀ f : P →* FundamentalGroup (closedEndBranch (core O hO p hp m) i)
        (layerToBranch (core O hO p hp m) (core O hO p hp n) i b),
      ∃ k : ℕ, ∃ hnk : n ≤ k,
        ∃ s : P →* FundamentalGroup (layer O hO p hp m k i)
          (laterLayerInclusion O hO p hp m hnk i b),
        (FundamentalGroup.map
          (layerToBranch (core O hO p hp m) (core O hO p hp k) i)
          (laterLayerInclusion O hO p hp m hnk i b)).comp s = f := by
  obtain ⟨N, hMN, hN⟩ := OriginalEndLayerGenerators.all_ends_uniform_capture O hO p hp m
  refine ⟨N, hMN, ?_⟩
  intro n hNn i b P _ _ f
  exact original_map_lifts O hO p hp m n i b (hN n hNn i) f

end RauzyN4.FinitelyPresentedOriginalMapLift

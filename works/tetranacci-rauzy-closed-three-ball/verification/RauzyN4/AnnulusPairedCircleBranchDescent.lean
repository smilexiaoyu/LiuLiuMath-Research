import RauzyN4.AnnulusPairedCircleSurgery
import RauzyN4.AnnulusBandSpliceBranches

/-!
The paired-circle operation strictly decreases an actual finite branch
family.  The surviving double locus is exactly a subfamily of the old
connected closed branches, and the selected branch is absent.  The
closed-complement hypothesis needed by local injectivity is derived
from this finite geometric partition.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnulusPairedCircleSurgery

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open AnnulusSpliceRealization

variable {S E F ι : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Fintype ι]

theorem paired_splice_branch_descent
    {B : Set S} (hB : IsPolyhedron B)
    {A : Set E} {g : S × ℝ → E} {f : E → F}
    (hf : IsPiecewiseAffineOn f A)
    (hg : IsPLHomeomorphOn g (B ×ˢ Icc (0 : ℝ) 1) A)
    (hloc : IsLocallyInjective (A.domRestrict f))
    (hcard : ∀ y : F, (A ∩ f ⁻¹' {y}).encard ≤ 2)
    {ψ : S → S} (hψ : IsPLHomeomorphOn ψ B B) (a b : I)
    (ha : 0 < (a : ℝ)) (hab : (a : ℝ) < (b : ℝ)) (hb : (b : ℝ) < 1)
    (hpair : ∀ z ∈ B, f (g (ψ z, (a : ℝ))) = f (g (z, (b : ℝ))))
    (D : ι → Set F) (hcover : doublePointSet f A = ⋃ i, D i)
    (hconnected : ∀ i, IsConnected (D i)) (hclosed : ∀ i, IsClosed (D i))
    (hdisjoint : Pairwise (fun i j => Disjoint (D i) (D j))) (c : ι)
    (hupper : IsPLHomeomorphOn (fun z => f (g (z, (b : ℝ)))) B (D c))
    (hfiber : ∀ z ∈ B, ∀ x ∈ A, f x = f (g (z, (b : ℝ))) →
      x = g (ψ z, (a : ℝ)) ∨ x = g (z, (b : ℝ))) :
    ∃ J : Finset ι, c ∉ J ∧ J.card < Fintype.card ι ∧
      doublePointSet (AnnulusBandSplicePL.splice B (f ∘ g) a b ψ)
        (B ×ˢ Icc (0 : ℝ) 1) = ⋃ i ∈ J, D i := by
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hB.isCompact
  let P : Set (S × ℝ) := B ×ˢ Icc (0 : ℝ) 1
  let k := AnnulusBandSplicePL.splice B (f ∘ g) a b ψ
  let e₀ : (I × B) ≃ₜ P := sourceHomeomorph B
  let e : (I × B) ≃ₜ A := e₀.trans (plHomeomorph hg)
  let φ : B ≃ₜ B := (plHomeomorph hψ).symm
  let H : C(I × B, F) := parametrizedMap hf hg
  have hpairH : ∀ z : B, H (a, φ.symm z) = H (b, z) := fun z => hpair z z.2
  let G : C(I × B, F) := AnnulusBandSplice.spliceMap H a b φ hpairH
  have hDold : doublePointSet H univ = doublePointSet f A :=
    doublePointSet_precomp_homeomorph e f
  have hDnew : doublePointSet G univ = doublePointSet k P := by
    have heq : (G : I × B → F) = fun q => k (e₀ q) := by
      funext q
      exact spliceMap_eq_plSplice hf hg hψ a b hpair q
    rw [heq]
    exact doublePointSet_precomp_homeomorph e₀ k
  have hJrange : Set.range (fun z : B => H (b, z)) = D c := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact hupper.bijOn.mapsTo z.2
    · intro hy
      obtain ⟨z, hz, hzy⟩ := hupper.bijOn.surjOn hy
      exact ⟨⟨z, hz⟩, hzy⟩
  have hfiberH : ∀ z : B, ∀ q : I × B, H q = H (b, z) →
      q = (a, φ.symm z) ∨ q = (b, z) := by
    intro z q hq
    rcases hfiber z z.2 (e q) (e q).2 hq with hlow | hupp
    · exact Or.inl (e.injective (Subtype.ext hlow))
    · exact Or.inr (e.injective (Subtype.ext hupp))
  have hHcard : ∀ y : F, (univ ∩ H ⁻¹' {y}).encard ≤ 2 := by
    intro y
    change (univ ∩ (fun q => f (e q)) ⁻¹' {y}).encard ≤ 2
    rw [fiber_encard_precomp_homeomorph e f y]
    exact hcard y
  have hHloc : IsLocallyInjective H := hloc.comp_right e.continuous e.injective
  have hHcover : doublePointSet H univ = ⋃ i, D i := hDold.trans hcover
  obtain ⟨J, hc, hlt, heq⟩ := AnnulusBandSplice.exists_splice_finite_branch_descent
    H a b φ hpairH ha hab hb hHloc hHcard hfiberH
    D hHcover hconnected hclosed hdisjoint c hJrange
  refine ⟨J, hc, hlt, ?_⟩
  change doublePointSet G univ = _ at heq
  rwa [hDnew] at heq

private theorem stdCircle_polyhedron' : IsPolyhedron (stdSimplexBoundary 2) := by
  let _ : Finite (simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)).faces :=
    (simplexBoundary_faces_finite _ _).to_subtype
  rw [← simplexBoundary_stdVertices_space 1]
  exact isPolyhedron_space _

/-- Actual geometric circles give an actual PL annular map with a
strictly smaller finite double-branch family. -/
theorem exists_branch_descent_of_paired_essential_circles
    {A C₀ C₁ : Set E} {h : (Fin 3 → ℝ) × ℝ → E} {f : E → F}
    (hh : IsPLHomeomorphOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) A)
    (hf : IsPiecewiseAffineOn f A)
    (hloc : IsLocallyInjective (A.domRestrict f))
    (hC₀ : IsPLSphere 1 C₀) (hC₁ : IsPLSphere 1 C₁)
    (hC₀A : C₀ ⊆ A \ (h '' (stdSimplexBoundary 2 ×ˢ {0}) ∪
      h '' (stdSimplexBoundary 2 ×ˢ {1})))
    (hC₁A : C₁ ⊆ A \ (h '' (stdSimplexBoundary 2 ×ˢ {0}) ∪
      h '' (stdSimplexBoundary 2 ×ˢ {1})))
    (hC₀ess : ¬ ∃ (K : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) K ∧ K ⊆ A ∧
        r '' stdSimplexBoundary 2 = C₀)
    (hC₁ess : ¬ ∃ (K : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) K ∧ K ⊆ A ∧
        r '' stdSimplexBoundary 2 = C₁)
    (hdis : Disjoint C₀ C₁)
    (D : ι → Set F) (hcover : doublePointSet f A = ⋃ i, D i)
    (hconnected : ∀ i, IsConnected (D i)) (hclosed : ∀ i, IsClosed (D i))
    (hdisjoint : Pairwise (fun i j => Disjoint (D i) (D j))) (c : ι)
    (hf₀ : IsPLHomeomorphOn f C₀ (D c)) (hf₁ : IsPLHomeomorphOn f C₁ (D c))
    (hcard : ∀ y : F, (A ∩ f ⁻¹' {y}).encard ≤ 2) :
    ∃ (k : (Fin 3 → ℝ) × ℝ → F) (J : Finset ι),
      IsPiecewiseAffineOn k (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ stdSimplexBoundary 2, k (z, 1) = f (h (z, 1))) ∧
      k '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}) =
        (f ∘ h) '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}) ∧
      k '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ f '' A ∧
      c ∉ J ∧ J.card < Fintype.card ι ∧
      doublePointSet k (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) = ⋃ i ∈ J, D i ∧
      (∀ y : F, ((stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∩ k ⁻¹' {y}).encard ≤ 2) ∧
      IsLocallyInjective ((stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1).domRestrict k) := by
  obtain ⟨g, a, b, ψ, hg, hg0, hg1, ha, hab, hb, hψ, hpair, hupper, hfiber⟩ :=
    AnnulusPairedCircleCoordinates.exists_ordered_pair_coordinates hh
      hC₀ hC₁ hC₀A hC₁A hC₀ess hC₁ess hdis hf₀ hf₁ hcard
  let aI : I := ⟨a, ha.le, (hab.trans hb).le⟩
  let bI : I := ⟨b, (ha.trans hab).le, hb.le⟩
  have hBne : (stdSimplexBoundary 2).Nonempty := by
    obtain ⟨x, hx⟩ := hC₀.isConnected.nonempty
    obtain ⟨z, hz, _⟩ := hupper.bijOn.surjOn (hf₀.bijOn.mapsTo hx)
    exact ⟨z, hz⟩
  have hrest : IsClosed (doublePointSet f A \ D c) :=
    AnnulusBandSplice.isClosed_sdiff_branch_of_finite_partition
      D hcover hclosed hdisjoint c
  let k := AnnulusBandSplicePL.splice (stdSimplexBoundary 2) (f ∘ g) a b ψ
  obtain ⟨hkPL, hk1, hk0, hkimage, _, _, hkcard, hkloc⟩ :=
    paired_splice_properties stdCircle_polyhedron' hBne hf hg hloc hcard hψ aI bI
      ha hab hb hpair hupper hfiber hrest
  obtain ⟨J, hc, hlt, hDeq⟩ :=
    paired_splice_branch_descent stdCircle_polyhedron' hf hg hloc hcard hψ aI bI
      ha hab hb hpair D hcover hconnected hclosed hdisjoint c hupper hfiber
  refine ⟨k, J, hkPL, ?_, ?_, hkimage, hc, hlt, hDeq, hkcard, hkloc⟩
  · intro z hz
    exact (hk1 z hz).trans (congrArg f (hg1 z hz))
  · calc
      k '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}) =
          (f ∘ g) '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}) := hk0
      _ = f '' (g '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)})) := (image_image f g _).symm
      _ = f '' (h '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)})) := by rw [hg0]
      _ = (f ∘ h) '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}) := image_image f h _

end RauzyN4.AnnulusPairedCircleSurgery

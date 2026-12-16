import RauzyN4.AnnulusPairedCircleCoordinates
import RauzyN4.AnnulusSpliceRealization

/-!
Actual paired essential-circle surgery.  The first theorem identifies
all properties of the explicit PL map, using the continuous splice.
The final theorem starts with the two geometric source circles and
produces their coordinates and gluing map internally.  It preserves the
specified late parametrization and deletes their actual target circle.

The inputs describe an already normal two-sheet stage.  No claim is made
here that an arbitrary continuous annular map has such a stage, or that
early boundary loops are simple.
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

variable {S E F : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem paired_splice_properties
    {B : Set S} (hB : IsPolyhedron B) (hBne : B.Nonempty)
    {A : Set E} {J : Set F} {g : S × ℝ → E} {f : E → F}
    (hf : IsPiecewiseAffineOn f A)
    (hg : IsPLHomeomorphOn g (B ×ˢ Icc (0 : ℝ) 1) A)
    (hloc : IsLocallyInjective (A.domRestrict f))
    (hcard : ∀ y : F, (A ∩ f ⁻¹' {y}).encard ≤ 2)
    {ψ : S → S} (hψ : IsPLHomeomorphOn ψ B B) (a b : I)
    (ha : 0 < (a : ℝ)) (hab : (a : ℝ) < (b : ℝ)) (hb : (b : ℝ) < 1)
    (hpair : ∀ z ∈ B, f (g (ψ z, (a : ℝ))) = f (g (z, (b : ℝ))))
    (hupper : IsPLHomeomorphOn (fun z => f (g (z, (b : ℝ)))) B J)
    (hfiber : ∀ z ∈ B, ∀ x ∈ A, f x = f (g (z, (b : ℝ))) →
      x = g (ψ z, (a : ℝ)) ∨ x = g (z, (b : ℝ)))
    (hrest : IsClosed (doublePointSet f A \ J)) :
    let k := AnnulusBandSplicePL.splice B (f ∘ g) a b ψ
    IsPiecewiseAffineOn k (B ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ B, k (z, 1) = f (g (z, 1))) ∧
      k '' (B ×ˢ {(0 : ℝ)}) = (f ∘ g) '' (B ×ˢ {(0 : ℝ)}) ∧
      k '' (B ×ˢ Icc (0 : ℝ) 1) ⊆ f '' A ∧
      doublePointSet k (B ×ˢ Icc (0 : ℝ) 1) ⊆ doublePointSet f A \ J ∧
      doublePointSet k (B ×ˢ Icc (0 : ℝ) 1) ⊂ doublePointSet f A ∧
      (∀ y : F, ((B ×ˢ Icc (0 : ℝ) 1) ∩ k ⁻¹' {y}).encard ≤ 2) ∧
      IsLocallyInjective ((B ×ˢ Icc (0 : ℝ) 1).domRestrict k) := by
  classical
  let P : Set (S × ℝ) := B ×ˢ Icc (0 : ℝ) 1
  let k := AnnulusBandSplicePL.splice B (f ∘ g) a b ψ
  let e₀ : (I × B) ≃ₜ P := sourceHomeomorph B
  let e : (I × B) ≃ₜ A := e₀.trans (plHomeomorph hg)
  let φ : B ≃ₜ B := (plHomeomorph hψ).symm
  let H : C(I × B, F) := parametrizedMap hf hg
  have hpairH : ∀ z : B, H (a, φ.symm z) = H (b, z) := fun z => hpair z z.2
  let G : C(I × B, F) := AnnulusBandSplice.spliceMap H a b φ hpairH
  have hGreal : ∀ q : I × B, G q = k (e₀ q) := by
    intro q
    exact spliceMap_eq_plSplice hf hg hψ a b hpair q
  have hDold : doublePointSet H univ = doublePointSet f A :=
    doublePointSet_precomp_homeomorph e f
  have hDnew : doublePointSet G univ = doublePointSet k P := by
    calc
      doublePointSet G univ = doublePointSet (fun q => k (e₀ q)) univ := by
        have heq : (G : I × B → F) = fun q => k (e₀ q) := funext hGreal
        rw [heq]
      _ = doublePointSet k P := doublePointSet_precomp_homeomorph e₀ k
  have hJrange : Set.range (fun z : B => H (b, z)) = J := by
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
  have hrestH : IsClosed (doublePointSet H univ \ Set.range (fun z : B => H (b, z))) := by
    rw [hDold, hJrange]
    exact hrest
  have hDsub : doublePointSet k P ⊆ doublePointSet f A \ J := by
    have h := AnnulusBandSplice.doublePointSet_splice_subset_sdiff_seam
      H a b φ hpairH ha hab hb hfiberH
    change doublePointSet G univ ⊆ _ at h
    rwa [hDnew, hDold, hJrange] at h
  obtain ⟨z₀, hz₀⟩ := hBne
  letI : Nonempty B := ⟨⟨z₀, hz₀⟩⟩
  have hDstrict : doublePointSet k P ⊂ doublePointSet f A := by
    have h := AnnulusBandSplice.doublePointSet_splice_ssubset
      H a b φ hpairH ha hab hb hfiberH
    change doublePointSet G univ ⊂ _ at h
    rwa [hDnew, hDold] at h
  have hHcard : ∀ y : F, (univ ∩ H ⁻¹' {y}).encard ≤ 2 := by
    intro y
    change (univ ∩ (fun q => f (e q)) ⁻¹' {y}).encard ≤ 2
    rw [fiber_encard_precomp_homeomorph e f y]
    exact hcard y
  have hGcard := AnnulusBandSplice.splice_fiber_le_two H a b φ hpairH ha hab hb hHcard
  have hkcard : ∀ y : F, (P ∩ k ⁻¹' {y}).encard ≤ 2 := by
    intro y
    rw [← fiber_encard_precomp_homeomorph e₀ k y]
    have heq : (fun q => k (e₀ q)) = (G : I × B → F) := (funext hGreal).symm
    rw [heq]
    exact hGcard y
  have hHloc : IsLocallyInjective H := hloc.comp_right e.continuous e.injective
  have hGloc := AnnulusBandSplice.splice_isLocallyInjective
    H a b φ hpairH ha hab hb hHloc hfiberH hrestH
  have hkloc : IsLocallyInjective (P.domRestrict k) := by
    have heq : (fun p : P => G (e₀.symm p)) = P.domRestrict k := by
      funext p
      change G (e₀.symm p) = k p
      simpa only [e₀.apply_symm_apply] using hGreal (e₀.symm p)
    rw [← heq]
    exact hGloc.comp_right e₀.symm.continuous e₀.symm.injective
  have hfg : IsPiecewiseAffineOn (f ∘ g) P :=
    (hf.comp hg.isPiecewiseAffineOn).mono_of_isPolyhedron
      (hB.prod isHPolytope_Icc.isPolyhedron) (fun q hq => ⟨hq, hg.bijOn.mapsTo hq⟩)
  have hkPL : IsPiecewiseAffineOn k P :=
    AnnulusBandSplicePL.splice_isPiecewiseAffineOn hB hfg hψ a.2 b.2 hpair
  refine ⟨hkPL, ?_, splice_image_zero (f ∘ g) a b hψ.bijOn, ?_,
    hDsub, hDstrict, hkcard, hkloc⟩
  · intro z _
    exact AnnulusBandSplicePL.splice_one (f ∘ g) a b ψ z
  · rintro y ⟨p, hp, rfl⟩
    let q : I × B := e₀.symm ⟨p, hp⟩
    let x : A := e (AnnulusBandSplice.spliceLift a b φ q)
    refine ⟨x, x.2, ?_⟩
    have heq := (AnnulusBandSplice.spliceMap_apply H a b φ hpairH q).symm.trans (hGreal q)
    change f x = k (e₀ q) at heq
    simpa only [q, e₀.apply_symm_apply] using heq

private theorem stdCircle_polyhedron : IsPolyhedron (stdSimplexBoundary 2) := by
  let _ : Finite (simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)).faces :=
    (simplexBoundary_faces_finite _ _).to_subtype
  rw [← simplexBoundary_stdVertices_space 1]
  exact isPolyhedron_space _

/-- Starting with the actual paired essential source circles, produce
the actual PL surgery map.  Coordinates, ordering, gluing, and exact
two-point fibers are all constructed inside this proof. -/
theorem exists_surgery_of_paired_essential_circles
    {A C₀ C₁ : Set E} {J : Set F} {h : (Fin 3 → ℝ) × ℝ → E} {f : E → F}
    (hh : IsPLHomeomorphOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) A)
    (hf : IsPiecewiseAffineOn f A)
    (hloc : IsLocallyInjective (A.domRestrict f))
    (hC₀ : IsPLSphere 1 C₀) (hC₁ : IsPLSphere 1 C₁)
    (hC₀A : C₀ ⊆ A \ (h '' (stdSimplexBoundary 2 ×ˢ {0}) ∪
      h '' (stdSimplexBoundary 2 ×ˢ {1})))
    (hC₁A : C₁ ⊆ A \ (h '' (stdSimplexBoundary 2 ×ˢ {0}) ∪
      h '' (stdSimplexBoundary 2 ×ˢ {1})))
    (hC₀ess : ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ A ∧
        r '' stdSimplexBoundary 2 = C₀)
    (hC₁ess : ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ A ∧
        r '' stdSimplexBoundary 2 = C₁)
    (hdis : Disjoint C₀ C₁)
    (hf₀ : IsPLHomeomorphOn f C₀ J) (hf₁ : IsPLHomeomorphOn f C₁ J)
    (hcard : ∀ y : F, (A ∩ f ⁻¹' {y}).encard ≤ 2)
    (hrest : IsClosed (doublePointSet f A \ J)) :
    ∃ k : (Fin 3 → ℝ) × ℝ → F,
      IsPiecewiseAffineOn k (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ stdSimplexBoundary 2, k (z, 1) = f (h (z, 1))) ∧
      k '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}) =
        (f ∘ h) '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}) ∧
      k '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ f '' A ∧
      doublePointSet k (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆
        doublePointSet f A \ J ∧
      doublePointSet k (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊂ doublePointSet f A ∧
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
  let k := AnnulusBandSplicePL.splice (stdSimplexBoundary 2) (f ∘ g) a b ψ
  obtain ⟨hkPL, hk1, hk0, hkimage, hkD, hkstrict, hkcard, hkloc⟩ :=
    paired_splice_properties stdCircle_polyhedron hBne hf hg hloc hcard hψ aI bI
      ha hab hb hpair hupper hfiber hrest
  refine ⟨k, hkPL, ?_, ?_, hkimage, hkD, hkstrict, hkcard, hkloc⟩
  · intro z hz
    exact (hk1 z hz).trans (congrArg f (hg1 z hz))
  · calc
      k '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}) =
          (f ∘ g) '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}) := hk0
      _ = f '' (g '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)})) := (image_image f g _).symm
      _ = f '' (h '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)})) := by rw [hg0]
      _ = (f ∘ h) '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}) := image_image f h _

end RauzyN4.AnnulusPairedCircleSurgery

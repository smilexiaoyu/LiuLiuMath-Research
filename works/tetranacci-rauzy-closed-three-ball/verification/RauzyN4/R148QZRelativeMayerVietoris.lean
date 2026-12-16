import RauzyN4.R148QZRelativeCapChains
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CochainExcision
import Mathlib.Algebra.Homology.HomologicalComplexBiprod

/-!
The actual Q/Z relative-cochain two-set Mayer–Vietoris sequence.

The cochains are Hom_Z of the accepted integer singular-chain quotient into
Q/Z, with their existing End(Q/Z)-module structure.  Surjectivity is proved
by splitting values on actual singular simplices, then lifting through the
actual Q/Z pair sequence.  The two-set object is the pullback of the two
relative-to-absolute inclusions.  It is deliberately not identified with
the relative cochains of the union at chain level.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits Set Module
open DifferentialGeometry.Topology
open RauzyN4.R148InjectiveHomologyDual RauzyN4.R148QZRelativeCohomology
open RauzyN4.R148QZCapChains RauzyN4.R148QZRelativeCapChains

namespace RauzyN4.R148QZRelativeMayerVietoris

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private theorem coefficient_pullback_eq_zero_iff (n : ℕ) (A : Set X)
    (φ : coefficientCochain R148QZReducedH0.coefficients n X) :
    φ.comp ((integralSingularChainMap (singularSubspaceInclusion A)).f n).hom = 0 ↔
      ∀ σ : integralSingularSimplex n X,
        range (integralSingularSimplexEquiv n X σ) ⊆ A →
          φ (integralSimplexChain n σ) = 0 := by
  constructor
  · intro hφ σ hσ
    have h := LinearMap.congr_fun hφ
      (integralSimplexChain n (integralSingularSimplexRestriction n A σ hσ))
    change φ ((integralSingularChainMap (singularSubspaceInclusion A)).f n _) = 0 at h
    rwa [integralSimplexChain_map, integralSingularSimplexRestriction_inclusion] at h
  · intro hφ
    apply (integralSingularChainBasis n A).ext
    intro σ
    change φ ((integralSingularChainMap (singularSubspaceInclusion A)).f n
      (integralSingularChainBasis n A σ)) = 0
    rw [integralSingularChainBasis_apply, integralSimplexChain_map]
    apply hφ
    rintro _ ⟨t, rfl⟩
    rw [integralSingularSimplexMap_apply]
    exact (integralSingularSimplexEquiv n A σ t).property

private theorem exists_coefficient_decomposition (n : ℕ) (A B : Set X)
    (φ : coefficientCochain R148QZReducedH0.coefficients n X)
    (hφ : φ.comp
      ((integralSingularChainMap (singularSubspaceInclusion (A ∩ B))).f n).hom = 0) :
    ∃ α β : coefficientCochain R148QZReducedH0.coefficients n X,
      α.comp ((integralSingularChainMap (singularSubspaceInclusion A)).f n).hom = 0 ∧
      β.comp ((integralSingularChainMap (singularSubspaceInclusion B)).f n).hom = 0 ∧
      α + β = φ := by
  classical
  let β : coefficientCochain R148QZReducedH0.coefficients n X :=
    (integralSingularChainBasis n X).constr ℕ
      (fun σ => if range (integralSingularSimplexEquiv n X σ) ⊆ A
        then φ (integralSimplexChain n σ) else 0)
  have hβ (σ : integralSingularSimplex n X) :
      β (integralSimplexChain n σ) =
        if range (integralSingularSimplexEquiv n X σ) ⊆ A
          then φ (integralSimplexChain n σ) else 0 := by
    change ((integralSingularChainBasis n X).constr ℕ _ :
      coefficientCochain R148QZReducedH0.coefficients n X) _ = _
    rw [← integralSingularChainBasis_apply, Basis.constr_basis, integralSingularChainBasis_apply]
  refine ⟨φ - β, β, ?_, ?_, sub_add_cancel φ β⟩
  · apply (coefficient_pullback_eq_zero_iff n A _).2
    intro σ hσ
    rw [LinearMap.sub_apply, hβ, if_pos hσ, sub_self]
  · apply (coefficient_pullback_eq_zero_iff n B _).2
    intro σ hσ
    rw [hβ]
    split_ifs with hA
    · exact (coefficient_pullback_eq_zero_iff n (A ∩ B) φ).1 hφ σ
        (fun x hx => ⟨hA hx, hσ hx⟩)
    · rfl

/-- Vanishing on the actual subspace chains is sufficient to descend to the
accepted relative Q/Z cochain object. -/
theorem exists_relative_of_ambient_vanishing (n : ℕ) (A : Set X)
    (φ : coefficientCochain R148QZReducedH0.coefficients n X)
    (hφ : φ.comp ((integralSingularChainMap (singularSubspaceInclusion A)).f n).hom = 0) :
    ∃ α : (qzRelativeCochains (TopCat.of X) A).X n,
      qzRelativeAmbientCochain A n α = φ := by
  let ψ := (qzCochainOnVendorEquiv X n).symm φ
  have hψ : qzCochainOnVendor X n ψ = φ :=
    (qzCochainOnVendorEquiv X n).apply_symm_apply φ
  have hz : (qzPairSequence (TopCat.of X) A).g.f n ψ = 0 := by
    apply (qzCochainOnVendorEquiv A n).injective
    change qzCochainOnVendor A n
      ((qzCochainMap (IntegerHomology.chains.map
        (TopCat.ofHom (singularSubspaceInclusion A)))).f n ψ) =
      qzCochainOnVendorEquiv A n 0
    rw [map_zero, qzCochainOnVendor_natural, hψ, hφ]
  obtain ⟨α, hα⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (qzPairSequence_degreewise_shortExact (TopCat.of X) A n).exact ψ hz
  refine ⟨α, ?_⟩
  rw [qzRelativeAmbientCochain_eq]
  exact (congrArg (qzCochainOnVendor X n) hα).trans hψ

theorem qzRelativeAmbientCochain_injective (n : ℕ) (A : Set X) :
    Function.Injective (qzRelativeAmbientCochain A n) := by
  intro α β h
  have hi := (qzPairSequence_degreewise_shortExact
    (TopCat.of X) A n).moduleCat_injective_f
  apply hi
  apply (qzCochainOnVendorEquiv X n).injective
  exact h

/-- The actual cochain pullback commutes with relative-to-absolute inclusion. -/
@[reassoc] theorem qzRelativeCochainMap_inclusion (f : TopCat.of X ⟶ TopCat.of Y)
    {A : Set X} {B : Set Y} (hf : MapsTo f A B) :
    qzRelativeCochainMap f hf ≫ (qzPairSequence (TopCat.of X) A).f =
      (qzPairSequence (TopCat.of Y) B).f ≫
        qzCochainMap (IntegerHomology.chains.map f) :=
  (qzPairSequenceMap f hf).comm₁₂

private theorem qzAbsoluteCochainMap_id :
    qzCochainMap (IntegerHomology.chains.map (𝟙 (TopCat.of X))) =
      𝟙 (qzSingularCochains (TopCat.of X)) := by
  rw [CategoryTheory.Functor.map_id, qzCochainMap_id]

private theorem qzRelativeCochainMap_id_inclusion {A B : Set X} (h : A ⊆ B) :
    qzRelativeCochainMap (𝟙 (TopCat.of X)) h ≫ (qzPairSequence (TopCat.of X) A).f =
      (qzPairSequence (TopCat.of X) B).f := by
  rw [qzRelativeCochainMap_inclusion, qzAbsoluteCochainMap_id]
  exact Category.comp_id (qzPairSequence (TopCat.of X) B).f

/-- Every actual relative cochain on the intersection is a sum of two
actual relative cochains, with no openness hypothesis. -/
theorem exists_relative_inter_decomposition (n : ℕ) (A B : Set X)
    (φ : (qzRelativeCochains (TopCat.of X) (A ∩ B)).X n) :
    ∃ (α : (qzRelativeCochains (TopCat.of X) A).X n)
      (β : (qzRelativeCochains (TopCat.of X) B).X n),
      (qzRelativeCochainMap (𝟙 (TopCat.of X))
        (show A ∩ B ⊆ A from inter_subset_left)).f n α +
      (qzRelativeCochainMap (𝟙 (TopCat.of X))
        (show A ∩ B ⊆ B from inter_subset_right)).f n β = φ := by
  obtain ⟨α, β, hα, hβ, hφ⟩ := exists_coefficient_decomposition n A B
    (qzRelativeAmbientCochain (A ∩ B) n φ)
    (qzRelativeAmbientCochain_pullback_zero (A ∩ B) n φ)
  obtain ⟨a, ha⟩ := exists_relative_of_ambient_vanishing n A α hα
  obtain ⟨b, hb⟩ := exists_relative_of_ambient_vanishing n B β hβ
  refine ⟨a, b, qzRelativeAmbientCochain_injective n (A ∩ B) ?_⟩
  rw [map_add]
  have hA := congrArg (fun f : qzRelativeCochains (TopCat.of X) A ⟶
      qzSingularCochains (TopCat.of X) => f.f n a)
    (qzRelativeCochainMap_id_inclusion (show A ∩ B ⊆ A from inter_subset_left))
  have hB := congrArg (fun f : qzRelativeCochains (TopCat.of X) B ⟶
      qzSingularCochains (TopCat.of X) => f.f n b)
    (qzRelativeCochainMap_id_inclusion (show A ∩ B ⊆ B from inter_subset_right))
  have hA' : qzRelativeAmbientCochain (A ∩ B) n
      ((qzRelativeCochainMap (𝟙 (TopCat.of X))
        (show A ∩ B ⊆ A from inter_subset_left)).f n a) =
      qzRelativeAmbientCochain A n a := congrArg (qzCochainOnVendor X n) hA
  have hB' : qzRelativeAmbientCochain (A ∩ B) n
      ((qzRelativeCochainMap (𝟙 (TopCat.of X))
        (show A ∩ B ⊆ B from inter_subset_right)).f n b) =
      qzRelativeAmbientCochain B n b := congrArg (qzCochainOnVendor X n) hB
  exact (congrArg₂ (· + ·) hA' hB').trans
    ((congrArg₂ (· + ·) ha hb).trans hφ)

def qzRelativeCochainInterSum (A B : Set X) :
    qzRelativeCochains (TopCat.of X) A ⊞ qzRelativeCochains (TopCat.of X) B ⟶
      qzRelativeCochains (TopCat.of X) (A ∩ B) :=
  biprod.desc
    (qzRelativeCochainMap (𝟙 (TopCat.of X))
      (show A ∩ B ⊆ A from inter_subset_left))
    (qzRelativeCochainMap (𝟙 (TopCat.of X))
      (show A ∩ B ⊆ B from inter_subset_right))

theorem qzRelativeCochainInterSum_surjective (n : ℕ) (A B : Set X) :
    Function.Surjective ((qzRelativeCochainInterSum A B).f n) := by
  intro φ
  obtain ⟨α, β, h⟩ := exists_relative_inter_decomposition n A B φ
  let a : qzRelativeCochains (TopCat.of X) A ⟶
      qzRelativeCochains (TopCat.of X) A ⊞ qzRelativeCochains (TopCat.of X) B := biprod.inl
  let b : qzRelativeCochains (TopCat.of X) B ⟶
      qzRelativeCochains (TopCat.of X) A ⊞ qzRelativeCochains (TopCat.of X) B := biprod.inr
  refine ⟨a.f n α + b.f n β, ?_⟩
  rw [map_add]
  have hA : a ≫ qzRelativeCochainInterSum A B =
      qzRelativeCochainMap (𝟙 (TopCat.of X))
        (show A ∩ B ⊆ A from inter_subset_left) := biprod.inl_desc _ _
  have hB : b ≫ qzRelativeCochainInterSum A B =
      qzRelativeCochainMap (𝟙 (TopCat.of X))
        (show A ∩ B ⊆ B from inter_subset_right) := biprod.inr_desc _ _
  exact (congrArg₂ (· + ·)
    (congrArg (fun f : qzRelativeCochains (TopCat.of X) A ⟶
      qzRelativeCochains (TopCat.of X) (A ∩ B) => f.f n α) hA)
    (congrArg (fun f : qzRelativeCochains (TopCat.of X) B ⟶
      qzRelativeCochains (TopCat.of X) (A ∩ B) => f.f n β) hB)).trans h

theorem qzRelativeCochainInterSum_epi (A B : Set X) :
    Epi (qzRelativeCochainInterSum A B) :=
  HomologicalComplex.epi_of_epi_f _ (fun n =>
    (ModuleCat.epi_iff_surjective _).2 (qzRelativeCochainInterSum_surjective n A B))

theorem qzRelativeCochainInterSum_natural (f : TopCat.of X ⟶ TopCat.of Y)
    {A B : Set X} {C D : Set Y} (hA : MapsTo f A C) (hB : MapsTo f B D) :
    biprod.map (qzRelativeCochainMap f hA) (qzRelativeCochainMap f hB) ≫
        qzRelativeCochainInterSum A B =
      qzRelativeCochainInterSum C D ≫ qzRelativeCochainMap f
        (show MapsTo f (A ∩ B) (C ∩ D) from fun _ hx => ⟨hA hx.1, hB hx.2⟩) := by
  unfold qzRelativeCochainInterSum
  apply biprod.hom_ext'
  · simp only [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc]
    rw [← qzRelativeCochainMap_comp, ← qzRelativeCochainMap_comp]
    rfl
  · simp only [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc]
    rw [← qzRelativeCochainMap_comp, ← qzRelativeCochainMap_comp]
    rfl

/-- Equal ambient cochains that vanish separately on A and on B. -/
def qzTwoSetRelativeCochains (A B : Set X) :
    CochainComplex (ModuleCat.{0} Scalars) ℕ :=
  pullback (qzPairSequence (TopCat.of X) A).f (qzPairSequence (TopCat.of X) B).f

def qzTwoSetRelativeCochainDifference (A B : Set X) :
    qzTwoSetRelativeCochains A B ⟶
      qzRelativeCochains (TopCat.of X) A ⊞ qzRelativeCochains (TopCat.of X) B :=
  biprod.lift (pullback.fst _ _) (-(pullback.snd _ _))

private theorem qz_inter_sum_inclusion (A B : Set X) :
    qzRelativeCochainInterSum A B ≫ (qzPairSequence (TopCat.of X) (A ∩ B)).f =
      biprod.desc (qzPairSequence (TopCat.of X) A).f
        (qzPairSequence (TopCat.of X) B).f := by
  apply biprod.hom_ext' <;>
    simp only [qzRelativeCochainInterSum, biprod.inl_desc_assoc, biprod.inr_desc_assoc,
      biprod.inl_desc, biprod.inr_desc]
  · exact qzRelativeCochainMap_id_inclusion inter_subset_left
  · exact qzRelativeCochainMap_id_inclusion inter_subset_right

theorem qzTwoSetRelativeCochainDifference_comp_sum (A B : Set X) :
    qzTwoSetRelativeCochainDifference A B ≫ qzRelativeCochainInterSum A B = 0 := by
  let : Mono (qzPairSequence (TopCat.of X) (A ∩ B)).f :=
    (qzPairSequence_shortExact (TopCat.of X) (A ∩ B)).mono_f
  apply (cancel_mono (qzPairSequence (TopCat.of X) (A ∩ B)).f).mp
  rw [Category.assoc, qz_inter_sum_inclusion]
  unfold qzTwoSetRelativeCochainDifference qzTwoSetRelativeCochains
  rw [biprod.lift_desc, Preadditive.neg_comp, pullback.condition, add_neg_cancel, zero_comp]

private def qzTwoSetKernelFork (A B : Set X) :
    KernelFork (qzRelativeCochainInterSum A B) :=
  KernelFork.ofι (qzTwoSetRelativeCochainDifference A B)
    (qzTwoSetRelativeCochainDifference_comp_sum A B)

private def qzTwoSetKernelIsLimit (A B : Set X) :
    IsLimit (qzTwoSetKernelFork A B) := by
  unfold qzTwoSetKernelFork qzTwoSetRelativeCochains
  refine Fork.IsLimit.mk _ (fun s => pullback.lift
    (s.ι ≫ biprod.fst) (-(s.ι ≫ biprod.snd)) ?_) ?_ ?_
  · rw [Preadditive.neg_comp]
    apply eq_neg_of_add_eq_zero_left
    have h := KernelFork.condition s =≫ (qzPairSequence (TopCat.of X) (A ∩ B)).f
    rw [Category.assoc, qz_inter_sum_inclusion, zero_comp,
      biprod.desc_eq, Preadditive.comp_add, ← Category.assoc, ← Category.assoc] at h
    exact h
  · intro s
    change _ ≫ qzTwoSetRelativeCochainDifference A B = s.ι
    apply biprod.hom_ext
    · unfold qzTwoSetRelativeCochainDifference
      erw [Category.assoc, biprod.lift_fst, pullback.lift_fst]
    · unfold qzTwoSetRelativeCochainDifference
      erw [Category.assoc, biprod.lift_snd, Preadditive.comp_neg, pullback.lift_snd, neg_neg]
  · intro s m h
    change m ≫ qzTwoSetRelativeCochainDifference A B = s.ι at h
    apply pullback.hom_ext
    · have h' := h =≫ (biprod.fst : qzRelativeCochains (TopCat.of X) A ⊞
          qzRelativeCochains (TopCat.of X) B ⟶ qzRelativeCochains (TopCat.of X) A)
      unfold qzTwoSetRelativeCochainDifference at h'
      erw [Category.assoc, biprod.lift_fst] at h'
      rw [pullback.lift_fst]
      exact h'
    · have h' := h =≫ (biprod.snd : qzRelativeCochains (TopCat.of X) A ⊞
          qzRelativeCochains (TopCat.of X) B ⟶ qzRelativeCochains (TopCat.of X) B)
      unfold qzTwoSetRelativeCochainDifference at h'
      erw [Category.assoc, biprod.lift_snd, Preadditive.comp_neg] at h'
      rw [pullback.lift_snd]
      exact neg_eq_iff_eq_neg.mp h'

def qzTwoSetRelativeCochainSequence (A B : Set X) :
    ShortComplex (CochainComplex (ModuleCat.{0} Scalars) ℕ) :=
  ShortComplex.mk (qzTwoSetRelativeCochainDifference A B)
    (qzRelativeCochainInterSum A B) (qzTwoSetRelativeCochainDifference_comp_sum A B)

theorem qzTwoSetRelativeCochainSequence_shortExact (A B : Set X) :
    (qzTwoSetRelativeCochainSequence A B).ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := qzRelativeCochainInterSum_epi A B }
  · exact (qzTwoSetRelativeCochainSequence A B).exact_of_f_is_kernel
      (qzTwoSetKernelIsLimit A B)
  · exact Fork.IsLimit.mono (qzTwoSetKernelIsLimit A B)

/-- The actual connecting map of the constructed short exact sequence. -/
def qzTwoSetRelativeCohomologyConnecting (n : ℕ) (A B : Set X) :
    qzRelativeCohomology (TopCat.of X) (A ∩ B) n ⟶
      (qzTwoSetRelativeCochains A B).homology (n + 1) :=
  (qzTwoSetRelativeCochainSequence_shortExact A B).δ n (n + 1) (by simp)

theorem qzTwoSetRelativeCohomology_exact_inter (n : ℕ) (A B : Set X) :
    Function.Exact
      (HomologicalComplex.homologyMap (qzRelativeCochainInterSum A B) n).hom
      (qzTwoSetRelativeCohomologyConnecting n A B).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((qzTwoSetRelativeCochainSequence_shortExact A B).homology_exact₃ n (n + 1) (by simp))

theorem qzTwoSetRelativeCohomology_exact_biprod (n : ℕ) (A B : Set X) :
    Function.Exact
      (HomologicalComplex.homologyMap (qzTwoSetRelativeCochainDifference A B) n).hom
      (HomologicalComplex.homologyMap (qzRelativeCochainInterSum A B) n).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((qzTwoSetRelativeCochainSequence_shortExact A B).homology_exact₂ n)

theorem qzTwoSetRelativeCohomology_exact_twoSet (n : ℕ) (A B : Set X) :
    Function.Exact (qzTwoSetRelativeCohomologyConnecting n A B).hom
      (HomologicalComplex.homologyMap
        (qzTwoSetRelativeCochainDifference A B) (n + 1)).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((qzTwoSetRelativeCochainSequence_shortExact A B).homology_exact₁ n (n + 1) (by simp))

def qzTwoSetRelativeCochainMap (f : TopCat.of X ⟶ TopCat.of Y)
    {A B : Set X} {C D : Set Y} (hA : MapsTo f A C) (hB : MapsTo f B D) :
    qzTwoSetRelativeCochains C D ⟶ qzTwoSetRelativeCochains A B :=
  pullback.lift
    (pullback.fst (qzPairSequence (TopCat.of Y) C).f
        (qzPairSequence (TopCat.of Y) D).f ≫ qzRelativeCochainMap f hA)
    (pullback.snd (qzPairSequence (TopCat.of Y) C).f
        (qzPairSequence (TopCat.of Y) D).f ≫ qzRelativeCochainMap f hB) (by
      rw [Category.assoc, qzRelativeCochainMap_inclusion, ← Category.assoc,
        pullback.condition, Category.assoc, Category.assoc, qzRelativeCochainMap_inclusion])

theorem qzTwoSetRelativeCochainDifference_natural (f : TopCat.of X ⟶ TopCat.of Y)
    {A B : Set X} {C D : Set Y} (hA : MapsTo f A C) (hB : MapsTo f B D) :
    qzTwoSetRelativeCochainMap f hA hB ≫ qzTwoSetRelativeCochainDifference A B =
      qzTwoSetRelativeCochainDifference C D ≫
        biprod.map (qzRelativeCochainMap f hA) (qzRelativeCochainMap f hB) := by
  unfold qzTwoSetRelativeCochainMap qzTwoSetRelativeCochainDifference qzTwoSetRelativeCochains
  apply biprod.hom_ext
  · erw [Category.assoc, biprod.lift_fst, pullback.lift_fst,
      Category.assoc, biprod.map_fst, biprod.lift_fst_assoc]
  · erw [Category.assoc, biprod.lift_snd, Preadditive.comp_neg, pullback.lift_snd,
      Category.assoc, biprod.map_snd, biprod.lift_snd_assoc, Preadditive.neg_comp]

def qzTwoSetRelativeCochainSequenceMap (f : TopCat.of X ⟶ TopCat.of Y)
    {A B : Set X} {C D : Set Y} (hA : MapsTo f A C) (hB : MapsTo f B D) :
    qzTwoSetRelativeCochainSequence C D ⟶ qzTwoSetRelativeCochainSequence A B where
  τ₁ := qzTwoSetRelativeCochainMap f hA hB
  τ₂ := biprod.map (qzRelativeCochainMap f hA) (qzRelativeCochainMap f hB)
  τ₃ := qzRelativeCochainMap f
    (show MapsTo f (A ∩ B) (C ∩ D) from fun _ hx => ⟨hA hx.1, hB hx.2⟩)
  comm₁₂ := qzTwoSetRelativeCochainDifference_natural f hA hB
  comm₂₃ := qzRelativeCochainInterSum_natural f hA hB

@[reassoc] theorem qzTwoSetRelativeCohomologyConnecting_natural (n : ℕ)
    (f : TopCat.of X ⟶ TopCat.of Y) {A B : Set X} {C D : Set Y}
    (hA : MapsTo f A C) (hB : MapsTo f B D) :
    qzTwoSetRelativeCohomologyConnecting n C D ≫
        HomologicalComplex.homologyMap (qzTwoSetRelativeCochainMap f hA hB) (n + 1) =
      qzRelativeCohomologyMap f
        (show MapsTo f (A ∩ B) (C ∩ D) from fun _ hx => ⟨hA hx.1, hB hx.2⟩) n ≫
        qzTwoSetRelativeCohomologyConnecting n A B :=
  HomologicalComplex.HomologySequence.δ_naturality (qzTwoSetRelativeCochainSequenceMap f hA hB)
    (qzTwoSetRelativeCochainSequence_shortExact C D)
    (qzTwoSetRelativeCochainSequence_shortExact A B) n (n + 1) (by simp)

end RauzyN4.R148QZRelativeMayerVietoris

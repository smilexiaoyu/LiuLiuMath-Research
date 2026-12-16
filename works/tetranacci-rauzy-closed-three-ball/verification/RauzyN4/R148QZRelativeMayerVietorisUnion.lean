import RauzyN4.R148QZRelativeMayerVietoris
import RauzyN4.R148QZRelativeCapHomology
import RauzyN4.R148QZExcision
import DifferentialGeometry.Topology.Homology.RelativeOpenEmbedding

/-!
Actual Q/Z relative Mayer–Vietoris for two open subsets.

The pullback cochain model from `R148QZRelativeMayerVietoris` is compared
with the original relative singular-chain quotient of the union.  The
comparison is a quasi-isomorphism, proved from actual chain excision and
the injective Q/Z coefficient.  No cohomology duality is assumed.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits Set Module
open DifferentialGeometry.Topology
open RauzyN4.R148InjectiveHomologyDual RauzyN4.R148QZRelativeCohomology
open RauzyN4.R148QZCapChains RauzyN4.R148QZRelativeCapChains
open RauzyN4.R148QZRelativeCapHomology RauzyN4.R148QZExcision
open RauzyN4.R148QZRelativeMayerVietoris

namespace RauzyN4.R148QZRelativeMayerVietorisUnion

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

private theorem exists_coefficient_relative_extension (n : ℕ) (A B : Set X)
    (φ : coefficientCochain R148QZReducedH0.coefficients n B)
    (hφ : φ.comp ((integralSingularChainMap
      (singularSubspaceInclusion (subspaceIntersection A B))).f n).hom = 0) :
    ∃ ψ : coefficientCochain R148QZReducedH0.coefficients n X,
      ψ.comp ((integralSingularChainMap (singularSubspaceInclusion A)).f n).hom = 0 ∧
      ψ.comp ((integralSingularChainMap (singularSubspaceInclusion B)).f n).hom = φ := by
  classical
  let ψ : coefficientCochain R148QZReducedH0.coefficients n X :=
    (integralSingularChainBasis n X).constr ℕ
      (fun σ => if hσ : range (integralSingularSimplexEquiv n X σ) ⊆ B
        then φ (integralSimplexChain n (integralSingularSimplexRestriction n B σ hσ)) else 0)
  have hψ (σ : integralSingularSimplex n X) :
      ψ (integralSimplexChain n σ) =
        if hσ : range (integralSingularSimplexEquiv n X σ) ⊆ B
          then φ (integralSimplexChain n (integralSingularSimplexRestriction n B σ hσ)) else 0 := by
    change ((integralSingularChainBasis n X).constr ℕ _ :
      coefficientCochain R148QZReducedH0.coefficients n X) _ = _
    rw [← integralSingularChainBasis_apply, Basis.constr_basis]
  refine ⟨ψ, ?_, ?_⟩
  · apply (coefficient_pullback_eq_zero_iff n A ψ).2
    intro σ hA
    rw [hψ]
    split_ifs with hB
    · apply (coefficient_pullback_eq_zero_iff n (subspaceIntersection A B) φ).1 hφ
      rintro _ ⟨t, rfl⟩
      change integralSingularSimplexEquiv n X σ t ∈ A
      exact hA ⟨t, rfl⟩
    · rfl
  · apply (integralSingularChainBasis n B).ext
    intro σ
    change ψ ((integralSingularChainMap (singularSubspaceInclusion B)).f n
      (integralSingularChainBasis n B σ)) = φ (integralSingularChainBasis n B σ)
    rw [integralSingularChainBasis_apply, integralSimplexChain_map, hψ]
    have hB : range (integralSingularSimplexEquiv n X
        (integralSingularSimplexMap n (singularSubspaceInclusion B) σ)) ⊆ B := by
      rintro _ ⟨t, rfl⟩
      rw [integralSingularSimplexMap_apply]
      exact (integralSingularSimplexEquiv n B σ t).property
    rw [dif_pos hB]
    congr 1

/-- The literal relative restriction is onto in every cochain degree. -/
theorem qzRelativeCochainMap_subspace_surjective (n : ℕ) (A B : Set X) :
    Function.Surjective ((qzRelativeCochainMap
      (TopCat.ofHom (singularSubspaceInclusion B)) (subspaceIntersection_mapsTo A B)).f n) := by
  intro φ
  obtain ⟨ψ, hA, hB⟩ := exists_coefficient_relative_extension n A B
    (qzRelativeAmbientCochain (subspaceIntersection A B) n φ)
    (qzRelativeAmbientCochain_pullback_zero (subspaceIntersection A B) n φ)
  obtain ⟨α, hα⟩ := exists_relative_of_ambient_vanishing n A ψ hA
  refine ⟨α, qzRelativeAmbientCochain_injective n (subspaceIntersection A B) ?_⟩
  rw [qzRelativeAmbientCochain_natural, hα]
  exact hB

/-- Integer open excision transported through the actual coefficient-chain
isomorphism, then dualized by the accepted natural Q/Z UCT. -/
theorem qzRelativeCochainMap_quasiIso_of_openEmbedding
    (f : ContinuousMap X Y) (hf : _root_.Topology.IsOpenEmbedding f)
    (K : Set X) (hK : IsClosed (f '' K)) :
    QuasiIso (qzRelativeCochainMap (TopCat.ofHom f)
      (mapsTo_iff_image_subset.mpr (image_compl_subset hf.injective) :
        MapsTo f Kᶜ (f '' K)ᶜ)) := by
  let hp : MapsTo f Kᶜ (f '' K)ᶜ :=
    mapsTo_iff_image_subset.mpr (image_compl_subset hf.injective)
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hv : IsIso (HomologicalComplex.homologyMap (integralRelativeChainMap f hp) n) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (integralRelativeHomologyMap_bijective_of_isOpenEmbedding_of_isClosed_image n f hf K hK)
  have heq : IntegerHomology.relativeHomologyMap (TopCat.ofHom f) hp n =
      (vendorIntegerRelativeHomologyIso Kᶜ n).inv ≫
        HomologicalComplex.homologyMap (integralRelativeChainMap f hp) n ≫
        (vendorIntegerRelativeHomologyIso (f '' K)ᶜ n).hom := by
    apply (cancel_epi (vendorIntegerRelativeHomologyIso Kᶜ n).hom).mp
    rw [Iso.hom_inv_id_assoc]
    exact (vendorIntegerRelativeHomologyIso_natural n f hp).symm
  have hz : IsIso (IntegerHomology.relativeHomologyMap (TopCat.ofHom f) hp n) := by
    rw [heq]
    infer_instance
  exact qzHomologyMap_isIso_of_homologyMap_isIso
    (IntegerHomology.relativeChainsMap (TopCat.ofHom f) hp) n

def subspaceUnionInclusion (A B : Set X) : C(B, ↥(A ∪ B)) :=
  ⟨fun x => ⟨x.val, Or.inr x.property⟩, continuous_subtype_val.subtype_mk _⟩

theorem qzRelativeCochainMap_union_excision (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) :
    QuasiIso (qzRelativeCochainMap (TopCat.ofHom (subspaceUnionInclusion A B))
      (show MapsTo (subspaceUnionInclusion A B) (subspaceIntersection A B)
        (subspaceIntersection A (A ∪ B)) from fun _ hx => hx)) := by
  let i := subspaceUnionInclusion A B
  have hi : _root_.Topology.IsOpenEmbedding i :=
    .inclusion subset_union_right (hB.preimage continuous_subtype_val)
  have himage : i '' (subspaceIntersection A B)ᶜ =
      (subspaceIntersection A (A ∪ B))ᶜ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      have hxB : x.val ∈ B := x.property.resolve_left hx
      exact ⟨⟨x.val, hxB⟩, hx, Subtype.ext rfl⟩
  have hclosed : IsClosed (i '' (subspaceIntersection A B)ᶜ) := by
    rw [himage]
    exact (hA.preimage continuous_subtype_val).isClosed_compl
  have h := qzRelativeCochainMap_quasiIso_of_openEmbedding i hi
    (subspaceIntersection A B)ᶜ hclosed
  have H : ∀ hp : MapsTo i ((subspaceIntersection A B)ᶜ)ᶜ
      (i '' (subspaceIntersection A B)ᶜ)ᶜ,
      QuasiIso (qzRelativeCochainMap (TopCat.ofHom i) hp) := fun _ => h
  rw [himage, compl_compl, compl_compl] at H
  exact H _

private theorem qz_identity_inclusion {A B : Set X} (h : A ⊆ B) :
    qzRelativeCochainMap (𝟙 (TopCat.of X)) h ≫ (qzPairSequence (TopCat.of X) A).f =
      (qzPairSequence (TopCat.of X) B).f := by
  rw [qzRelativeCochainMap_inclusion, CategoryTheory.Functor.map_id, qzCochainMap_id]
  exact Category.comp_id (qzPairSequence (TopCat.of X) B).f

/-- The map is restriction of the actual union-relative cochain to both pairs. -/
def qzRelativeCochainUnionComparison (A B : Set X) :
    qzRelativeCochains (TopCat.of X) (A ∪ B) ⟶ qzTwoSetRelativeCochains A B :=
  pullback.lift
    (qzRelativeCochainMap (𝟙 (TopCat.of X))
      (show A ⊆ A ∪ B from subset_union_left))
    (qzRelativeCochainMap (𝟙 (TopCat.of X))
      (show B ⊆ A ∪ B from subset_union_right)) (by
        rw [qz_identity_inclusion, qz_identity_inclusion])

theorem qzRelativeCochainUnionComparison_natural (f : TopCat.of X ⟶ TopCat.of Y)
    {A B : Set X} {C D : Set Y} (hA : MapsTo f A C) (hB : MapsTo f B D) :
    qzRelativeCochainUnionComparison C D ≫ qzTwoSetRelativeCochainMap f hA hB =
      qzRelativeCochainMap f
        (show MapsTo f (A ∪ B) (C ∪ D) from fun _ hx => hx.elim
          (fun h => Or.inl (hA h)) (fun h => Or.inr (hB h))) ≫
        qzRelativeCochainUnionComparison A B := by
  unfold qzRelativeCochainUnionComparison qzTwoSetRelativeCochainMap qzTwoSetRelativeCochains
  apply pullback.hom_ext
  · erw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    conv_rhs => rw [Category.assoc]
    erw [pullback.lift_fst, ← qzRelativeCochainMap_comp, ← qzRelativeCochainMap_comp]
    rfl
  · erw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
    conv_rhs => rw [Category.assoc]
    erw [pullback.lift_snd, ← qzRelativeCochainMap_comp, ← qzRelativeCochainMap_comp]
    rfl

private def twoSetCochainProjection (A B : Set X) :
    qzTwoSetRelativeCochains A B ⟶ qzRelativeCochains (TopCat.of X) A := pullback.fst _ _

private def relativeCochainRestriction (A B : Set X) :
    qzRelativeCochains (TopCat.of X) A ⟶
      qzRelativeCochains (TopCat.of B) (subspaceIntersection A B) :=
  qzRelativeCochainMap (TopCat.ofHom (singularSubspaceInclusion B))
    (subspaceIntersection_mapsTo A B)

private theorem twoSet_projection_restriction_zero (A B : Set X) :
    twoSetCochainProjection A B ≫ relativeCochainRestriction A B = 0 := by
  let : Mono (qzPairSequence (TopCat.of B) (subspaceIntersection A B)).f :=
    (qzPairSequence_shortExact (TopCat.of B) (subspaceIntersection A B)).mono_f
  apply (cancel_mono (qzPairSequence (TopCat.of B) (subspaceIntersection A B)).f).mp
  unfold twoSetCochainProjection relativeCochainRestriction qzTwoSetRelativeCochains
  rw [Category.assoc, qzRelativeCochainMap_inclusion, ← Category.assoc, pullback.condition]
  change (pullback.snd (qzPairSequence (TopCat.of X) A).f
    (qzPairSequence (TopCat.of X) B).f ≫ (qzPairSequence (TopCat.of X) B).f) ≫
      (qzPairSequence (TopCat.of X) B).g = _
  rw [Category.assoc, (qzPairSequence (TopCat.of X) B).zero, comp_zero, zero_comp]

private def twoSetProjectionKernelIsLimit (A B : Set X) :
    IsLimit (KernelFork.ofι (twoSetCochainProjection A B)
      (twoSet_projection_restriction_zero A B)) := by
  let r := relativeCochainRestriction A B
  let ιA := (qzPairSequence (TopCat.of X) A).f
  let ιB := (qzPairSequence (TopCat.of X) B).f
  let : Mono ιB := (qzPairSequence_shortExact (TopCat.of X) B).mono_f
  have hker (s : KernelFork r) :
      (s.ι ≫ ιA) ≫ (qzPairSequence (TopCat.of X) B).g = 0 := by
    have h := KernelFork.condition s =≫
      (qzPairSequence (TopCat.of B) (subspaceIntersection A B)).f
    change (s.ι ≫ relativeCochainRestriction A B) ≫ _ = _ at h
    unfold relativeCochainRestriction at h
    rw [Category.assoc, qzRelativeCochainMap_inclusion, ← Category.assoc, zero_comp] at h
    exact h
  let b (s : KernelFork r) : s.pt ⟶ qzRelativeCochains (TopCat.of X) B :=
    (qzPairSequence_shortExact (TopCat.of X) B).exact.lift (s.ι ≫ ιA) (hker s)
  have hb (s : KernelFork r) : b s ≫ ιB = s.ι ≫ ιA :=
    (qzPairSequence_shortExact (TopCat.of X) B).exact.lift_f _ _
  refine Fork.IsLimit.mk _ (fun s => pullback.lift s.ι (b s) (hb s).symm) ?_ ?_
  · intro s
    change pullback.lift s.ι (b s) (hb s).symm ≫ pullback.fst ιA ιB = s.ι
    exact pullback.lift_fst _ _ _
  · intro s m hm
    change m ≫ pullback.fst ιA ιB = s.ι at hm
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      exact hm
    · rw [pullback.lift_snd]
      apply (cancel_mono ιB).mp
      erw [hb, Category.assoc, ← pullback.condition, ← Category.assoc, hm]

private def relativeUnionCochainInclusion (A B : Set X) :
    qzRelativeCochains (TopCat.of X) (A ∪ B) ⟶ qzRelativeCochains (TopCat.of X) A :=
  qzRelativeCochainMap (𝟙 (TopCat.of X)) (show A ⊆ A ∪ B from subset_union_left)

private theorem relative_union_inclusion_absolute (A B : Set X) :
    relativeUnionCochainInclusion A B ≫ (qzPairSequence (TopCat.of X) A).f =
      (qzPairSequence (TopCat.of X) (A ∪ B)).f :=
  qz_identity_inclusion subset_union_left

private theorem relative_union_inclusion_restriction_zero (A B : Set X) :
    relativeUnionCochainInclusion A B ≫ relativeCochainRestriction A (A ∪ B) = 0 := by
  let : Mono (qzPairSequence (TopCat.of ↥(A ∪ B)) (subspaceIntersection A (A ∪ B))).f :=
    (qzPairSequence_shortExact (TopCat.of ↥(A ∪ B)) (subspaceIntersection A (A ∪ B))).mono_f
  apply (cancel_mono
    (qzPairSequence (TopCat.of ↥(A ∪ B)) (subspaceIntersection A (A ∪ B))).f).mp
  unfold relativeCochainRestriction
  rw [Category.assoc, qzRelativeCochainMap_inclusion, ← Category.assoc,
    relative_union_inclusion_absolute]
  change (qzPairSequence (TopCat.of X) (A ∪ B)).f ≫
    (qzPairSequence (TopCat.of X) (A ∪ B)).g = _
  rw [(qzPairSequence (TopCat.of X) (A ∪ B)).zero, zero_comp]

private def relativeUnionCochainKernelIsLimit (A B : Set X) :
    IsLimit (KernelFork.ofι (relativeUnionCochainInclusion A B)
      (relative_union_inclusion_restriction_zero A B)) := by
  let r := relativeCochainRestriction A (A ∪ B)
  let ιA := (qzPairSequence (TopCat.of X) A).f
  let ιU := (qzPairSequence (TopCat.of X) (A ∪ B)).f
  let : Mono ιA := (qzPairSequence_shortExact (TopCat.of X) A).mono_f
  let : Mono ιU := (qzPairSequence_shortExact (TopCat.of X) (A ∪ B)).mono_f
  have hker (s : KernelFork r) :
      (s.ι ≫ ιA) ≫ (qzPairSequence (TopCat.of X) (A ∪ B)).g = 0 := by
    have h := KernelFork.condition s =≫
      (qzPairSequence (TopCat.of ↥(A ∪ B)) (subspaceIntersection A (A ∪ B))).f
    change (s.ι ≫ relativeCochainRestriction A (A ∪ B)) ≫ _ = _ at h
    unfold relativeCochainRestriction at h
    rw [Category.assoc, qzRelativeCochainMap_inclusion, ← Category.assoc, zero_comp] at h
    exact h
  let b (s : KernelFork r) : s.pt ⟶ qzRelativeCochains (TopCat.of X) (A ∪ B) :=
    (qzPairSequence_shortExact (TopCat.of X) (A ∪ B)).exact.lift (s.ι ≫ ιA) (hker s)
  have hb (s : KernelFork r) : b s ≫ ιU = s.ι ≫ ιA :=
    (qzPairSequence_shortExact (TopCat.of X) (A ∪ B)).exact.lift_f _ _
  refine Fork.IsLimit.mk _ b ?_ ?_
  · intro s
    change b s ≫ relativeUnionCochainInclusion A B = s.ι
    apply (cancel_mono ιA).mp
    change (b s ≫ relativeUnionCochainInclusion A B) ≫
      (qzPairSequence (TopCat.of X) A).f = _
    rw [Category.assoc, relative_union_inclusion_absolute]
    exact hb s
  · intro s m hm
    change m ≫ relativeUnionCochainInclusion A B = s.ι at hm
    apply (cancel_mono ιU).mp
    rw [hb]
    change m ≫ (qzPairSequence (TopCat.of X) (A ∪ B)).f =
      s.ι ≫ (qzPairSequence (TopCat.of X) A).f
    rw [← relative_union_inclusion_absolute, ← Category.assoc, hm]

private def relativeUnionRestrictionSequence (A B : Set X) :
    ShortComplex (CochainComplex (ModuleCat.{0} Scalars) ℕ) :=
  ShortComplex.mk (relativeUnionCochainInclusion A B) (relativeCochainRestriction A (A ∪ B))
    (relative_union_inclusion_restriction_zero A B)

private def twoSetRelativeRestrictionSequence (A B : Set X) :
    ShortComplex (CochainComplex (ModuleCat.{0} Scalars) ℕ) :=
  ShortComplex.mk (twoSetCochainProjection A B) (relativeCochainRestriction A B)
    (twoSet_projection_restriction_zero A B)

private def relativeUnionRestrictionComparison (A B : Set X) :
    relativeUnionRestrictionSequence A B ⟶ twoSetRelativeRestrictionSequence A B where
  τ₁ := qzRelativeCochainUnionComparison A B
  τ₂ := 𝟙 _
  τ₃ := qzRelativeCochainMap (TopCat.ofHom (subspaceUnionInclusion A B))
    (show MapsTo (subspaceUnionInclusion A B) (subspaceIntersection A B)
      (subspaceIntersection A (A ∪ B)) from fun _ hx => hx)
  comm₁₂ := by
    change qzRelativeCochainUnionComparison A B ≫ twoSetCochainProjection A B =
      relativeUnionCochainInclusion A B ≫ 𝟙 _
    unfold qzRelativeCochainUnionComparison twoSetCochainProjection
    erw [pullback.lift_fst, Category.comp_id]
    rfl
  comm₂₃ := by
    change 𝟙 _ ≫ relativeCochainRestriction A B = relativeCochainRestriction A (A ∪ B) ≫ _
    rw [Category.id_comp]
    unfold relativeCochainRestriction
    rw [← qzRelativeCochainMap_comp]
    rfl

private theorem relative_restriction_epi (A B : Set X) : Epi (relativeCochainRestriction A B) :=
  HomologicalComplex.epi_of_epi_f _ (fun n => (ModuleCat.epi_iff_surjective _).2
    (qzRelativeCochainMap_subspace_surjective n A B))

private theorem relativeUnionRestrictionSequence_shortExact (A B : Set X) :
    (relativeUnionRestrictionSequence A B).ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := relative_restriction_epi A (A ∪ B) }
  · exact (relativeUnionRestrictionSequence A B).exact_of_f_is_kernel
      (relativeUnionCochainKernelIsLimit A B)
  · exact Fork.IsLimit.mono (relativeUnionCochainKernelIsLimit A B)

private theorem twoSetRelativeRestrictionSequence_shortExact (A B : Set X) :
    (twoSetRelativeRestrictionSequence A B).ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := relative_restriction_epi A B }
  · exact (twoSetRelativeRestrictionSequence A B).exact_of_f_is_kernel
      (twoSetProjectionKernelIsLimit A B)
  · exact Fork.IsLimit.mono (twoSetProjectionKernelIsLimit A B)

/-- The actual union comparison induces isomorphisms on cohomology.
Its proof uses two constructed short exact sequences and actual excision. -/
theorem qzRelativeCochainUnionComparison_quasiIso (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) : QuasiIso (qzRelativeCochainUnionComparison A B) := by
  let φ := relativeUnionRestrictionComparison A B
  let F := HomologicalComplex.opFunctor (ModuleCat.{0} Scalars) (.up ℕ)
  have h₃ : QuasiIso φ.τ₃ := qzRelativeCochainMap_union_excision A B hA hB
  have h₂ : QuasiIso φ.τ₂ := inferInstanceAs
    (QuasiIso (𝟙 (qzRelativeCochains (TopCat.of X) A)))
  have h := HomologicalComplex.HomologySequence.quasiIso_τ₃
    (F.mapShortComplex.map (ShortComplex.opMap φ))
    ((twoSetRelativeRestrictionSequence_shortExact A B).op.map_of_exact F)
    ((relativeUnionRestrictionSequence_shortExact A B).op.map_of_exact F)
    ((HomologicalComplex.quasiIso_opFunctor_map_iff φ.τ₃).mpr h₃)
    ((HomologicalComplex.quasiIso_opFunctor_map_iff φ.τ₂).mpr h₂)
  exact (HomologicalComplex.quasiIso_opFunctor_map_iff φ.τ₁).mp h

/-- The connecting morphism lands in the original relative cohomology of
the union, through the proved inverse of the actual comparison. -/
def qzRelativeMayerVietorisConnecting (n : ℕ) (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) :
    qzRelativeCohomology (TopCat.of X) (A ∩ B) n ⟶
      qzRelativeCohomology (TopCat.of X) (A ∪ B) (n + 1) := by
  let := qzRelativeCochainUnionComparison_quasiIso A B hA hB
  exact qzTwoSetRelativeCohomologyConnecting n A B ≫
    inv (HomologicalComplex.homologyMap (qzRelativeCochainUnionComparison A B) (n + 1))

@[reassoc] theorem qzRelativeMayerVietorisConnecting_comparison (n : ℕ) (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) :
    qzRelativeMayerVietorisConnecting n A B hA hB ≫
        HomologicalComplex.homologyMap (qzRelativeCochainUnionComparison A B) (n + 1) =
      qzTwoSetRelativeCohomologyConnecting n A B := by
  let := qzRelativeCochainUnionComparison_quasiIso A B hA hB
  unfold qzRelativeMayerVietorisConnecting
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

theorem qzRelativeCohomology_mayerVietoris_exact_inter (n : ℕ) (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) :
    Function.Exact
      (HomologicalComplex.homologyMap (qzRelativeCochainInterSum A B) n).hom
      (qzRelativeMayerVietorisConnecting n A B hA hB).hom := by
  let := qzRelativeCochainUnionComparison_quasiIso A B hA hB
  have hinj : Function.Injective
      (HomologicalComplex.homologyMap (qzRelativeCochainUnionComparison A B) (n + 1)).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  intro α
  rw [← (qzTwoSetRelativeCohomology_exact_inter n A B) α]
  have h := congrArg (fun f : qzRelativeCohomology (TopCat.of X) (A ∩ B) n ⟶
      (qzTwoSetRelativeCochains A B).homology (n + 1) => f α)
    (qzRelativeMayerVietorisConnecting_comparison n A B hA hB)
  change (HomologicalComplex.homologyMap
    (qzRelativeCochainUnionComparison A B) (n + 1))
    (qzRelativeMayerVietorisConnecting n A B hA hB α) =
      qzTwoSetRelativeCohomologyConnecting n A B α at h
  constructor
  · intro hα
    rw [hα, map_zero] at h
    exact h.symm
  · intro hα
    apply hinj
    rw [map_zero, h]
    exact hα

def qzRelativeCochainUnionDifference (A B : Set X) :
    qzRelativeCochains (TopCat.of X) (A ∪ B) ⟶
      qzRelativeCochains (TopCat.of X) A ⊞ qzRelativeCochains (TopCat.of X) B :=
  biprod.lift
    (qzRelativeCochainMap (𝟙 (TopCat.of X)) (show A ⊆ A ∪ B from subset_union_left))
    (-(qzRelativeCochainMap (𝟙 (TopCat.of X)) (show B ⊆ A ∪ B from subset_union_right)))

theorem qzRelativeCochainUnionComparison_difference (A B : Set X) :
    qzRelativeCochainUnionComparison A B ≫ qzTwoSetRelativeCochainDifference A B =
      qzRelativeCochainUnionDifference A B := by
  unfold qzRelativeCochainUnionComparison qzTwoSetRelativeCochainDifference
    qzRelativeCochainUnionDifference qzTwoSetRelativeCochains
  apply biprod.hom_ext
  · rw [Category.assoc, biprod.lift_fst, pullback.lift_fst, biprod.lift_fst]
  · rw [Category.assoc, biprod.lift_snd, Preadditive.comp_neg, pullback.lift_snd, biprod.lift_snd]

theorem qzRelativeCohomology_mayerVietoris_exact_union (n : ℕ) (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) :
    Function.Exact (qzRelativeMayerVietorisConnecting n A B hA hB).hom
      (HomologicalComplex.homologyMap (qzRelativeCochainUnionDifference A B) (n + 1)).hom := by
  let := qzRelativeCochainUnionComparison_quasiIso A B hA hB
  let q := (HomologicalComplex.homologyMap
    (qzRelativeCochainUnionComparison A B) (n + 1)).hom
  have hinj : Function.Injective q := (ModuleCat.mono_iff_injective _).1 inferInstance
  have hcomp := HomologicalComplex.homologyMap_comp
    (qzRelativeCochainUnionComparison A B) (qzTwoSetRelativeCochainDifference A B) (n + 1)
  rw [qzRelativeCochainUnionComparison_difference] at hcomp
  intro α
  have heq : (HomologicalComplex.homologyMap
      (qzRelativeCochainUnionDifference A B) (n + 1)).hom α =
      (HomologicalComplex.homologyMap
        (qzTwoSetRelativeCochainDifference A B) (n + 1)).hom (q α) :=
    congrArg (fun f => ModuleCat.Hom.hom f α) hcomp
  rw [heq, (qzTwoSetRelativeCohomology_exact_twoSet n A B) (q α)]
  constructor
  · rintro ⟨β, hβ⟩
    refine ⟨β, hinj ?_⟩
    exact (congrArg (fun f : qzRelativeCohomology (TopCat.of X) (A ∩ B) n ⟶
        (qzTwoSetRelativeCochains A B).homology (n + 1) => f β)
      (qzRelativeMayerVietorisConnecting_comparison n A B hA hB)).trans hβ
  · rintro ⟨β, rfl⟩
    exact ⟨β, (congrArg (fun f : qzRelativeCohomology (TopCat.of X) (A ∩ B) n ⟶
        (qzTwoSetRelativeCochains A B).homology (n + 1) => f β)
      (qzRelativeMayerVietorisConnecting_comparison n A B hA hB)).symm⟩

theorem qzRelativeCohomology_mayerVietoris_exact_biprod (n : ℕ) (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) :
    Function.Exact
      (HomologicalComplex.homologyMap (qzRelativeCochainUnionDifference A B) n).hom
      (HomologicalComplex.homologyMap (qzRelativeCochainInterSum A B) n).hom := by
  let := qzRelativeCochainUnionComparison_quasiIso A B hA hB
  have hsurj : Function.Surjective
      (HomologicalComplex.homologyMap (qzRelativeCochainUnionComparison A B) n).hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  have hcomp := HomologicalComplex.homologyMap_comp
    (qzRelativeCochainUnionComparison A B) (qzTwoSetRelativeCochainDifference A B) n
  rw [qzRelativeCochainUnionComparison_difference] at hcomp
  intro α
  rw [(qzTwoSetRelativeCohomology_exact_biprod n A B) α]
  constructor
  · rintro ⟨β, hβ⟩
    obtain ⟨γ, hγ⟩ := hsurj β
    refine ⟨γ, ?_⟩
    have h := congrArg (fun g => ModuleCat.Hom.hom g γ) hcomp
    change _ = (HomologicalComplex.homologyMap (qzTwoSetRelativeCochainDifference A B) n).hom
      ((HomologicalComplex.homologyMap (qzRelativeCochainUnionComparison A B) n).hom γ) at h
    rw [hγ] at h
    exact h.trans hβ
  · rintro ⟨β, rfl⟩
    exact ⟨(HomologicalComplex.homologyMap (qzRelativeCochainUnionComparison A B) n).hom β,
      (congrArg (fun g => ModuleCat.Hom.hom g β) hcomp).symm⟩

@[reassoc] theorem qzRelativeMayerVietorisConnecting_natural (n : ℕ)
    (f : TopCat.of X ⟶ TopCat.of Y) {A B : Set X} {C D : Set Y}
    (hA : IsOpen A) (hB : IsOpen B) (hC : IsOpen C) (hD : IsOpen D)
    (hfA : MapsTo f A C) (hfB : MapsTo f B D) :
    qzRelativeMayerVietorisConnecting n C D hC hD ≫
        qzRelativeCohomologyMap f
          (show MapsTo f (A ∪ B) (C ∪ D) from fun _ hx => hx.elim
            (fun h => Or.inl (hfA h)) (fun h => Or.inr (hfB h))) (n + 1) =
      qzRelativeCohomologyMap f
        (show MapsTo f (A ∩ B) (C ∩ D) from fun _ hx => ⟨hfA hx.1, hfB hx.2⟩) n ≫
        qzRelativeMayerVietorisConnecting n A B hA hB := by
  let := qzRelativeCochainUnionComparison_quasiIso A B hA hB
  apply (cancel_mono (HomologicalComplex.homologyMap
    (qzRelativeCochainUnionComparison A B) (n + 1))).mp
  have hq := congrArg (fun g => HomologicalComplex.homologyMap g (n + 1))
    (qzRelativeCochainUnionComparison_natural f hfA hfB)
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hq
  change HomologicalComplex.homologyMap (qzRelativeCochainUnionComparison C D) (n + 1) ≫
      HomologicalComplex.homologyMap (qzTwoSetRelativeCochainMap f hfA hfB) (n + 1) =
    qzRelativeCohomologyMap f
      (show MapsTo f (A ∪ B) (C ∪ D) from fun _ hx => hx.elim
        (fun h => Or.inl (hfA h)) (fun h => Or.inr (hfB h))) (n + 1) ≫
      HomologicalComplex.homologyMap (qzRelativeCochainUnionComparison A B) (n + 1) at hq
  rw [Category.assoc, ← hq, ← Category.assoc,
    qzRelativeMayerVietorisConnecting_comparison,
    qzTwoSetRelativeCohomologyConnecting_natural,
    Category.assoc, qzRelativeMayerVietorisConnecting_comparison]

end RauzyN4.R148QZRelativeMayerVietorisUnion

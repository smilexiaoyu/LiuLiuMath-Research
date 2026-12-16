import RauzyN4.R148QZCapChains
import DifferentialGeometry.Topology.Homology.DirectedUnion

/-! Actual coefficient homology on a directed open cover.

The finite-support argument uses the original coproduct of simplex summands.
The directed union of the actual inclusion ranges is a submodule; its quotient
map vanishes on every actual simplex summand, hence vanishes by the coproduct
universal property. Compactness of each simplex image therefore puts every
actual finite chain in one stage. Cycle lifting uses the actual injective
chain inclusion, and zero detection applies the same argument to a bounding
chain. No continuity or duality statement is assumed.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set
open DifferentialGeometry.Topology

namespace RauzyN4.R148QZHomologyDirectedUnion

open R148QZCapChains

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- These are abbreviations of the original categorical coefficient homology. -/
abbrev coefficientHomology (D : ModuleCat.{0} ℤ) (n : ℕ) (X : Type)
    [TopologicalSpace X] : ModuleCat.{0} ℤ :=
  (coefficientChains D X).homology n

abbrev coefficientHomologyMap (D : ModuleCat.{0} ℤ) (n : ℕ) (f : C(X, Y)) :
    coefficientHomology D n X ⟶ coefficientHomology D n Y :=
  HomologicalComplex.homologyMap (coefficientChainMap D f) n

private theorem coefficientChainMap_comp (D : ModuleCat.{0} ℤ)
    (f : C(X, Y)) (g : C(Y, Z)) :
    coefficientChainMap D (g.comp f) = coefficientChainMap D f ≫ coefficientChainMap D g :=
  ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj D).map_comp
    (TopCat.ofHom f) (TopCat.ofHom g)

/-- The actual subspace chain map is injective in every degree, also with
nonfree and torsion coefficient modules. -/
theorem coefficientChainInclusion_injective (D : ModuleCat.{0} ℤ) (n : ℕ) (A : Set X) :
    Function.Injective ((coefficientChainMap D (singularSubspaceInclusion A)).f n) := by
  letI : Mono (TopCat.ofHom (singularSubspaceInclusion A)) :=
    (TopCat.mono_iff_injective _).mpr Subtype.val_injective
  letI : Mono (coefficientChainMap D (singularSubspaceInclusion A)) :=
    inferInstanceAs (Mono (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj D).map
      (TopCat.ofHom (singularSubspaceInclusion A))))
  exact (ModuleCat.mono_iff_injective _).mp inferInstance

/-- Universal generation by the actual coefficient-valued simplex summands. -/
theorem coefficientChains_submodule_eq_top (D : ModuleCat.{0} ℤ) (n : ℕ)
    (P : Submodule ℤ ((coefficientChains D X).X n))
    (hP : ∀ (σ : integralSingularSimplex n X) (a : D), coefficientSimplex D n σ a ∈ P) :
    P = ⊤ := by
  let Q : ModuleCat.{0} ℤ := @ModuleCat.of ℤ _
    (((coefficientChains D X).X n) ⧸ P)
    (Submodule.Quotient.addCommGroup P) (Submodule.Quotient.module P)
  let q : (coefficientChains D X).X n ⟶ Q :=
    @ModuleCat.ofHom ℤ _ ((coefficientChains D X).X n)
      (((coefficientChains D X).X n) ⧸ P)
      ((coefficientChains D X).X n).isAddCommGroup ((coefficientChains D X).X n).isModule
      (Submodule.Quotient.addCommGroup P) (Submodule.Quotient.module P) P.mkQ
  have hq : q = 0 := by
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply DFunLike.ext
    intro a
    change (Submodule.Quotient.mk (coefficientSimplex D n σ a) :
      ((coefficientChains D X).X n) ⧸ P) = 0
    exact (Submodule.Quotient.mk_eq_zero P).mpr (hP σ a)
  apply top_unique
  intro c _
  apply (Submodule.Quotient.mk_eq_zero P).mp
  exact ConcreteCategory.congr_hom hq c

/-- The range of the specified genuine coefficient chain inclusion. -/
def coefficientChainRange (D : ModuleCat.{0} ℤ) (n : ℕ) (A : Set X) :
    Submodule ℤ ((coefficientChains D X).X n) :=
  LinearMap.range ((coefficientChainMap D (singularSubspaceInclusion A)).f n).hom

theorem coefficientChainRange_mono (D : ModuleCat.{0} ℤ) (n : ℕ)
    {A B : Set X} (hAB : A ⊆ B) : coefficientChainRange D n A ≤ coefficientChainRange D n B := by
  rintro c ⟨b, rfl⟩
  refine ⟨(coefficientChainMap D (ContinuousMap.inclusion hAB)).f n b, ?_⟩
  exact (congrArg (fun φ : coefficientChains D A ⟶ coefficientChains D X => φ.f n b)
    (coefficientChainMap_comp D (ContinuousMap.inclusion hAB)
      (singularSubspaceInclusion B))).symm

/-- A directed family containing every simplex image contains every actual
finite chain. The directed union of ranges itself is a submodule, so the
coproduct universal property proves the finite-support assertion. -/
theorem exists_coefficientChain_inclusion_eq_of_simplex_cover
    (D : ModuleCat.{0} ℤ) (n : ℕ) {ι : Type} [Nonempty ι]
    (U : ι → Set X) (hdir : Directed (· ⊆ ·) U)
    (hsimplex : ∀ σ : integralSingularSimplex n X,
      ∃ i, range (integralSingularSimplexEquiv n X σ) ⊆ U i)
    (c : (coefficientChains D X).X n) :
    ∃ i, ∃ b : (coefficientChains D (U i)).X n,
      (coefficientChainMap D (singularSubspaceInclusion (U i))).f n b = c := by
  have hrdir : Directed (· ≤ ·) (fun i => coefficientChainRange D n (U i)) := by
    intro i j
    obtain ⟨k, hik, hjk⟩ := hdir i j
    exact ⟨k, coefficientChainRange_mono D n hik, coefficientChainRange_mono D n hjk⟩
  have htop : (⨆ i, coefficientChainRange D n (U i)) = ⊤ := by
    apply coefficientChains_submodule_eq_top
    intro σ a
    obtain ⟨i, hi⟩ := hsimplex σ
    apply (le_iSup (fun i => coefficientChainRange D n (U i)) i)
    refine ⟨coefficientSimplex D n (integralSingularSimplexRestriction n (U i) σ hi) a, ?_⟩
    rw [coefficientSimplex_map, integralSingularSimplexRestriction_inclusion]
  obtain ⟨i, b, hb⟩ := (Submodule.mem_iSup_of_directed
    (fun i => coefficientChainRange D n (U i)) hrdir).mp
      (show c ∈ ⨆ i, coefficientChainRange D n (U i) from htop.symm ▸ Submodule.mem_top)
  exact ⟨i, b, hb⟩

/-- Every genuine chain with arbitrary integer-module coefficients has an
actual compact carrier. This is proved from its original coproduct summands. -/
theorem exists_isCompact_coefficientChain_inclusion_eq
    (D : ModuleCat.{0} ℤ) (n : ℕ) (c : (coefficientChains D X).X n) :
    ∃ K : Set X, IsCompact K ∧ ∃ b : (coefficientChains D K).X n,
      (coefficientChainMap D (singularSubspaceInclusion K)).f n b = c := by
  let ι := {K : Set X // IsCompact K}
  letI : Nonempty ι := ⟨⟨∅, isCompact_empty⟩⟩
  obtain ⟨K, b, hb⟩ := exists_coefficientChain_inclusion_eq_of_simplex_cover D n
    (fun K : ι => K.val)
    (fun K L => ⟨⟨K.val ∪ L.val, K.property.union L.property⟩,
      subset_union_left, subset_union_right⟩)
    (fun σ => ⟨⟨range (integralSingularSimplexEquiv n X σ),
      isCompact_range (integralSingularSimplexEquiv n X σ).continuous⟩, Subset.rfl⟩) c
  exact ⟨K.val, K.property, b, hb⟩

theorem exists_coefficientChain_inclusion_eq_of_directed_open_cover
    (D : ModuleCat.{0} ℤ) (n : ℕ) {ι : Type} [Nonempty ι]
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hdir : Directed (· ⊆ ·) U) (hcover : ⋃ i, U i = univ)
    (c : (coefficientChains D X).X n) :
    ∃ i, ∃ b : (coefficientChains D (U i)).X n,
      (coefficientChainMap D (singularSubspaceInclusion (U i))).f n b = c := by
  apply exists_coefficientChain_inclusion_eq_of_simplex_cover D n U hdir
  intro σ
  exact (isCompact_range (integralSingularSimplexEquiv n X σ).continuous).elim_directed_cover
    U hU (by rw [hcover]; exact subset_univ _) hdir

/-- Lift an actual cycle, using injectivity of the actual subspace chain map. -/
theorem exists_coefficientHomologyMap_eq_of_directed_open_cover
    (D : ModuleCat.{0} ℤ) (n : ℕ) {ι : Type} [Nonempty ι]
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hdir : Directed (· ⊆ ·) U) (hcover : ⋃ i, U i = univ)
    (α : coefficientHomology D n X) :
    ∃ i, ∃ β : coefficientHomology D n (U i),
      coefficientHomologyMap D n (singularSubspaceInclusion (U i)) β = α := by
  obtain ⟨c, hc⟩ := moduleHomologyClass_surjective ((coefficientChains D X).sc n) α
  obtain ⟨i, c', hc'⟩ :=
    exists_coefficientChain_inclusion_eq_of_directed_open_cover D n U hU hdir hcover c.val
  have hdc' : (coefficientChains D (U i)).d n ((ComplexShape.down ℕ).next n) c' = 0 := by
    apply coefficientChainInclusion_injective D ((ComplexShape.down ℕ).next n) (U i)
    have h := congrArg (fun f => f c')
      ((coefficientChainMap D (singularSubspaceInclusion (U i))).comm n
        ((ComplexShape.down ℕ).next n))
    change (coefficientChains D X).d n ((ComplexShape.down ℕ).next n)
      ((coefficientChainMap D (singularSubspaceInclusion (U i))).f n c') =
      (coefficientChainMap D (singularSubspaceInclusion (U i))).f
        ((ComplexShape.down ℕ).next n)
        ((coefficientChains D (U i)).d n ((ComplexShape.down ℕ).next n) c') at h
    rw [← h, hc']
    exact c.property.trans (map_zero _).symm
  refine ⟨i, moduleHomologyClass ((coefficientChains D (U i)).sc n) ⟨c', hdc'⟩, ?_⟩
  exact (moduleHomologyClass_map
      ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ)
        n).map (coefficientChainMap D (singularSubspaceInclusion (U i))))
      ⟨c', hdc'⟩).trans
    ((congrArg (moduleHomologyClass ((coefficientChains D X).sc n))
      (Subtype.ext hc')).trans hc)

/-- A zero relation in the union is already a zero relation in a later
subspace: its actual bounding chain has compact support. -/
theorem exists_coefficientHomologyMap_inclusion_eq_zero_of_directed_open_cover
    (D : ModuleCat.{0} ℤ) (n : ℕ) {ι : Type}
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hdir : Directed (· ⊆ ·) U) (hcover : ⋃ i, U i = univ)
    (i : ι) (α : coefficientHomology D n (U i))
    (hα : coefficientHomologyMap D n (singularSubspaceInclusion (U i)) α = 0) :
    ∃ j, ∃ hij : U i ⊆ U j,
      coefficientHomologyMap D n (ContinuousMap.inclusion hij) α = 0 := by
  letI : Nonempty ι := ⟨i⟩
  let φ := (HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ)
    (ComplexShape.down ℕ) n).map
      (coefficientChainMap D (singularSubspaceInclusion (U i)))
  obtain ⟨c, hc⟩ := moduleHomologyClass_surjective ((coefficientChains D (U i)).sc n) α
  have hc0 : moduleHomologyClass ((coefficientChains D X).sc n) (moduleCycleMap φ c) = 0 := by
    rw [← moduleHomologyClass_map]
    change coefficientHomologyMap D n (singularSubspaceInclusion (U i))
      (moduleHomologyClass ((coefficientChains D (U i)).sc n) c) = 0
    rw [hc]
    exact hα
  obtain ⟨b, hb⟩ := (moduleHomologyClass_eq_zero_iff _ _).mp hc0
  let p := (ComplexShape.down ℕ).prev n
  change (coefficientChains D X).d p n b =
    (coefficientChainMap D (singularSubspaceInclusion (U i))).f n c.val at hb
  obtain ⟨k, b', hb'⟩ :=
    exists_coefficientChain_inclusion_eq_of_directed_open_cover D p U hU hdir hcover b
  obtain ⟨j, hij, hkj⟩ := hdir i k
  let bj := (coefficientChainMap D (ContinuousMap.inclusion hkj)).f p b'
  have hbj : (coefficientChainMap D (singularSubspaceInclusion (U j))).f p bj = b := by
    exact ((congrArg (fun φ : coefficientChains D (U k) ⟶ coefficientChains D X => φ.f p b')
      (coefficientChainMap_comp D (ContinuousMap.inclusion hkj)
        (singularSubspaceInclusion (U j)))).symm).trans hb'
  let f := ContinuousMap.inclusion hij
  let ψ := (HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ)
    (ComplexShape.down ℕ) n).map (coefficientChainMap D f)
  refine ⟨j, hij, ?_⟩
  rw [← hc]
  change ShortComplex.homologyMap ψ
    (moduleHomologyClass ((coefficientChains D (U i)).sc n) c) = 0
  rw [moduleHomologyClass_map, moduleHomologyClass_eq_zero_iff]
  refine ⟨bj, ?_⟩
  change (coefficientChains D (U j)).d p n bj = (coefficientChainMap D f).f n c.val
  apply coefficientChainInclusion_injective D n (U j)
  have hcomm := congrArg (fun g => g bj)
    ((coefficientChainMap D (singularSubspaceInclusion (U j))).comm p n)
  change (coefficientChains D X).d p n
      ((coefficientChainMap D (singularSubspaceInclusion (U j))).f p bj) =
    (coefficientChainMap D (singularSubspaceInclusion (U j))).f n
      ((coefficientChains D (U j)).d p n bj) at hcomm
  rw [← hcomm, hbj, hb]
  exact congrArg (fun φ : coefficientChains D (U i) ⟶ coefficientChains D X => φ.f n c.val)
    (coefficientChainMap_comp D f (singularSubspaceInclusion (U j)))

section OrderedCover

variable (X : TopCat.{0}) {ι : Type} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
variable (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hmono : Monotone U)
variable (hcover : ⋃ i, U i = univ)

include hmono

private theorem cover_directed : Directed (· ⊆ ·) U := by
  intro i j
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  exact ⟨k, hmono hik, hmono hjk⟩

include hU hcover

/-- Actual Q/Z target-side representatives, with the same ordered-cover
interface as compact-support extension by zero. -/
theorem exists_open_representative (n : ℕ) (z : R148QZReducedH0.homology X n) :
    ∃ i, ∃ a : R148QZReducedH0.homology (TopCat.of (U i)) n,
      R148QZReducedH0.homologyMap (IntegerHomology.inclusion X (U i)) n a = z :=
  exists_coefficientHomologyMap_eq_of_directed_open_cover R148QZReducedH0.coefficients n
    U hU (cover_directed X U hmono) hcover z

/-- Actual Q/Z target-side zero detection at a larger ordered-cover index. -/
theorem inclusion_eventual_zero (n : ℕ) (i : ι)
    (a : R148QZReducedH0.homology (TopCat.of (U i)) n)
    (ha : R148QZReducedH0.homologyMap (IntegerHomology.inclusion X (U i)) n a = 0) :
    ∃ j, ∃ hij : i ≤ j,
      R148QZReducedH0.homologyMap (IntegerHomology.setInclusion (hmono hij)) n a = 0 := by
  obtain ⟨j, hij, hj⟩ := exists_coefficientHomologyMap_inclusion_eq_zero_of_directed_open_cover
    R148QZReducedH0.coefficients n U hU (cover_directed X U hmono) hcover i a ha
  obtain ⟨l, hil, hjl⟩ := exists_ge_ge i j
  refine ⟨l, hil, ?_⟩
  have hcomp : IntegerHomology.setInclusion hij ≫ IntegerHomology.setInclusion (hmono hjl) =
      IntegerHomology.setInclusion (hmono hil) := by ext x; rfl
  rw [← hcomp, R148QZReducedH0.homologyMap_comp]
  change R148QZReducedH0.homologyMap (IntegerHomology.setInclusion (hmono hjl)) n
    (R148QZReducedH0.homologyMap (IntegerHomology.setInclusion hij) n a) = 0
  rw [show R148QZReducedH0.homologyMap (IntegerHomology.setInclusion hij) n a = 0 from hj,
    map_zero]

/-- If actual bonding maps eventually kill every stage, the actual Q/Z
homology of the union is zero. The eventual-zero condition remains explicit. -/
theorem isZero_of_eventual_inclusion_zero (n : ℕ)
    (hzero : ∀ i, ∃ j, ∃ hij : i ≤ j,
      R148QZReducedH0.homologyMap (IntegerHomology.setInclusion (hmono hij)) n = 0) :
    IsZero (R148QZReducedH0.homology X n) := by
  have hz : ∀ z : R148QZReducedH0.homology X n, z = 0 := by
    intro z
    obtain ⟨i, a, rfl⟩ := exists_open_representative X U hU hmono hcover n z
    obtain ⟨j, hij, hj⟩ := hzero i
    have hcomp : IntegerHomology.setInclusion (hmono hij) ≫
        IntegerHomology.inclusion X (U j) = IntegerHomology.inclusion X (U i) := by ext x; rfl
    rw [← hcomp, R148QZReducedH0.homologyMap_comp, hj, zero_comp]
    rfl
  letI : Subsingleton (R148QZReducedH0.homology X n) := ⟨fun a b => (hz a).trans (hz b).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

end OrderedCover
end RauzyN4.R148QZHomologyDirectedUnion

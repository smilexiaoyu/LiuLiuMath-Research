import RauzyN4.R148RelativeLocalSupport
import DifferentialGeometry.Topology.Homology.SmallRelativeRepresentatives
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CarrierMaps

/-! Concrete two-chains, their finite geometric supports, and their original
relative integer classes. No support is replaced by a nerve or a graph. -/
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.R148RelativeTwoChainCarriers
open R148QZRelativeCapHomology
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def carrier (n : ℕ) (c : (integralSingularChains X).X n) : Set X :=
  ⋃ σ ∈ (integralSingularChainRepr n X c).support,
    range (integralSingularSimplexEquiv n X σ)

theorem carrier_isCompact (n : ℕ) (c : (integralSingularChains X).X n) :
    IsCompact (carrier n c) :=
  (integralSingularChainRepr n X c).support.isCompact_biUnion
    (fun σ _ => isCompact_range (integralSingularSimplexEquiv n X σ).continuous)

theorem carrier_subset (n : ℕ) (A : Set X) (c : (integralSingularChains X).X n)
    (hc : c ∈ integralSingularChainsIn n A) : carrier n c ⊆ A := by
  intro x hx
  rcases mem_iUnion₂.mp hx with ⟨σ, hs, hx⟩
  exact (integralSingularChainsIn_mem_iff n A c).mp hc σ
    (Finsupp.mem_support_iff.mp hs) hx

theorem mem_chainsIn_carrier (n : ℕ) (c : (integralSingularChains X).X n) :
    c ∈ integralSingularChainsIn n (carrier n c) := by
  apply (integralSingularChainsIn_mem_iff n _ c).mpr
  intro σ hσ x hx
  exact mem_iUnion₂.mpr ⟨σ, Finsupp.mem_support_iff.mpr hσ, hx⟩

abbrev boundary (c : (integralSingularChains X).X 2) :
    (integralSingularChains X).X 1 := (integralSingularChains X).d 2 1 c

/-- A quotient cycle with the given absolute chain as its literal lift. -/
def quotientCycle (A : Set X) (c : (integralSingularChains X).X 2)
    (hc : boundary c ∈ integralSingularChainsIn 1 A) :
    LinearMap.ker ((integralRelativeChains A).sc 2).g.hom := by
  let π : integralSingularChains X ⟶ integralRelativeChains A :=
    (integralRelativeChainSequence A).g
  refine ⟨π.f 2 c, ?_⟩
  have hz : π.f 1 (boundary c) = 0 := by
    apply (chainCokernelπ_eq_zero_iff _ 1 _).mpr
    have hh := hc
    rw [integralSingularChainsIn_eq_range] at hh
    exact hh
  change (integralRelativeChains A).d 2 ((ComplexShape.down ℕ).next 2) (π.f 2 c) = 0
  rw [ChainComplex.next_nat_succ]
  exact (ConcreteCategory.congr_hom (π.comm 2 1) c).trans hz

/-- Public endpoint uses the project's unchanged literal integer pair. -/
def twoClass (A : Set X) (c : (integralSingularChains X).X 2)
    (hc : boundary c ∈ integralSingularChainsIn 1 A) :
    IntegerHomology.relativeHomology (TopCat.of X) A 2 :=
  (vendorIntegerRelativeHomologyIso A 2).hom
    (moduleHomologyClass ((integralRelativeChains A).sc 2) (quotientCycle A c hc))

theorem twoClass_zero_of_carried (A : Set X) (c : (integralSingularChains X).X 2)
    (hc : boundary c ∈ integralSingularChainsIn 1 A)
    (hcA : c ∈ integralSingularChainsIn 2 A) : twoClass A c hc = 0 := by
  have hπ : (integralRelativeChainSequence A).g.f 2 c = 0 := by
    apply (chainCokernelπ_eq_zero_iff _ 2 _).mpr
    have hh := hcA
    rw [integralSingularChainsIn_eq_range] at hh
    exact hh
  have hz : quotientCycle A c hc = 0 := Subtype.ext hπ
  rw [twoClass, hz, map_zero, map_zero]

/-- Retain both the actual induced chain map and the actual relative map. -/
theorem twoClass_natural (f : C(X,Y)) {A : Set X} {D : Set Y}
    (hf : MapsTo f A D) (c : (integralSingularChains X).X 2)
    (hc : boundary c ∈ integralSingularChainsIn 1 A)
    (hfc : boundary ((integralSingularChainMap f).f 2 c) ∈
      integralSingularChainsIn 1 D) :
    IntegerHomology.relativeHomologyMap (TopCat.ofHom f) hf 2 (twoClass A c hc) =
      twoClass D ((integralSingularChainMap f).f 2 c) hfc := by
  let φ := (HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ)
    (ComplexShape.down ℕ) 2).map (integralRelativeChainMap f hf)
  have hcycle : moduleCycleMap φ (quotientCycle A c hc) =
      quotientCycle D ((integralSingularChainMap f).f 2 c) hfc := by
    apply Subtype.ext
    exact congrArg (fun g => g.f 2 c) (integralRelativeChainMap_π f hf)
  have hmap := moduleHomologyClass_map φ (quotientCycle A c hc)
  rw [hcycle] at hmap
  have hnat := ConcreteCategory.congr_hom
    (vendorIntegerRelativeHomologyIso_natural 2 f hf)
    (moduleHomologyClass ((integralRelativeChains A).sc 2) (quotientCycle A c hc))
  change (vendorIntegerRelativeHomologyIso D 2).hom
    (integralRelativeHomologyMap 2 f hf _) = _ at hnat
  exact hnat.symm.trans (congrArg (fun a =>
    (vendorIntegerRelativeHomologyIso D 2).hom a) hmap)

theorem twoClass_subset {A D : Set X} (hAD : A ⊆ D)
    (c : (integralSingularChains X).X 2)
    (hc : boundary c ∈ integralSingularChainsIn 1 A)
    (hd : boundary c ∈ integralSingularChainsIn 1 D) :
    IntegerHomology.relativeHomologyMap (𝟙 (TopCat.of X)) hAD 2 (twoClass A c hc) =
      twoClass D c hd := by
  simpa only [integralSingularChainMap_id, HomologicalComplex.id_f, ModuleCat.id_apply, TopCat.ofHom_id]
    using twoClass_natural (ContinuousMap.id X) hAD c hc
      (show boundary ((integralSingularChainMap (ContinuousMap.id X)).f 2 c) ∈
        integralSingularChainsIn 1 D by simpa only
          [integralSingularChainMap_id, HomologicalComplex.id_f, ModuleCat.id_apply, TopCat.ofHom_id] using hd)

/-- Existing small-chain representative theorem supplies an actual absolute
lift; this specialization introduces no unknown representation hypothesis. -/
theorem exists_twoChain_representative (A : Set X)
    (a : IntegerHomology.relativeHomology (TopCat.of X) A 2) :
    ∃ (c : (integralSingularChains X).X 2)
      (hc : boundary c ∈ integralSingularChainsIn 1 A), twoClass A c hc = a := by
  let av := (vendorIntegerRelativeHomologyIso A 2).inv a
  obtain ⟨c, z, _, hdc, hz, hclass⟩ :=
    exists_small_relative_homology_representative 2 A (fun _ : Unit => (univ : Set X))
      (fun _ => isOpen_univ) (fun _ => ⟨(), mem_univ _⟩) av
  have hc : boundary c ∈ integralSingularChainsIn 1 A := by
    have hn : (ComplexShape.down ℕ).next 2 = 1 := (ComplexShape.down ℕ).next_eq' rfl
    rw [hn] at hdc
    exact hdc
  have hcz : quotientCycle A c hc = z := Subtype.ext hz
  refine ⟨c, hc, ?_⟩
  rw [twoClass, hcz, hclass]
  exact Iso.inv_hom_id_apply _ _

end RauzyN4.R148RelativeTwoChainCarriers

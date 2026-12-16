import RauzyN4.R148QZRelativeCohomology
import DifferentialGeometry.Topology.Homology.Relative.Excision

/-! Excision for the actual relative Q/Z cochains.

The pinned coefficient-generic integer excision theorem is instantiated
at the project's actual coefficient object Z. Its relative cokernel and
pair map agree with the project's definitions. Natural injective-coefficient
UCT then makes the actual contravariant Q/Z pair map an isomorphism.

The hypotheses are the usual two-open-set cover. No cohomology excision,
comparison theorem, Poincare duality, or geometric vanishing is assumed.
-/

noncomputable section
open Set CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite

namespace RauzyN4.R148QZExcision

open R148InjectiveHomologyDual R148QZRelativeCohomology

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

section UCTTransport

variable {K L : IntegerChains}

/-- An isomorphism of the actual integer homology map gives a Q/Z
cohomology isomorphism by the natural UCT, in the opposite direction. -/
def qzIsoOfHomologyMapIso (f : K ⟶ L) (n : ℕ)
    [IsIso (HomologicalComplex.homologyMap f n)] :
    (qzCochains L).homology n ≅ (qzCochains K).homology n :=
  qzHomologyDualIso L n ≪≫
    dualFunctor.mapIso (asIso (HomologicalComplex.homologyMap f n)).op ≪≫
    (qzHomologyDualIso K n).symm

/-- The constructed isomorphism is exactly the specified pullback map. -/
@[simp] theorem qzIsoOfHomologyMapIso_hom (f : K ⟶ L) (n : ℕ)
    [IsIso (HomologicalComplex.homologyMap f n)] :
    (qzIsoOfHomologyMapIso f n).hom =
      HomologicalComplex.homologyMap (qzCochainMap f) n := by
  apply (cancel_mono (qzHomologyDualIso K n).hom).mp
  simp only [qzIsoOfHomologyMapIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.op_hom, asIso_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  exact (qzHomologyDualIso_naturality f n).symm

theorem qzHomologyMap_isIso_of_homologyMap_isIso (f : K ⟶ L) (n : ℕ)
    [IsIso (HomologicalComplex.homologyMap f n)] :
    IsIso (HomologicalComplex.homologyMap (qzCochainMap f) n) := by
  rw [← qzIsoOfHomologyMapIso_hom f n]
  infer_instance

end UCTTransport

section ActualIntegerExcision

/-- The coefficient-generic vendor complex uses the same actual Z
coefficient, quotient, and maps as the project's IntegerHomology API. -/
theorem relativeChainMap_eq_vendor {X Y : TopCat.{0}} {A : Set X} {B : Set Y}
    (f : X ⟶ Y) (hf : Set.MapsTo f A B) :
    IntegerHomology.relativeChainsMap f hf =
      DifferentialGeometry.Homology.relativeChainMap IntegerHomology.coefficients f hf := rfl

/-- The relative subspace of B is the literal preimage of A. -/
abbrev restrictedSet (X : TopCat.{0}) (A B : Set X) : Set B :=
  {b : B | (b : X) ∈ A}

theorem excision_mapsTo (X : TopCat.{0}) (A B : Set X) :
    Set.MapsTo (IntegerHomology.inclusion X B) (restrictedSet X A B) A :=
  fun _ hx => hx

/-- Genuine integer relative-chain excision, on the unchanged inclusion.
The pinned proof uses small singular chains and barycentric subdivision. -/
theorem integerOpenExcision_quasiIso (X : TopCat.{0}) (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) :
    QuasiIso (IntegerHomology.relativeChainsMap (IntegerHomology.inclusion X B)
      (excision_mapsTo X A B)) := by
  exact DifferentialGeometry.Homology.quasiIso_relativeChainMap_of_openCover
    X B A IntegerHomology.coefficients hB hA (by simpa only [Set.union_comm] using hcover)

def integerOpenExcisionIso (X : TopCat.{0}) (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) (n : ℕ) :
    IntegerHomology.relativeHomology (TopCat.of B) (restrictedSet X A B) n ≅
      IntegerHomology.relativeHomology X A n := by
  letI := integerOpenExcision_quasiIso X A B hA hB hcover
  exact asIso (HomologicalComplex.homologyMap
    (IntegerHomology.relativeChainsMap (IntegerHomology.inclusion X B)
      (excision_mapsTo X A B)) n)

@[simp] theorem integerOpenExcisionIso_hom (X : TopCat.{0}) (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) (n : ℕ) :
    (integerOpenExcisionIso X A B hA hB hcover n).hom =
      IntegerHomology.relativeHomologyMap (IntegerHomology.inclusion X B)
        (excision_mapsTo X A B) n := rfl

/-- The relative map acts on a quotient representative by the actual
singular chain inclusion. -/
theorem excisionChainMap_on_quotient (X : TopCat.{0}) (A B : Set X) (n : ℕ)
    (c : (IntegerHomology.chains.obj (TopCat.of B)).X n) :
    (IntegerHomology.relativeChainsMap (IntegerHomology.inclusion X B)
        (excision_mapsTo X A B)).f n
      ((cokernel.π (IntegerHomology.chains.map
        (IntegerHomology.inclusion (TopCat.of B) (restrictedSet X A B)))).f n c) =
      (cokernel.π (IntegerHomology.chains.map (IntegerHomology.inclusion X A))).f n
        ((IntegerHomology.chains.map (IntegerHomology.inclusion X B)).f n c) := by
  exact congrArg
    (fun k : IntegerHomology.chains.obj (TopCat.of B) ⟶ IntegerHomology.relativeChains X A =>
      k.f n c)
    (IntegerHomology.quotient_map_comm (IntegerHomology.inclusion X B) (excision_mapsTo X A B))

end ActualIntegerExcision

section QZExcision

def qzOpenExcisionMap (X : TopCat.{0}) (A B : Set X) (n : ℕ) :
    qzRelativeCohomology X A n ⟶
      qzRelativeCohomology (TopCat.of B) (restrictedSet X A B) n :=
  qzRelativeCohomologyMap (IntegerHomology.inclusion X B) (excision_mapsTo X A B) n

/-- The actual relative cochain pullback evaluated on an original chain
representative is literal restriction along the singular inclusion. -/
theorem qzOpenExcisionCochainMap_on_quotient
    (X : TopCat.{0}) (A B : Set X) (n : ℕ)
    (χ : (qzRelativeCochains X A).X n)
    (c : (IntegerHomology.chains.obj (TopCat.of B)).X n) :
    qzRelativeCochainLinearEquiv (TopCat.of B) (restrictedSet X A B) n
      ((qzRelativeCochainMap (IntegerHomology.inclusion X B) (excision_mapsTo X A B)).f n χ)
      ((cokernel.π (IntegerHomology.chains.map
        (IntegerHomology.inclusion (TopCat.of B) (restrictedSet X A B)))).f n c) =
      qzRelativeCochainLinearEquiv X A n χ
        ((cokernel.π (IntegerHomology.chains.map (IntegerHomology.inclusion X A))).f n
          ((IntegerHomology.chains.map (IntegerHomology.inclusion X B)).f n c)) := by
  rw [qzRelativeCochainMap_apply, excisionChainMap_on_quotient]

def qzOpenExcisionIso (X : TopCat.{0}) (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) (n : ℕ) :
    qzRelativeCohomology X A n ≅
      qzRelativeCohomology (TopCat.of B) (restrictedSet X A B) n := by
  letI := integerOpenExcision_quasiIso X A B hA hB hcover
  exact qzIsoOfHomologyMapIso
    (IntegerHomology.relativeChainsMap (IntegerHomology.inclusion X B)
      (excision_mapsTo X A B)) n

/-- Excision is the actual inclusion-induced map, rather than an
isomorphism selected independently of the pair. -/
@[simp] theorem qzOpenExcisionIso_hom (X : TopCat.{0}) (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) (n : ℕ) :
    (qzOpenExcisionIso X A B hA hB hcover n).hom = qzOpenExcisionMap X A B n := by
  letI := integerOpenExcision_quasiIso X A B hA hB hcover
  exact qzIsoOfHomologyMapIso_hom
    (IntegerHomology.relativeChainsMap (IntegerHomology.inclusion X B)
      (excision_mapsTo X A B)) n

theorem qzOpenExcisionMap_isIso (X : TopCat.{0}) (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) (n : ℕ) :
    IsIso (qzOpenExcisionMap X A B n) := by
  rw [← qzOpenExcisionIso_hom X A B hA hB hcover n]
  infer_instance

/-- The UCT square remains attached to the specified excision map. -/
theorem qzOpenExcisionUCT_naturality (X : TopCat.{0}) (A B : Set X) (n : ℕ)
    (a : qzRelativeCohomology X A n) :
    qzRelativeUCT (TopCat.of B) (restrictedSet X A B) n (qzOpenExcisionMap X A B n a) =
      (qzRelativeUCT X A n a).comp
        (IntegerHomology.relativeHomologyMap (IntegerHomology.inclusion X B)
          (excision_mapsTo X A B) n).hom :=
  qzRelativeUCT_naturality (IntegerHomology.inclusion X B) (excision_mapsTo X A B) n a

end QZExcision

section PairNesting

theorem qzRelativePullback_congr {X Y : TopCat.{0}} {A : Set X} {B : Set Y}
    {f g : X ⟶ Y} (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B) (hfg : f = g) (n : ℕ) :
    qzRelativeCohomologyMap f hf n = qzRelativeCohomologyMap g hg n := by
  cases hfg
  rfl

theorem restrictedPair_mapsTo {X : TopCat.{0}} {A A' B B' : Set X}
    (hAA : A ⊆ A') (hBB : B ⊆ B') :
    Set.MapsTo (IntegerHomology.setInclusion hBB)
      (restrictedSet X A B) (restrictedSet X A' B') :=
  fun _ hx => hAA hx

/-- The two routes in the geometric pair-nesting square are literally the
same actual continuous inclusion into X. -/
theorem excision_pair_square {X : TopCat.{0}} {B B' : Set X} (hBB : B ⊆ B') :
    IntegerHomology.inclusion X B ≫ 𝟙 X =
      IntegerHomology.setInclusion hBB ≫ IntegerHomology.inclusion X B' := by
  ext x
  rfl

/-- Both the ambient pair and the excised pair may enlarge. The actual
Q/Z pullbacks commute with the specified excision maps before imposing
any open-cover hypotheses. -/
theorem qzOpenExcisionMap_naturality {X : TopCat.{0}} {A A' B B' : Set X}
    (hAA : A ⊆ A') (hBB : B ⊆ B') (n : ℕ) :
    qzRelativeCohomologyMap (𝟙 X)
        (show Set.MapsTo (𝟙 X) A A' from fun _ hx => hAA hx) n ≫
      qzOpenExcisionMap X A B n =
    qzOpenExcisionMap X A' B' n ≫
      qzRelativeCohomologyMap (IntegerHomology.setInclusion hBB)
        (restrictedPair_mapsTo hAA hBB) n := by
  unfold qzOpenExcisionMap
  rw [← qzRelativeCohomologyMap_comp
    (IntegerHomology.inclusion X B) (excision_mapsTo X A B)
    (𝟙 X) (show Set.MapsTo (𝟙 X) A A' from fun _ hx => hAA hx) n,
    ← qzRelativeCohomologyMap_comp
      (IntegerHomology.setInclusion hBB) (restrictedPair_mapsTo hAA hBB)
      (IntegerHomology.inclusion X B') (excision_mapsTo X A' B') n]
  exact qzRelativePullback_congr _ _ (excision_pair_square hBB) n

/-- The same strict pair square for the genuine excision isomorphisms. -/
theorem qzOpenExcisionIso_naturality {X : TopCat.{0}} {A A' B B' : Set X}
    (hAA : A ⊆ A') (hBB : B ⊆ B')
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ)
    (hA' : IsOpen A') (hB' : IsOpen B') (hcover' : A' ∪ B' = Set.univ) (n : ℕ) :
    qzRelativeCohomologyMap (𝟙 X)
        (show Set.MapsTo (𝟙 X) A A' from fun _ hx => hAA hx) n ≫
      (qzOpenExcisionIso X A B hA hB hcover n).hom =
    (qzOpenExcisionIso X A' B' hA' hB' hcover' n).hom ≫
      qzRelativeCohomologyMap (IntegerHomology.setInclusion hBB)
        (restrictedPair_mapsTo hAA hBB) n := by
  simpa only [qzOpenExcisionIso_hom] using qzOpenExcisionMap_naturality hAA hBB n

end PairNesting

end RauzyN4.R148QZExcision

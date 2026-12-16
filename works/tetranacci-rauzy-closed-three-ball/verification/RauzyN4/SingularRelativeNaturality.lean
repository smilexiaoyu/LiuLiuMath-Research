import RauzyN4.SingularRelativeHomology
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-! Functoriality of the ACTUAL relative integer singular-chain quotient
and naturality of its connecting morphisms. No finite nerve is used. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
namespace RauzyN4.IntegerHomology
set_option maxHeartbeats 4000000

variable {X Y Z : TopCat.{0}} {A : Set X} {B : Set Y} {D : Set Z}

def subspaceMap (f : X ⟶ Y) (hf : Set.MapsTo f A B) : TopCat.of A ⟶ TopCat.of B :=
  TopCat.ofHom ⟨fun x => ⟨f x, hf x.property⟩,
    (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem inclusion_subspace_comm (f : X ⟶ Y) (hf : Set.MapsTo f A B) :
    inclusion X A ≫ f = subspaceMap f hf ≫ inclusion Y B := rfl

/-- Map induced on the actual cokernel of all subspace singular chains. -/
def relativeChainsMap (f : X ⟶ Y) (hf : Set.MapsTo f A B) :
    relativeChains X A ⟶ relativeChains Y B :=
  cokernel.map (chains.map (inclusion X A)) (chains.map (inclusion Y B))
    (chains.map (subspaceMap f hf)) (chains.map f)
    (by rw [← chains.map_comp, ← chains.map_comp, inclusion_subspace_comm f hf])

@[reassoc (attr := simp)] theorem quotient_map_comm (f : X ⟶ Y) (hf : Set.MapsTo f A B) :
    cokernel.π (chains.map (inclusion X A)) ≫ relativeChainsMap f hf =
      chains.map f ≫ cokernel.π (chains.map (inclusion Y B)) := by
  exact cokernel.π_desc _ _ _

def pairSequenceMap (f : X ⟶ Y) (hf : Set.MapsTo f A B) :
    pairSequence X A ⟶ pairSequence Y B where
  τ₁ := chains.map (subspaceMap f hf)
  τ₂ := chains.map f
  τ₃ := relativeChainsMap f hf
  comm₁₂ := by
    change chains.map (subspaceMap f hf) ≫ chains.map (inclusion Y B) =
      chains.map (inclusion X A) ≫ chains.map f
    rw [← chains.map_comp, ← chains.map_comp, inclusion_subspace_comm f hf]
  comm₂₃ := (quotient_map_comm f hf).symm

abbrev relativeHomologyMap (f : X ⟶ Y) (hf : Set.MapsTo f A B) (n : ℕ) :
    relativeHomology X A n ⟶ relativeHomology Y B n :=
  HomologicalComplex.homologyMap (relativeChainsMap f hf) n

@[simp] theorem relativeChainsMap_id (X : TopCat.{0}) (A : Set X) :
    relativeChainsMap (𝟙 X) (show Set.MapsTo (𝟙 X) A A from fun _ hx => hx) =
      𝟙 (relativeChains X A) := by
  apply (cancel_epi (cokernel.π (chains.map (inclusion X A)))).1
  rw [quotient_map_comm, chains.map_id, Category.id_comp, Category.comp_id]

@[simp] theorem relativeChainsMap_comp (f : X ⟶ Y) (hf : Set.MapsTo f A B)
    (g : Y ⟶ Z) (hg : Set.MapsTo g B D) :
    relativeChainsMap (f ≫ g) (hg.comp hf) =
      relativeChainsMap f hf ≫ relativeChainsMap g hg := by
  apply (cancel_epi (cokernel.π (chains.map (inclusion X A)))).1
  rw [quotient_map_comm, ← Category.assoc, quotient_map_comm, Category.assoc,
    quotient_map_comm, chains.map_comp, Category.assoc]

@[simp] theorem relativeHomologyMap_id (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    relativeHomologyMap (𝟙 X) (show Set.MapsTo (𝟙 X) A A from fun _ hx => hx) n =
      𝟙 (relativeHomology X A n) := by simp [relativeHomologyMap]

@[simp] theorem relativeHomologyMap_comp (f : X ⟶ Y) (hf : Set.MapsTo f A B)
    (g : Y ⟶ Z) (hg : Set.MapsTo g B D) (n : ℕ) :
    relativeHomologyMap (f ≫ g) (hg.comp hf) n =
      relativeHomologyMap f hf n ≫ relativeHomologyMap g hg n := by
  dsimp only [relativeHomologyMap]
  rw [relativeChainsMap_comp, HomologicalComplex.homologyMap_comp]

/-- The connecting morphism is compatible with every continuous map of
actual pairs. This includes the maps needed for nested neighborhoods. -/
@[reassoc] theorem connecting_naturality (f : X ⟶ Y) (hf : Set.MapsTo f A B) (n : ℕ) :
    relativeHomologyMap f hf (n+1) ≫ connecting Y B n =
      connecting X A n ≫ HomologicalComplex.homologyMap (chains.map (subspaceMap f hf)) n :=
  (HomologicalComplex.HomologySequence.δ_naturality (pairSequenceMap f hf)
    (pairSequence_shortExact X A) (pairSequence_shortExact Y B) (n+1) n (by simp)).symm

/-- The full short exact sequence is also short exact at EVERY chain degree. -/
theorem pairSequence_degreewise_shortExact (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    ((pairSequence X A).map (HomologicalComplex.eval (ModuleCat.{0} ℤ)
      (ComplexShape.down ℕ) n)).ShortExact :=
  (HomologicalComplex.shortExact_iff_degreewise_shortExact (pairSequence X A)).mp
    (pairSequence_shortExact X A) n

end RauzyN4.IntegerHomology

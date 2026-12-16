import RauzyN4.OpenCoverFreeKernel
import RauzyN4.IndexedFreeProductFactorEmbedding

/-! An actual two-open-set cover with trivial overlap groups produces an
injective binary free-product detector whose left factor is the ORIGINAL
based fundamental group of the left open set.  The triangle is literal;
there is no hidden basepoint conjugacy and no free-product conclusion is
assumed of the ambient space. -/

noncomputable section
open Set Function CategoryTheory
open scoped ContinuousMap
open DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.OpenCoverRootFreeFactor

open FaithfulComponentRepresentation DisconnectedOpenCoverGluing
open GlobalHNNDetectionGoal IndexedFreeProductFactorEmbedding
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

universe u

section Vertex
variable (X : Type u) [TopologicalSpace X]

abbrev vertexAt (b : X) : Skeleton X :=
  (representativeRetraction (componentChoice X)).obj (FundamentalGroupoid.mk b)

def endVertexEquiv (b : X) : FundamentalGroup X b ≃* VertexGroup X (vertexAt X b) := by
  let T := representativeRetraction (componentChoice X)
  let x := FundamentalGroupoid.mk b
  let f := T.mapEnd x
  have hf : Injective f := by
    letI : T.Faithful := componentRetraction_faithful X
    exact T.map_injective
  have hs : Surjective f := by
    intro g
    let t := (componentChoice X).normalizedHom x
    refine ⟨Groupoid.inv t ≫ g.val ≫ t, ?_⟩
    apply Subtype.ext
    simp [f, T, Functor.mapEnd, representativeRetraction, t, Category.assoc]
  exact MulEquiv.ofBijective f ⟨hf, hs⟩

theorem representation_end (b : X) (g : FundamentalGroup X b) :
    (representation X).map g =
      Monoid.CoprodI.of (M := VertexGroup X) (i := vertexAt X b)
        (endVertexEquiv X b g) := by
  change Monoid.CoprodI.of (M := VertexGroup X) (i := vertexAt X b)
    (((representativeRetraction (componentChoice X)).map g) ≫ eqToHom _) =
      Monoid.CoprodI.of (M := VertexGroup X) (i := vertexAt X b)
        ((representativeRetraction (componentChoice X)).map g)
  simp only [eqToHom_refl, Category.comp_id]

end Vertex

section Detector
variable {X : Type u} [TopologicalSpace X] (U V : Set X)
    (hleft : ∀ z : ↑(U ∩ V), Injective (FundamentalGroup.map (interToLeft U V) z))
    (hright : ∀ z : ↑(U ∩ V), Injective (FundamentalGroup.map (interToRight U V) z))
    [hEdges : ∀ e : Edge U V, Subsingleton (EdgeGroup U V e)]
    (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = univ)

abbrev Factors := CoproductFreeFactorKernel.Factors (OpenCoverFreeKernel.Vertex U V) (Edge U V)
abbrev rootIndex (b : U) : Option (OpenCoverFreeKernel.VertexIndex U V) :=
  some (Sum.inl (vertexAt U b))

/-- The global detector on a literal left-side loop is exactly its actual
skeleton vertex word.  This follows from the accepted cover extension's
literal restriction equality. -/
theorem code_detector_on_left (b : U) (g : FundamentalGroup U b) :
    OpenCoverFreeKernel.code U V hleft hright
      (detectorHom U V hleft hright hU hV hc ((subsetToAmbient U) b)
        (FundamentalGroup.map (subsetToAmbient U) b g)) =
      Monoid.CoprodI.of (M := Factors U V) (i := rootIndex U V b)
        (endVertexEquiv U b g) := by
  have h := eq_of_heq (Functor.hcongr_hom
    ((actualLocalDetector U V hleft hright).extension_comp_left hU hV hc) g)
  change detectorHom U V hleft hright hU hV hc ((subsetToAmbient U) b)
      (FundamentalGroup.map (subsetToAmbient U) b g) =
    baseEmbedding U V hleft hright
      (Monoid.CoprodI.of (M := SideFactor U V) (i := false)
        ((representation U).map g)) at h
  rw [h, OpenCoverFreeKernel.code_base, representation_end]
  simp only [OpenCoverFreeKernel.baseInto, OpenCoverFreeKernel.sideInto,
    Monoid.CoprodI.lift_of]
  rfl

def leftBinaryDetector (b : U) : FundamentalGroup X ((subsetToAmbient U) b) →*
    Monoid.Coprod (FundamentalGroup U b) (OpenCoverFreeKernel.FlatSource U V) :=
  (Monoid.Coprod.map (endVertexEquiv U b).symm.toMonoidHom
    (MonoidHom.id (OpenCoverFreeKernel.FlatSource U V))).comp
    ((isolate (Factors U V) (rootIndex U V b)).comp
      ((OpenCoverFreeKernel.code U V hleft hright).comp
        (detectorHom U V hleft hright hU hV hc ((subsetToAmbient U) b))))

theorem leftBinaryDetector_injective (b : U) :
    Injective (leftBinaryDetector U V hleft hright hU hV hc b) := by
  apply (map_left_equiv_injective (endVertexEquiv U b).symm).comp
  apply (isolate_injective (Factors U V) (rootIndex U V b)).comp
  apply (OpenCoverFreeKernel.code_injective U V hleft hright).comp
  exact GlobalHNNFaithful.detectorHom_injective U V hleft hright hc hU hV
    ((subsetToAmbient U) b)

theorem leftBinaryDetector_comp_inclusion (b : U) :
    (leftBinaryDetector U V hleft hright hU hV hc b).comp
        (FundamentalGroup.map (subsetToAmbient U) b) = Monoid.Coprod.inl := by
  ext g
  change Monoid.Coprod.map (endVertexEquiv U b).symm.toMonoidHom (MonoidHom.id _)
    (isolate (Factors U V) (rootIndex U V b)
      (OpenCoverFreeKernel.code U V hleft hright
        (detectorHom U V hleft hright hU hV hc ((subsetToAmbient U) b)
          (FundamentalGroup.map (subsetToAmbient U) b g)))) = Monoid.Coprod.inl g
  rw [code_detector_on_left, isolate_selected]
  change Monoid.Coprod.inl ((endVertexEquiv U b).symm (endVertexEquiv U b g)) =
    (Monoid.Coprod.inl g : Monoid.Coprod (FundamentalGroup U b)
      (OpenCoverFreeKernel.FlatSource U V))
  exact congrArg Monoid.Coprod.inl ((endVertexEquiv U b).symm_apply_apply g)

end Detector

/-- All detector and trivial-edge hypotheses are paid from the actual open
cover and the actual based overlap groups.  No side connectedness is needed. -/
theorem exists_left_binary_detector {X : Type u} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = univ)
    (hO : ∀ z : ↑(U ∩ V), Subsingleton (FundamentalGroup ↑(U ∩ V) z)) (b : U) :
    ∃ ψ : FundamentalGroup X ((subsetToAmbient U) b) →*
        Monoid.Coprod (FundamentalGroup U b) (OpenCoverFreeKernel.FlatSource U V),
      Injective ψ ∧ ψ.comp (FundamentalGroup.map (subsetToAmbient U) b) =
        Monoid.Coprod.inl := by
  let hl : ∀ z : ↑(U ∩ V), Injective (FundamentalGroup.map (interToLeft U V) z) :=
    fun z _ _ _ => (hO z).elim _ _
  let hr : ∀ z : ↑(U ∩ V), Injective (FundamentalGroup.map (interToRight U V) z) :=
    fun z _ _ _ => (hO z).elim _ _
  letI : ∀ e : Edge U V, Subsingleton (EdgeGroup U V e) := fun e => ⟨by
    intro x y
    apply Subtype.ext
    exact (hO e.1.as).elim x.val y.val⟩
  exact ⟨leftBinaryDetector U V hl hr hU hV hc b,
    leftBinaryDetector_injective U V hl hr hU hV hc b,
    leftBinaryDetector_comp_inclusion U V hl hr hU hV hc b⟩

end RauzyN4.OpenCoverRootFreeFactor

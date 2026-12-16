import RauzyN4.TwoDiskPlanarSource
import RauzyN4.SeamPatchOpenRegion

/-!
The actual union of two embedded disks is placed in the actual closed
double of its original finite three-manifold.  In contrast to a proper
annulus constructor, this permits the first disk to lie in an interior
seam.  No artificial properness requirement is imposed on that first
source component.  Equality of physical values, image sets and original
boundary membership are preserved exactly.
-/

noncomputable section
open Set Topology Classical
open scoped Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.TwoDiskClosedDoubleMap
open AnnularNormalization AnnularDoubleModel SeamPatchOpenRegion

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem image_eq_copySet
    (N : Geometry.SimplicialComplex ℝ E)
    {f : Plane → E} {D : Plane → (double 3 N).space} {P T : Set Plane}
    (hval : EqOn (Subtype.val ∘ D) (inclusion N ∘ f) P)
    (hTP : T ⊆ P) : D '' T = copySet N (f '' T) := by
  apply Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact ⟨f x, mem_image_of_mem f hx, (hval (hTP hx)).symm⟩
  · rintro y ⟨z, ⟨x, hx, hxz⟩, hzy⟩
    refine ⟨x, hx, ?_⟩
    apply Subtype.ext
    exact (hval (hTP hx)).trans ((congrArg (inclusion N) hxz).trans hzy)

theorem exists_actual_map
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    {A B : Set E} (S : TwoDiskPlanarSource.Data A B)
    (hAN : A ⊆ N.space) (hBN : B ⊆ N.space) :
    letI := combinatorialChartedSpace (double 3 N)
      (isCombinatorialManifold_double_succ_succ N hN)
    ∃ D : FiniteSurfaceMap (double 3 N).space,
      D.domain = S.domain ∧
      EqOn (Subtype.val ∘ ⇑D) (inclusion N ∘ S.map) S.domain ∧
      (⇑D) '' S.first = copySet N A ∧ (⇑D) '' S.second = copySet N B ∧
      MapsTo (⇑D) D.domain (copyCarrier N) ∧
      (∀ x ∈ S.domain, ∀ z ∈ S.domain, D x = D z ↔ S.map x = S.map z) ∧
      (∀ x ∈ S.domain,
        D x ∈ boundaryWall N ↔ S.map x ∈ (boundaryComplex 3 N).space) ∧
      (∀ y, (D.domain ∩ (⇑D) ⁻¹' {y}).encard ≤ 2) := by
  classical
  let _ := combinatorialChartedSpace (double 3 N)
    (isCombinatorialManifold_double_succ_succ N hN)
  let L := double 3 N
  have hL : IsCombinatorialManifold 3 L := isCombinatorialManifold_double_succ_succ N hN
  have hmapN : MapsTo S.map S.domain N.space := by
    intro x hx
    rcases hx with hx | hx
    · exact hAN (S.first_product.bijOn.mapsTo hx)
    · exact hBN (S.second_product.bijOn.mapsTo hx)
  let F : Plane → E × E × ℝ := inclusion N ∘ S.map
  have hι := inclusion_isPLHomeomorphOn N
  have hF : IsPiecewiseAffineOn F S.domain :=
    (hι.isPiecewiseAffineOn.comp S.piecewiseAffine).mono_of_isPolyhedron
      S.domain_polyhedron (fun x hx => ⟨hx, hmapN hx⟩)
  have hFL : MapsTo F S.domain L.space := (inclusion_mapsTo_double N).comp hmapN
  obtain ⟨x₀, hx₀⟩ := S.first_ball.nonempty
  have hx₀D : x₀ ∈ S.domain := Or.inl hx₀
  let T := combinatorialPLPieceIn L hL ⟨F x₀, hFL hx₀D⟩
  let D : FiniteSurfaceMap L.space :=
    ⟨S.domain, ⟨S.domain_polyhedron, S.domain_regular⟩,
      T.map ∘ F, T.isPLOn_comp hF hFL⟩
  have hval : EqOn (Subtype.val ∘ ⇑D) F S.domain := by
    intro x hx
    change (if hz : F x ∈ L.space then (⟨F x, hz⟩ : L.space)
      else ⟨F x₀, hFL hx₀D⟩).val = F x
    rw [dif_pos (hFL hx)]
  have hsame : ∀ x ∈ S.domain, ∀ z ∈ S.domain, D x = D z ↔ S.map x = S.map z := by
    intro x hx z hz
    constructor
    · intro heq
      apply hι.bijOn.injOn (hmapN hx) (hmapN hz)
      exact (hval hx).symm.trans ((congrArg Subtype.val heq).trans (hval hz))
    · intro heq
      apply Subtype.ext
      exact (hval hx).trans ((congrArg (inclusion N) heq).trans (hval hz).symm)
  have hwall : ∀ x ∈ S.domain,
      D x ∈ boundaryWall N ↔ S.map x ∈ (boundaryComplex 3 N).space := by
    intro x hx
    change ((D x : L.space) : E × E × ℝ) ∈
      inclusion N '' (boundaryComplex 3 N).space ↔ _
    constructor
    · rintro ⟨y, hy, hyx⟩
      have heq : y = S.map x := hι.bijOn.injOn
        (boundaryComplex_space_subset 3 N hy) (hmapN hx) (hyx.trans (hval hx))
      exact heq ▸ hy
    · intro hxb
      exact ⟨S.map x, hxb, (hval hx).symm⟩
  refine ⟨D, rfl, hval, ?_, ?_, ?_, hsame, hwall, ?_⟩
  · rw [image_eq_copySet N hval (subset_union_left : S.first ⊆ S.domain),
      S.first_product.image_eq]
  · rw [image_eq_copySet N hval (subset_union_right : S.second ⊆ S.domain),
      S.second_product.image_eq]
  · intro x hx
    exact ⟨S.map x, hmapN hx, (hval hx).symm⟩
  · intro y
    by_cases hne : (D.domain ∩ (⇑D) ⁻¹' {y}).Nonempty
    · obtain ⟨x, hx, hxy⟩ := hne
      apply (encard_mono (show D.domain ∩ (⇑D) ⁻¹' {y} ⊆
          S.domain ∩ S.map ⁻¹' {S.map x} from ?_)).trans (S.fiber_le_two (S.map x))
      rintro z ⟨hz, hzy⟩
      exact ⟨hz, (hsame z hz x hx).mp (hzy.trans hxy.symm)⟩
    · have hemp : D.domain ∩ (⇑D) ⁻¹' {y} = ∅ := eq_empty_iff_forall_notMem.mpr
        (fun x hx => hne ⟨x, hx⟩)
      rw [hemp, encard_empty]
      exact bot_le

end RauzyN4.TwoDiskClosedDoubleMap

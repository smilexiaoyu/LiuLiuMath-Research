import RauzyN4.TuckerSurgeryCertified
import DifferentialGeometry.Topology.PiecewiseLinear.AmbientPointMove
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RadialHomotopy
import DifferentialGeometry.Topology.LocalDegree.SphereDegree
import Mathlib.Analysis.Convex.GaugeRescale

noncomputable section

open Set Metric ContinuousMap
open DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Homology DifferentialGeometry.LocalDegree

namespace RauzyN4.BingSeparatingPLRadial

abbrev E := EuclideanSpace ℝ (Fin 3)

def radial (S : Set E) (a : E) (ha : a ∉ S) : C(S, EuclideanSphere 2) :=
  (DifferentialGeometry.Topology.puncturedSpaceSphereHomotopyEquiv E).toFun.comp
    ⟨fun x => ⟨x.val - a, sub_ne_zero.mpr (fun h => ha (h ▸ x.property))⟩,
      (continuous_subtype_val.sub continuous_const).subtype_mk _⟩

@[simp]
theorem radial_apply (S : Set E) (a : E) (ha : a ∉ S) (x : S) :
    (radial S a ha x : E) = ‖x.val - a‖⁻¹ • (x.val - a) :=
  DifferentialGeometry.Topology.puncturedSpaceSphereHomotopyEquiv_apply E _

/-- The bounded complementary component selects the interior of the PL filling. -/
private theorem exists_filling {S : Set E} {a : E} (hS : IsPLSphere 2 S)
    (ha : a ∉ S) (hb : Bornology.IsBounded (connectedComponentIn Sᶜ a)) :
    ∃ D : Set E, IsPLBall 3 D ∧ frontier D = S ∧ a ∈ interior D := by
  obtain ⟨D, hD, hf, -, hcover, -, -, ho, hu⟩ := hS.exists_isPLBall_complement_components
  refine ⟨D, hD, hf, ?_⟩
  have hx : a ∈ interior D ∪ Dᶜ := by rw [← hcover]; exact ha
  rcases hx with hi | hout
  · exact hi
  · apply False.elim
    apply hu
    have hsub : Dᶜ ⊆ Sᶜ := by rw [hcover]; exact subset_union_right
    exact hb.subset (ho.isPreconnected.subset_connectedComponentIn hout hsub)

/-- One ambient homeomorphism straightens the embedded sphere and centers the puncture. -/
theorem exists_pointed_ambient {S : Set E} {a : E} (hS : IsPLSphere 2 S)
    (ha : a ∉ S) (hb : Bornology.IsBounded (connectedComponentIn Sᶜ a)) :
    ∃ H : E ≃ₜ E, H a = 0 ∧ H '' S = sphere (0 : E) 1 := by
  classical
  obtain ⟨D, hD, hDf, haD⟩ := exists_filling hS ha hb
  obtain ⟨T, h, hi, hc, -, hSf, -⟩ :=
    hS.isSimplyEmbedded.2 univ convex_univ isOpen_univ (subset_univ S)
  let C := convexHull ℝ (T : Set E)
  have hC : IsPLBall 3 C := (hasPushProperty_convexHull_simplex T hi hc).1
  have hfront : frontier (h '' D) = frontier C := by
    rw [← h.image_frontier, hDf]
    exact hSf
  have hne : (interior (h '' D)).Nonempty := by
    rw [← h.image_interior]
    exact ⟨h a, mem_image_of_mem h haD⟩
  have hDC : h '' D = C := DifferentialGeometry.Analysis.IsCompact.eq_of_frontier_eq_convex_closed
    (hD.isPolyhedron.isCompact.image h.continuous) hne (convex_convexHull ℝ _)
    hC.isPolyhedron.isCompact.isClosed hfront
  have haC : h a ∈ interior C := by
    rw [← hDC, ← h.image_interior]
    exact mem_image_of_mem _ haD
  obtain ⟨k, hk, -, hkf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_convexHull ℝ (T : Set E)) ⟨h a, haC⟩ hC.isPolyhedron.isCompact.isBounded
  have hka : k (h a) ∈ ball (0 : E) 1 := hk ▸ mem_image_of_mem k haC
  obtain ⟨m, -, hmfix, hma⟩ := exists_isPLHomeomorphOn_map_point_eqOn_compl
    isOpen_ball (convex_ball (0 : E) 1).isPreconnected hka (mem_ball_self zero_lt_one)
  have hm : m '' sphere (0 : E) 1 = sphere 0 1 := by
    apply EqOn.image_eq_self
    intro x hx
    apply hmfix
    exact fun hi => (ne_of_lt (mem_ball.mp hi)) (mem_sphere.mp hx)
  refine ⟨(h.trans k).trans m, hma, ?_⟩
  change (m ∘ k ∘ h) '' S = _
  rw [Set.image_comp, Set.image_comp, hSf, hkf, hm]

private def sectionEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (i : C(Y,X)) (hi : e.toFun.comp i = ContinuousMap.id Y) : Y ≃ₕ X := by
  have h : (e.invFun.comp (e.toFun.comp i)).Homotopic i :=
    e.left_inv.comp (.refl i)
  rw [hi] at h
  have hi' : e.invFun.Homotopic i := h
  exact { toFun := i
          invFun := e.toFun
          left_inv := hi ▸ .refl _
          right_inv := (hi'.symm.comp (.refl e.toFun)).trans e.left_inv }

private def unitInclusion : C(EuclideanSphere 2, ({0}ᶜ : Set E)) :=
  ⟨fun x => ⟨x.val, ne_of_mem_sphere x.property one_ne_zero⟩,
    continuous_subtype_val.subtype_mk _⟩

private def unitInclusionEquiv : EuclideanSphere 2 ≃ₕ ({0}ᶜ : Set E) :=
  sectionEquiv (DifferentialGeometry.Topology.puncturedSpaceSphereHomotopyEquiv E) unitInclusion (by
    apply ContinuousMap.ext
    intro v
    apply Subtype.ext
    change ((DifferentialGeometry.Topology.puncturedSpaceSphereHomotopyEquiv E) (unitInclusion v) : E) = v.val
    rw [DifferentialGeometry.Topology.puncturedSpaceSphereHomotopyEquiv_apply]
    change ‖v.val‖⁻¹ • v.val = v.val
    rw [mem_sphere_zero_iff_norm.mp v.property, inv_one, one_smul])

/-- The physical radial map is a homotopy equivalence on the given PL sphere. -/
theorem exists_radial_homotopyEquiv {S : Set E} {a : E} (hS : IsPLSphere 2 S)
    (ha : a ∉ S) (hb : Bornology.IsBounded (connectedComponentIn Sᶜ a)) :
    ∃ F : S ≃ₕ EuclideanSphere 2, F.toFun = radial S a ha := by
  obtain ⟨H, h0, hSph⟩ := exists_pointed_ambient hS ha hb
  let k : S ≃ₜ EuclideanSphere 2 := H.subtype (fun x => by
    change x ∈ S ↔ H x ∈ sphere (0 : E) 1
    rw [← hSph, H.injective.mem_set_image])
  let G : E ≃ₜ E := H.symm.trans (Homeomorph.subRight a)
  have hG : G 0 = 0 := by
    change H.symm 0 - a = 0
    exact sub_eq_zero.mpr (H.symm_apply_eq.mpr h0.symm)
  let q : ({0}ᶜ : Set E) ≃ₜ ({0}ᶜ : Set E) := G.subtype (fun x => by
    change x ≠ 0 ↔ G x ≠ 0
    constructor
    · intro hx he
      exact hx (G.injective (he.trans hG.symm))
    · intro hx he
      exact hx (he ▸ hG))
  refine ⟨((k.toHomotopyEquiv.trans unitInclusionEquiv).trans q.toHomotopyEquiv).trans
    (DifferentialGeometry.Topology.puncturedSpaceSphereHomotopyEquiv E), ?_⟩
  apply ContinuousMap.ext
  intro x
  apply congrArg (DifferentialGeometry.Topology.puncturedSpaceSphereHomotopyEquiv E).toFun
  apply Subtype.ext
  change H.symm (H x.val) - a = x.val - a
  rw [H.symm_apply_apply]

theorem radial_degree_isUnit {S : Set E} {a : E} (hS : IsPLSphere 2 S)
    (ha : a ∉ S) (hb : Bornology.IsBounded (connectedComponentIn Sᶜ a))
    (p : EuclideanSphere 2 ≃ₜ S) :
    IsUnit (euclideanSphereDegree ((radial S a ha).comp (p : C(EuclideanSphere 2,S)))) := by
  obtain ⟨F, hF⟩ := exists_radial_homotopyEquiv hS ha hb
  rw [← hF]
  exact euclideanSphereDegree_isUnit (p.toHomotopyEquiv.trans F)

theorem radial_degree_eq_one_or_neg_one {S : Set E} {a : E} (hS : IsPLSphere 2 S)
    (ha : a ∉ S) (hb : Bornology.IsBounded (connectedComponentIn Sᶜ a))
    (p : EuclideanSphere 2 ≃ₜ S) :
    euclideanSphereDegree ((radial S a ha).comp (p : C(EuclideanSphere 2,S))) = 1 ∨
      euclideanSphereDegree ((radial S a ha).comp (p : C(EuclideanSphere 2,S))) = -1 :=
  Int.isUnit_iff.mp (radial_degree_isUnit hS ha hb p)

theorem radial_generator {S : Set E} {a : E} (hS : IsPLSphere 2 S)
    (ha : a ∉ S) (hb : Bornology.IsBounded (connectedComponentIn Sᶜ a))
    (p : EuclideanSphere 2 ≃ₜ S) :
    let f := (radial S a ha).comp (p : C(EuclideanSphere 2,S))
    let g := euclideanSphereTopGenerator 2
    reducedSingularHomologyMap (ModuleCat.of ℤ ℤ) (TopCat.ofHom f) 2 g = g ∨
      reducedSingularHomologyMap (ModuleCat.of ℤ ℤ) (TopCat.ofHom f) 2 g = -g := by
  dsimp only
  rw [euclideanSphereDegree_generator]
  rcases radial_degree_eq_one_or_neg_one hS ha hb p with h | h
  · exact Or.inl (by rw [h, one_zsmul])
  · exact Or.inr (by rw [h, neg_one_zsmul])

end RauzyN4.BingSeparatingPLRadial

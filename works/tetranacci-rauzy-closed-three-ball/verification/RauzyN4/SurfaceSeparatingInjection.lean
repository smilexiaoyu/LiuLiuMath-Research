import RauzyN4.SurfaceCircleProductNeighborhood
import RauzyN4.CollaredAmalgamInjection

/-!
An interior separating actual PL circle produces its two actual
finite connected orientable surface sides.  Injectivity of the
literal circle inclusion into both sides implies injectivity into
the original surface, through the actual collar and closed cover.
No abstract amalgam or preselected side decomposition is assumed.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.SurfaceSeparatingInjection

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

structure Data (K : Geometry.SimplicialComplex ℝ E) (J : Set E) (hJK : J ⊆ K.space) where
  left : Geometry.SimplicialComplex ℝ E
  right : Geometry.SimplicialComplex ℝ E
  finite_left : left.faces.Finite
  finite_right : right.faces.Finite
  left_manifold : IsCombinatorialManifoldWithBoundary 2 left
  right_manifold : IsCombinatorialManifoldWithBoundary 2 right
  left_orientable : letI : Finite left.faces := finite_left.to_subtype
    IsOrientable 2 left
  right_orientable : letI : Finite right.faces := finite_right.to_subtype
    IsOrientable 2 right
  left_connected : IsConnected left.space
  right_connected : IsConnected right.space
  cover : left.space ∪ right.space = K.space
  meet : left.space ∩ right.space = J
  left_boundary : (boundaryComplex 2 left).space =
    J ∪ (left.space ∩ (boundaryComplex 2 K).space)
  right_boundary : (boundaryComplex 2 right).space =
    J ∪ (right.space ∩ (boundaryComplex 2 K).space)
  component_closures : ∃ a ∈ K.space \ J, ∃ b ∈ K.space \ J,
    left.space = closure (connectedComponentIn (K.space \ J) a) ∧
    right.space = closure (connectedComponentIn (K.space \ J) b)
  circle_sphere : IsPLSphere 1 J
  circle_neighborhood : SurfaceCircleProductNeighborhood.Data K J hJK

/-- Both actual sides and the actual open collar are produced from
the original separating circle. -/
theorem exists_actual_sides
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    (hconn : IsPreconnected K.space)
    {J : Set E} (hJ : IsPLSphere 1 J) (hJK : J ⊆ K.space)
    (hBd : Disjoint J (boundaryComplex 2 K).space)
    (hsep : ¬ IsPreconnected (K.space \ J)) : Nonempty (Data K J hJK) := by
  obtain ⟨A, B, hAfin, hBfin, hA, hB, hAo, hBo, hAc, hBc,
      hcover, hmeet, hAbd, hBbd, hcomponents⟩ :=
    hK.exists_manifold_pair_of_separating_circle K hor hconn hJ hJK hBd hsep
  letI : Finite A.faces := hAfin.to_subtype
  letI : Finite B.faces := hBfin.to_subtype
  obtain ⟨Q⟩ := SurfaceCircleProductNeighborhood.exists_product_neighborhood K hK hor hJ hJK hBd
  exact ⟨{
    left := A
    right := B
    finite_left := hAfin
    finite_right := hBfin
    left_manifold := hA
    right_manifold := hB
    left_orientable := hAo
    right_orientable := hBo
    left_connected := hAc
    right_connected := hBc
    cover := hcover
    meet := hmeet
    left_boundary := hAbd
    right_boundary := hBbd
    component_closures := hcomponents
    circle_sphere := hJ
    circle_neighborhood := Q }⟩

private theorem closure_preimage_sdiff_of_boundary_intersection
    {K A : Geometry.SimplicialComplex ℝ E} [Finite A.faces]
    (hA : IsCombinatorialManifoldWithBoundary 2 A)
    {T : Set E} (hT : A.space ∩ T ⊆ (boundaryComplex 2 A).space)
    (hAK : A.space ⊆ K.space) :
    closure (((↑) : K.space → E) ⁻¹' (A.space \ T)) =
      ((↑) : K.space → E) ⁻¹' A.space := by
  have hsub : A.space \ (boundaryComplex 2 A).space ⊆ A.space \ T :=
    fun _ hx => ⟨hx.1, fun h => hx.2 (hT ⟨hx.1, h⟩)⟩
  have hcl : closure (A.space \ T) = A.space :=
    Subset.antisymm (closure_minimal sdiff_subset (isPolyhedron_space A).isClosed)
      (hA.space_subset_closure_sdiff_boundaryComplex_space.trans (closure_mono hsub))
  rw [_root_.Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
    Subtype.image_preimage_coe, inter_eq_right.mpr (sdiff_subset.trans hAK), hcl]

private def preimageHomeomorph {K A : Set E} (hAK : A ⊆ K) :
    (((↑) : K → E) ⁻¹' A) ≃ₜ A where
  toFun x := ⟨x.val.val, x.property⟩
  invFun a := ⟨Set.inclusion hAK a, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_inclusion hAK).subtype_mk _

private theorem map_injective_of_postcomp
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (x : X)
    (h : Function.Injective (FundamentalGroup.map (g.comp f) x)) :
    Function.Injective (FundamentalGroup.map f x) := by
  intro p q hpq
  apply h
  have hh := congrArg (FundamentalGroup.map g (f x)) hpq
  change Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.map p f) g =
    Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.map q f) g at hh
  rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp] at hh
  exact hh

namespace Data

variable {K : Geometry.SimplicialComplex ℝ E} {J : Set E} {hJK : J ⊆ K.space}

theorem left_subset (D : Data K J hJK) : D.left.space ⊆ K.space :=
  subset_union_left.trans D.cover.subset

theorem right_subset (D : Data K J hJK) : D.right.space ⊆ K.space :=
  subset_union_right.trans D.cover.subset

theorem circle_left (D : Data K J hJK) : J ⊆ D.left.space :=
  D.meet.symm.subset.trans inter_subset_left

theorem circle_right (D : Data K J hJK) : J ⊆ D.right.space :=
  D.meet.symm.subset.trans inter_subset_right

def leftInclusion (D : Data K J hJK) : C(J, D.left.space) :=
  ContinuousMap.inclusion D.circle_left

def rightInclusion (D : Data K J hJK) : C(J, D.right.space) :=
  ContinuousMap.inclusion D.circle_right

/-- The hypotheses concern only the two literal inclusions into the
two internally selected actual sides.  The actual closed-cover and
open-collar gluing proof produces the original-surface injection. -/
theorem seam_injective (D : Data K J hJK) (j : J)
    (hL : Function.Injective (FundamentalGroup.map D.leftInclusion j))
    (hR : Function.Injective (FundamentalGroup.map D.rightInclusion j)) :
    Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hJK) j) := by
  letI : Finite D.left.faces := D.finite_left.to_subtype
  letI : Finite D.right.faces := D.finite_right.to_subtype
  letI : CompactSpace J := isCompact_iff_compactSpace.mp D.circle_sphere.isPolyhedron.isCompact
  letI : PathConnectedSpace J :=
    isPathConnected_iff_pathConnectedSpace.mp D.circle_sphere.isPathConnected_one
  let P : Set K.space := ((↑) : K.space → E) ⁻¹' D.left.space
  let Q : Set K.space := ((↑) : K.space → E) ⁻¹' D.right.space
  have hPcl : closure (P \ Q) = P := by
    change closure (((↑) : K.space → E) ⁻¹' (D.left.space \ D.right.space)) =
      ((↑) : K.space → E) ⁻¹' D.left.space
    exact closure_preimage_sdiff_of_boundary_intersection D.left_manifold
      (D.meet.subset.trans (subset_union_left.trans D.left_boundary.symm.subset)) D.left_subset
  have hQcl : closure (Q \ P) = Q := by
    change closure (((↑) : K.space → E) ⁻¹' (D.right.space \ D.left.space)) =
      ((↑) : K.space → E) ⁻¹' D.right.space
    exact closure_preimage_sdiff_of_boundary_intersection D.right_manifold
      (((inter_comm D.right.space D.left.space).trans D.meet).subset.trans
        (subset_union_left.trans D.right_boundary.symm.subset)) D.right_subset
  let eP : P ≃ₜ D.left.space := preimageHomeomorph D.left_subset
  let eQ : Q ≃ₜ D.right.space := preimageHomeomorph D.right_subset
  letI : PathConnectedSpace D.left.space := isPathConnected_iff_pathConnectedSpace.mp
    (SimplicialComplex.isPathConnected_geometricSpace D.left D.left_connected)
  letI : PathConnectedSpace D.right.space := isPathConnected_iff_pathConnectedSpace.mp
    (SimplicialComplex.isPathConnected_geometricSpace D.right D.right_connected)
  letI : PathConnectedSpace P := eP.symm.surjective.pathConnectedSpace eP.symm.continuous
  letI : PathConnectedSpace Q := eQ.symm.surjective.pathConnectedSpace eQ.symm.continuous
  have hcover : P ∪ Q = univ := by
    change ((↑) : K.space → E) ⁻¹' D.left.space ∪
      ((↑) : K.space → E) ⁻¹' D.right.space = univ
    rw [← preimage_union, D.cover, Subtype.coe_preimage_self]
  have hmeet : P ∩ Q = range (Set.inclusion hJK) := by
    change ((↑) : K.space → E) ⁻¹' D.left.space ∩
      ((↑) : K.space → E) ⁻¹' D.right.space = _
    rw [← preimage_inter, D.meet, Set.range_inclusion]
    rfl
  let sP : C(J, P) :=
    ⟨fun z => ⟨Set.inclusion hJK z, D.circle_left z.property⟩,
      (continuous_inclusion hJK).subtype_mk _⟩
  let sQ : C(J, Q) :=
    ⟨fun z => ⟨Set.inclusion hJK z, D.circle_right z.property⟩,
      (continuous_inclusion hJK).subtype_mk _⟩
  let p : C(P, D.left.space) := ⟨eP, eP.continuous⟩
  let q : C(Q, D.right.space) := ⟨eQ, eQ.continuous⟩
  have hp : p.comp sP = D.leftInclusion := rfl
  have hq : q.comp sQ = D.rightInclusion := rfl
  have hsP : Function.Injective (FundamentalGroup.map sP j) := by
    apply map_injective_of_postcomp sP p j
    rwa [hp]
  have hsQ : Function.Injective (FundamentalGroup.map sQ j) := by
    apply map_injective_of_postcomp sQ q j
    rwa [hq]
  have h := CollaredAmalgamInjection.seam_injective_of_actual_closed_sides
    D.circle_neighborhood.collar hcover hmeet hPcl hQcl
    (isPathConnected_iff_pathConnectedSpace.mpr inferInstance)
    (isPathConnected_iff_pathConnectedSpace.mpr inferInstance)
    sP sQ (fun _ => rfl) (fun _ => rfl) j hsP hsQ
  have heq : (DifferentialGeometry.Topology.VanKampen.subsetToAmbient P).comp sP =
      ContinuousMap.inclusion hJK := rfl
  rwa [heq] at h

theorem seam_injective_at_all_points (D : Data K J hJK)
    (hL : ∀ j : J, Function.Injective (FundamentalGroup.map D.leftInclusion j))
    (hR : ∀ j : J, Function.Injective (FundamentalGroup.map D.rightInclusion j)) :
    ∀ j : J, Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hJK) j) :=
  fun j => D.seam_injective j (hL j) (hR j)

end Data

end RauzyN4.SurfaceSeparatingInjection

import RauzyN4.BingSphereNeighborhoodRetraction
import RauzyN4.BingSphereSideFrontier
import RauzyN4.FiniteClosedPasting
import Mathlib.Tactic

/-!
Independent research continuation, 2026-11-17. NOT NATIVE VERIFIED.
This file is outside the currently compiling 42-module B14 native scope.

The original embedded sphere gives an actual arbitrarily small retraction
of an open neighborhood onto either closed complementary side. The proof
pastes the identity on the closed side with the actual sphere retraction
on the other side. The two maps agree on the original sphere, which is
proved to be the exact frontier of the actual complementary component.

Deleting any actual closed set is handled by taking the open inverse image
of its complement under the constructed retraction. Thus the deleted closed
side also has an actual small open-neighborhood retraction. Neither an ANR
certificate, a collar, a three-dimensional relative push, nor a pi_2-nullity
hypothesis is supplied or asserted. In particular, the deleted-side result
alone does not assert a uniform filling radius near the deleted set.
-/

noncomputable section
open Set Topology Metric
open scoped ContinuousMap

namespace RauzyN4.BingClosedSideNeighborhoodRetraction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

abbrev Space3 := EuclideanSpace ℝ (Fin 3)
abbrev SourceSphere := ↥(Metric.sphere (0 : Space3) 1)

/-- The closure of either actual complementary component has an actual
small retraction from an open ambient neighborhood. The original embedding
and an actual component point are the only geometric inputs. -/
theorem exists_small_open_neighborhood_retraction
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e)
    (a : Space3) (ha : a ∈ (range e)ᶜ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ (N : Set Space3)
      (hCN : closure (connectedComponentIn (range e)ᶜ a) ⊆ N)
      (R : C(N, closure (connectedComponentIn (range e)ᶜ a))),
      IsOpen N ∧
      (∀ x : closure (connectedComponentIn (range e)ᶜ a),
        R ⟨x, hCN x.property⟩ = x) ∧
      ∀ x : N, dist (R x : Space3) (x : Space3) < epsilon := by
  classical
  let U := connectedComponentIn (range e)ᶜ a
  have hUo : IsOpen U :=
    (isCompact_range e.continuous).isClosed.isOpen_compl.connectedComponentIn
  have hfrontier : frontier U = range e :=
    BingSphereSideFrontier.euclidean_frontier_component_eq_range e he ha
  have hSC : range e ⊆ closure U :=
    BingSphereSideFrontier.euclidean_range_subset_closure_component e he ha
  obtain ⟨V, hSV, r, hVo, hr, hsmall⟩ :=
    BingSphereNeighborhoodRetraction.exists_small_open_neighborhood_retraction
      e he hepsilon
  let N := U ∪ V
  have hNo : IsOpen N := hUo.union hVo
  have hCN : closure U ⊆ N := by
    intro x hx
    by_cases hxU : x ∈ U
    · exact Or.inl hxU
    · have hxfr : x ∈ frontier U :=
        ⟨hx, fun hi => hxU (interior_subset hi)⟩
      exact Or.inr (hSV (hfrontier.subset hxfr))
  let A : Set N := Subtype.val ⁻¹' closure U
  let B : Set N := Subtype.val ⁻¹' Uᶜ
  have hAc : IsClosed A := isClosed_closure.preimage continuous_subtype_val
  have hBc : IsClosed B := hUo.isClosed_compl.preimage continuous_subtype_val
  have hcover : A ∪ B = univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    by_cases hx : (x : Space3) ∈ U
    · exact Or.inl (subset_closure hx)
    · exact Or.inr hx
  have hBV (x : B) : (x.val : Space3) ∈ V := by
    rcases x.val.property with hxU | hxV
    · exact False.elim (x.property hxU)
    · exact hxV
  let f : C(A, closure U) :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      continuous_toFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let jV : C(B, V) :=
    { toFun := fun x => ⟨x.val.val, hBV x⟩
      continuous_toFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let g : C(B, closure U) :=
    { toFun := fun x => ⟨e (r (jV x)), hSC ⟨r (jV x), rfl⟩⟩
      continuous_toFun :=
        (e.continuous.comp (r.continuous.comp jV.continuous)).subtype_mk _ }
  have hagree : ∀ x (hxA : x ∈ A) (hxB : x ∈ B),
      f ⟨x, hxA⟩ = g ⟨x, hxB⟩ := by
    intro x hxA hxB
    have hxfr : (x : Space3) ∈ frontier U :=
      ⟨hxA, fun hi => hxB (interior_subset hi)⟩
    obtain ⟨q, hq⟩ := hfrontier.subset hxfr
    apply Subtype.ext
    change (x : Space3) = e (r ⟨(x : Space3), hBV ⟨x, hxB⟩⟩)
    have hrq : r ⟨(x : Space3), hBV ⟨x, hxB⟩⟩ = q := by
      have hv : (⟨(x : Space3), hBV ⟨x, hxB⟩⟩ : V) =
          ⟨e q, hSV ⟨q, rfl⟩⟩ := Subtype.ext hq.symm
      rw [hv, hr q]
    rw [hrq]
    exact hq.symm
  let P := ClosedPasting.union A B hAc hBc f g hagree
  let j : C(N, ↥(A ∪ B)) :=
    { toFun := fun x => ⟨x, by rw [hcover]; trivial⟩
      continuous_toFun := continuous_id.subtype_mk
        (fun x : N => by rw [hcover]; trivial) }
  let R : C(N, closure U) := P.comp j
  have hRA (x : N) (hx : x ∈ A) : R x = f ⟨x, hx⟩ := by
    change P ⟨x, Or.inl hx⟩ = f ⟨x, hx⟩
    exact ClosedPasting.union_left A B hAc hBc f g hagree ⟨x, hx⟩
  have hRB (x : N) (hx : x ∈ B) : R x = g ⟨x, hx⟩ := by
    change P ⟨x, Or.inr hx⟩ = g ⟨x, hx⟩
    exact ClosedPasting.union_right A B hAc hBc f g hagree ⟨x, hx⟩
  refine ⟨N, hCN, R, hNo, ?_, ?_⟩
  · intro x
    exact hRA ⟨x, hCN x.property⟩ x.property
  · intro x
    by_cases hx : (x : Space3) ∈ closure U
    · rw [hRA x hx]
      change dist (x : Space3) (x : Space3) < epsilon
      simpa only [dist_self] using hepsilon
    · have hxB : x ∈ B := fun hxU => hx (subset_closure hxU)
      rw [hRB x hxB]
      exact hsmall (jV ⟨x, hxB⟩)

/-- Removing an actual closed set from the closed complementary side
preserves the explicit small-neighborhood retraction. The neighborhood is
the open inverse image of the complement under the already constructed
retraction, so no extension or ANR assumption is introduced. -/
theorem exists_small_open_neighborhood_retraction_avoiding_closed_set
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e)
    (a : Space3) (ha : a ∈ (range e)ᶜ)
    (K : Set Space3) (hK : IsClosed K)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ (N : Set Space3)
      (hCN : closure (connectedComponentIn (range e)ᶜ a) \ K ⊆ N)
      (R : C(N, ↥(closure (connectedComponentIn (range e)ᶜ a) \ K))),
      IsOpen N ∧
      (∀ x : ↥(closure (connectedComponentIn (range e)ᶜ a) \ K),
        R ⟨x, hCN x.property⟩ = x) ∧
      ∀ x : N, dist (R x : Space3) (x : Space3) < epsilon := by
  classical
  let C := closure (connectedComponentIn (range e)ᶜ a)
  obtain ⟨N₀, hCN₀, R₀, hN₀o, hfix, hsmall⟩ :=
    exists_small_open_neighborhood_retraction e he a ha hepsilon
  let V : Set N₀ := {x | (R₀ x : Space3) ∉ K}
  have hVo : IsOpen V :=
    hK.isOpen_compl.preimage (continuous_subtype_val.comp R₀.continuous)
  let N : Set Space3 := Subtype.val '' V
  have hNo : IsOpen N := hN₀o.isOpenMap_subtype_val V hVo
  have hNN₀ : N ⊆ N₀ := by
    rintro x ⟨y, hy, rfl⟩
    exact y.property
  have hCN : C \ K ⊆ N := by
    intro x hx
    refine ⟨⟨x, hCN₀ hx.1⟩, ?_, rfl⟩
    change (R₀ ⟨x, hCN₀ hx.1⟩ : Space3) ∉ K
    rw [hfix ⟨x, hx.1⟩]
    exact hx.2
  let j : C(N, N₀) := ⟨Set.inclusion hNN₀, continuous_inclusion hNN₀⟩
  have havoid (x : N) : (R₀ (j x) : Space3) ∉ K := by
    obtain ⟨y, hy, heq⟩ := x.property
    have hj : j x = y := Subtype.ext heq.symm
    rw [hj]
    exact hy
  let R : C(N, ↥(C \ K)) :=
    { toFun := fun x => ⟨R₀ (j x), ⟨(R₀ (j x)).property, havoid x⟩⟩
      continuous_toFun :=
        (continuous_subtype_val.comp (R₀.continuous.comp j.continuous)).subtype_mk _ }
  refine ⟨N, hCN, R, hNo, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    change (R₀ (j ⟨x, hCN x.property⟩) : Space3) = (x : Space3)
    exact congrArg Subtype.val (hfix ⟨x, x.property.1⟩)
  · intro x
    exact hsmall (j x)

end RauzyN4.BingClosedSideNeighborhoodRetraction

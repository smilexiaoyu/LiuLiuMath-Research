import RauzyN4.OrderedChainInclusion

/-!
Actual two-dimensional chain propagation.  If the boundary of a top
chain is supported on a proper subcomplex of the actual manifold
boundary, the chain is zero.  One missing boundary edge starts the
propagation along the actual connected dual graph.  No orientability,
classification, or precomputed homology map is used in this argument.
-/

noncomputable section
open Set Topology Classical CategoryTheory CategoryTheory.Limits AlgebraicTopology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.SimplicialComplex

namespace RauzyN4.SurfaceBoundaryChainSupport

open OrderedChainInclusion

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E k : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [LinearOrder E] [Field k]

private theorem boundaryComplex_eq_canonical
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : DecidableEq F) (n : ℕ) (K : Geometry.SimplicialComplex ℝ F) :
    @boundaryComplex F _ _ d n K = @boundaryComplex F _ _ (Classical.decEq F) n K :=
  congrArg (fun d' : DecidableEq F => @boundaryComplex F _ _ d' n K)
    (Subsingleton.elim d (Classical.decEq F))

abbrev TopFace (K : Geometry.SimplicialComplex ℝ E) :=
  Face K.toPreAbstractSimplicialComplex 2

abbrev Edge (K : Geometry.SimplicialComplex ℝ E) :=
  Face K.toPreAbstractSimplicialComplex 1

def coefficient (K : Geometry.SimplicialComplex ℝ E)
    (c : TopFace K → k) (s : Finset E) : k :=
  if hs : s ∈ K.faces ∧ s.card = 3 then c ⟨s, hs⟩ else 0

theorem coefficient_face (K : Geometry.SimplicialComplex ℝ E)
    (c : TopFace K → k) (s : TopFace K) : coefficient K c s.1 = c s := by
  unfold coefficient
  split_ifs with hs
  · rfl
  · exact (hs s.property).elim

theorem boundary_apply (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (c : TopFace K → k) (e : Edge K) :
    orderedNormalizedBoundary (k := k) K.toPreAbstractSimplicialComplex 1 c e =
      ∑ s ∈ faceCofaces K e.1 3,
        coefficient K c s * (simplexBoundaryCoefficient (inferInstance : LinearOrder E) s e.1 : k) := by
  have hc : (fun s : TopFace K => coefficient K c s.1) = c := by
    funext s
    exact coefficient_face K c s
  calc
    orderedNormalizedBoundary (k := k) K.toPreAbstractSimplicialComplex 1 c e =
        orderedNormalizedBoundary (k := k) K.toPreAbstractSimplicialComplex 1
          (fun s : TopFace K => coefficient K c s.1) e := congrArg
            (fun a => orderedNormalizedBoundary (k := k) K.toPreAbstractSimplicialComplex 1 a e)
            hc.symm
    _ = _ := orderedNormalizedBoundary_apply_eq_sum_faceCofaces
      (inferInstance : LinearOrder E) K 1 (coefficient K c) e

theorem boundary_apply_singleton (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (c : TopFace K → k) (e : Edge K) (s : TopFace K)
    (hco : faceCofaces K e.1 3 = {s.1}) :
    orderedNormalizedBoundary (k := k) K.toPreAbstractSimplicialComplex 1 c e =
      c s * (simplexBoundaryCoefficient (inferInstance : LinearOrder E) s.1 e.1 : k) := by
  rw [boundary_apply, hco, Finset.sum_singleton, coefficient_face]

theorem boundary_apply_pair (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (c : TopFace K → k) (e : Edge K) (s t : TopFace K)
    (hst : s.1 ≠ t.1) (hco : faceCofaces K e.1 3 = {s.1, t.1}) :
    orderedNormalizedBoundary (k := k) K.toPreAbstractSimplicialComplex 1 c e =
      c s * (simplexBoundaryCoefficient (inferInstance : LinearOrder E) s.1 e.1 : k) +
      c t * (simplexBoundaryCoefficient (inferInstance : LinearOrder E) t.1 e.1 : k) := by
  rw [boundary_apply, hco]
  simp only [Finset.sum_pair hst, coefficient_face]

theorem coefficient_zero_of_adj
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (c : TopFace K → k)
    (hz : ∀ e : Edge K, e.1 ∉ (boundaryComplex 2 K).faces →
      orderedNormalizedBoundary (k := k) K.toPreAbstractSimplicialComplex 1 c e = 0)
    {s t : TopFace K} (hadj : (dualGraph 2 K).Adj s t)
    (hszero : c s = 0) : c t = 0 := by
  obtain ⟨hne, f, hf, hfcard, hfs, hft⟩ := hadj
  have hst : s.1 ≠ t.1 := fun h => hne (Subtype.ext h)
  have hsub : ({s.1, t.1} : Finset (Finset E)) ⊆ faceCofaces K f 3 := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨(mem_faceCofaces K).mpr ⟨s.2.1, s.2.2, hfs⟩,
      (mem_faceCofaces K).mpr ⟨t.2.1, t.2.2, hft⟩⟩
  have hcases : (faceCofaces K f 3).card = 1 ∨ (faceCofaces K f 3).card = 2 := by
    simpa using hK.card_faceCofaces_eq_one_or_two K hf hfcard
  have htwo : (faceCofaces K f 3).card = 2 := hcases.resolve_left (by
    intro hone
    have hge := Finset.card_le_card hsub
    rw [Finset.card_pair hst, hone] at hge
    omega)
  have hpair : faceCofaces K f 3 = {s.1, t.1} := by
    apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [htwo, Finset.card_pair hst]
  have hnot : f ∉ (boundaryComplex 2 K).faces := by
    intro hfb
    have hiff : f ∈ (boundaryComplex 2 K).faces ↔ (faceCofaces K f 3).card = 1 := by
      simpa only [boundaryComplex_eq_canonical] using
        hK.mem_boundaryComplex_iff_card_cofaces_eq_one K hf hfcard
    have hone := hiff.mp hfb
    omega
  have hzero := hz ⟨f, hf, hfcard⟩ hnot
  rw [boundary_apply_pair K c ⟨f, hf, hfcard⟩ s t hst hpair,
    hszero, zero_mul, zero_add] at hzero
  apply (mul_eq_zero.mp hzero).resolve_right
  rcases simplexBoundaryCoefficient_eq_one_or_neg_one
      (inferInstance : LinearOrder E) hft (by omega) with h | h <;>
    simp [h]

theorem coefficient_zero_of_reachable
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (c : TopFace K → k)
    (hz : ∀ e : Edge K, e.1 ∉ (boundaryComplex 2 K).faces →
      orderedNormalizedBoundary (k := k) K.toPreAbstractSimplicialComplex 1 c e = 0)
    {s t : TopFace K} (hreach : (dualGraph 2 K).Reachable s t)
    (hszero : c s = 0) : c t = 0 := by
  obtain ⟨w⟩ := hreach
  revert hszero
  induction w with
  | nil => exact id
  | cons h w ih =>
      intro hs
      exact ih (coefficient_zero_of_adj K hK c hz h hs)

/-- Missing a single actual boundary edge forces a relative top cycle
to vanish, by propagation through the actual finite dual graph. -/
theorem topChain_eq_zero_of_missing_boundary_edge
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (hconn : _root_.IsPreconnected K.space) (c : TopFace K → k)
    (hz : ∀ e : Edge K, e.1 ∉ (boundaryComplex 2 K).faces →
      orderedNormalizedBoundary (k := k) K.toPreAbstractSimplicialComplex 1 c e = 0)
    (e : Edge K) (heb : e.1 ∈ (boundaryComplex 2 K).faces)
    (hez : orderedNormalizedBoundary (k := k) K.toPreAbstractSimplicialComplex 1 c e = 0) :
    c = 0 := by
  have hiff : e.1 ∈ (boundaryComplex 2 K).faces ↔ (faceCofaces K e.1 3).card = 1 := by
    simpa only [boundaryComplex_eq_canonical] using
      hK.mem_boundaryComplex_iff_card_cofaces_eq_one K e.2.1 e.2.2
  have hone := hiff.mp heb
  obtain ⟨s, hco⟩ := Finset.card_eq_one.mp hone
  have hsmem : s ∈ faceCofaces K e.1 3 := by
    rw [hco]
    exact Finset.mem_singleton_self s
  obtain ⟨hsK, hscard, hes⟩ := (mem_faceCofaces K).mp hsmem
  let s₀ : TopFace K := ⟨s, hsK, hscard⟩
  have hs₀ : c s₀ = 0 := by
    rw [boundary_apply_singleton K c e s₀ hco] at hez
    apply (mul_eq_zero.mp hez).resolve_right
    change (simplexBoundaryCoefficient (inferInstance : LinearOrder E) s e.1 : k) ≠ 0
    rcases simplexBoundaryCoefficient_eq_one_or_neg_one
        (inferInstance : LinearOrder E) hes (by omega) with h | h <;>
      simp [h]
  funext t
  exact coefficient_zero_of_reachable K hK c hz
    (hK.dualGraph_preconnected hconn s₀ t) hs₀

theorem topChain_eq_zero_of_boundary_supported_on_proper_subcomplex
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (hconn : _root_.IsPreconnected K.space)
    (L : Geometry.SimplicialComplex ℝ E)
    (hLB : L.faces ⊆ (boundaryComplex 2 K).faces)
    (e : Edge K) (heb : e.1 ∈ (boundaryComplex 2 K).faces) (heL : e.1 ∉ L.faces)
    (c : TopFace K → k)
    (hsupport : ∀ f : Edge K, f.1 ∉ L.faces →
      orderedNormalizedBoundary (k := k) K.toPreAbstractSimplicialComplex 1 c f = 0) :
    c = 0 := by
  exact topChain_eq_zero_of_missing_boundary_edge K hK hconn c
    (fun f hf => hsupport f (fun hfL => hf (hLB hfL))) e heb (hsupport e heL)

end RauzyN4.SurfaceBoundaryChainSupport

import RauzyN4.BingParametrizedPLAdvance
import Mathlib.Topology.TietzeExtension

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingCompactPLAdvance
open BingOriginalSphereRetraction R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false

/-- A compact set need not be polyhedral to admit a supported ambient PL step
towards each of its given target values. Only the gap on the original compact set
is prescribed. -/
theorem advance_towards {P O : Set E} (hP : IsCompact P) (hO : IsOpen O) (hPO : P ⊆ O)
    (f : C(P,E)) {γ : ℝ} (hγ : 0 < γ) (hgap : ∀ x : P, γ ≤ dist x.val (f x))
    (G : E ≃ₜ E) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ (H : E ≃ₜ E) (b : ℝ), 0 < b ∧ IsPLHomeomorphOn H univ univ ∧ EqOn H id Oᶜ ∧
      (∀ x : E, dist (H x) x < α) ∧
      (∀ y : E, dist ((G.trans H).symm y) (G.symm y) < β) ∧
      ∀ x : P, dist (H x.val) (f x) + b ≤ dist x.val (f x) := by
  let : TietzeExtension.{0} E := TietzeExtension.of_homeo (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ))
  obtain ⟨F,hF⟩ := ContinuousMap.exists_restrict_eq hP.isClosed f
  have hmatch (x : P) : F x.val = f x := DFunLike.congr_fun hF x
  let V := {x : E | γ/2 < dist x (F x)}
  have hV : IsOpen V := isOpen_lt continuous_const (continuous_id.dist F.continuous)
  have hPV : P ⊆ V := fun x hx => by
    change γ/2 < dist x (F x)
    rw [show F x = f ⟨x,hx⟩ from hmatch ⟨x,hx⟩]
    exact (half_lt_self hγ).trans_le (hgap ⟨x,hx⟩)
  obtain ⟨Q,hQ,hPQ,hQU⟩ := exists_isPolyhedron_neighborhood hP (hO.inter hV) (subset_inter hPO hPV)
  obtain ⟨H,b,hb,hpl,hfix,hfor,hin,hgain⟩ := BingParametrizedPLAdvance.advance_towards
    hQ hO (hQU.trans inter_subset_left) F F.continuous.continuousOn (half_pos hγ)
    (fun x hx => LT.lt.le ((hQU hx).2)) G hα hβ
  exact ⟨H,b,hb,hpl,hfix,hfor,hin,fun x => hmatch x ▸ hgain x.val (interior_subset (hPQ x.property))⟩

/-- A source-coordinate PL correction strictly improves all inverse labels on
the original boundary. Its support may be localized to a given open neighborhood
of that inverse image, and it fixes the entire closed unit ball pointwise. -/
theorem inverse_compact_step (G : E ≃ₜ E) (hG : G '' sphere (0:E) 1 ⊆ euclideanInside)
    {O : Set E} (hO : IsOpen O) (hAO : G.symm '' range e ⊆ O)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ (J : E ≃ₜ E) (b : ℝ), 0 < b ∧ IsPLHomeomorphOn J univ univ ∧
      EqOn J id (O \ closedBall (0:E) 1)ᶜ ∧
      EqOn (J.symm.trans G) G (closedBall (0:E) 1) ∧
      (∀ x : E, dist ((J.symm.trans G) x) (G x) < α) ∧
      (∀ y : E, dist ((J.symm.trans G).symm y) (G.symm y) < β) ∧
      ∀ p : S2, dist ((J.symm.trans G).symm (e p)) p.val + b ≤ dist (G.symm (e p)) p.val := by
  classical
  let A := G.symm '' range e
  let B := closedBall (0:E) 1
  have hBU : G '' B ⊆ euclideanInside := by
    apply subset_closure.trans (BingOriginalInsideEuclidean.bounded_closure_subset_of_frontier_subset
      (euclideanTile_isCompact.isBounded.subset (euclideanInside_eq_interior ▸ interior_subset))
      (closureOutside ▸ euclideanOutside_isConnected.closure)
      (((isCompact_closedBall (0:E) 1).image G.continuous).isBounded) ?_)
    rw [← G.image_frontier, show frontier B = sphere (0:E) 1 from frontier_closedBall _ one_ne_zero]
    exact hG
  have hsep : A ⊆ Bᶜ := by
    rintro _ ⟨_,⟨p,rfl⟩,rfl⟩ hx
    have heU := hBU (mem_image_of_mem G hx)
    rw [G.apply_symm_apply] at heU
    exact actualComplementPair.left_subset_compl heU (boundaryEmbedding_range.subset ⟨p,rfl⟩)
  have hA : IsCompact A := (isCompact_range e.continuous).image G.symm.continuous
  let g : S2 ≃ₜ A := boundaryEmbedding_isClosedEmbedding.isEmbedding.toHomeomorph.trans
    (G.symm.image (range e))
  let f : C(A,E) := ⟨fun x => (g.symm x : E),continuous_subtype_val.comp g.symm.continuous⟩
  have hfB (x : A) : f x ∈ B := sphere_subset_closedBall (g.symm x).property
  let V := O \ B
  have hV : IsOpen V := hO.sdiff isClosed_closedBall
  have hAV : A ⊆ V := subset_inter hAO hsep
  obtain ⟨γ,hγ,hbuf⟩ := hA.exists_cthickening_subset_open isClosed_closedBall.isOpen_compl hsep
  have gap (x : A) : γ ≤ dist x.val (f x) := by
    by_contra! hlt
    exact (hbuf (mem_cthickening_of_dist_le (f x) x.val γ A x.property ((dist_comm _ _).trans_le hlt.le))) (hfB x)
  obtain ⟨J,b,hb,hpl,hfix,hj,hi,hgain⟩ := advance_towards hA hV hAV f hγ gap G.symm hβ hα
  refine ⟨J,b,hb,hpl,hfix,?_,hi,fun y => hj (G.symm y),?_⟩
  · intro x hx
    have he : J x = x := hfix (fun hy => hy.2 hx)
    change G (J.symm x) = G x
    rw [J.symm_apply_eq.mpr he.symm]
  · intro p
    have he : f (g p) = p.val := congrArg Subtype.val (g.symm_apply_apply p)
    have hg : (g p : E) = G.symm (e p) := by simp [g]; rfl
    change dist (J (G.symm (e p))) p.val + b ≤ dist (G.symm (e p)) p.val
    simpa only [he,hg] using hgain (g p)

end RauzyN4.BingCompactPLAdvance

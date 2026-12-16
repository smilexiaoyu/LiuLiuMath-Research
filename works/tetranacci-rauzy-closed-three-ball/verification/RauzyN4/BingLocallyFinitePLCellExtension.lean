import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryExtension
import DifferentialGeometry.Topology.PiecewiseLinear.BallReplacement
import DifferentialGeometry.Topology.PiecewiseLinear.LocallyFinitePLHomeomorphGluing

/-! Construct the inherited map on every positive-dimensional cell by
intrinsic PL boundary extension, then paste the entire locally finite
layer. In this fixed library, piecewise affine means locally finite at
each point; no finite triangulation of the whole ambient space is assumed. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingLocallyFinitePLCellExtension

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {ι : Type*}

/-- The initial zero skeleton uses the actual individual simplex charts.
This statement also works for any disjoint locally finite family of cells. -/
theorem extend_disjoint_cells {n : ℕ} {P : ι → Set E} {Q : ι → Set F}
    (p : ι → (Fin (n+1) → ℝ) → E) (q : ι → (Fin (n+1) → ℝ) → F)
    (hp : ∀ i, IsPLHomeomorphOn (p i) (stdSimplex ℝ (Fin (n+1))) (P i))
    (hq : ∀ i, IsPLHomeomorphOn (q i) (stdSimplex ℝ (Fin (n+1))) (Q i))
    (hP : LocallyFinite P) (hQ : LocallyFinite Q)
    (hdisP : Pairwise fun i j => Disjoint (P i) (P j))
    (hdisQ : Pairwise fun i j => Disjoint (Q i) (Q j)) :
    ∃ G : E → F, IsPLHomeomorphOn G (⋃ i, P i) (⋃ i, Q i) ∧
      ∀ i, G '' P i = Q i := by
  classical
  let f (i : ι) : E → F := q i ∘ Function.invFunOn (p i) (stdSimplex ℝ (Fin (n+1)))
  have hf (i : ι) : IsPLHomeomorphOn (f i) (P i) (Q i) := (hp i).symm.trans (hq i)
  let F₀ : E → F := fun _ => 0
  have hF₀ : IsPLHomeomorphOn F₀ ∅ ∅ := by
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;> intro x hx <;> exact hx.elim
  have compat (i j : ι) : EqOn (f i) (f j) (P i ∩ P j) := by
    intro x hx
    by_cases he : i=j
    · subst j; rfl
    · exact ((Set.disjoint_left.mp (hdisP he)) hx.1 hx.2).elim
  have meet (i j : ι) : f i '' (P i ∩ P j) = Q i ∩ Q j := by
    by_cases he : i=j
    · subst j; simpa only [inter_self] using (hf i).image_eq
    · rw [Set.disjoint_iff_inter_eq_empty.mp (hdisP he),
        Set.disjoint_iff_inter_eq_empty.mp (hdisQ he),image_empty]
  obtain ⟨G,hG,_,hcell⟩ := exists_isPLHomeomorphOn_union_of_locallyFinite_pieces
    (A := (∅ : Set E)) (B := (∅ : Set F))
    (K := ∅ ∪ ⋃ i, P i) (Y := ∅ ∪ ⋃ i, Q i)
    isClosed_empty isClosed_empty
    (fun i => (show IsPLBall n (P i) from ⟨p i,hp i⟩).isPolyhedron.isClosed)
    (fun i => (show IsPLBall n (Q i) from ⟨q i,hq i⟩).isPolyhedron.isClosed)
    hF₀ hf (fun _ _ hx => hx.1.elim)
    (fun _ => by simp) compat meet rfl rfl
    (fun x _ => hP x) (fun y _ => hQ y)
  exact ⟨G,by simpa only [empty_union] using hG,fun i => (hcell i).2⟩

/-- Every cell map is produced here from the inherited PL map on its full
intrinsic rim. In particular, agreement of whole face/edge parameters is
an output of the construction, not a map supplied in the input. -/
theorem extend_positive_layer {n : ℕ} {A : Set E} {B : Set F}
    {P : ι → Set E} {Q : ι → Set F} {F₀ : E → F}
    (hA : IsClosed A) (hB : IsClosed B)
    (p : ι → (Fin (n+2) → ℝ) → E) (q : ι → (Fin (n+2) → ℝ) → F)
    (hp : ∀ i, IsPLHomeomorphOn (p i) (stdSimplex ℝ (Fin (n+2))) (P i))
    (hq : ∀ i, IsPLHomeomorphOn (q i) (stdSimplex ℝ (Fin (n+2))) (Q i))
    (prim : ∀ i, p i '' stdSimplexBoundary (n+1) = A ∩ P i)
    (qrim : ∀ i, q i '' stdSimplexBoundary (n+1) = B ∩ Q i)
    (hP : LocallyFinite P) (hQ : LocallyFinite Q)
    (hPmeet : ∀ i j, i ≠ j → P i ∩ P j ⊆ A)
    (hQmeet : ∀ i j, i ≠ j → Q i ∩ Q j ⊆ B)
    (hF₀ : IsPLHomeomorphOn F₀ A B)
    (trace : ∀ i, F₀ '' (A ∩ P i) = B ∩ Q i) :
    ∃ G : E → F, IsPLHomeomorphOn G (A ∪ ⋃ i, P i) (B ∪ ⋃ i, Q i) ∧
      EqOn G F₀ A ∧ ∀ i, G '' P i = Q i := by
  classical
  have each (i : ι) : ∃ f : E → F, IsPLHomeomorphOn f (P i) (Q i) ∧
      EqOn f F₀ (p i '' stdSimplexBoundary (n+1)) := by
    have hpoly := (hp i).isPLSphere_image_stdSimplexBoundary.isPolyhedron
    have hsub : p i '' stdSimplexBoundary (n+1) ⊆ A := by
      rw [prim i]
      exact inter_subset_left
    have hr := hF₀.restrict hpoly hsub
    have himage : F₀ '' (p i '' stdSimplexBoundary (n+1)) =
        q i '' stdSimplexBoundary (n+1) := by rw [prim i,qrim i,trace i]
    rw [himage] at hr
    exact exists_isPLHomeomorphOn_of_stdSimplexBoundary (hp i) (hq i) hr
  choose f hf hboundary using each
  have base (i : ι) : EqOn F₀ (f i) (A ∩ P i) := by
    intro x hx
    exact (hboundary i ((prim i).symm.subset hx)).symm
  have compat (i j : ι) : EqOn (f i) (f j) (P i ∩ P j) := by
    intro x hx
    by_cases he : i=j
    · subst j; rfl
    · have ha := hPmeet i j he hx
      exact (base i ⟨ha,hx.1⟩).symm.trans (base j ⟨ha,hx.2⟩)
  have meet (i j : ι) : f i '' (P i ∩ P j) = Q i ∩ Q j := by
    by_cases he : i=j
    · subst j; simpa only [inter_self] using (hf i).image_eq
    · apply Subset.antisymm
      · rintro y ⟨x,hx,rfl⟩
        exact ⟨(hf i).bijOn.mapsTo hx.1,
          (compat i j hx).symm ▸ (hf j).bijOn.mapsTo hx.2⟩
      · intro y hy
        have hb := hQmeet i j he hy
        obtain ⟨x,hx,hxy⟩ := (trace i).symm.subset ⟨hb,hy.1⟩
        obtain ⟨z,hz,hzy⟩ := (trace j).symm.subset ⟨hb,hy.2⟩
        have hxz : x=z := hF₀.bijOn.injOn hx.1 hz.1 (hxy.trans hzy.symm)
        exact ⟨x,⟨hx.2,hxz.symm ▸ hz.2⟩,(base i hx).symm.trans hxy⟩
  obtain ⟨G,hG,hbase,hcell⟩ := exists_isPLHomeomorphOn_union_of_locallyFinite_pieces
    hA hB
    (fun i => (show IsPLBall (n+1) (P i) from ⟨p i,hp i⟩).isPolyhedron.isClosed)
    (fun i => (show IsPLBall (n+1) (Q i) from ⟨q i,hq i⟩).isPolyhedron.isClosed)
    hF₀ hf base trace compat meet rfl rfl (fun x _ => hP x) (fun y _ => hQ y)
  exact ⟨G,hG,hbase,fun i => (hcell i).2⟩

/-- The global PL conclusion uses the vendor's local definition. -/
theorem pl_inverse {g : E ≃ₜ E} (hg : IsPLHomeomorphOn g univ univ) :
    IsPLHomeomorphOn g.symm univ univ := by
  apply hg.symm.congr
  intro y _
  apply g.injective
  exact (g.apply_symm_apply y).trans (hg.bijOn.invOn_invFunOn.2 (mem_univ y)).symm

theorem pl_iterate {g : E → E} (hg : IsPLHomeomorphOn g univ univ) (n : ℕ) :
    IsPLHomeomorphOn (g^[n]) univ univ := by
  induction n with
  | zero =>
    have hid : IsPiecewiseAffineOn (id : E → E) univ := isPiecewiseAffineOn_id isOpen_univ
    exact ⟨bijOn_id univ,hid,hid.congr fun x hx => (bijOn_id univ).invOn_invFunOn.1 hx⟩
  | succ n ih =>
    have he : (g^[n+1]) = g ∘ (g^[n]) := by
      funext x
      simp only [Function.iterate_succ_apply',Function.comp_apply]
    rw [he]
    exact ih.trans hg

theorem finite_patch_iterates {g : E ≃ₜ E} (hg : IsPLHomeomorphOn g univ univ)
    (n : ℕ) {K : Set E} (hK : IsPolyhedron K) :
    IsPLHomeomorphOn (g^[n]) K ((g^[n]) '' K) ∧
      IsPLHomeomorphOn (g.symm^[n]) K ((g.symm^[n]) '' K) :=
  ⟨(pl_iterate hg n).restrict hK (subset_univ K),
    (pl_iterate (pl_inverse hg) n).restrict hK (subset_univ K)⟩

end RauzyN4.BingLocallyFinitePLCellExtension

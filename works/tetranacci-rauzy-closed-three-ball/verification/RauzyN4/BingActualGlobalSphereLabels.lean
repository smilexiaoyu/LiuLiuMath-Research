import RauzyN4.BingSphereLabelBarrier
import RauzyN4.BingSeparatedAmbientApproximants
import RauzyN4.BingOriginalDenseMarks
import RauzyN4.R148ActualClosedSideANE
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-! One continuous labelling on a fixed neighborhood gives all boundary
parameters on every selected polyhedral sphere in both prescribed coordinates. -/
noncomputable section
open Set Filter Metric Topology DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.BingActualGlobalSphereLabels
open R148ActualEuclideanBoundarySphere BingOriginalDenseMarks BingActualFixedWordThreeColor
open BingSphereLabelBarrier (E S2 Cylinder)
local notation "B" => fixedWordBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

theorem exists_actual_neighborhood_label :
    ∃ (W : Set E) (_ : IsOpen W) (hW : B ⊆ W) (R : C(W,S2)),
      ∀ q, R ⟨boundaryEmbedding q,hW (fixedWordBoundary_eq_embedding_range.symm ▸
        mem_range_self q)⟩ = q := by
  let e : S2 ≃ₜ euclideanBoundary := boundaryEmbedding_isClosedEmbedding.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr boundaryEmbedding_range)
  obtain ⟨W,ho,hr,r,hfix⟩ := R148ActualClosedSideANE.euclideanBoundary_neighborhoodRetraction
  have eqB : B = euclideanBoundary := fixedWordBoundary_eq_embedding_range.trans boundaryEmbedding_range
  have hBW : B ⊆ W := fun x hx => hr ⟨x,eqB ▸ hx⟩
  refine ⟨W,ho,hBW,(⟨e.symm, e.symm.continuous⟩ : C(euclideanBoundary,S2)).comp r,?_⟩
  intro q
  exact (congrArg e.symm (hfix (e q))).trans (e.symm_apply_apply q)

private theorem exists_label_tube {W : Set E} (ho : IsOpen W) (hW : B ⊆ W) (R : C(W,S2))
    (hR : ∀ q, R ⟨boundaryEmbedding q,hW (fixedWordBoundary_eq_embedding_range.symm ▸
      mem_range_self q)⟩ = q) (G : E ≃ₜ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ (ht : thickening δ B ⊆ W), ∀ x (hx : x ∈ thickening δ B),
      let p := boundaryEmbedding (R ⟨x,ht hx⟩)
      dist x p < ε ∧ dist (G.symm x) (G.symm p) < ε := by
  let V : Set W := {x | dist (x : E) (boundaryEmbedding (R x)) < ε ∧
    dist (G.symm x) (G.symm (boundaryEmbedding (R x))) < ε}
  have hc := boundaryEmbedding.continuous.comp R.continuous
  have hV : IsOpen V := (isOpen_lt (continuous_subtype_val.dist hc) continuous_const).inter
    (isOpen_lt ((G.symm.continuous.comp continuous_subtype_val).dist (G.symm.continuous.comp hc))
      continuous_const)
  have hin : B ⊆ Subtype.val '' V := by
    rw [fixedWordBoundary_eq_embedding_range]
    rintro _ ⟨q,rfl⟩
    let x : W := ⟨boundaryEmbedding q,hW (fixedWordBoundary_eq_embedding_range.symm ▸ mem_range_self q)⟩
    have he : R x = q := hR q
    refine ⟨x,?_,rfl⟩
    change dist (boundaryEmbedding q) (boundaryEmbedding (R x)) < ε ∧
      dist (G.symm (boundaryEmbedding q)) (G.symm (boundaryEmbedding (R x))) < ε
    simpa only [he,dist_self,and_self] using hε
  obtain ⟨δ,hδ,ha⟩ := fixedWordBoundary_isCompact.exists_thickening_subset_open
    (ho.isOpenMap_subtype_val V hV) hin
  have ht : thickening δ B ⊆ W := fun x hx => by
    obtain ⟨z,_,rfl⟩ := ha hx
    exact z.property
  refine ⟨δ,hδ,ht,?_⟩
  intro x hx
  obtain ⟨z,hz,rfl⟩ := ha hx
  exact hz

def protectedCylinder (F : C(S2,E)) : C(Cylinder,E) := {
  toFun z := AffineMap.lineMap (boundaryEmbedding z.1) (F z.1) (z.2 : ℝ)
  continuous_toFun := by simp only [AffineMap.lineMap_apply_module]; fun_prop }

private theorem cylinder_thin (F : C(S2,E)) {d : ℝ}
    (h : ∀ q, dist (F q) (boundaryEmbedding q) < d) (z : Cylinder) :
    protectedCylinder F z ∈ thickening d B := by
  apply mem_thickening_iff.mpr
  refine ⟨boundaryEmbedding z.1,fixedWordBoundary_eq_embedding_range.symm ▸ mem_range_self _,?_⟩
  change dist (AffineMap.lineMap _ _ (z.2 : ℝ)) _ < _
  rw [dist_lineMap_left,Real.norm_of_nonneg z.2.property.1]
  have hs := mul_le_mul_of_nonneg_right z.2.property.2
    (dist_nonneg (x := boundaryEmbedding z.1) (y := F z.1))
  rw [one_mul] at hs
  exact hs.trans_lt ((dist_comm _ _).trans_lt (h z.1))

/-- The same neighborhood labelling applies to all stages, all points of every
stage and the entire short separating cylinder. The old coordinates are given
before choosing any of the spheres. -/
theorem exists_fixed_word_spheres_with_global_labels (a : E) (ha : a ∈ Bᶜ)
    (G : ℕ → E ≃ₜ E) (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) :
    ∃ (W : Set E) (_ : IsOpen W) (hBW : B ⊆ W) (R : C(W,S2))
      (T : ℕ → Set E) (H : ℕ → E ≃ₜ E) (F : ℕ → C(S2,E)) (hT : ∀ n, T n ⊆ W),
      (∀ p, R ⟨boundaryEmbedding p,hBW (fixedWordBoundary_eq_embedding_range.symm ▸
        mem_range_self p)⟩ = p) ∧ Pairwise (fun i j => Disjoint (T i) (T j)) ∧
      (∀ n, H n '' sphere (0 : E) 1 = T n) ∧
      (∀ n, IsPLSphere 2 (T n) ∧ T n ⊆ connectedComponentIn Bᶜ a) ∧
      (∀ n, Separates (T n) B (range (F n))) ∧
      (∀ n z, protectedCylinder (F n) z ∈ W) ∧
      (∀ n q, dist (F n q) (boundaryEmbedding q) < b n) ∧
      (∀ n (x : T n), let p := boundaryEmbedding (R ⟨x,hT n x.property⟩)
        dist (x : E) p < b n ∧ dist ((G n).symm x) ((G n).symm p) < b n) ∧
      ∀ n p, ∃ (q : S2) (t : unitInterval) (x : T n),
        x.val = AffineMap.lineMap (boundaryEmbedding q) (F n q) (t : ℝ) ∧
        R ⟨x,hT n x.property⟩ = p := by
  obtain ⟨W,ho,hBW,R,hR⟩ := exists_actual_neighborhood_label
  choose d hd hwin hsmall using fun n => exists_label_tube ho hBW R hR (G n) (hb n)
  obtain ⟨δ,_,_,produce⟩ := BingSeparatedAmbientApproximants.exists_fixed_word_separated_ambient_approximants
    a ha (ε := 1) (by norm_num)
  obtain ⟨ρ,_,F,T,H,_,hρ,st,dis,_⟩ := produce (fun n => min (d n) (b n))
    (fun n => lt_min (hd n) (hb n))
  have tthin (n : ℕ) : T n ⊆ thickening (d n) B := fun x hx =>
    thickening_mono ((hρ n).2.trans (min_le_left _ _)) B ((st n).subset_thin hx).2.1
  have hT (n : ℕ) : T n ⊆ W := (tthin n).trans (hwin n)
  have cthin (n : ℕ) (z : Cylinder) : protectedCylinder (F n) z ∈ thickening (d n) B :=
    cylinder_thin (F n) (fun q => ((st n).protected_close q).trans_le
      ((hρ n).2.trans (min_le_left _ _))) z
  refine ⟨W,ho,hBW,R,T,H,F,hT,hR,dis,fun n => (st n).sphere_image,
    fun n => ⟨(st n).pl_sphere,fun _ hx => ((st n).subset_thin hx).1⟩,fun n => (st n).separates,
    fun n z => hwin n (cthin n z),
    fun n q => ((st n).protected_close q).trans_le ((hρ n).2.trans (min_le_right _ _)),
    fun n x => hsmall n x (tthin n x.property),?_⟩
  intro n p
  let X := protectedCylinder (F n)
  let Z : C(Cylinder,W) := ⟨fun z => ⟨X z,hwin n (cthin n z)⟩, X.continuous.subtype_mk _⟩
  have x₀ (q : S2) : X (q,0) = boundaryEmbedding q := by simp [X,protectedCylinder]
  have x₁ (q : S2) : X (q,1) = F n q := by simp [X,protectedCylinder]
  obtain ⟨z,hz,hp⟩ := BingSphereLabelBarrier.separator_hits_all (st n).separates X (R.comp Z)
    (fun q => x₀ q ▸ (fixedWordBoundary_eq_embedding_range.symm ▸ mem_range_self q))
    (fun q => x₁ q ▸ mem_range_self q) (fun q => by
      change R (Z (q,0)) = q
      exact (congrArg R (Subtype.ext (x₀ q))).trans (hR q)) p
  exact ⟨z.1,z.2,⟨X z,hz⟩,rfl,hp⟩
end RauzyN4.BingActualGlobalSphereLabels

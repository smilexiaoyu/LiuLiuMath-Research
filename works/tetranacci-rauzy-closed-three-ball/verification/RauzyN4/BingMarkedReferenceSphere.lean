import RauzyN4.BingAdaptiveTwoCoordinateWindows
import RauzyN4.BingWindowAssembly
import RauzyN4.BingSupportedPointGerm
import RauzyN4.BingRegularFacetPatch

/-! An ambient image approximating the original boundary and containing
an exact planar germ at each of finitely many prescribed boundary marks. -/

noncomputable section
open Set Filter Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingMarkedReferenceSphere
open BingAdaptiveTwoCoordinateWindows

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := ↥(sphere (0 : E) 1)

private theorem common_motion_radius {k : ℕ} (b : ℝ) (hb : 0 < b)
    (d : Fin k → ℝ) (hd : ∀ i, 0 < d i) : ∃ s : ℝ, 0 < s ∧ s ≤ b ∧ ∀ i, s ≤ d i := by
  classical
  by_cases h : Nonempty (Fin k)
  · let _ : Nonempty (Fin k) := h
    obtain ⟨j, _, hj⟩ := Finset.univ.exists_min_image d Finset.univ_nonempty
    exact ⟨min b (d j), lt_min hb (hd j), min_le_left _ _,
      fun i => (min_le_right _ _).trans (hj i (Finset.mem_univ i))⟩
  · exact ⟨b, hb, le_rfl, fun i => (h ⟨i⟩).elim⟩

private theorem transport_flat_germ (Q : E ≃ₜ E) (T : Set E) (x p : E) (V : Submodule ℝ E)
    (hflat : ∃ U ∈ 𝓝 x, ∀ z ∈ U, z ∈ T ↔ z - x ∈ V)
    (htrans : ∃ W ∈ 𝓝 x, EqOn Q (fun z => p + (z - x)) W) :
    ∃ U ∈ 𝓝 p, ∀ z ∈ U, z ∈ Q '' T ↔ z - p ∈ V := by
  obtain ⟨U, hU, hplane⟩ := hflat
  obtain ⟨W, hW, hQ⟩ := htrans
  have hcenter : Q x = p := by simpa using hQ (mem_of_mem_nhds hW)
  have hinv : Q.symm p = x := by rw [← hcenter, Q.symm_apply_apply]
  have hN : Q.symm ⁻¹' (U ∩ W) ∈ 𝓝 p :=
    Q.symm.continuous.continuousAt.preimage_mem_nhds (by
      simpa only [hinv] using (inter_mem hU hW : U ∩ W ∈ 𝓝 x))
  refine ⟨_, hN, ?_⟩
  intro z hz
  have hpre : Q.symm z ∈ U ∩ W := hz
  have hsub : z - p = Q.symm z - x := by
    calc
      z - p = Q (Q.symm z) - p := by rw [Q.apply_symm_apply]
      _ = Q.symm z - x := by
        rw [hQ hpre.2]
        exact add_sub_cancel_left p (Q.symm z - x)
  have himage : z ∈ Q '' T ↔ Q.symm z ∈ T := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [Q.symm_apply_apply] using hy
    · intro hy
      exact ⟨Q.symm z, hy, Q.apply_symm_apply z⟩
  rw [hsub]
  exact himage.trans (hplane _ hpre.1)

private theorem image_thickenings (Q : E ≃ₜ E) {T B : Set E} {η b coarse : ℝ}
    (hTB : T ⊆ thickening η B) (hBT : B ⊆ thickening η T)
    (hmove : ∀ x, dist x (Q x) ≤ b) (hcost : η + b ≤ coarse) :
    Q '' T ⊆ thickening coarse B ∧ B ⊆ thickening coarse (Q '' T) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hd⟩ := mem_thickening_iff.mp (hTB hx)
    refine mem_thickening_iff.mpr ⟨y, hy, ?_⟩
    have hm : dist (Q x) x ≤ b := by simpa only [dist_comm] using hmove x
    calc
      dist (Q x) y ≤ dist (Q x) x + dist x y := dist_triangle _ _ _
      _ < coarse := by linarith
  · intro x hx
    obtain ⟨y, hy, hd⟩ := mem_thickening_iff.mp (hBT hx)
    refine mem_thickening_iff.mpr ⟨Q y, mem_image_of_mem Q hy, ?_⟩
    calc
      dist x (Q y) ≤ dist x y + dist y (Q y) := dist_triangle _ _ _
      _ < coarse := by linarith [hmove y]

private theorem assemble_reference_marks {k : ℕ} {B : Set E} (p : Fin k → B)
    {b r η coarse : ℝ} (w : TwoCoordinateWindows (Homeomorph.refl E) p b r)
    (h₀ : E ≃ₜ E) (T : Set E) (himage : h₀ '' sphere (0 : E) 1 = T)
    (hTB : T ⊆ thickening η B) (hBT : B ⊆ thickening η T) (hcost : η + b ≤ coarse)
    (localMoves : ∀ i, ∃ (x : E) (V : Submodule ℝ E) (g : E ≃ₜ E),
      x ∈ ball (p i : E) r ∧ Module.finrank ℝ V = 2 ∧
      (∃ U ∈ 𝓝 x, ∀ z ∈ U, z ∈ T ↔ z - x ∈ V) ∧ EqOn g id (ball (p i : E) r)ᶜ ∧
      ∃ U ∈ 𝓝 x, EqOn g (fun z => (p i : E) + (z - x)) U) :
    ∃ h : E ≃ₜ E, h '' sphere (0 : E) 1 ⊆ thickening coarse B ∧
      B ⊆ thickening coarse (h '' sphere (0 : E) 1) ∧
      ∀ i, ∃ V : Submodule ℝ E, Module.finrank ℝ V = 2 ∧ ∃ U ∈ 𝓝 (p i : E),
        ∀ z ∈ U, z ∈ h '' sphere (0 : E) 1 ↔ z - (p i : E) ∈ V := by
  classical
  choose x V g hx hdim hflat hfix hloc using localMoves
  obtain ⟨Q, _, hQ, hmove, _⟩ := BingWindowAssembly.exists_assembled_maps w g hfix
  have himage' : (h₀.trans Q) '' sphere (0 : E) 1 = Q '' T := by
    calc
      (h₀.trans Q) '' sphere (0 : E) 1 = Q '' (h₀ '' sphere (0 : E) 1) :=
        (Set.image_image Q h₀ _).symm
      _ = Q '' T := congrArg (Set.image Q) himage
  obtain ⟨hf, hb⟩ := image_thickenings Q hTB hBT (show ∀ z, dist z (Q z) ≤ b from hmove) hcost
  refine ⟨h₀.trans Q, ?_⟩
  rw [himage']
  refine ⟨hf, hb, ?_⟩
  intro i
  refine ⟨V i, hdim i, transport_flat_germ Q T (x i) (p i) (V i) (hflat i) ?_⟩
  obtain ⟨U, hU, hUeq⟩ := hloc i
  refine ⟨U ∩ ball (p i : E) r, inter_mem hU (isOpen_ball.mem_nhds (hx i)), ?_⟩
  intro z hz
  exact (hQ i hz.2).trans (hUeq hz.1)

/-- At any coarse precision an ambient image of the unit sphere passes exactly
through all prescribed boundary marks and is a plane near each one. -/
theorem exists_marked_reference_sphere (e : C(S2,E)) (he : IsEmbedding e)
    (a : E) (ha : a ∈ (range e)ᶜ) (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    {k : ℕ} (p : Fin k → range e) (hp : Function.Injective p) {coarse : ℝ} (hcoarse : 0 < coarse) :
    ∃ h : E ≃ₜ E, h '' sphere (0 : E) 1 ⊆ thickening coarse (range e) ∧
      range e ⊆ thickening coarse (h '' sphere (0 : E) 1) ∧
      ∀ i, ∃ V : Submodule ℝ E, Module.finrank ℝ V = 2 ∧ ∃ U ∈ 𝓝 (p i : E),
        ∀ z ∈ U, z ∈ h '' sphere (0 : E) 1 ↔ z - (p i : E) ∈ V := by
  classical
  obtain ⟨r, w⟩ := exists_two_coordinate_windows (Homeomorph.refl E) p hp
    (show 0 < coarse/4 by positivity)
  have hr : 0 < r := w.radius_pos
  have cutoff (i : Fin k) := BingSupportedPointGerm.exists_supported_ball_translation_germ
    (x := (p i : E)) (c := (p i : E)) (ρ := r/2) (R := r) (half_pos hr)
    (closedBall_subset_ball (half_lt_self hr))
  choose d hd move using cutoff
  obtain ⟨s, hs, hsr, hsd⟩ := common_motion_radius (r/4) (by positivity) d hd
  obtain ⟨_, _, _, produce⟩ := BingPLSphereAmbientApproximants.exists_original_ambient_sphere_approximants
    e he a ha hfill (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨F, T, h₀, stage⟩ := produce (fun _ : ℕ => s/2) (fun _ => half_pos hs)
  have hTB : T 0 ⊆ thickening (s/2) (range e) := fun _ hx => ((stage 0).subset_thin hx).2.1
  have hBT : range e ⊆ thickening (s/2) (T 0) := by
    rintro _ ⟨u, rfl⟩
    exact mem_thickening_iff.mpr ((stage 0).boundary_near_sphere u)
  have hcost : s/2 + coarse/4 ≤ coarse := by linarith [w.radius_lt]
  apply assemble_reference_marks p w (h₀ 0) (T 0) (stage 0).sphere_image hTB hBT hcost
  intro i
  obtain ⟨u, hu⟩ := (p i).property
  obtain ⟨z, hz, hdist⟩ := (stage 0).boundary_near_sphere u
  have hzN : ball (p i : E) s ∈ 𝓝 z := by
    apply isOpen_ball.mem_nhds
    change dist z (p i : E) < s
    calc
      dist z (p i : E) = dist (e u) z := by rw [hu, dist_comm]
      _ < s := hdist.trans (half_lt_self hs)
  obtain ⟨x, hx, V, hdim, hflat⟩ :=
    DifferentialGeometry.Topology.PiecewiseLinear.exists_regular_flat_point_of_isPLSphere
      (stage 0).pl_sphere hz hzN
  have hxhalf : x ∈ ball (p i : E) (r/2) := ball_subset_ball (by linarith : s ≤ r/2) hx
  have hxwin : x ∈ ball (p i : E) r := ball_subset_ball (by linarith : s ≤ r) hx
  have hxd : dist x (p i : E) < d i := (show dist x (p i : E) < s from hx).trans_le (hsd i)
  let dest : E := (p i : E) + ((p i : E) - x)
  have hdest : dist dest (p i : E) < d i := by
    calc
      dist dest (p i : E) = ‖(p i : E) - x‖ := by
        rw [dist_eq_norm]
        congr 1
        dsimp [dest]
        abel
      _ = dist x (p i : E) := by rw [dist_comm x (p i : E), dist_eq_norm]
      _ < _ := hxd
  obtain ⟨g, _, hgfix, hgcore, _⟩ := move i dest hdest
  refine ⟨x, V, g, hxwin, hdim, hflat, hgfix, ball (p i : E) (r/2),
    isOpen_ball.mem_nhds hxhalf, ?_⟩
  intro y hy
  calc
    g y = y + (dest - (p i : E)) := hgcore (ball_subset_closedBall hy)
    _ = (p i : E) + (y - x) := by dsimp [dest]; abel

/-- The projected fixed-word boundary supplies the embedding and its certified
small-circle filling, leaving the marked points and precision as inputs. -/
theorem exists_fixed_word_marked_reference_sphere (a : E)
    (ha : a ∈ BingActualFixedWordThreeColor.fixedWordBoundaryᶜ) {k : ℕ}
    (p : Fin k → BingActualFixedWordThreeColor.fixedWordBoundary) (hp : Function.Injective p)
    {coarse : ℝ} (hcoarse : 0 < coarse) :
    ∃ h : E ≃ₜ E, h '' sphere (0 : E) 1 ⊆ thickening coarse BingActualFixedWordThreeColor.fixedWordBoundary ∧
      BingActualFixedWordThreeColor.fixedWordBoundary ⊆ thickening coarse (h '' sphere (0 : E) 1) ∧
      ∀ i, ∃ V : Submodule ℝ E, Module.finrank ℝ V = 2 ∧ ∃ U ∈ 𝓝 (p i : E),
        ∀ z ∈ U, z ∈ h '' sphere (0 : E) 1 ↔ z - (p i : E) ∈ V := by
  let e := R148ActualEuclideanBoundarySphere.boundaryEmbedding
  have hB : BingActualFixedWordThreeColor.fixedWordBoundary = range e :=
    BingActualFixedWordThreeColor.fixedWordBoundary_eq_embedding_range
  let marks (i : Fin k) : range e := ⟨p i, hB.le (p i).property⟩
  have hinj : Function.Injective marks := by
    intro i j hij
    apply hp
    exact Subtype.ext (congrArg (fun z : range e => (z : E)) hij)
  obtain ⟨h, hs, ht, hf⟩ := exists_marked_reference_sphere e
    R148ActualEuclideanBoundarySphere.boundaryEmbedding_isClosedEmbedding.isEmbedding a
    (fun hx => ha (hB.ge hx)) OriginalComplementOneULCCertified.boundary_embedding_small_circle_filling
    marks hinj hcoarse
  exact ⟨h, by simpa only [hB] using hs, by simpa only [hB] using ht, fun i => hf i⟩

end RauzyN4.BingMarkedReferenceSphere

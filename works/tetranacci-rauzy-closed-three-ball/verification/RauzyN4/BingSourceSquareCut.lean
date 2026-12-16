import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-!
Proof development. Verification status is recorded in the checkpoint receipts.

An actual square cut on an arbitrary embedded standard two-sphere.
The only chart used is a stereographic chart on the standard source
sphere.  The target embedding may be wild.  No ambient collar,
Schoenflies theorem, PL approximation, square-to-disk homeomorphism,
homology vanishing hypothesis, or preselected cut is an input.

The literal source of the output is unitInterval × unitInterval, matching
the proposed arbitrary-square-complement homology theorem.
-/

noncomputable section
open Set Topology Metric Classical
open scoped ContinuousMap unitInterval

namespace RauzyN4.BingSourceSquareCut

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev SourceSphere := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
abbrev Square := unitInterval × unitInterval

/-- The literal affine parameterization of the square [-R,R]². -/
def squareBox (R : ℝ) (t : Square) : Plane :=
  WithLp.toLp 2 ![2 * R * (t.1 : ℝ) - R, 2 * R * (t.2 : ℝ) - R]

theorem continuous_squareBox (R : ℝ) : Continuous (squareBox R) := by
  have h : Continuous (fun t : Square =>
      (![2 * R * (t.1 : ℝ) - R, 2 * R * (t.2 : ℝ) - R] : Fin 2 → ℝ)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> fun_prop
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp h

theorem injective_squareBox {R : ℝ} (hR : 0 < R) :
    Function.Injective (squareBox R) := by
  intro x y hxy
  have h0 : 2 * R * (x.1 : ℝ) - R = 2 * R * (y.1 : ℝ) - R := by
    simpa [squareBox] using congrArg (fun z : Plane => z 0) hxy
  have h1 : 2 * R * (x.2 : ℝ) - R = 2 * R * (y.2 : ℝ) - R := by
    simpa [squareBox] using congrArg (fun z : Plane => z 1) hxy
  have hR2 : 2 * R ≠ 0 := ne_of_gt (by positivity : 0 < 2 * R)
  have hx0 : (x.1 : ℝ) = (y.1 : ℝ) :=
    mul_left_cancel₀ hR2 (by linarith)
  have hx1 : (x.2 : ℝ) = (y.2 : ℝ) :=
    mul_left_cancel₀ hR2 (by linarith)
  exact Prod.ext (Subtype.ext hx0) (Subtype.ext hx1)

theorem isClosedEmbedding_squareBox {R : ℝ} (hR : 0 < R) :
    IsClosedEmbedding (squareBox R) :=
  (continuous_squareBox R).isClosedEmbedding (injective_squareBox hR)

/-- A norm bound puts a point in the actual square parameterization.
Only the inclusion of a Euclidean ball in a coordinate square is needed. -/
theorem mem_range_squareBox_of_norm_le {R : ℝ} (hR : 0 < R)
    {w : Plane} (hw : ‖w‖ ≤ R) : w ∈ range (squareBox R) := by
  have hcoord : ∀ i : Fin 2, -R ≤ w i ∧ w i ≤ R := by
    intro i
    apply abs_le.mp
    have hwi : ‖w i‖ ≤ ‖w‖ := PiLp.norm_apply_le w i
    simpa only [Real.norm_eq_abs] using hwi.trans hw
  have hR2 : 0 < 2 * R := by positivity
  let a : unitInterval := ⟨(w 0 + R) / (2 * R),
    div_nonneg (by linarith [(hcoord 0).1]) hR2.le,
    (div_le_iff₀ hR2).mpr (by linarith [(hcoord 0).2])⟩
  let b : unitInterval := ⟨(w 1 + R) / (2 * R),
    div_nonneg (by linarith [(hcoord 1).1]) hR2.le,
    (div_le_iff₀ hR2).mpr (by linarith [(hcoord 1).2])⟩
  refine ⟨(a, b), ?_⟩
  ext i
  fin_cases i <;> simp [squareBox, a, b, ne_of_gt hR]
    <;> field_simp <;> ring

variable {Y : Type} [MetricSpace Y]

/-- From the original embedding and a positive ambient scale, construct
a literal embedded square whose removal leaves only a small cap around
the specified sphere point.  This does not presuppose any nice disk. -/
theorem exists_square_cut
    (e : C(SourceSphere, Y)) (he : IsEmbedding e)
    (q : SourceSphere) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ d : C(Square, Y),
      IsEmbedding d ∧ range d ⊆ range e ∧ e q ∉ range d ∧
      range e \ range d ⊆ ball (e q) epsilon := by
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨by simp⟩
  let sigma : OpenPartialHomeomorph SourceSphere Plane := stereographic' 2 q
  have hsource : sigma.source = {q}ᶜ := by simp [sigma]
  have htarget : sigma.target = univ := by simp [sigma]
  have hinv : IsOpenEmbedding sigma.symm := sigma.symm.isOpenEmbedding htarget
  let L : Set SourceSphere := (e ⁻¹' ball (e q) epsilon)ᶜ
  have hL : IsCompact L :=
    ((isOpen_ball.preimage e.continuous).isClosed_compl).isCompact
  have hLsource : L ⊆ sigma.source := by
    intro x hx
    rw [hsource]
    change x ≠ q
    intro hxq
    subst x
    exact hx (by simpa using hepsilon)
  have himage : IsCompact (sigma '' L) :=
    hL.image_of_continuousOn (sigma.continuousOn.mono hLsource)
  obtain ⟨R, hR, hbound⟩ := himage.isBounded.exists_pos_norm_le
  let d : C(Square, Y) :=
    ⟨fun t => e (sigma.symm (squareBox R t)),
      e.continuous.comp (hinv.continuous.comp (continuous_squareBox R))⟩
  have hd : IsEmbedding d :=
    he.comp (hinv.isEmbedding.comp (isClosedEmbedding_squareBox hR).isEmbedding)
  refine ⟨d, hd, ?_, ?_, ?_⟩
  · rintro y ⟨t, rfl⟩
    exact ⟨sigma.symm (squareBox R t), rfl⟩
  · rintro ⟨t, ht⟩
    change e (sigma.symm (squareBox R t)) = e q at ht
    have hne : sigma.symm (squareBox R t) ≠ q := by
      have hm := sigma.map_target (show squareBox R t ∈ sigma.target by rw [htarget]; trivial)
      simpa only [hsource, mem_compl_iff, mem_singleton_iff] using hm
    exact hne (he.injective ht)
  · rintro y ⟨⟨x, rfl⟩, hxnot⟩
    by_contra hxball
    have hxL : x ∈ L := hxball
    obtain ⟨t, ht⟩ := mem_range_squareBox_of_norm_le hR
      (hbound (sigma x) (mem_image_of_mem sigma hxL))
    apply hxnot
    refine ⟨t, ?_⟩
    change e (sigma.symm (squareBox R t)) = e x
    rw [ht, sigma.left_inv (hLsource hxL)]

/-- The actual square cut also supplies a positive ball about the pole
which misses its entire image.  This is the ball used for the second
path in the homological Phragmen--Brouwer construction. -/
theorem exists_square_cut_with_gap
    (e : C(SourceSphere, Y)) (he : IsEmbedding e)
    (q : SourceSphere) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ (d : C(Square, Y)) (delta : ℝ),
      IsEmbedding d ∧ range d ⊆ range e ∧ e q ∉ range d ∧
      range e \ range d ⊆ ball (e q) epsilon ∧
      0 < delta ∧ delta ≤ epsilon ∧ ball (e q) delta ⊆ (range d)ᶜ := by
  obtain ⟨d, hd, hdsub, hdq, hcap⟩ := exists_square_cut e he q hepsilon
  have hclosed : IsClosed (range d) := (isCompact_range d.continuous).isClosed
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl (e q) hdq
  refine ⟨d, min r epsilon, hd, hdsub, hdq, hcap, lt_min hr hepsilon,
    min_le_right _ _, ?_⟩
  exact (ball_subset_ball (min_le_left _ _)).trans hrsub

end RauzyN4.BingSourceSquareCut

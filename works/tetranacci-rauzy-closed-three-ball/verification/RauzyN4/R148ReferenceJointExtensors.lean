import RauzyN4.R148ReferenceFaceIntersections
import Mathlib.Analysis.Complex.Tietze

/-! Explicit Tietze retracts for the finite intersections of the twelve
oriented faces of the reference zonotope.

The retraction below is written in the source coordinates.  For a nonempty
compatible family `U`, coordinates prescribed as first coordinates are sent
to `1`, coordinates prescribed as second coordinates are sent to `0`, and
all remaining coordinates are clamped in the interval `[0,1]` after taking
their difference with the zero coordinate of a fixed member of `U`.  Thus
the proof uses the actual cube-face description, rather than an abstract
convex-set or affine-span AE theorem.
-/
noncomputable section
open Set Topology
namespace RauzyN4.R148Reference
open scoped Classical
universe u
set_option autoImplicit false
set_option maxHeartbeats 6000000

/-- The source-cube coefficient map used by the explicit joint retraction. -/
def jointClamp (U : Finset (Fin 12)) (j₀ : Fin 4) (x : E) : Coefficients :=
  fun k =>
    if ∃ r ∈ U, (facetPair r).1 = k then 1
    else if ∃ r ∈ U, (facetPair r).2 = k then 0
    else min 1 (max 0 (d x k - d x j₀))

theorem jointClamp_continuous (U : Finset (Fin 12)) (j₀ : Fin 4) :
    Continuous (jointClamp U j₀) := by
  apply continuous_pi
  intro k
  by_cases h₁ : ∃ r ∈ U, (facetPair r).1 = k
  · simpa only [jointClamp, if_pos h₁] using
      (continuous_const : Continuous (fun _ : E => (1 : ℝ)))
  · by_cases h₀ : ∃ r ∈ U, (facetPair r).2 = k
    · simpa only [jointClamp, if_neg h₁, if_pos h₀] using
        (continuous_const : Continuous (fun _ : E => (0 : ℝ)))
    · have hd : Continuous (fun x : E => d x k - d x j₀) := by
        change Continuous (difference k j₀)
        exact difference_continuous k j₀
      simpa [jointClamp, h₁, h₀] using
        (continuous_const.min (continuous_const.max hd))

theorem jointClamp_mem_facetCube (U : Finset (Fin 12))
    (hC : facetCompatible U) (j₀ : Fin 4) (x : E)
    (r : Fin 12) (hr : r ∈ U) :
    jointClamp U j₀ x ∈ facetCube (facetPair r).1 (facetPair r).2 := by
  have hbounds : ∀ k : Fin 4,
      0 ≤ jointClamp U j₀ x k ∧ jointClamp U j₀ x k ≤ 1 := by
    intro k
    by_cases h₁ : ∃ s ∈ U, (facetPair s).1 = k
    · simp [jointClamp, h₁]
    · by_cases h₀ : ∃ s ∈ U, (facetPair s).2 = k
      · simp [jointClamp, h₁, h₀]
      · simp only [jointClamp, h₁, h₀, ↓reduceIte]
        constructor
        · exact le_min (by norm_num) (le_max_left _ _)
        · exact min_le_left _ _
  have hcube : jointClamp U j₀ x ∈ cube := by
    constructor
    · intro k
      exact (hbounds k).1
    · intro k
      exact (hbounds k).2
  have hfirst : jointClamp U j₀ x (facetPair r).1 = 1 := by
    have h₁ : ∃ s ∈ U, (facetPair s).1 = (facetPair r).1 :=
      ⟨r, hr, rfl⟩
    simp [jointClamp, h₁]
  have hsecond : jointClamp U j₀ x (facetPair r).2 = 0 := by
    have hn : ¬ ∃ s ∈ U, (facetPair s).1 = (facetPair r).2 := by
      rintro ⟨s, hs, hsr⟩
      exact (hC s hs r hr) hsr
    have h₀ : ∃ s ∈ U, (facetPair s).2 = (facetPair r).2 :=
      ⟨r, hr, rfl⟩
    simp [jointClamp, hn, h₀]
  exact ⟨hcube, hfirst, hsecond⟩

theorem jointClamp_L_mem_ambientJoint (U : Finset (Fin 12))
    (hC : facetCompatible U) (j₀ : Fin 4) (x : E) :
    L (jointClamp U j₀ x) ∈ ambientJoint U := by
  intro r hr
  exact ⟨jointClamp U j₀ x,
    jointClamp_mem_facetCube U hC j₀ x r hr, rfl⟩

/-- Every compatible nonempty joint is a retract of the ambient Euclidean
space.  The chosen member supplies the reference zero coordinate. -/
theorem ambientJoint_retract (U : Finset (Fin 12)) (hU : U.Nonempty)
    (hC : facetCompatible U) :
    ∃ q : C(E, ambientJoint U),
      ∀ y : ambientJoint U, q (y : E) = y := by
  obtain ⟨r₀, hr₀⟩ := hU
  let j₀ : Fin 4 := (facetPair r₀).2
  let q : C(E, ambientJoint U) :=
    { toFun := fun x =>
        ⟨L (jointClamp U j₀ x), jointClamp_L_mem_ambientJoint U hC j₀ x⟩
      continuous_toFun :=
        (L_continuous.comp (jointClamp_continuous U j₀)).subtype_mk _ }
  refine ⟨q, ?_⟩
  intro y
  have hy₀ : (y : E) ∈ facet (facetPair r₀).1 (facetPair r₀).2 := by
    have hy := (mem_ambientJoint U (y : E)).mp y.property r₀ hr₀
    exact hy
  change (y : E) ∈ L '' facetCube (facetPair r₀).1 (facetPair r₀).2 at hy₀
  obtain ⟨t, ht, hty⟩ := hy₀
  change t ∈ cube ∧ t (facetPair r₀).1 = 1 ∧
    t (facetPair r₀).2 = 0 at ht
  have ht_face : ∀ r ∈ U,
      t (facetPair r).1 = 1 ∧ t (facetPair r).2 = 0 := by
    intro r hr
    have hyr : (y : E) ∈ facet (facetPair r).1 (facetPair r).2 := by
      have hy := (mem_ambientJoint U (y : E)).mp y.property r hr
      exact hy
    obtain ⟨hyZ, hdiff⟩ :=
      (mem_facet_iff (y : E) (facetPair r).1 (facetPair r).2).mp hyr
    rw [← hty, d_L, d_L] at hdiff
    have hi : t (facetPair r).1 ≤ 1 := ht.1.2 (facetPair r).1
    have hj : 0 ≤ t (facetPair r).2 := ht.1.1 (facetPair r).2
    constructor <;> linarith
  have hcoord : ∀ k : Fin 4, jointClamp U j₀ (y : E) k = t k := by
    intro k
    by_cases h₁ : ∃ r ∈ U, (facetPair r).1 = k
    · obtain ⟨r, hr, hrk⟩ := h₁
      have h₁' : ∃ r ∈ U, (facetPair r).1 = k := ⟨r, hr, hrk⟩
      have htk := (ht_face r hr).1
      rw [hrk] at htk
      simp [jointClamp, h₁', htk]
    · by_cases h₀ : ∃ r ∈ U, (facetPair r).2 = k
      · obtain ⟨r, hr, hrk⟩ := h₀
        have h₀' : ∃ r ∈ U, (facetPair r).2 = k := ⟨r, hr, hrk⟩
        have htk := (ht_face r hr).2
        rw [hrk] at htk
        simp [jointClamp, h₁, h₀', htk]
      · have hj₀ : t j₀ = 0 := (ht_face r₀ hr₀).2
        have hd : d (y : E) k - d (y : E) j₀ = t k := by
          rw [← hty, d_L, d_L, hj₀]
          ring
        have hk₀ : 0 ≤ t k := ht.1.1 k
        have hk₁ : t k ≤ 1 := ht.1.2 k
        simp [jointClamp, h₁, h₀, hd, max_eq_right hk₀, min_eq_right hk₁]
  apply Subtype.ext
  change L (jointClamp U j₀ (y : E)) = (y : E)
  rw [show jointClamp U j₀ (y : E) = t from funext hcoord, hty]

/-- Every nonempty compatible reference joint is a genuine absolute extensor.
The ambient target is finite-dimensional Euclidean space, hence a Tietze
space, and `ambientJoint_retract` transfers that structure by `of_retract`. -/
theorem ambientJoint_tietze (U : Finset (Fin 12)) (hU : U.Nonempty)
    (hC : facetCompatible U) : TietzeExtension.{u,0} (ambientJoint U) := by
  letI : TietzeExtension.{u,0} E := TietzeExtension.of_tvs ℝ
  obtain ⟨q, hq⟩ := ambientJoint_retract U hU hC
  apply TietzeExtension.of_retract
    (⟨Subtype.val, continuous_subtype_val⟩ : C(ambientJoint U, E)) q
  apply ContinuousMap.ext
  intro y
  exact hq y

/-- The same explicit retract transfers across the actual relative-face
homeomorphism supplied by `R148ReferenceFaceIntersections`. -/
theorem referenceJoint_tietze (U : Finset (Fin 12)) (hU : U.Nonempty)
    (hC : facetCompatible U) : TietzeExtension.{u,0} (referenceJoint U) := by
  letI : TietzeExtension.{u,0} (ambientJoint U) := ambientJoint_tietze U hU hC
  exact TietzeExtension.of_homeo (referenceJointHomeomorph U hU)

end RauzyN4.R148Reference

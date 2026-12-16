import RauzyN4.ProjectiveRimGeometry

noncomputable section
open Set Topology
open scoped ContinuousMap
open LeanEval.Topology.ClassificationOfSurfaces
namespace RauzyN4.ProjectiveRimGeometry
open CanonicalRim CanonicalRimStandard ClosedRimEdges
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem fourier_half : Real.fourierChar (1/2:ℝ) = (-1:Circle) := by
  apply Subtype.ext
  change Complex.exp (↑(2*Real.pi*(1/2:ℝ))*Complex.I) = -1
  have he : (2*Real.pi*(1/2:ℝ)) = Real.pi := by ring
  rw [he,Complex.exp_pi_mul_I]

theorem halfturn (t : ℝ) :
    Real.fourierChar ((1+t)/2) = -Real.fourierChar (t/2) := by
  rw [show (1+t)/2 = (1/2:ℝ)+t/2 by ring,AddChar.map_add_eq_mul,fourier_half]
  simp

theorem q_pair (t : unitInterval) :
    q (Real.fourierChar ((t:ℝ)/2)) = q (Real.fourierChar ((1+(t:ℝ))/2)) := by
  simpa [nPoint,angleMap,q] using nGlueA 1 (0:Fin 1) t

/-- Exact original antipodal identification, proved from the two literal arcs. -/
theorem q_antipodal (z : Circle) : q z = q (-z) := by
  obtain ⟨t,ht|ht⟩ := circle_two_arcs z
  · rw [ht,← halfturn]
    exact q_pair t
  · rw [ht,halfturn,neg_neg]
    simpa only [halfturn] using (q_pair t).symm

theorem toCircle_injective : Function.Injective toCircle := by
  intro x y hxy
  obtain ⟨z,rfl⟩ := (rimCircleMap_surjective (NonOrientableRel 1 0) (nonorientable_boundaryOnly 1 0)) x
  obtain ⟨w,rfl⟩ := (rimCircleMap_surjective (NonOrientableRel 1 0) (nonorientable_boundaryOnly 1 0)) y
  have hs : z^2 = w^2 := by simpa only [toCircle_q] using hxy
  have hc : (z:ℂ)^2 = (w:ℂ)^2 := congrArg (fun a : Circle => (a:ℂ)) hs
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc with he | he
  · exact congrArg q (Subtype.ext he)
  · have hz : z = -w := Subtype.ext he
    rw [hz]
    exact (q_antipodal w).symm

theorem toCircle_surjective : Function.Surjective toCircle := by
  intro z
  obtain ⟨w,hw⟩ := square_surjective z
  exact ⟨q w,(toCircle_q w).trans hw⟩

theorem toCircle_quotient : IsQuotientMap toCircle := by
  have hs : IsQuotientMap square :=
    square.continuous.isClosedMap.isQuotientMap square.continuous square_surjective
  apply IsQuotientMap.of_comp q.continuous toCircle.continuous
  change IsQuotientMap ((toCircle.comp q) : Circle → Circle)
  have he : toCircle.comp q = square := by
    apply ContinuousMap.ext
    intro z
    exact toCircle_q z
  rw [he]
  exact hs

/-- The SAME original rim is a circle; its map is the square of the raw boundary parameter. -/
def originalHomeomorph : Rim ≃ₜ Circle :=
  (isHomeomorph_iff_isQuotientMap_injective.mpr ⟨toCircle_quotient,toCircle_injective⟩).homeomorph toCircle

theorem originalHomeomorph_q (z : Circle) : originalHomeomorph (q z) = z^2 := toCircle_q z

@[simp] theorem originalHomeomorph_base : originalHomeomorph (nBase 1) = 1 := by
  change toCircle (q 1) = 1
  rw [toCircle_q,one_pow]

theorem originalHomeomorph_point (u : ℝ) : originalHomeomorph (nPoint 1 u) = Real.fourierChar u := by
  have he : nPoint 1 u = q (Real.fourierChar (u/2)) := by simp [nPoint,angleMap,q]
  rw [he,originalHomeomorph_q]
  change square (Real.fourierChar (u/2)) = _
  rw [square_fourier]
  congr 1;ring

end RauzyN4.ProjectiveRimGeometry

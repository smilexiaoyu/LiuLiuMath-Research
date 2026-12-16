import RauzyN4.PinnedLoopCompatible

/-!
An actual PL interval embedded about zero inside (-1,1) is the image
of the central half interval under an internally constructed PL
self-homeomorphism.  The endpoints and zero are fixed.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.IntervalLocalEmbeddingExtension

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

private abbrev J : Set ℝ := Icc (-1 : ℝ) 1
private abbrev H : Set ℝ := Icc (-(1 / 2 : ℝ)) (1 / 2)

private theorem neg_interval : IsPLHomeomorphOn (fun x : ℝ => -x) J J := by
  have hp : IsPiecewiseAffineOn (fun x : ℝ => -x) J :=
    isPiecewiseAffineOn_of_affine_of_isHPolytope (-AffineMap.id ℝ ℝ) isHPolytope_Icc
  refine isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    isHPolytope_Icc.isPolyhedron hp ⟨?_, ?_, ?_⟩
  · intro x hx
    constructor <;> linarith [hx.1, hx.2]
  · intro x _ y _ hxy
    exact neg_injective hxy
  · intro x hx
    exact ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, neg_neg x⟩

private theorem exists_increasing_parameter
    {w : ℝ → ℝ}
    (hw : IsPLHomeomorphOn w J (w '' J)) (hw0 : w 0 = 0) :
    ∃ b : ℝ → ℝ, IsPLHomeomorphOn b J (w '' J) ∧ b 0 = 0 ∧ StrictMonoOn b J := by
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (by norm_num : (-1 : ℝ) ≤ 1)
    hw.isPiecewiseAffineOn.continuousOn hw.bijOn.injOn with h | h
  · exact ⟨w, hw, hw0, h⟩
  · let b : ℝ → ℝ := w ∘ fun x : ℝ => -x
    refine ⟨b, neg_interval.trans hw, ?_, ?_⟩
    · change w (-0) = 0
      rw [neg_zero, hw0]
    · intro x hx y hy hxy
      exact h (neg_interval.bijOn.mapsTo hy) (neg_interval.bijOn.mapsTo hx)
        (neg_lt_neg hxy)

private theorem extend_increasing
    {b : ℝ → ℝ} {A : Set ℝ}
    (hb : IsPLHomeomorphOn b J A) (hb0 : b 0 = 0)
    (hmono : StrictMonoOn b J) (hA : A ⊆ Ioo (-1 : ℝ) 1) :
    ∃ u : ℝ → ℝ, IsPLHomeomorphOn u J J ∧
      u (-1) = -1 ∧ u 0 = 0 ∧ u 1 = 1 ∧ u '' H = A := by
  have hbm : b (-1) ∈ Ioo (-1 : ℝ) 1 := hA (hb.bijOn.mapsTo (by norm_num))
  have hbp : b 1 ∈ Ioo (-1 : ℝ) 1 := hA (hb.bijOn.mapsTo (by norm_num))
  have hbm0 : b (-1) < 0 := by
    have hh := hmono (by norm_num : (-1 : ℝ) ∈ J) (by norm_num : (0 : ℝ) ∈ J)
      (by norm_num : (-1 : ℝ) < 0)
    rwa [hb0] at hh
  have hbp0 : 0 < b 1 := by
    have hh := hmono (by norm_num : (0 : ℝ) ∈ J) (by norm_num : (1 : ℝ) ∈ J)
      (by norm_num : (0 : ℝ) < 1)
    rwa [hb0] at hh
  have hAeq : A = Icc (b (-1)) (b 1) :=
    hb.image_eq.symm.trans
      (ContinuousOn.image_Icc_of_monotoneOn (by norm_num : (-1 : ℝ) ≤ 1)
        hb.isPiecewiseAffineOn.continuousOn hmono.monotoneOn)
  have hscale : IsPLHomeomorphOn (fun s : ℝ => 2 * s) H J := by
    have hh := isPLHomeomorphOn_mul_add_Icc (m := 2) (c := 0)
      (a := -(1 / 2)) (b := 1 / 2) (a' := -1) (b' := 1)
      (by norm_num) (by norm_num) (by norm_num)
    exact hh.congr (fun s _ => by change 2 * s = 2 * s + 0; rw [add_zero])
  let m : ℝ → ℝ := fun s => b (2 * s)
  have hm : IsPLHomeomorphOn m H (Icc (b (-1)) (b 1)) := by
    rw [← hAeq]
    exact hscale.trans hb
  have hmm : m (-(1 / 2)) = b (-1) := by
    change b (2 * (-(1 / 2 : ℝ))) = b (-1)
    rw [show (2 : ℝ) * (-(1 / 2)) = -1 by norm_num]
  have hmp : m (1 / 2) = b 1 := by
    change b (2 * (1 / 2 : ℝ)) = b 1
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]
  obtain ⟨l, hl, hlm, hlp⟩ := exists_isPLHomeomorphOn_Icc_map_endpoints
    (show (-1 : ℝ) < -(1 / 2) from by norm_num) hbm.1
  obtain ⟨r, hr, hrm, hrp⟩ := exists_isPLHomeomorphOn_Icc_map_endpoints
    (show (1 / 2 : ℝ) < 1 from by norm_num) hbp.2
  have hcompatLM : EqOn l m (Icc (-1 : ℝ) (-(1 / 2)) ∩ H) := by
    intro x hx
    have he : x = -(1 / 2 : ℝ) := le_antisymm hx.1.2 hx.2.1
    rw [he, hlp, hmm]
  have hmeetLM : SurjOn l (Icc (-1 : ℝ) (-(1 / 2)) ∩ H)
      (Icc (-1 : ℝ) (b (-1)) ∩ Icc (b (-1)) (b 1)) := by
    intro y hy
    have he : y = b (-1) := le_antisymm hy.1.2 hy.2.1
    exact ⟨-(1 / 2), ⟨by norm_num, by norm_num⟩, hlp.trans he.symm⟩
  obtain ⟨lm, hlmMap, hlml, hlmm⟩ := exists_isPLHomeomorphOn_union
    isHPolytope_Icc.isPolyhedron isHPolytope_Icc.isPolyhedron hl hm hcompatLM hmeetLM
  have hdomainLM : Icc (-1 : ℝ) (-(1 / 2)) ∪ H = Icc (-1 : ℝ) (1 / 2) :=
    Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
  have htargetLM : Icc (-1 : ℝ) (b (-1)) ∪ Icc (b (-1)) (b 1) =
      Icc (-1 : ℝ) (b 1) := Icc_union_Icc_eq_Icc hbm.1.le (hbm0.trans hbp0).le
  rw [hdomainLM, htargetLM] at hlmMap
  have hlmhalf : lm (1 / 2) = b 1 := (hlmm (by norm_num)).trans hmp
  have hcompat : EqOn lm r (Icc (-1 : ℝ) (1 / 2) ∩ Icc (1 / 2 : ℝ) 1) := by
    intro x hx
    have he : x = (1 / 2 : ℝ) := le_antisymm hx.1.2 hx.2.1
    rw [he, hlmhalf, hrm]
  have hmeet : SurjOn lm (Icc (-1 : ℝ) (1 / 2) ∩ Icc (1 / 2 : ℝ) 1)
      (Icc (-1 : ℝ) (b 1) ∩ Icc (b 1) 1) := by
    intro y hy
    have he : y = b 1 := le_antisymm hy.1.2 hy.2.1
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hlmhalf.trans he.symm⟩
  obtain ⟨u, hu, hulm, hur⟩ := exists_isPLHomeomorphOn_union
    isHPolytope_Icc.isPolyhedron isHPolytope_Icc.isPolyhedron
    hlmMap hr hcompat hmeet
  rw [Icc_union_Icc_eq_Icc (by norm_num : (-1 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1),
    Icc_union_Icc_eq_Icc (by linarith : (-1 : ℝ) ≤ b 1) hbp.2.le] at hu
  have hum : EqOn u m H := fun x hx =>
    (hulm ⟨(by linarith [hx.1]), hx.2⟩).trans (hlmm hx)
  refine ⟨u, hu, ?_, ?_, ?_, ?_⟩
  · exact (hulm (by norm_num)).trans ((hlml (by norm_num)).trans hlm)
  · have hh := hum (show (0 : ℝ) ∈ H from by norm_num)
    change u 0 = b (2 * 0) at hh
    rw [mul_zero, hb0] at hh
    exact hh
  · exact (hur (by norm_num)).trans hrp
  · exact hum.image_eq.trans (hm.image_eq.trans hAeq.symm)

/-- The original embedded interval, with either parameter direction,
is represented by a central subinterval of a positive self-map. -/
theorem exists_extension
    {w : ℝ → ℝ}
    (hw : IsPLHomeomorphOn w (Icc (-1 : ℝ) 1) (w '' Icc (-1 : ℝ) 1))
    (hw0 : w 0 = 0) (hwin : MapsTo w (Icc (-1 : ℝ) 1) (Ioo (-1 : ℝ) 1)) :
    ∃ u : ℝ → ℝ, IsPLHomeomorphOn u (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) ∧
      u (-1) = -1 ∧ u 0 = 0 ∧ u 1 = 1 ∧
      u '' Icc (-(1 / 2 : ℝ)) (1 / 2) = w '' Icc (-1 : ℝ) 1 := by
  obtain ⟨b, hb, hb0, hmono⟩ := exists_increasing_parameter hw hw0
  exact extend_increasing hb hb0 hmono (image_subset_iff.mpr hwin)

end RauzyN4.IntervalLocalEmbeddingExtension

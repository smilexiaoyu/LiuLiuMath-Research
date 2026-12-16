import RauzyN4.FrozenSameKernelHomotopyGoal

noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.CompactWholeMapHomotopy
open R148ActualEuclideanBoundarySphere R148ActualClosedSideANE SameKernelHomotopyGoal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

/-- A single ambient neighborhood and retraction control the WHOLE compact
reference image. Straight segments are retracted into the fixed K ∩ O. -/
theorem compact_whole_map_homotopy : CompactWholeMapHomotopyGoal := by
  intro K hret O hO C hC hCKO
  obtain ⟨R, hR, hKR, r, hr⟩ := hret
  let V : Set R := (fun z => (r z : Space3)) ⁻¹' O
  have hV : IsOpen V := hO.preimage (continuous_subtype_val.comp r.continuous)
  let W : Set Space3 := Subtype.val '' V
  have hW : IsOpen W := hR.isOpenEmbedding_subtypeVal.isOpenMap _ hV
  have hCW : C ⊆ W := by
    intro x hx
    let xK : K := ⟨x, (hCKO hx).1⟩
    refine ⟨⟨x, hKR xK⟩, ?_, rfl⟩
    change (r ⟨x, hKR xK⟩ : Space3) ∈ O
    have hfix : (r ⟨x, hKR xK⟩ : Space3) = x := congrArg Subtype.val (hr xK)
    exact hfix.symm ▸ (hCKO hx).2
  obtain ⟨δ, hδ, hδW⟩ := hC.exists_thickening_subset_open hW hCW
  refine ⟨δ, hδ, ?_⟩
  intro X _ f g hf hdist
  let seg : C(unitInterval × X, Space3) :=
    ⟨fun z => (1 - (z.1 : ℝ)) • (f z.2 : Space3) + (z.1 : ℝ) • (g z.2 : Space3), by
      fun_prop⟩
  have hseg (z : unitInterval × X) : seg z ∈ W := by
    apply hδW
    apply Metric.ball_subset_thickening (hf z.2) δ
    rw [Metric.mem_ball, dist_eq_norm]
    have heq : seg z - (f z.2 : Space3) =
        (z.1 : ℝ) • ((g z.2 : Space3) - (f z.2 : Space3)) := by
      dsimp only [seg, ContinuousMap.coe_mk]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [heq, norm_smul, Real.norm_of_nonneg z.1.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) z.1.property.2).trans_lt
      (by simpa only [dist_eq_norm] using hdist z.2)
  have hWR : W ⊆ R := by
    rintro y ⟨z, hz, rfl⟩
    exact z.property
  let toR : C(unitInterval × X, R) :=
    ⟨fun z => ⟨seg z, hWR (hseg z)⟩, seg.continuous.subtype_mk _⟩
  have hrO (z : unitInterval × X) : (r (toR z) : Space3) ∈ O := by
    obtain ⟨y, hy, he⟩ := hseg z
    have hyR : y = toR z := Subtype.ext he
    exact hyR ▸ hy
  let H : f.Homotopy g :=
    { toFun := fun z => ⟨(r (toR z)).val, (r (toR z)).property, hrO z⟩
      continuous_toFun :=
        (continuous_subtype_val.comp (r.continuous.comp toR.continuous)).subtype_mk _
      map_zero_left := by
        intro x
        apply Subtype.ext
        have he : toR (0,x) = ⟨(f x : Space3), hKR ⟨f x, (f x).property.1⟩⟩ := by
          apply Subtype.ext
          simp [toR, seg]
        change (r (toR (0,x)) : Space3) = (f x : Space3)
        rw [he]
        exact congrArg Subtype.val (hr ⟨f x, (f x).property.1⟩)
      map_one_left := by
        intro x
        apply Subtype.ext
        have he : toR (1,x) = ⟨(g x : Space3), hKR ⟨g x, (g x).property.1⟩⟩ := by
          apply Subtype.ext
          simp [toR, seg]
        change (r (toR (1,x)) : Space3) = (g x : Space3)
        rw [he]
        exact congrArg Subtype.val (hr ⟨g x, (g x).property.1⟩) }
  refine ⟨H, ?_⟩
  intro t x hfg
  apply Subtype.ext
  have he : toR (t,x) = ⟨(f x : Space3), hKR ⟨f x, (f x).property.1⟩⟩ := by
    apply Subtype.ext
    change (1 - (t : ℝ)) • (f x : Space3) + (t : ℝ) • (g x : Space3) = (f x : Space3)
    rw [← hfg, ← add_smul, sub_add_cancel, one_smul]
  change (r (toR (t,x)) : Space3) = (f x : Space3)
  rw [he]
  exact congrArg Subtype.val (hr ⟨f x, (f x).property.1⟩)

theorem original_frozen_goal : CompactWholeMapHomotopyGoal := compact_whole_map_homotopy
end RauzyN4.CompactWholeMapHomotopy

import RauzyN4.PinnedLoopCompatible

/-!
Source gluing and actual target pasting for returning-arc surgery.
The source construction is independent of a target map.  The target
map is used only on its actual polyhedral domain, so a cap added to
the source never requires an extension of a nontrivial target loop.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ReturningArcPLPasting

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Glue the actual source disks along the specified actual PL arc.
The pointwise seam identification is retained in the conclusion. -/
theorem exists_source_glue
    {U V A B : Set Plane} (hU : IsPLBall 2 U) (hV : IsPLBall 2 V)
    (hA : IsPLBall 1 A) {a₀ a₁ : Plane}
    (hAarc : Schoenflies.IsArcBetween A a₀ a₁) (hAfront : A ⊆ frontier U)
    {g : Plane → Plane} (hg : IsPLHomeomorphOn g A B) (hBfront : B ⊆ frontier V) :
    ∃ (P Q : Set Plane) (f₁ f₂ : Plane → Plane),
      IsPLBall 2 P ∧ IsPLBall 2 Q ∧ IsPLBall 2 (P ∪ Q) ∧
      IsPLBall 1 (P ∩ Q) ∧ P ∩ Q ⊆ frontier P ∧ P ∩ Q ⊆ frontier Q ∧
      IsPLHomeomorphOn f₁ P U ∧ IsPLHomeomorphOn f₂ Q V ∧
      EqOn f₂ (g ∘ f₁) (P ∩ Q) ∧
      f₁ '' (P ∩ Q) = A ∧ f₂ '' (P ∩ Q) = B ∧
      ∃ (p q : Plane) (R T : Set Plane),
        Schoenflies.IsCutPair (frontier P) p q (P ∩ Q) R ∧
        Schoenflies.IsCutPair (frontier Q) p q (P ∩ Q) T ∧
        IsPLBall 1 R ∧ IsPLBall 1 T ∧ frontier (P ∪ Q) = R ∪ T ∧
        f₁ p = a₀ ∧ f₁ q = a₁ ∧ f₂ p = g a₀ ∧ f₂ q = g a₁ := by
  obtain ⟨K, L, hKfin, hLfin, hK, hL, hKL, p, q, hpq, hinter, hSK, hSL⟩ :=
    exists_isPLBall_pair_with_segment_inter
  letI : Finite K.faces := hKfin.to_subtype
  letI : Finite L.faces := hLfin.to_subtype
  let S := segment ℝ p q
  have hS : IsPLBall 1 S := isPLBall_segment hpq
  have hSarc : Schoenflies.IsArcBetween S p q := Schoenflies.isArcBetween_segment hpq
  obtain ⟨a, ha, ha₀, ha₁⟩ :=
    exists_isPLHomeomorphOn_of_isArcBetween hS hA hSarc hAarc
  have hSfrontK : S ⊆ frontier K.space := by
    rw [← boundaryComplex_space_eq_of_isPLBall_of_frontier K hK hK.isPLSphere_frontier rfl]
    exact hSK
  have hSfrontL : S ⊆ frontier L.space := by
    rw [← boundaryComplex_space_eq_of_isPLBall_of_frontier L hL hL.isPLSphere_frontier rfl]
    exact hSL
  obtain ⟨b₁, hb₁, hb₁a⟩ := exists_isPLHomeomorphOn_eqOn_arc_of_isPLSphere_one
    hK.isPLSphere_frontier hU.isPLSphere_frontier hSarc hSfrontK ha hAfront
  obtain ⟨f₁, hf₁, hf₁b⟩ := exists_isPLHomeomorphOn_of_frontier hK hU hb₁
  have hf₁a : EqOn f₁ a S := (hf₁b.mono hSfrontK).trans hb₁a
  have hga : IsPLHomeomorphOn (g ∘ a) S B := ha.trans hg
  obtain ⟨b₂, hb₂, hb₂ga⟩ := exists_isPLHomeomorphOn_eqOn_arc_of_isPLSphere_one
    hL.isPLSphere_frontier hV.isPLSphere_frontier hSarc hSfrontL hga hBfront
  obtain ⟨f₂, hf₂, hf₂b⟩ := exists_isPLHomeomorphOn_of_frontier hL hV hb₂
  have hf₂ga : EqOn f₂ (g ∘ a) S := (hf₂b.mono hSfrontL).trans hb₂ga
  have hf₂f₁ : EqOn f₂ (g ∘ f₁) S := by
    intro x hx
    exact (hf₂ga hx).trans (congrArg g (hf₁a hx).symm)
  refine ⟨K.space, L.space, f₁, f₂, hK, hL, hKL, hinter.symm ▸ hS,
    ?_, ?_, hf₁, hf₂, hinter.symm ▸ hf₂f₁, ?_, ?_, ?_⟩
  · rw [hinter]
    exact hSfrontK
  · rw [hinter]
    exact hSfrontL
  · rw [hinter]
    exact (Set.image_congr hf₁a).trans ha.image_eq
  · rw [hinter]
    exact (Set.image_congr hf₂ga).trans hga.image_eq
  · obtain ⟨R, T, hcutK, hcutL, hR, hT, hfront⟩ :=
      exists_complementary_frontier_arcs_of_isPLBall_union_between hK hL
        (hinter.symm ▸ hS) (by rw [hinter]; exact hSarc)
        (hinter.symm ▸ hSfrontK) (hinter.symm ▸ hSfrontL)
    refine ⟨p, q, R, T, hcutK, hcutL, hR, hT, hfront, ?_, ?_, ?_, ?_⟩
    · exact (hf₁a hSarc.left_mem).trans ha₀
    · exact (hf₁a hSarc.right_mem).trans ha₁
    · exact (hf₂ga hSarc.left_mem).trans (congrArg g ha₀)
    · exact (hf₂ga hSarc.right_mem).trans (congrArg g ha₁)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pulling back the part of an actual target-map domain through a
source disk chart produces an actual polyhedron. -/
theorem isPolyhedron_chart_domain
    {P U Z : Set Plane} {a : Plane → Plane}
    (ha : IsPLHomeomorphOn a P U) (hU : IsPolyhedron U) (hZ : IsPolyhedron Z) :
    IsPolyhedron (P ∩ a ⁻¹' Z) := by
  have h := ha.isPolyhedron_preimage (hU.inter hZ) inter_subset_left
  have heq : P ∩ a ⁻¹' (U ∩ Z) = P ∩ a ⁻¹' Z := by
    ext x
    exact ⟨fun hx => ⟨hx.1, hx.2.2⟩,
      fun hx => ⟨hx.1, ha.bijOn.mapsTo hx.1, hx.2⟩⟩
  rwa [heq] at h

/-- Paste the original target map only where its original domain is
present.  No value on an added source cap is assumed or used. -/
theorem exists_partial_target_pasting
    {P Q U V A B Z : Set Plane} {a b g : Plane → Plane}
    (hU : IsPolyhedron U) (hV : IsPolyhedron V) (hZ : IsPolyhedron Z)
    (ha : IsPLHomeomorphOn a P U) (hb : IsPLHomeomorphOn b Q V)
    (hseam : EqOn b (g ∘ a) (P ∩ Q))
    (ha_seam : a '' (P ∩ Q) = A) (hb_seam : b '' (P ∩ Q) = B)
    (hAZ : A ⊆ Z) (hBZ : B ⊆ Z)
    {f : Plane → F} (hf : IsPiecewiseAffineOn f Z) (hmatch : EqOn f (f ∘ g) A) :
    ∃ H : Plane → F,
      IsPolyhedron (P ∩ a ⁻¹' Z) ∧ IsPolyhedron (Q ∩ b ⁻¹' Z) ∧
      (P ∩ a ⁻¹' Z) ∩ (Q ∩ b ⁻¹' Z) = P ∩ Q ∧
      IsPiecewiseAffineOn H ((P ∩ a ⁻¹' Z) ∪ (Q ∩ b ⁻¹' Z)) ∧
      EqOn H (f ∘ a) (P ∩ a ⁻¹' Z) ∧ EqOn H (f ∘ b) (Q ∩ b ⁻¹' Z) ∧
      H '' ((P ∩ a ⁻¹' Z) ∪ (Q ∩ b ⁻¹' Z)) = f '' ((U ∪ V) ∩ Z) := by
  let P₀ := P ∩ a ⁻¹' Z
  let Q₀ := Q ∩ b ⁻¹' Z
  have hP₀ : IsPolyhedron P₀ := isPolyhedron_chart_domain ha hU hZ
  have hQ₀ : IsPolyhedron Q₀ := isPolyhedron_chart_domain hb hV hZ
  have hmeet : P₀ ∩ Q₀ = P ∩ Q := by
    apply Subset.antisymm
    · exact fun _ hx => ⟨hx.1.1, hx.2.1⟩
    · intro x hx
      exact ⟨⟨hx.1, hAZ (ha_seam.subset ⟨x, hx, rfl⟩)⟩,
        hx.2, hBZ (hb_seam.subset ⟨x, hx, rfl⟩)⟩
  have hcompat : EqOn (f ∘ a) (f ∘ b) (P₀ ∩ Q₀) := by
    intro x hx
    have hxs : x ∈ P ∩ Q := hmeet.subset hx
    change f (a x) = f (b x)
    rw [hseam hxs]
    exact hmatch (ha_seam.subset ⟨x, hxs, rfl⟩)
  let H := P₀.piecewise (f ∘ a) (f ∘ b)
  have hleft : EqOn H (f ∘ a) P₀ := P₀.piecewise_eqOn _ _
  have hright : EqOn H (f ∘ b) Q₀ := by
    intro x hx
    by_cases hxP : x ∈ P₀
    · exact (hleft hxP).trans (hcompat ⟨hxP, hx⟩)
    · exact P₀.piecewise_eq_of_notMem _ _ hxP
  have hHleft : IsPiecewiseAffineOn H P₀ :=
    (hf.comp ha.isPiecewiseAffineOn).congr hleft
  have hHright : IsPiecewiseAffineOn H Q₀ :=
    (hf.comp hb.isPiecewiseAffineOn).congr hright
  refine ⟨H, hP₀, hQ₀, hmeet,
    hHleft.union_of_isClosed hHright hP₀.isClosed hQ₀.isClosed,
    hleft, hright, ?_⟩
  apply Subset.antisymm
  · rintro y ⟨x, hxP | hxQ, rfl⟩
    · exact ⟨a x, ⟨Or.inl (ha.bijOn.mapsTo hxP.1), hxP.2⟩, (hleft hxP).symm⟩
    · exact ⟨b x, ⟨Or.inr (hb.bijOn.mapsTo hxQ.1), hxQ.2⟩, (hright hxQ).symm⟩
  · rintro y ⟨x, ⟨hxU | hxV, hxZ⟩, rfl⟩
    · obtain ⟨z, hzP, hzx⟩ := ha.bijOn.surjOn hxU
      have hz : z ∈ P₀ := by
        refine ⟨hzP, ?_⟩
        change a z ∈ Z
        exact hzx.symm ▸ hxZ
      exact ⟨z, Or.inl hz, (hleft hz).trans (congrArg f hzx)⟩
    · obtain ⟨z, hzQ, hzx⟩ := hb.bijOn.surjOn hxV
      have hz : z ∈ Q₀ := by
        refine ⟨hzQ, ?_⟩
        change b z ∈ Z
        exact hzx.symm ▸ hxZ
      exact ⟨z, Or.inr hz, (hright hz).trans (congrArg f hzx)⟩

end RauzyN4.ReturningArcPLPasting

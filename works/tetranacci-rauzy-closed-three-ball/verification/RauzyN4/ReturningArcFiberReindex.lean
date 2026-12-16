import RauzyN4.ReturningArcAnnularMap

/-!
The actual double cross-regluing has a pointwise reindexing onto the
old partial source.  The reindexing need not be continuous: it chooses
the old A sheet at the first seam and the old C sheet at the second.
It is an actual bijection and preserves every target value.  Thus all
fiber cardinalities and the double-point set are derived from the old
map, before the subsequent geometric tube resolution.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ReturningArcFiberReindex

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open RauzyN4.ReturningArcCrossGlue RauzyN4.ReturningArcHolePreservation
open RauzyN4.ReturningArcAnnularMap RauzyN4.ReturningAnnulusSource
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

def reindex {U₁ U₂ U₃ A C : Set Plane} {g : Plane → Plane}
    (R : SourceData U₁ U₂ U₃ A C g) (x : Plane) : Plane :=
  if x ∈ R.Q' then R.f₃ x else
    if R.h x ∈ R.P then R.f₁ (R.h x) else R.f₂ (R.h x)

variable {U₁ U₂ U₃ A C Z : Set Plane} {g : Plane → Plane}

private theorem not_right_of_left (R : SourceData U₁ U₂ U₃ A C g)
    {x : Plane} (hx : x ∈ R.P') (hhx : R.h x ∈ R.P) : x ∉ R.Q' := by
  intro hxQ
  have ha := R.final_left_image.subset ⟨x, ⟨hx, hxQ⟩, rfl⟩
  exact disjoint_left.mp R.remaining_disjoint ha ⟨hhx, R.remaining_subset ha⟩

private theorem middle_avoids (R : SourceData U₁ U₂ U₃ A C g)
    {x : Plane} (hx : x ∈ R.P') (hxQ : x ∉ R.Q')
    (hhxQ : R.h x ∈ R.Q) (hhxP : R.h x ∉ R.P) :
    R.f₂ (R.h x) ∉ A ∪ C := by
  rintro (ha | hc)
  · obtain ⟨q, hq, hqx⟩ := R.remaining_map.bijOn.surjOn ha
    have hqh : q = R.h x :=
      R.map_middle.bijOn.injOn (R.remaining_subset hq) hhxQ hqx
    have hhA : R.h x ∈ R.A' := hqh ▸ hq
    obtain ⟨y, hy, hyx⟩ := R.final_left_image.symm.subset hhA
    exact hxQ ((R.map_first.bijOn.injOn hy.1 hx hyx) ▸ hy.2)
  · obtain ⟨q, hq, hqx⟩ := R.first_right_image.symm.subset hc
    exact hhxP ((R.map_middle.bijOn.injOn hq.2 hhxQ hqx) ▸ hq.1)

private theorem reindex_right (R : SourceData U₁ U₂ U₃ A C g)
    {x : Plane} (hx : x ∈ R.Q') : reindex R x = R.f₃ x := by
  rw [reindex, if_pos hx]

private theorem reindex_left (R : SourceData U₁ U₂ U₃ A C g)
    {x : Plane} (hxQ : x ∉ R.Q') (hhx : R.h x ∈ R.P) :
    reindex R x = R.f₁ (R.h x) := by
  rw [reindex, if_neg hxQ, if_pos hhx]

private theorem reindex_middle (R : SourceData U₁ U₂ U₃ A C g)
    {x : Plane} (hxQ : x ∉ R.Q') (hhx : R.h x ∉ R.P) :
    reindex R x = R.f₂ (R.h x) := by
  rw [reindex, if_neg hxQ, if_neg hhx]

/-- The reindexing is bijective on the entire source disk used to
organize the cuts.  This assertion uses no target map on that disk. -/
theorem reindex_bijOn_full (R : SourceData U₁ U₂ U₃ A C g)
    (h₁₂ : U₁ ∩ U₂ = A) (h₂₃ : U₂ ∩ U₃ = C) (h₁₃ : Disjoint U₁ U₃) :
    BijOn (reindex R) (R.P' ∪ R.Q') (U₁ ∪ U₂ ∪ U₃) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    by_cases hxQ : x ∈ R.Q'
    · rw [reindex_right R hxQ]
      exact Or.inr (R.map_right.bijOn.mapsTo hxQ)
    · have hxP := hx.resolve_right hxQ
      by_cases hhxP : R.h x ∈ R.P
      · rw [reindex_left R hxQ hhxP]
        exact Or.inl (Or.inl (R.map_left.bijOn.mapsTo hhxP))
      · rw [reindex_middle R hxQ hhxP]
        exact Or.inl (Or.inr (R.map_middle.bijOn.mapsTo
          ((R.map_first.bijOn.mapsTo hxP).resolve_left hhxP)))
  · intro x hx y hy hxy
    by_cases hxQ : x ∈ R.Q'
    · by_cases hyQ : y ∈ R.Q'
      · rw [reindex_right R hxQ, reindex_right R hyQ] at hxy
        exact R.map_right.bijOn.injOn hxQ hyQ hxy
      · have hyP := hy.resolve_right hyQ
        by_cases hhyP : R.h y ∈ R.P
        · rw [reindex_right R hxQ, reindex_left R hyQ hhyP] at hxy
          exact (disjoint_left.mp h₁₃ (R.map_left.bijOn.mapsTo hhyP)
            (hxy ▸ R.map_right.bijOn.mapsTo hxQ)).elim
        · have hhyQ := (R.map_first.bijOn.mapsTo hyP).resolve_left hhyP
          rw [reindex_right R hxQ, reindex_middle R hyQ hhyP] at hxy
          exact (middle_avoids R hyP hyQ hhyQ hhyP
            (Or.inr (h₂₃.subset ⟨R.map_middle.bijOn.mapsTo hhyQ,
              hxy ▸ R.map_right.bijOn.mapsTo hxQ⟩))).elim
    · have hxP := hx.resolve_right hxQ
      by_cases hhxP : R.h x ∈ R.P
      · by_cases hyQ : y ∈ R.Q'
        · rw [reindex_left R hxQ hhxP, reindex_right R hyQ] at hxy
          exact (disjoint_left.mp h₁₃ (R.map_left.bijOn.mapsTo hhxP)
            (hxy.symm ▸ R.map_right.bijOn.mapsTo hyQ)).elim
        · have hyP := hy.resolve_right hyQ
          by_cases hhyP : R.h y ∈ R.P
          · rw [reindex_left R hxQ hhxP, reindex_left R hyQ hhyP] at hxy
            exact R.map_first.bijOn.injOn hxP hyP
              (R.map_left.bijOn.injOn hhxP hhyP hxy)
          · have hhyQ := (R.map_first.bijOn.mapsTo hyP).resolve_left hhyP
            rw [reindex_left R hxQ hhxP, reindex_middle R hyQ hhyP] at hxy
            exact (middle_avoids R hyP hyQ hhyQ hhyP
              (Or.inl (h₁₂.subset ⟨hxy ▸ R.map_left.bijOn.mapsTo hhxP,
                R.map_middle.bijOn.mapsTo hhyQ⟩))).elim
      · have hhxQ := (R.map_first.bijOn.mapsTo hxP).resolve_left hhxP
        by_cases hyQ : y ∈ R.Q'
        · rw [reindex_middle R hxQ hhxP, reindex_right R hyQ] at hxy
          exact (middle_avoids R hxP hxQ hhxQ hhxP
            (Or.inr (h₂₃.subset ⟨R.map_middle.bijOn.mapsTo hhxQ,
              hxy.symm ▸ R.map_right.bijOn.mapsTo hyQ⟩))).elim
        · have hyP := hy.resolve_right hyQ
          by_cases hhyP : R.h y ∈ R.P
          · rw [reindex_middle R hxQ hhxP, reindex_left R hyQ hhyP] at hxy
            exact (middle_avoids R hxP hxQ hhxQ hhxP
              (Or.inl (h₁₂.subset ⟨hxy.symm ▸ R.map_left.bijOn.mapsTo hhyP,
                R.map_middle.bijOn.mapsTo hhxQ⟩))).elim
          · have hhyQ := (R.map_first.bijOn.mapsTo hyP).resolve_left hhyP
            rw [reindex_middle R hxQ hhxP, reindex_middle R hyQ hhyP] at hxy
            exact R.map_first.bijOn.injOn hxP hyP
              (R.map_middle.bijOn.injOn hhxQ hhyQ hxy)
  · intro z hz
    by_cases hz₃ : z ∈ U₃
    · obtain ⟨x, hx, hfx⟩ := R.map_right.bijOn.surjOn hz₃
      exact ⟨x, Or.inr hx, (reindex_right R hx).trans hfx⟩
    · by_cases hz₁ : z ∈ U₁
      · obtain ⟨q, hq, hfq⟩ := R.map_left.bijOn.surjOn hz₁
        obtain ⟨x, hx, hhx⟩ := R.map_first.bijOn.surjOn (Or.inl hq)
        have hhP : R.h x ∈ R.P := hhx.symm ▸ hq
        exact ⟨x, Or.inl hx,
          (reindex_left R (not_right_of_left R hx hhP) hhP).trans
            ((congrArg R.f₁ hhx).trans hfq)⟩
      · have hz₂ : z ∈ U₂ := (hz.resolve_right hz₃).resolve_left hz₁
        obtain ⟨q, hq, hfq⟩ := R.map_middle.bijOn.surjOn hz₂
        have hqP : q ∉ R.P := by
          intro hqP
          have hzC : z ∈ C := hfq ▸ R.first_right_image.subset ⟨q, ⟨hqP, hq⟩, rfl⟩
          exact hz₃ (h₂₃.symm.subset hzC).2
        obtain ⟨x, hx, hhx⟩ := R.map_first.bijOn.surjOn (Or.inr hq)
        have hhP : R.h x ∉ R.P := fun h => hqP (hhx ▸ h)
        have hxQ : x ∉ R.Q' := by
          intro hxQ
          have hhA := R.final_left_image.subset ⟨x, ⟨hx, hxQ⟩, rfl⟩
          have hzA : z ∈ A := ((congrArg R.f₂ hhx).trans hfq) ▸
            R.remaining_map.bijOn.mapsTo hhA
          exact hz₁ (h₁₂.symm.subset hzA).1
        exact ⟨x, Or.inl hx,
          (reindex_middle R hxQ hhP).trans ((congrArg R.f₂ hhx).trans hfq)⟩

theorem finalDomain_eq_reindex_preimage (R : SourceData U₁ U₂ U₃ A C g)
    (hAZ : A ⊆ Z) (hCZ : C ⊆ Z) :
    finalDomain R Z = (R.P' ∪ R.Q') ∩ reindex R ⁻¹' Z := by
  ext x
  constructor
  · intro hx
    have hxfull : x ∈ R.P' ∪ R.Q' := by
      rcases hx with hx | hx
      · exact Or.inl hx.1
      · exact Or.inr hx.1
    refine ⟨hxfull, ?_⟩
    change reindex R x ∈ Z
    by_cases hxQ : x ∈ R.Q'
    · rw [reindex_right R hxQ]
      rcases hx with hx | hx
      · exact hCZ (R.final_right_image.subset ⟨x, ⟨hx.1, hxQ⟩, rfl⟩)
      · exact hx.2
    · have hxP := hxfull.resolve_right hxQ
      rcases hx with hx | hx
      · by_cases hhP : R.h x ∈ R.P
        · rw [reindex_left R hxQ hhP]
          rcases hx.2 with hh | hh
          · exact hh.2
          · exact hAZ (R.first_left_image.subset ⟨R.h x, ⟨hhP, hh.1⟩, rfl⟩)
        · rw [reindex_middle R hxQ hhP]
          exact ((show R.h x ∈ firstDomain R Z from hx.2).resolve_left
            (fun h => hhP h.1)).2
      · exact (hxQ hx.1).elim
  · rintro ⟨hx, hz⟩
    change reindex R x ∈ Z at hz
    by_cases hxQ : x ∈ R.Q'
    · rw [reindex_right R hxQ] at hz
      exact Or.inr ⟨hxQ, hz⟩
    · have hxP := hx.resolve_right hxQ
      by_cases hhP : R.h x ∈ R.P
      · rw [reindex_left R hxQ hhP] at hz
        exact Or.inl ⟨hxP, Or.inl ⟨hhP, hz⟩⟩
      · rw [reindex_middle R hxQ hhP] at hz
        have hhQ := (R.map_first.bijOn.mapsTo hxP).resolve_left hhP
        exact Or.inl ⟨hxP, Or.inr ⟨hhQ, hz⟩⟩

/-- The actual partial source, including its puncture, is reindexed
without choosing any value of the original map on the omitted cap. -/
theorem reindex_bijOn (R : SourceData U₁ U₂ U₃ A C g)
    (h₁₂ : U₁ ∩ U₂ = A) (h₂₃ : U₂ ∩ U₃ = C) (h₁₃ : Disjoint U₁ U₃)
    (hZ : Z ⊆ U₁ ∪ U₂ ∪ U₃) (hAZ : A ⊆ Z) (hCZ : C ⊆ Z) :
    BijOn (reindex R) (finalDomain R Z) Z := by
  have hb := reindex_bijOn_full R h₁₂ h₂₃ h₁₃
  have heq := finalDomain_eq_reindex_preimage R hAZ hCZ
  refine ⟨fun _ hx => (heq.subset hx).2,
    hb.injOn.mono (fun _ hx => (heq.subset hx).1), ?_⟩
  intro z hz
  obtain ⟨x, hx, hxz⟩ := hb.surjOn (hZ hz)
  refine ⟨x, heq.symm.subset ⟨hx, ?_⟩, hxz⟩
  change reindex R x ∈ Z
  exact hxz.symm ▸ hz

variable {F : Type*}

theorem target_eq_reindex (R : SourceData U₁ U₂ U₃ A C g)
    (hAZ : A ⊆ Z) (hCZ : C ⊆ Z) {f H G : Plane → F}
    (hH₁ : EqOn H (f ∘ R.f₁) (R.P ∩ R.f₁ ⁻¹' Z))
    (hH₂ : EqOn H (f ∘ R.f₂) (R.Q ∩ R.f₂ ⁻¹' Z))
    (hG₁ : EqOn G (H ∘ R.h) (R.P' ∩ R.h ⁻¹' firstDomain R Z))
    (hG₂ : EqOn G (f ∘ R.f₃) (R.Q' ∩ R.f₃ ⁻¹' Z)) :
    EqOn G (f ∘ reindex R) (finalDomain R Z) := by
  intro x hx
  have hx' := (finalDomain_eq_reindex_preimage R hAZ hCZ).subset hx
  have hz : reindex R x ∈ Z := hx'.2
  change G x = f (reindex R x)
  by_cases hxQ : x ∈ R.Q'
  · rw [reindex_right R hxQ] at hz ⊢
    exact hG₂ ⟨hxQ, hz⟩
  · have hxP := hx'.1.resolve_right hxQ
    by_cases hhP : R.h x ∈ R.P
    · rw [reindex_left R hxQ hhP] at hz ⊢
      exact (hG₁ ⟨hxP, Or.inl ⟨hhP, hz⟩⟩).trans (hH₁ ⟨hhP, hz⟩)
    · have hhQ := (R.map_first.bijOn.mapsTo hxP).resolve_left hhP
      rw [reindex_middle R hxQ hhP] at hz ⊢
      exact (hG₁ ⟨hxP, Or.inr ⟨hhQ, hz⟩⟩).trans (hH₂ ⟨hhQ, hz⟩)

theorem fiber_encard_eq_of_bijOn
    {X Y W : Type*} {P : Set X} {Q : Set Y} {r : X → Y} {f : Y → W} {k : X → W}
    (hr : BijOn r P Q) (heq : EqOn k (f ∘ r) P) (y : W) :
    (P ∩ k ⁻¹' {y}).encard = (Q ∩ f ⁻¹' {y}).encard := by
  have hi : r '' (P ∩ k ⁻¹' {y}) = Q ∩ f ⁻¹' {y} := by
    ext z
    constructor
    · rintro ⟨x, ⟨hx, hxy⟩, rfl⟩
      exact ⟨hr.mapsTo hx, (heq hx).symm.trans hxy⟩
    · rintro ⟨hz, hzy⟩
      obtain ⟨x, hx, hxz⟩ := hr.surjOn hz
      refine ⟨x, ⟨hx, ?_⟩, hxz⟩
      change k x = y
      exact (heq hx).trans ((congrArg f hxz).trans hzy)
  exact (hr.injOn.mono inter_subset_left).encard_image.symm.trans (congrArg Set.encard hi)

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The generated actual annulus preserves the complete old fiber
cardinality function and double locus.  No cardinality statement for
the generated map is an input. -/
theorem result_fibers_and_doublePoints
    {D : Set Plane} {κ : Source → Plane} {f : Plane → F}
    (T : Result D A C Z g κ f) (hZD : Z ⊆ D) (hAZ : A ⊆ Z) (hCZ : C ⊆ Z) :
    (∀ y, (annulus ∩ (T.G ∘ T.ψ) ⁻¹' {y}).encard = (Z ∩ f ⁻¹' {y}).encard) ∧
      doublePointSet (T.G ∘ T.ψ) annulus = doublePointSet f Z := by
  have hZ : Z ⊆ T.U₁ ∪ T.U₂ ∪ T.U₃ := hZD.trans T.cover.symm.subset
  have hr := reindex_bijOn T.source T.left_inter T.right_inter T.outside_disjoint hZ hAZ hCZ
  have heq := target_eq_reindex T.source hAZ hCZ
    T.first_left T.first_right T.final_left T.final_right
  constructor
  · intro y
    exact (fiber_encard_eq_of_bijOn T.parametrization.bijOn (fun _ _ => rfl) y).trans
      (fiber_encard_eq_of_bijOn hr heq y)
  · exact (doublePointSet_comp_of_bijOn T.parametrization.bijOn).trans
      ((doublePointSet_congr heq).trans (doublePointSet_comp_of_bijOn hr))

end RauzyN4.ReturningArcFiberReindex

import RauzyN4.ReturningArcFiberReindex
import RauzyN4.ReturningArcCleanLate

/-!
Normal crossings of the actual old annular map are transported through
the actual cross-regluing away from its selected branch.  The paid
off-cut PL source charts are used on auxiliary constant source cells;
the actual target map is never extended to the source cap.  Restricting
those PL charts back to the actual partial source handles the puncture.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ReturningArcNormalTransport

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

open RauzyN4.ReturningArcCrossGlue RauzyN4.ReturningArcHolePreservation
open RauzyN4.ReturningArcAnnularMap RauzyN4.ReturningAnnulusSource
open RauzyN4.ReturningArcFiberReindex
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {U₁ U₂ U₃ A C Z : Set Plane} {g : Plane → Plane}

def back (R : SourceData U₁ U₂ U₃ A C g) : Plane → Plane :=
  crossRegluedPullback R.P' R.P R.h R.f₁ R.f₂ R.f₃

def seams (R : SourceData U₁ U₂ U₃ A C g) : Set Plane :=
  (R.P' ∩ R.h ⁻¹' (R.P ∩ R.Q)) ∪ (R.P' ∩ R.Q')

theorem back_eq_pullback (R : SourceData U₁ U₂ U₃ A C g) :
    back R = ReturningArcCleanLate.pullback R := rfl

/-- Exactly the two new seams map to the old cuts under the
piecewise source pullback. -/
theorem back_mem_cuts_iff (R : SourceData U₁ U₂ U₃ A C g)
    (h₁₂ : U₁ ∩ U₂ = A) (h₂₃ : U₂ ∩ U₃ = C) (h₁₃ : Disjoint U₁ U₃)
    {x : Plane} (hx : x ∈ R.P' ∪ R.Q') : back R x ∈ A ∪ C ↔ x ∈ seams R := by
  have hAU₁ : A ⊆ U₁ := h₁₂.symm.subset.trans inter_subset_left
  have hCU₃ : C ⊆ U₃ := h₂₃.symm.subset.trans inter_subset_right
  by_cases hxP : x ∈ R.P'
  · by_cases hhP : R.h x ∈ R.P
    · have hv : back R x = R.f₁ (R.h x) := crossRegluedPullback_eq_left hxP hhP
      constructor
      · intro hcuts
        rw [hv] at hcuts
        rcases hcuts with hA | hC
        · obtain ⟨q, hq, hqx⟩ := R.first_left_image.symm.subset hA
          have heq := R.map_left.bijOn.injOn hq.1 hhP hqx
          have hh : R.h x ∈ R.P ∩ R.Q := heq ▸ hq
          exact Or.inl ⟨hxP, hh⟩
        · exact (disjoint_left.mp h₁₃ (R.map_left.bijOn.mapsTo hhP) (hCU₃ hC)).elim
      · intro hs
        rw [hv]
        rcases hs with hs | hs
        · exact Or.inl (R.first_left_image.subset ⟨R.h x, hs.2, rfl⟩)
        · have hhA := R.final_left_image.subset ⟨x, hs, rfl⟩
          exact (disjoint_left.mp R.remaining_disjoint hhA
            ⟨hhP, R.remaining_subset hhA⟩).elim
    · have hhQ := (R.map_first.bijOn.mapsTo hxP).resolve_left hhP
      have hv : back R x = R.f₂ (R.h x) := crossRegluedPullback_eq_middle hxP hhP
      constructor
      · intro hcuts
        rw [hv] at hcuts
        rcases hcuts with hA | hC
        · obtain ⟨q, hq, hqx⟩ := R.remaining_map.bijOn.surjOn hA
          have heq := R.map_middle.bijOn.injOn (R.remaining_subset hq) hhQ hqx
          obtain ⟨z, hz, hzx⟩ := R.final_left_image.symm.subset (heq ▸ hq)
          exact Or.inr ((R.map_first.bijOn.injOn hz.1 hxP hzx) ▸ hz)
        · obtain ⟨q, hq, hqx⟩ := R.first_right_image.symm.subset hC
          exact (hhP ((R.map_middle.bijOn.injOn hq.2 hhQ hqx) ▸ hq.1)).elim
      · intro hs
        rw [hv]
        rcases hs with hs | hs
        · exact (hhP hs.2.1).elim
        · exact Or.inl (R.remaining_map.bijOn.mapsTo
            (R.final_left_image.subset ⟨x, hs, rfl⟩))
  · have hxQ := hx.resolve_left hxP
    have hv : back R x = R.f₃ x := crossRegluedPullback_eq_right hxP
    constructor
    · intro hcuts
      rw [hv] at hcuts
      rcases hcuts with hA | hC
      · exact (disjoint_left.mp h₁₃ (hAU₁ hA) (R.map_right.bijOn.mapsTo hxQ)).elim
      · obtain ⟨q, hq, hqx⟩ := R.final_right_image.symm.subset hC
        exact (hxP ((R.map_right.bijOn.injOn hq.2 hxQ hqx) ▸ hq.1)).elim
    · intro hs
      rcases hs with hs | hs <;> exact (hxP hs.1).elim

theorem reindex_eq_back_off_cuts (R : SourceData U₁ U₂ U₃ A C g)
    (h₁₂ : U₁ ∩ U₂ = A) (h₂₃ : U₂ ∩ U₃ = C) (h₁₃ : Disjoint U₁ U₃)
    {x : Plane} (hx : x ∈ R.P' ∪ R.Q') (hoff : back R x ∉ A ∪ C) :
    reindex R x = back R x := by
  have hn : x ∉ seams R := fun hs => hoff ((back_mem_cuts_iff R h₁₂ h₂₃ h₁₃ hx).mpr hs)
  by_cases hxQ : x ∈ R.Q'
  · have hxP : x ∉ R.P' := fun h => hn (Or.inr ⟨h, hxQ⟩)
    rw [reindex, if_pos hxQ]
    exact (crossRegluedPullback_eq_right hxP).symm
  · have hxP := hx.resolve_right hxQ
    by_cases hhP : R.h x ∈ R.P
    · rw [reindex, if_neg hxQ, if_pos hhP]
      exact (crossRegluedPullback_eq_left hxP hhP).symm
    · rw [reindex, if_neg hxQ, if_neg hhP]
      exact (crossRegluedPullback_eq_middle hxP hhP).symm

private def sourceCell {D : Set Plane} (hD : IsPLBall 2 D) :
    SingularTwoCell (EuclideanSpace ℝ (Fin 3)) := by
  have hpa : IsPiecewiseAffineOn (fun _ : Plane => (0 : EuclideanSpace ℝ (Fin 3))) D :=
    (isPiecewiseAffineOn_of_affine (AffineMap.const ℝ Plane (0 : EuclideanSpace ℝ (Fin 3)))
      isOpen_univ).mono_of_isPolyhedron hD.isPolyhedron (subset_univ D)
  have hpl : IsPLOn 2 3 (fun _ : Plane => (0 : EuclideanSpace ℝ (Fin 3))) D := by
    intro x hx
    refine ⟨hpa.continuousOn x hx, ?_⟩
    change IsPiecewiseAffineWithinAt (fun _ : Plane => (0 : EuclideanSpace ℝ (Fin 3))) D x
    exact hpa x hx
  exact ⟨D, hD, fun _ => 0, hpl⟩

/-- Pure source PL coordinates off the two actual cuts.  The three
constant cells here are used only to supply the disk domains to the
paid source lemmas; no value of the actual target map occurs. -/
theorem source_pl_off_cuts {D : Set Plane} (hD : IsPLBall 2 D)
    (R : SourceData U₁ U₂ U₃ A C g)
    (hcover : U₁ ∪ U₂ ∪ U₃ = D)
    (h₁₂ : U₁ ∩ U₂ = A) (h₂₃ : U₂ ∩ U₃ = C) (h₁₃ : Disjoint U₁ U₃)
    (hA : IsPLBall 1 A) (hC : IsPLBall 1 C) :
    IsPLHomeomorphOn (back R) ((R.P' ∪ R.Q') ∩ (seams R)ᶜ) (D ∩ (A ∪ C)ᶜ) := by
  let D₀ := sourceCell hD
  let H₀ := sourceCell R.first_ball
  let G₀ := sourceCell R.final_ball
  have hmem : ∀ x ∈ G₀.domain,
      (crossRegluedPullback R.P' R.P R.h R.f₁ R.f₂ R.f₃ x ∈ (A ∪ C)ᶜ ↔
        x ∈ (seams R)ᶜ) := by
    intro x hx
    exact not_congr (back_mem_cuts_iff R h₁₂ h₂₃ h₁₃ hx)
  have hnotA : ∀ x ∈ D₀.domain ∩ (A ∪ C)ᶜ, x ∉ A :=
    fun _ hx h => hx.2 (Or.inl h)
  have hnotC : ∀ x ∈ D₀.domain ∩ (A ∪ C)ᶜ, x ∉ C :=
    fun _ hx h => hx.2 (Or.inr h)
  have hseams : IsClosed (seams R) :=
    ((R.map_first.isPiecewiseAffineOn.continuousOn).preimage_isClosed_of_isClosed
      R.outer_left_ball.isPolyhedron.isClosed
      (R.left_ball.isPolyhedron.isClosed.inter R.middle_ball.isPolyhedron.isClosed)).union
      (R.outer_left_ball.isPolyhedron.isClosed.inter R.outer_right_ball.isPolyhedron.isClosed)
  have hcuts : IsClosed (A ∪ C) := hA.isPolyhedron.isClosed.union hC.isPolyhedron.isClosed
  have hb := bijOn_crossRegluedPullback_inter_of_isOpen
    (D := D₀) (H := H₀) (G := G₀) hcover h₁₂ h₂₃ h₁₃ rfl
    R.map_left R.map_middle R.first_right_image rfl R.map_first R.map_right
    R.final_right_image hmem hnotA hnotC
  refine ⟨hb, ?_, ?_⟩
  · exact isPiecewiseAffineOn_crossRegluedPullback_inter_of_isOpen
      (H := H₀) (G := G₀) h₁₂ R.left_ball R.middle_ball rfl
      R.map_left R.map_middle R.first_left_image R.remaining_arc
      R.outer_left_ball R.outer_right_ball rfl R.map_first R.map_right R.final_left_image
      hseams.isOpen_compl (fun x hx => hnotA _ (hb.mapsTo hx))
  · exact isPiecewiseAffineOn_invFunOn_crossRegluedPullback_inter_of_isOpen
      (D := D₀) (H := H₀) (G := G₀) hcover h₁₂ h₂₃ h₁₃
      R.left_ball R.middle_ball rfl R.map_left R.map_middle R.first_right_image
      rfl R.map_first R.outer_right_ball R.map_right R.final_right_image
      hcuts.isOpen_compl hb inter_subset_left hnotA hnotC

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual old normal crossing at a point outside the selected
branch gives a normal crossing of the actual reglued partial map.
All source restrictions are constructed inside this proof. -/
theorem result_normal_at [FiniteDimensional ℝ F] {D : Set Plane} {κ : Source → Plane} {f : Plane → F}
    (T : Result D A C Z g κ f) (hD : IsPLBall 2 D)
    (hA : IsPLBall 1 A) (hC : IsPLBall 1 C)
    (hZD : Z ⊆ D) (hAZ : A ⊆ Z) (hCZ : C ⊆ Z)
    {Γ Bd : Set F} (hΓ : IsClosed Γ) (hpre : Z ∩ f ⁻¹' Γ = A ∪ C)
    {y : F} (hy : y ∉ Γ) (hold : HasPLNormalDoubleCrossingAt f Z Bd y) :
    HasPLNormalDoubleCrossingAt T.G (finalDomain T.source Z) Bd y := by
  let R := T.source
  let Y := finalDomain R Z
  let N : Set F := Γᶜ
  let old : Set Plane := Z ∩ f ⁻¹' N
  let new : Set Plane := Y ∩ T.G ⁻¹' N
  have hN : IsOpen N := hΓ.isOpen_compl
  have hr := source_pl_off_cuts hD R T.cover T.left_inter T.right_inter
    T.outside_disjoint hA hC
  have hval : EqOn T.G (f ∘ back R) Y := by
    rw [back_eq_pullback]
    intro x hx
    exact ReturningArcCleanLate.target_eq_pullback R hAZ
      T.first_left T.first_right T.final_left T.final_right hx
  have hbackZ : MapsTo (back R) Y Z := by
    rw [back_eq_pullback]
    exact fun x hx => ReturningArcCleanLate.pullback_mem_source R hAZ hx
  have holdoff (z : Plane) (hz : z ∈ old) : z ∉ A ∪ C := by
    intro hcuts
    exact hz.2 (hpre.symm.subset hcuts).2
  have hnewfull (x : Plane) (hx : x ∈ Y) : x ∈ R.P' ∪ R.Q' :=
    ((finalDomain_eq_reindex_preimage R hAZ hCZ).subset hx).1
  have hnewold (x : Plane) (hx : x ∈ new) : back R x ∈ old := by
    refine ⟨hbackZ hx.1, ?_⟩
    change f (back R x) ∈ N
    have hxv : T.G x = f (back R x) := hval hx.1
    rw [← hxv]
    exact hx.2
  have hnewsub : new ⊆ (R.P' ∪ R.Q') ∩ (seams R)ᶜ := by
    intro x hx
    have hxfull := hnewfull x hx.1
    exact ⟨hxfull, fun hs => holdoff _ (hnewold x hx)
      ((back_mem_cuts_iff R T.left_inter T.right_inter T.outside_disjoint hxfull).mpr hs)⟩
  have holdsub : old ⊆ D ∩ (A ∪ C)ᶜ :=
    fun x hx => ⟨hZD hx.1, holdoff x hx⟩
  have hback : ∀ x ∈ (R.P' ∪ R.Q') ∩ (seams R)ᶜ, back R x ∈ old → x ∈ new := by
    intro x hx hz
    have heq := reindex_eq_back_off_cuts R T.left_inter T.right_inter
      T.outside_disjoint hx.1 (holdoff _ hz)
    have hxY : x ∈ Y := by
      apply (finalDomain_eq_reindex_preimage R hAZ hCZ).symm.subset
      refine ⟨hx.1, ?_⟩
      change reindex R x ∈ Z
      rw [heq]
      exact hz.1
    refine ⟨hxY, ?_⟩
    change T.G x ∈ N
    rw [hval hxY]
    exact hz.2
  have hbij : BijOn (back R) new old := by
    refine ⟨fun x hx => hnewold x hx, hr.bijOn.injOn.mono hnewsub, ?_⟩
    intro z hz
    obtain ⟨x, hx, hxz⟩ := hr.bijOn.surjOn (holdsub hz)
    exact ⟨x, hback x hx (hxz.symm ▸ hz), hxz⟩
  have hnormal₀ : HasPLNormalDoubleCrossingAt f old Bd y :=
    hold.inter_preimage_of_isOpen hN hy
  have hnormal₁ : HasPLNormalDoubleCrossingAt (f ∘ back R) new Bd y :=
    hnormal₀.precomp_bijOn_of_isPLHomeomorphOn hr hbij hnewsub holdsub hback
  have hnormal₂ : HasPLNormalDoubleCrossingAt T.G new Bd y :=
    hnormal₁.congr_source (fun x hx => (hval hx.1).symm)
  apply hnormal₂.of_eqOn_of_isOpen T.final_pl.continuousOn hN hy
  · ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, hx.2⟩⟩
  · exact fun _ _ => rfl

/-- Normality off the selected old branch is produced on the actual
standard annulus returned by the cross-regluing constructor. -/
theorem result_normal_off_branch [FiniteDimensional ℝ F] {D : Set Plane} {κ : Source → Plane} {f : Plane → F}
    (T : Result D A C Z g κ f) (hD : IsPLBall 2 D)
    (hA : IsPLBall 1 A) (hC : IsPLBall 1 C)
    (hZD : Z ⊆ D) (hAZ : A ⊆ Z) (hCZ : C ⊆ Z)
    {Γ Bd : Set F} (hΓ : IsClosed Γ) (hpre : Z ∩ f ⁻¹' Γ = A ∪ C)
    (hold : ∀ y ∈ doublePointSet f Z, HasPLNormalDoubleCrossingAt f Z Bd y) :
    ∀ y ∈ doublePointSet (T.G ∘ T.ψ) annulus, y ∉ Γ →
      HasPLNormalDoubleCrossingAt (T.G ∘ T.ψ) annulus Bd y := by
  intro y hy hyΓ
  have hyold := (result_fibers_and_doublePoints T hZD hAZ hCZ).2.subset hy
  have hn := result_normal_at T hD hA hC hZD hAZ hCZ hΓ hpre hyΓ (hold y hyold)
  exact hn.precomp_isPLHomeomorphOn T.parametrization

end RauzyN4.ReturningArcNormalTransport

import RauzyN4.ReturningArcNormalTransport
import RauzyN4.FiniteSurfaceMap

/-!
Intrinsic normal crossings of the actual old map survive the two
source gluings away from the selected returning branch.  The proof
uses the old target chart and the actual PL source pullback off the
cuts.  No Euclidean normal form in a higher dimensional ambient
embedding, and no target map on the source cap, is required.
-/

noncomputable section
open Set Topology Classical
open scoped Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ReturningArcChartedNormalTransport

open RauzyN4.ReturningArcCrossGlue RauzyN4.ReturningArcHolePreservation
open RauzyN4.ReturningArcAnnularMap RauzyN4.ReturningAnnulusSource
open RauzyN4.ReturningArcFiberReindex RauzyN4.ReturningArcNormalTransport

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

universe u
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem normal_at_of_actual_pullback
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {Full U₁ U₂ U₃ A C Z : Set Plane} {g : Plane → Plane}
    (R : SourceData U₁ U₂ U₃ A C g)
    (hFull : IsPLBall 2 Full) (hcover : U₁ ∪ U₂ ∪ U₃ = Full)
    (h₁₂ : U₁ ∩ U₂ = A) (h₂₃ : U₂ ∩ U₃ = C) (h₁₃ : Disjoint U₁ U₃)
    (hA : IsPLBall 1 A) (hC : IsPLBall 1 C)
    (hZFull : Z ⊆ Full) (hAZ : A ⊆ Z) (hCZ : C ⊆ Z)
    {f G : Plane → M} (hG : ContinuousOn G (finalDomain R Z))
    (hval : EqOn G (f ∘ back R) (finalDomain R Z))
    {Γ Bd : Set M} (hΓ : IsClosed Γ) (hpre : Z ∩ f ⁻¹' Γ = A ∪ C)
    {y : M} (hy : y ∉ Γ)
    (hold : ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
      HasPLNormalDoubleCrossingAt (e ∘ f) (Z ∩ f ⁻¹' e.source)
        (e '' (e.source ∩ Bd)) (e y)) :
    ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
      HasPLNormalDoubleCrossingAt (e ∘ G) (finalDomain R Z ∩ G ⁻¹' e.source)
        (e '' (e.source ∩ Bd)) (e y) := by
  obtain ⟨e, he, hye, hn⟩ := hold
  let Y := finalDomain R Z
  let O := e.target ∩ e.symm ⁻¹' Γᶜ
  let old := (Z ∩ f ⁻¹' e.source) ∩ (e ∘ f) ⁻¹' O
  let new := (Y ∩ G ⁻¹' e.source) ∩ (e ∘ G) ⁻¹' O
  have hO : IsOpen O := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact Filter.inter_mem (e.open_target.mem_nhds hz.1)
      ((e.continuousAt_symm hz.1).preimage_mem_nhds
        (hΓ.isOpen_compl.mem_nhds hz.2))
  have heyO : e y ∈ O := by
    refine ⟨e.map_source hye, ?_⟩
    change e.symm (e y) ∉ Γ
    rw [e.left_inv hye]
    exact hy
  have hr := source_pl_off_cuts hFull R hcover h₁₂ h₂₃ h₁₃ hA hC
  have hbackZ : MapsTo (back R) Y Z := by
    rw [back_eq_pullback]
    exact fun x hx => ReturningArcCleanLate.pullback_mem_source R hAZ hx
  have holdoff (z : Plane) (hz : z ∈ old) : z ∉ A ∪ C := by
    intro hcuts
    have hzΓ : f z ∈ Γ := (hpre.symm.subset hcuts).2
    have hznot : e.symm (e (f z)) ∉ Γ := hz.2.2
    rw [e.left_inv hz.1.2] at hznot
    exact hznot hzΓ
  have hnewfull (x : Plane) (hx : x ∈ Y) : x ∈ R.P' ∪ R.Q' :=
    ((finalDomain_eq_reindex_preimage R hAZ hCZ).subset hx).1
  have hnewold (x : Plane) (hx : x ∈ new) : back R x ∈ old := by
    have hxv : G x = f (back R x) := hval hx.1.1
    refine ⟨⟨hbackZ hx.1.1, ?_⟩, ?_⟩
    · change f (back R x) ∈ e.source
      rw [← hxv]
      exact hx.1.2
    · change e (f (back R x)) ∈ O
      rw [← hxv]
      exact hx.2
  have hnewsub : new ⊆ (R.P' ∪ R.Q') ∩ (seams R)ᶜ := by
    intro x hx
    have hxfull := hnewfull x hx.1.1
    exact ⟨hxfull, fun hs => holdoff _ (hnewold x hx)
      ((back_mem_cuts_iff R h₁₂ h₂₃ h₁₃ hxfull).mpr hs)⟩
  have holdsub : old ⊆ Full ∩ (A ∪ C)ᶜ :=
    fun x hx => ⟨hZFull hx.1.1, holdoff x hx⟩
  have hback : ∀ x ∈ (R.P' ∪ R.Q') ∩ (seams R)ᶜ, back R x ∈ old → x ∈ new := by
    intro x hx hz
    have hrb := reindex_eq_back_off_cuts R h₁₂ h₂₃ h₁₃ hx.1 (holdoff _ hz)
    have hxY : x ∈ Y := by
      apply (finalDomain_eq_reindex_preimage R hAZ hCZ).symm.subset
      refine ⟨hx.1, ?_⟩
      change reindex R x ∈ Z
      rw [hrb]
      exact hz.1.1
    have hxv : G x = f (back R x) := hval hxY
    refine ⟨⟨hxY, ?_⟩, ?_⟩
    · change G x ∈ e.source
      rw [hxv]
      exact hz.1.2
    · change e (G x) ∈ O
      rw [hxv]
      exact hz.2
  have hbij : BijOn (back R) new old := by
    refine ⟨fun x hx => hnewold x hx, hr.bijOn.injOn.mono hnewsub, ?_⟩
    intro z hz
    obtain ⟨x, hx, hxz⟩ := hr.bijOn.surjOn (holdsub hz)
    exact ⟨x, hback x hx (hxz.symm ▸ hz), hxz⟩
  have hn₀ : HasPLNormalDoubleCrossingAt (e ∘ f) old
      (e '' (e.source ∩ Bd)) (e y) := hn.inter_preimage_of_isOpen hO heyO
  have hn₁ : HasPLNormalDoubleCrossingAt ((e ∘ f) ∘ back R) new
      (e '' (e.source ∩ Bd)) (e y) :=
    hn₀.precomp_bijOn_of_isPLHomeomorphOn hr hbij hnewsub holdsub hback
  have hn₂ : HasPLNormalDoubleCrossingAt (e ∘ G) new
      (e '' (e.source ∩ Bd)) (e y) :=
    hn₁.congr_source (fun x hx => congrArg e (hval hx.1.1).symm)
  have hc : ContinuousOn (e ∘ G) (Y ∩ G ⁻¹' e.source) :=
    e.continuousOn.comp (hG.mono inter_subset_left) (fun x hx => hx.2)
  refine ⟨e, he, hye, ?_⟩
  apply hn₂.of_eqOn_of_isOpen hc hO heyO
  · ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, hx.2⟩⟩
  · exact fun _ _ => rfl

section ActualResult

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Full A C Z : Set Plane} {g : Plane → Plane} {κ : Source → Plane}
  {f G : Plane → M} (j : M → F) (hj : Function.Injective j)
  (T : Result Full A C Z g κ (j ∘ f))

include hj

theorem result_eq_reindex
    (hAZ : A ⊆ Z) (hCZ : C ⊆ Z)
    (hval : EqOn (j ∘ G) T.G (finalDomain T.source Z)) :
    EqOn G (f ∘ reindex T.source) (finalDomain T.source Z) := by
  have h := target_eq_reindex T.source hAZ hCZ
    T.first_left T.first_right T.final_left T.final_right
  intro x hx
  apply hj
  exact (hval hx).trans (h hx)

theorem result_fibers_and_dpp
    (hZFull : Z ⊆ Full) (hAZ : A ⊆ Z) (hCZ : C ⊆ Z)
    (hval : EqOn (j ∘ G) T.G (finalDomain T.source Z)) :
    (∀ y, (finalDomain T.source Z ∩ G ⁻¹' {y}).encard =
      (Z ∩ f ⁻¹' {y}).encard) ∧
      doublePointSet G (finalDomain T.source Z) = doublePointSet f Z := by
  have hr := reindex_bijOn T.source T.left_inter T.right_inter T.outside_disjoint
    (hZFull.trans T.cover.symm.subset) hAZ hCZ
  have heq := result_eq_reindex j hj T hAZ hCZ hval
  exact ⟨fiber_encard_eq_of_bijOn hr heq,
    (doublePointSet_congr heq).trans (doublePointSet_comp_of_bijOn hr)⟩

theorem result_clean_late_planar
    (hZFull : Z ⊆ Full) (hAZ : A ⊆ Z) (hCZ : C ⊆ Z)
    (hval : EqOn (j ∘ G) T.G (finalDomain T.source Z))
    (hclean : ∀ x ∈ circle, Z ∩ f ⁻¹' {f (κ (x, 1))} = {κ (x, 1)}) :
    ∀ x ∈ circle,
      finalDomain T.source Z ∩ G ⁻¹' {G (T.ψ (x, 1))} = {T.ψ (x, 1)} := by
  have hr := reindex_bijOn T.source T.left_inter T.right_inter T.outside_disjoint
    (hZFull.trans T.cover.symm.subset) hAZ hCZ
  have heq := result_eq_reindex j hj T hAZ hCZ hval
  intro x hx
  have hxY := T.parametrization.bijOn.mapsTo
    (show (x, (1 : ℝ)) ∈ annulus from ⟨hx, zero_le_one, le_rfl⟩)
  have hxlate : G (T.ψ (x, 1)) = f (κ (x, 1)) := by
    apply hj
    exact (hval hxY).trans (T.late_exact x hx)
  have hρx : reindex T.source (T.ψ (x, 1)) = κ (x, 1) :=
    mem_singleton_iff.mp ((hclean x hx).subset
      ⟨hr.mapsTo hxY, (heq hxY).symm.trans hxlate⟩)
  ext z
  constructor
  · rintro ⟨hz, hzf⟩
    have hρz : reindex T.source z = κ (x, 1) :=
      mem_singleton_iff.mp ((hclean x hx).subset
        ⟨hr.mapsTo hz, (heq hz).symm.trans (hzf.trans hxlate)⟩)
    exact hr.injOn hz hxY (hρz.trans hρx.symm)
  · intro hz
    have hzx : z = T.ψ (x, 1) := mem_singleton_iff.mp hz
    subst z
    exact ⟨hxY, rfl⟩

theorem result_normal_at
    (hFull : IsPLBall 2 Full) (hA : IsPLBall 1 A) (hC : IsPLBall 1 C)
    (hZFull : Z ⊆ Full) (hAZ : A ⊆ Z) (hCZ : C ⊆ Z)
    (hG : ContinuousOn G (finalDomain T.source Z))
    (hval : EqOn (j ∘ G) T.G (finalDomain T.source Z))
    {Γ Bd : Set M} (hΓ : IsClosed Γ) (hpre : Z ∩ f ⁻¹' Γ = A ∪ C)
    {y : M} (hy : y ∉ Γ)
    (hold : ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
      HasPLNormalDoubleCrossingAt (e ∘ f) (Z ∩ f ⁻¹' e.source)
        (e '' (e.source ∩ Bd)) (e y)) :
    ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
      HasPLNormalDoubleCrossingAt (e ∘ G) (finalDomain T.source Z ∩ G ⁻¹' e.source)
        (e '' (e.source ∩ Bd)) (e y) := by
  have hback : EqOn G (f ∘ back T.source) (finalDomain T.source Z) := by
    intro x hx
    apply hj
    have hp := ReturningArcCleanLate.target_eq_pullback T.source hAZ
      T.first_left T.first_right T.final_left T.final_right hx
    exact (hval hx).trans hp
  exact normal_at_of_actual_pullback T.source hFull T.cover T.left_inter T.right_inter
    T.outside_disjoint hA hC hZFull hAZ hCZ hG hback hΓ hpre hy hold

theorem result_normal_off_branch
    (hFull : IsPLBall 2 Full) (hA : IsPLBall 1 A) (hC : IsPLBall 1 C)
    (hZFull : Z ⊆ Full) (hAZ : A ⊆ Z) (hCZ : C ⊆ Z)
    (hG : ContinuousOn G (finalDomain T.source Z))
    (hval : EqOn (j ∘ G) T.G (finalDomain T.source Z))
    {Γ Bd : Set M} (hΓ : IsClosed Γ) (hpre : Z ∩ f ⁻¹' Γ = A ∪ C)
    (hold : ∀ y ∈ doublePointSet f Z,
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (e ∘ f) (Z ∩ f ⁻¹' e.source)
          (e '' (e.source ∩ Bd)) (e y)) :
    ∀ y ∈ doublePointSet G (finalDomain T.source Z), y ∉ Γ →
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (e ∘ G) (finalDomain T.source Z ∩ G ⁻¹' e.source)
          (e '' (e.source ∩ Bd)) (e y) := by
  intro y hy hyΓ
  have heq := (result_fibers_and_dpp j hj T hZFull hAZ hCZ hval).2
  exact result_normal_at j hj T hFull hA hC hZFull hAZ hCZ hG hval hΓ hpre hyΓ
    (hold y (heq.subset hy))

end ActualResult

end RauzyN4.ReturningArcChartedNormalTransport

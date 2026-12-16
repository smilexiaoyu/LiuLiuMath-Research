import RauzyN4.BingSidePLSphereApproximation
import RauzyN4.BingFiniteDisjointThreeDomainAssembly
import RauzyN4.BingPolyhedralWorkingDomain
import DifferentialGeometry.Topology.PiecewiseLinear.CircleParametrization
import DifferentialGeometry.Topology.Homotopy.SphereFilling
import Mathlib.Tactic

/-!
New research successor. This is not a reconstruction of an older frozen source.

One actual sphere is chosen and compressed in finitely many disjoint windows.
The original small-circle hypothesis pays ambient nullity on the final sphere:
the target is the whole original complementary component intersected with a
window, not an arbitrary thinner neighborhood or a protected singular image.

The conclusion retains one-sided proximity and separation from the selected
point. It does not claim two-sided Hausdorff approximation, a small ambient
move from the initial sphere, or simultaneous control in overlapping windows.
-/

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingDisjointWindowIntrinsicControl

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := ↥(sphere (0 : E) 1)
private abbrev inc {A B : Set E} (h : A ⊆ B) : C(↥A, ↥B) :=
  ⟨Set.inclusion h, continuous_inclusion h⟩

private theorem nullhomotopic_of_complex_disk_extension
    {X : Type*} [TopologicalSpace X] (γ : C(loopCircle, X))
    (F : C(PathDisk.Disk, X))
    (hF : F.comp (ContinuousMap.inclusion sphere_subset_closedBall) =
      γ.comp (PathDisk.circleParameter : C(PathDisk.Sphere, loopCircle))) :
    γ.Nullhomotopic := by
  have hnull :
      (γ.comp (PathDisk.circleParameter : C(PathDisk.Sphere, loopCircle))).Nullhomotopic :=
    nullhomotopic_of_exists_continuous_closedBall
      (E := ℂ) (by norm_num : (0 : ℝ) ≤ 1) ⟨F, hF⟩
  have h := hnull.comp_left
    (PathDisk.circleParameter.symm : C(loopCircle, PathDisk.Sphere))
  have heq :
      (γ.comp (PathDisk.circleParameter : C(PathDisk.Sphere, loopCircle))).comp
        (PathDisk.circleParameter.symm : C(loopCircle, PathDisk.Sphere)) = γ := by
    apply ContinuousMap.ext
    intro x
    exact congrArg γ (PathDisk.circleParameter.apply_symm_apply x)
  exact heq ▸ h

/-- The radius is chosen before the actual terminal sphere. Every small
free loop on that same sphere contracts on the sphere inside its own window. -/
theorem exists_original_side_sphere_with_disjoint_window_intrinsic_control
    (e : C(S2, E)) (he : IsEmbedding e) (a : E) (ha : a ∈ (range e)ᶜ)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    (n : ℕ) (p : Fin n → S2) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (hrε : r ≤ ε)
    (hballs : Pairwise fun i j => Disjoint (ball (e (p i)) r) (ball (e (p j)) r))
    (haBalls : ∀ i, a ∉ ball (e (p i)) r) :
    ∃ (δ : ℝ) (hδr : δ ≤ r / 2) (W : Fin n → Set E)
      (hCW : ∀ i, closedBall (e (p i)) (r / 2) ⊆ W i) (T : Set E),
      0 < δ ∧
      (∀ i, IsOpen (W i) ∧ IsCompact (closure (W i)) ∧
        closure (W i) ⊆ ball (e (p i)) r) ∧
      Pairwise (fun i j => Disjoint (W i) (W j)) ∧
      IsPLSphere 2 T ∧ T ⊆ connectedComponentIn (range e)ᶜ a ∩ thickening ε (range e) ∧
      Separates T (range e) {a} ∧
      (∀ i, ∀ γ : C(loopCircle, ↥(T ∩ (W i ∩ connectedComponentIn (range e)ᶜ a))),
        ((inc (show T ∩ (W i ∩ connectedComponentIn (range e)ᶜ a) ⊆
            W i ∩ connectedComponentIn (range e)ᶜ a from inter_subset_right)).comp γ).Nullhomotopic →
          γ.Nullhomotopic) ∧
      ∀ i, ∀ γ : C(loopCircle, ↥(T ∩ ball (e (p i)) δ)),
        ((inc (show T ∩ ball (e (p i)) δ ⊆ T ∩ W i from
          fun _ hx => ⟨hx.1, hCW i
            (mem_closedBall.mpr ((mem_ball.mp hx.2).le.trans hδr))⟩)).comp γ).Nullhomotopic := by
  classical
  let U : Set E := connectedComponentIn (range e)ᶜ a
  have hU : IsOpen U :=
    (isCompact_range e.continuous).isClosed.isOpen_compl.connectedComponentIn
  have haU : a ∈ U := mem_connectedComponentIn ha
  have hhalf : 0 < r / 2 := half_pos hr
  obtain ⟨δ, hδ, hδr, fill⟩ :=
    BingCircleControl.uniform_component_ball_filling hfill (r / 2) hhalf
  have chooseW (i : Fin n) :
      ∃ W : Set E, IsOpen W ∧ closedBall (e (p i)) (r / 2) ⊆ W ∧
        IsCompact (closure W) ∧ closure W ⊆ ball (e (p i)) r ∧
        ∀ O X : Set E, IsPolyhedron X → X ⊆ O →
          IsPolyhedron (X \ (W ∩ O)) :=
    BingPolyhedralWorkingDomain.exists_open_working_domain_with_universal_polyhedral_complements
      (isCompact_closedBall _ _) isOpen_ball
      (fun x hx => mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith)))
  choose W hWo hCW hWcompact hWball hWpoly using chooseW
  have hWsub (i : Fin n) : W i ⊆ ball (e (p i)) r :=
    subset_closure.trans (hWball i)
  have hWdis : Pairwise (fun i j => Disjoint (W i) (W j)) :=
    fun i j hij => (hballs hij).mono (hWsub i) (hWsub j)
  let windows : Fin n → Set E := fun i => W i ∩ U
  have hwin (i : Fin n) : IsOpen (windows i) := (hWo i).inter hU
  have hwinU (i : Fin n) : windows i ⊆ U := inter_subset_right
  have hwinDis : Pairwise (fun i j => Disjoint (windows i) (windows j)) :=
    fun i j hij => (hWdis hij).mono inter_subset_left inter_subset_left
  letI : SimplyConnectedSpace S2 := sphereTwoSimplyConnectedSpace
  obtain ⟨P, hPfin, hP, hPc, hPo, hPt, hPsub, hPsep, hPsphere⟩ :=
    BingSidePLSphereApproximation.exists_side_separating_PL_sphere_from_compact_set
      e he a ha hfill isCompact_singleton isConnected_singleton
      (singleton_subset_iff.mpr haU)
      isOpen_thickening (self_subset_thickening hε (range e))
  letI := hPfin.to_subtype
  have hEconn : IsConnected (range e) := isConnected_range e.continuous
  obtain ⟨x₀, hx₀⟩ := hEconn.nonempty
  have hsep0 : Separates P.space {x₀} {a} := by
    obtain ⟨A, B, hA, hB, hAB, hcover, hEA, haB⟩ := hPsep
    exact ⟨A, B, hA, hB, hAB, hcover, singleton_subset_iff.mpr (hEA hx₀), haB⟩
  have hxWin (i : Fin n) : x₀ ∉ windows i :=
    fun hx => connectedComponentIn_subset (range e)ᶜ a hx.2 hx₀
  have haWin (i : Fin n) : a ∉ windows i :=
    fun hx => haBalls i (hWsub i hx.1)
  obtain ⟨T, hT, hTU, hTsource, hsep, hterm, _hreflect, _hambient⟩ :=
    BingFiniteDisjointThreeDomainAssembly.exists_common_terminal_sphere_preserving_all_three_domain_controls
      n Finset.univ windows U P.space hPsphere
      (fun x hx => (hPsub hx).1)
      (fun i _ => hwin i) (fun i _ => hwinU i)
      (fun i _ j _ hij => hwinDis hij)
      (fun i _ X hX hXU => hWpoly i U X hX.isPolyhedron hXU)
      hsep0 (fun i _ => hxWin i) (fun i _ => haWin i)
  have hTthin : T ⊆ thickening ε (range e) := by
    intro x hx
    rcases hTsource hx with hxP | hxWin
    · exact (hPsub hxP).2
    · obtain ⟨i, _hi, hxi⟩ := mem_iUnion₂.mp hxWin
      exact mem_thickening_iff.mpr
        ⟨e (p i), mem_range_self _, (mem_ball.mp (hWsub i hxi.1)).trans_le hrε⟩
  have hET : range e ⊆ Tᶜ :=
    fun x hx hxT => connectedComponentIn_subset (range e)ᶜ a (hTU hxT) hx
  have haT : ({a} : Set E) ⊆ Tᶜ := hsep.right_subset_compl
  have hsepWhole : Separates T (range e) {a} :=
    (separates_iff_not_mem_connectedComponentIn hT.isPolyhedron.isClosed
      hEconn.isPreconnected isPreconnected_singleton hET haT hx₀ (mem_singleton a)).mpr
      (hsep.not_mem_connectedComponentIn (mem_singleton x₀) (mem_singleton a))
  refine ⟨δ, hδr, W, hCW, T, hδ,
    fun i => ⟨hWo i, hWcompact i, hWball i⟩,
    hWdis, hT, fun x hx => ⟨hTU hx, hTthin hx⟩, hsepWhole,
    fun i => hterm i (Finset.mem_univ _), ?_⟩
  intro i γ
  have hsmall : T ∩ ball (e (p i)) δ ⊆ T ∩ windows i := by
    intro x hx
    exact ⟨hx.1, hCW i (mem_closedBall.mpr ((mem_ball.mp hx.2).le.trans hδr)),
      hTU hx.1⟩
  let γW : C(loopCircle, ↥(T ∩ windows i)) := (inc hsmall).comp γ
  let γU : C(loopCircle, ↥(windows i)) := (inc inter_subset_right).comp γW
  let β : C(PathDisk.Sphere, E) :=
    ⟨fun z => (γ (PathDisk.circleParameter z) : E),
      continuous_subtype_val.comp (γ.continuous.comp PathDisk.circleParameter.continuous)⟩
  have hβ : range β ⊆ U ∩ ball (e (p i)) δ := by
    rintro x ⟨z, rfl⟩
    exact ⟨hTU (γ (PathDisk.circleParameter z)).property.1,
      (γ (PathDisk.circleParameter z)).property.2⟩
  obtain ⟨F, hFtrace, hFimage⟩ := fill (e (p i)) a β hβ
  let FW : C(PathDisk.Disk, ↥(windows i)) :=
    ⟨fun z => ⟨F z, hCW i (ball_subset_closedBall (hFimage (mem_range_self z)).2),
        (hFimage (mem_range_self z)).1⟩,
      F.continuous.subtype_mk _⟩
  have hFW : FW.comp (ContinuousMap.inclusion sphere_subset_closedBall) =
      γU.comp (PathDisk.circleParameter : C(PathDisk.Sphere, loopCircle)) := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    exact congrArg (fun k : C(PathDisk.Sphere, E) => k z) hFtrace
  have hγU : γU.Nullhomotopic := nullhomotopic_of_complex_disk_extension γU FW hFW
  have hγW : γW.Nullhomotopic := hterm i (Finset.mem_univ _) γW hγU
  have hforget : T ∩ windows i ⊆ T ∩ W i := fun _ hx => ⟨hx.1, hx.2.1⟩
  exact hγW.comp_right (inc hforget)

end RauzyN4.BingDisjointWindowIntrinsicControl

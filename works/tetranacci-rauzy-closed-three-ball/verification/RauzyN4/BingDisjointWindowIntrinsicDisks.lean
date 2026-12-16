import RauzyN4.BingDisjointWindowIntrinsicControl
import RauzyN4.BingOpenSphereIntrinsicDisk

/-!
The complete intrinsic-disk conclusion uses the same selected terminal sphere.
After this sphere and radius are fixed, any actual finite family of small
simple PL circles in the corresponding windows has simultaneous complete PL
disk fillings. The disks are disjoint because the whole working windows are
disjoint. No target disk, terminality, or nullhomotopy is an original input.
-/

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingDisjointWindowIntrinsicDisks

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := ↥(sphere (0 : E) 1)
private abbrev inc {A B : Set E} (h : A ⊆ B) : C(↥A, ↥B) :=
  ⟨Set.inclusion h, continuous_inclusion h⟩

/-- Select the sphere first; then fill every specified small simple circle
by a whole embedded PL disk in that same sphere and its own small window. -/
theorem exists_original_side_sphere_with_simultaneous_small_PL_disks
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
      (∀ i, ∀ γ : C(loopCircle, ↥(T ∩ ball (e (p i)) δ)),
        ((inc (show T ∩ ball (e (p i)) δ ⊆ T ∩ W i from
          fun _ hx => ⟨hx.1, hCW i
            (mem_closedBall.mpr ((mem_ball.mp hx.2).le.trans hδr))⟩)).comp γ).Nullhomotopic) ∧
      ∀ J : Fin n → Set E,
        (∀ i, IsPLSphere 1 (J i)) →
        (∀ i, J i ⊆ T ∩ ball (e (p i)) δ) →
        ∃ (D : Fin n → Set E) (q : Fin n → (Fin 3 → ℝ) → E),
          (∀ i, IsPLHomeomorphOn (q i) (stdSimplex ℝ (Fin 3)) (D i) ∧
            D i ⊆ T ∩ W i ∧ q i '' stdSimplexBoundary 2 = J i ∧
            D i ⊆ ball (e (p i)) r ∧
            ∀ x ∈ D i, ∀ y ∈ D i, dist x y < 2 * r) ∧
          Pairwise (fun i j => Disjoint (D i) (D j)) := by
  classical
  obtain ⟨δ, hδr, W, hCW, T, hδ, hW, hWdis, hT, hTsub, hsep, hterm, hloop⟩ :=
    BingDisjointWindowIntrinsicControl.exists_original_side_sphere_with_disjoint_window_intrinsic_control
      e he a ha hfill n p hε hr hrε hballs haBalls
  refine ⟨δ, hδr, W, hCW, T, hδ, hW, hWdis, hT, hTsub, hsep, hterm, hloop, ?_⟩
  intro J hJ hJsub
  have one (i : Fin n) : ∃ (D : Set E) (q : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) D ∧
      D ⊆ T ∩ W i ∧ q '' stdSimplexBoundary 2 = J i := by
    have hsmall : T ∩ ball (e (p i)) δ ⊆ T ∩ W i :=
      fun _ hx => ⟨hx.1, hCW i
        (mem_closedBall.mpr ((mem_ball.mp hx.2).le.trans hδr))⟩
    have hJWi : J i ⊆ T ∩ W i := (hJsub i).trans hsmall
    obtain ⟨b⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one (hJ i)
    let γ : C(loopCircle, ↥(T ∩ ball (e (p i)) δ)) :=
      (inc (hJsub i)).comp (b : C(loopCircle, J i))
    have hn := (hloop i γ).comp_left (b.symm : C(J i, loopCircle))
    have hnull : (inc hJWi).Nullhomotopic := by
      have heq : ((inc hsmall).comp γ).comp (b.symm : C(J i, loopCircle)) =
          inc hJWi := by
        apply ContinuousMap.ext
        intro x
        apply Subtype.ext
        change (b (b.symm x) : E) = (x : E)
        rw [b.apply_symm_apply]
      exact heq ▸ hn
    exact BingOpenSphereIntrinsicDisk.exists_PL_disk_in_open_sphere_of_nullhomotopic
      hT (hW i).1 (hJ i) hJWi hnull
  choose D q hq hD hqJ using one
  have hDball (i : Fin n) : D i ⊆ ball (e (p i)) r :=
    fun x hx => (hW i).2.2 (subset_closure (hD i hx).2)
  refine ⟨D, q, ?_, ?_⟩
  · intro i
    refine ⟨hq i, hD i, hqJ i, hDball i, ?_⟩
    intro x hx y hy
    have hx' := mem_ball.mp (hDball i hx)
    have hy' : dist (e (p i)) y < r := by
      simpa only [dist_comm] using mem_ball.mp (hDball i hy)
    calc
      dist x y ≤ dist x (e (p i)) + dist (e (p i)) y := dist_triangle _ _ _
      _ < r + r := add_lt_add hx' hy'
      _ = 2 * r := by ring
  · intro i j hij
    exact (hWdis hij).mono (fun _ hx => (hD i hx).2) (fun _ hx => (hD j hx).2)

end RauzyN4.BingDisjointWindowIntrinsicDisks

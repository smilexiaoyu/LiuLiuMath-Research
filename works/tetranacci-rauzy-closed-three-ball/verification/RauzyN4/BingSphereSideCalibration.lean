import RauzyN4.BingParametrizedDenseApproximants
import RauzyN4.BingCompatibleBoundaryRefinement
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! Finite interpolation on the two open sides of the round sphere, with the
entire sphere fixed pointwise. -/
noncomputable section
open Set Metric Topology Filter EuclideanGeometry
namespace RauzyN4.BingSphereSideCalibration
open BingCompatibleBoundaryRefinement (E A)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000

private theorem outer_connected (F : Finset E) :
    IsConnected ((closedBall (0:E) 1)ᶜ \ (F : Set E)) := by
  classical
  let b : E ≃ₜ ball (0:E) 1 := Homeomorph.unitBall
  let z : E → E := fun t => (b t : E)
  let f : E → E := fun t => inversion (0:E) 1 (z t)
  have iz : Function.Injective z := Subtype.val_injective.comp b.injective
  have jf : Function.Injective f := (inversion_injective (0:E) one_ne_zero).comp iz
  let K : Set E := (z ⁻¹' {0}) ∪ (f ⁻¹' (F : Set E))
  have hk : K.Finite := ((finite_singleton (0:E)).preimage iz.injOn).union (F.finite_toSet.preimage jf.injOn)
  have dim : 1 < Module.rank ℝ E := by apply Module.one_lt_rank_of_one_lt_finrank; simp
  have hcon := hk.countable.isConnected_compl_of_one_lt_rank dim
  have hz : Continuous z := continuous_subtype_val.comp b.continuous
  have hf : ContinuousOn f Kᶜ := continuousOn_const.inversion continuousOn_const hz.continuousOn
    (fun t ht he => ht (Or.inl (show z t ∈ ({0} : Set E) from he)))
  have him : f '' Kᶜ = (closedBall (0:E) 1)ᶜ \ (F : Set E) := by
    ext y
    constructor
    · rintro ⟨t,ht,rfl⟩
      have hn : z t ≠ 0 := fun he => ht (Or.inl (show z t ∈ ({0} : Set E) from he))
      have hb : dist (z t) 0 < 1 := (b t).property
      refine ⟨?_,fun he => ht (Or.inr he)⟩
      change ¬dist (inversion (0:E) 1 (z t)) 0 ≤ 1
      rw [dist_inversion_center,one_pow,not_le]
      exact (lt_div_iff₀ (dist_pos.mpr hn)).mpr (by simpa using hb)
    · rintro ⟨hy,hF⟩
      have hd : 1 < dist y 0 := lt_of_not_ge hy
      have hd0 : 0 < dist y 0 := zero_lt_one.trans hd
      let v := inversion (0:E) 1 y
      have hv : v ∈ ball (0:E) 1 := by
        change dist (inversion (0:E) 1 y) 0 < 1
        rw [dist_inversion_center,one_pow]
        exact (div_lt_iff₀ hd0).mpr (by simpa using hd)
      obtain ⟨t,he⟩ := b.surjective ⟨v,hv⟩
      have hez : z t = v := congrArg Subtype.val he
      have hfy : f t = y := by
        change inversion (0:E) 1 (z t) = y
        rw [hez]
        exact inversion_inversion _ one_ne_zero _
      refine ⟨t,?_,hfy⟩
      rintro (ht|ht)
      · have hv0 : v = 0 := hez.symm.trans (show z t = 0 from ht)
        exact (dist_pos.mp hd0) ((inversion_eq_center one_ne_zero).mp hv0)
      · exact hF (hfy ▸ (show f t ∈ (F : Set E) from ht))
  rw [← him]
  exact hcon.image f hf

private theorem move_near (F : Finset E) {p u : E} (hpA : p ∉ A) (hu : u ∈ A)
    (hpF : p ∉ F) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E ≃ₜ E, EqOn g id A ∧ (∀ z ∈ F, g z = z) ∧ dist (g p) u < ε := by
  classical
  have fresh {U : Set E} (ho : IsOpen U) (hf : u ∈ frontier U) :
      ∃ y ∈ U, y ∉ F ∧ dist y u < ε := by
    have hD : Dense ((F : Set E)ᶜ) :=
      (dense_univ.sdiff_finite F.finite_toSet).mono (fun _ hy => hy.2)
    have he := (_root_.mem_closure_iff.mp (frontier_subset_closure hf))
      (ball u ε) isOpen_ball (mem_ball_self hε)
    obtain ⟨y,hy,hyF⟩ := hD.inter_open_nonempty _ (isOpen_ball.inter ho) he
    exact ⟨y,hy.2,hyF,hy.1⟩
  by_cases hi : p ∈ ball (0:E) 1
  · have hfront : u ∈ frontier (ball (0:E) 1) := by
      rw [frontier_ball (0:E) one_ne_zero]
      exact hu
    obtain ⟨y,hy,hyF,hd⟩ := fresh isOpen_ball hfront
    obtain ⟨g,he,hf,hg⟩ := BingRelativePointMotion.exists_in_ball_avoiding 0 1 F hi hy hpF hyF
    exact ⟨g,fun _ hz => hf (Set.disjoint_left.mp sphere_disjoint_ball hz),hg,by rw [he]; exact hd⟩
  · have hp : p ∈ (closedBall (0:E) 1)ᶜ := by
      intro h
      apply hpA
      change dist p (0 : E) = 1
      exact (show dist p (0 : E) ≤ 1 from h).antisymm (le_of_not_gt (show ¬ dist p (0 : E) < 1 from hi))
    have hu' : u ∈ frontier ((closedBall (0:E) 1)ᶜ) := by
      rw [frontier_compl,frontier_closedBall _ one_ne_zero]
      exact hu
    obtain ⟨y,hy,hyF,hd⟩ := fresh isClosed_closedBall.isOpen_compl hu'
    obtain ⟨g,_,hf,he⟩ := BingRelativePointMotion.exists_supported_motion_of_open_connected
      (isClosed_closedBall.isOpen_compl.sdiff F.finite_toSet.isClosed) (outer_connected F)
      (show p ∈ (closedBall (0:E) 1)ᶜ \ (F:Set E) from ⟨hp,hpF⟩) ⟨hy,hyF⟩
    refine ⟨g,fun _ hz => hf (fun h => h.1 (sphere_subset_closedBall hz)),
      fun z hz => hf (fun h => h.2 hz),?_⟩
    rw [he]
    exact hd

theorem exists_fixed_sphere_finite_recenter {ι : Type*} [Fintype ι]
    (p u : ι → E) (hinj : Function.Injective p) (hp : ∀ i, p i ∉ A)
    (hu : ∀ i, u i ∈ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E ≃ₜ E, EqOn g id A ∧ ∀ i, dist (g (p i)) (u i) < ε := by
  classical
  have build (s : Finset ι) : ∃ g : E ≃ₜ E, EqOn g id A ∧
      ∀ j ∈ s, dist (g (p j)) (u j) < ε := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Homeomorph.refl E,fun _ _ => rfl,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨g,hA,hold⟩ := ih
      let F := s.image (fun j => g (p j))
      have houtside : g (p i) ∉ A := by
        intro h
        have eq : g (p i) = p i := g.injective (hA h)
        exact hp i (eq ▸ h)
      have hfree : g (p i) ∉ F := by
        intro h
        obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
        exact hi ((hinj (g.injective he)) ▸ hj)
      obtain ⟨k,hk,keep,hnew⟩ := move_near F houtside (hu i) hfree hε
      refine ⟨g.trans k,?_,?_⟩
      · intro x hx
        change k (g x) = x
        rw [show g x = x from hA hx]
        exact hk hx
      · intro j hj
        change dist (k (g (p j))) (u j) < ε
        rcases Finset.mem_insert.mp hj with h|h
        · subst j
          exact hnew
        · rw [keep _ (Finset.mem_image.mpr ⟨j,h,rfl⟩)]
          exact hold j h
  obtain ⟨g,hA,hg⟩ := build Finset.univ
  exact ⟨g,hA,fun i => hg i (Finset.mem_univ i)⟩

theorem uniform_closedBall_images {ι X Y : Type*} [Finite ι] [MetricSpace X] [MetricSpace Y]
    (f : C(X,Y)) (p : ι → X) (q : ι → Y) {ε : ℝ} (h : ∀ i, dist (f (p i)) (q i) < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ i, f '' closedBall (p i) ρ ⊆ ball (q i) ε := by
  have one (i : ι) : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      f '' closedBall (p i) ρ ⊆ ball (q i) ε := by
    have hU : f ⁻¹' ball (q i) ε ∈ 𝓝 (p i) :=
      (isOpen_ball.preimage f.continuous).mem_nhds (mem_ball.mpr (h i))
    obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp hU
    filter_upwards [Ioo_mem_nhdsGT hδ] with ρ hr
    rintro _ ⟨x,hx,rfl⟩
    exact hs (closedBall_subset_ball hr.2 hx)
  have all : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), ∀ i, f '' closedBall (p i) ρ ⊆ ball (q i) ε :=
    Filter.eventually_all.mpr one
  have pos : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), 0 < ρ := self_mem_nhdsWithin
  exact (pos.and all).exists
end RauzyN4.BingSphereSideCalibration


import DifferentialGeometry.Topology.InvarianceOfDomainManifold
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.MetricSpace.ProperSpace

/- Rigidity of a sphere image under an arbitrary ambient homeomorphism.

  The input is only a continuous embedding of the round two-sphere and one
  inclusion into an ambient homeomorphic copy of that sphere.  The reverse
  inclusion is supplied by invariance of domain on the compact connected
  two-manifold S².  No PL structure is used on the given embedding or on the
  ambient homeomorphism.
-/

noncomputable section

open Set Filter Metric Topology

namespace RauzyN4

abbrev BingSphereE3 := EuclideanSpace ℝ (Fin 3)
abbrev BingSphereS2 := Metric.sphere (0 : BingSphereE3) 1

/- A continuous injective parametrisation of S² cannot have a proper image
   inside an ambient homeomorphic copy of S². -/
theorem sphere_image_eq_of_continuous_injective_of_subset
    {f : BingSphereS2 → BingSphereE3} (hf : Continuous f)
    (hinj : Function.Injective f) (h : BingSphereE3 ≃ₜ BingSphereE3)
    (hsub : range f ⊆ h '' BingSphereS2) :
    range f = h '' BingSphereS2 := by
  let _ : CompactSpace BingSphereS2 := Metric.sphere.compactSpace _ _
  obtain ⟨v, hv⟩ :=
    (NormedSpace.sphere_nonempty (E := BingSphereE3) (x := 0) (r := 1)).mpr
      (by norm_num)
  let _ : Nonempty BingSphereS2 := ⟨⟨v, hv⟩⟩
  have hdim : 1 < Module.rank ℝ BingSphereE3 := by
    rw [← Module.finrank_eq_rank]
    norm_num
  let _ : ConnectedSpace BingSphereS2 :=
    isConnected_iff_connectedSpace.mp
      (isConnected_sphere hdim (0 : BingSphereE3) (by norm_num))
  have hmem (x : BingSphereS2) : h.symm (f x) ∈ BingSphereS2 := by
    obtain ⟨y, hy, hyf⟩ := hsub ⟨x, rfl⟩
    have hxy : h.symm (f x) = y := by
      rw [← hyf, h.symm_apply_apply]
    exact hxy.symm ▸ hy
  let g : BingSphereS2 → BingSphereS2 := fun x => ⟨h.symm (f x), hmem x⟩
  have hg : Continuous g := by
    exact (h.symm.continuous.comp hf).subtype_mk _
  have hginj : Function.Injective g := by
    intro x y hxy
    have hxy' : h.symm (f x) = h.symm (f y) := by
      exact congrArg Subtype.val hxy
    exact hinj (h.symm.injective hxy')
  have hgsurj : Function.Surjective g :=
    DifferentialGeometry.Topology.surjective_of_continuous_injective
      (E := EuclideanSpace ℝ (Fin 2)) hg hginj
  apply Subset.antisymm hsub
  rintro z ⟨y, hy, rfl⟩
  obtain ⟨x, hxy⟩ := hgsurj ⟨y, hy⟩
  refine ⟨x, ?_⟩
  have hxy' : h.symm (f x) = y := by
    simpa [g] using congrArg Subtype.val hxy
  calc
    f x = h (h.symm (f x)) := (h.apply_symm_apply (f x)).symm
    _ = h y := by rw [hxy']

/- The form used by the Bing files: `IsEmbedding` already supplies both
   continuity and injectivity, so only the one-sided ambient inclusion remains.
   This is the recommended public bridge for a limit argument. -/
theorem sphere_image_eq_of_isEmbedding_of_subset
    {f : BingSphereS2 → BingSphereE3} (hf : IsEmbedding f)
    (h : BingSphereE3 ≃ₜ BingSphereE3)
    (hsub : range f ⊆ h '' BingSphereS2) :
    range f = h '' BingSphereS2 :=
  sphere_image_eq_of_continuous_injective_of_subset hf.continuous hf.injective h hsub

/- This is the one-sided limit form needed by the ambient straightening
   argument.  Uniform convergence of the ambient stages plus only the
   boundary-to-stage estimate gives `range f ⊆ H '' S²`; sphere rigidity then
   recovers equality and removes the reverse Hausdorff estimate. -/
theorem sphere_image_eq_of_uniform_limit_of_one_sided_approximation
    {hseq : ℕ → BingSphereE3 ≃ₜ BingSphereE3}
    (H : BingSphereE3 ≃ₜ BingSphereE3)
    {f : BingSphereS2 → BingSphereE3} (hf : Continuous f)
    (hinj : Function.Injective f)
    (hlim : TendstoUniformly (fun n => (hseq n : BingSphereE3 → BingSphereE3))
      H atTop)
    (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0))
    (hbackward : ∀ n, ∀ y ∈ range f, ∃ x ∈ BingSphereS2,
      dist ((hseq n) x) y ≤ c n) :
    range f = H '' BingSphereS2 := by
  have hHS : IsClosed (H '' BingSphereS2) :=
    ((isCompact_sphere (0 : BingSphereE3) 1).image H.continuous).isClosed
  have hsub : range f ⊆ H '' BingSphereS2 := by
    intro y hy
    apply hHS.closure_eq.subset
    apply Metric.mem_closure_iff.mpr
    intro epsilon hepsilon
    have hu := (Metric.tendstoUniformly_iff.mp hlim) (epsilon / 2)
      (half_pos hepsilon)
    have hv := hc.eventually (gt_mem_nhds (half_pos hepsilon))
    obtain ⟨n, hn, hcn⟩ := (hu.and hv).exists
    obtain ⟨x, hx, hxy⟩ := hbackward n y hy
    refine ⟨H x, ⟨x, hx, rfl⟩, ?_⟩
    calc
      dist y (H x) = dist (H x) y := dist_comm _ _
      _ ≤ dist (H x) ((hseq n) x) + dist ((hseq n) x) y :=
        dist_triangle _ _ _
      _ ≤ dist (H x) ((hseq n) x) + c n := add_le_add le_rfl hxy
      _ < epsilon / 2 + epsilon / 2 := add_lt_add (hn x) hcn
      _ = epsilon := add_halves epsilon
  exact sphere_image_eq_of_continuous_injective_of_subset hf hinj H hsub

theorem sphere_image_eq_of_uniform_limit_of_one_sided_approximation_of_isEmbedding
    {hseq : ℕ → BingSphereE3 ≃ₜ BingSphereE3}
    (H : BingSphereE3 ≃ₜ BingSphereE3)
    {f : BingSphereS2 → BingSphereE3} (hf : IsEmbedding f)
    (hlim : TendstoUniformly (fun n => (hseq n : BingSphereE3 → BingSphereE3))
      H atTop)
    (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0))
    (hbackward : ∀ n, ∀ y ∈ range f, ∃ x ∈ BingSphereS2,
      dist ((hseq n) x) y ≤ c n) :
    range f = H '' BingSphereS2 :=
  sphere_image_eq_of_uniform_limit_of_one_sided_approximation H hf.continuous
    hf.injective hlim c hc hbackward

end RauzyN4


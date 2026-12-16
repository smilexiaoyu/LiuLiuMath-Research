import RauzyN4.BingProgressGeometryBundle

noncomputable section
open Set Metric Topology Filter TopologicalSpace

namespace RauzyN4.BingStableLimitPatch
open BingOriginalSphereRetraction

set_option autoImplicit false
set_option Elab.async false

/-- If actual inverse charts have already stabilized on an open physical
set, the forward limit has exactly the old chart on its preimage, and no
other source point can map into that set. -/
theorem stable_inverse_patch (G : ℕ → E ≃ₜ E) {F : E → E}
    (lim : TendstoUniformly (fun n => (G n : E → E)) F atTop) {V : Set E} (op : IsOpen V)
    (N : ℕ) (fixed : ∀ n ≥ N, EqOn (G n).symm (G N).symm V) :
    F ⁻¹' V = (G N) ⁻¹' V ∧ EqOn F (G N) ((G N) ⁻¹' V) ∧
      ∀ y ∈ V, F ⁻¹' {y} = {(G N).symm y} := by
  have exactF (x : E) (hx : G N x ∈ V) : F x = G N x := by
    apply tendsto_nhds_unique (lim.tendsto_at x)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have eq : (G n).symm (G N x) = x := (fixed n hn hx).trans ((G N).symm_apply_apply x)
    exact ((G n).symm_apply_eq.mp eq)
  have exactI (x : E) (hy : F x ∈ V) : (G N).symm (F x) = x := by
    apply tendsto_nhds_unique ((G N).symm.continuous.continuousAt.tendsto.comp (lim.tendsto_at x))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N,(lim.tendsto_at x).eventually (op.mem_nhds hy)] with n hn hv
    exact ((G n).symm_apply_apply x).symm.trans (fixed n hn hv)
  have eqV : F ⁻¹' V = (G N) ⁻¹' V := by
    ext x
    change F x ∈ V ↔ G N x ∈ V
    constructor
    · intro hx
      have eq : G N x = F x := (congrArg (G N) (exactI x hx)).symm.trans ((G N).apply_symm_apply _)
      exact eq.symm ▸ hx
    · intro hx
      exact (exactF x hx).symm ▸ hx
  refine ⟨eqV,fun x hx => exactF x hx,?_⟩
  intro y hy
  ext x
  constructor
  · intro hx
    change F x = y at hx
    exact (exactI x (hx.symm ▸ hy)).symm.trans (congrArg (G N).symm hx)
  · rintro (rfl : x = (G N).symm y)
    exact (exactF _ (by simpa only [Homeomorph.apply_symm_apply] using hy)).trans ((G N).apply_symm_apply y)

/-- Stabilizing an open part of the standard source equivalently makes
its entire physical image a region with singleton fibers of the limit. -/
theorem stable_forward_patch (G : ℕ → E ≃ₜ E) {F : E → E}
    (lim : TendstoUniformly (fun n => (G n : E → E)) F atTop) {V : Set E} (op : IsOpen V)
    (N : ℕ) (fixed : ∀ n ≥ N, EqOn (G n) (G N) V) :
    F ⁻¹' ((G N) '' V) = V ∧ EqOn F (G N) V ∧
      ∀ y ∈ (G N) '' V, F ⁻¹' {y} = {(G N).symm y} := by
  have inv (n : ℕ) (hn : N ≤ n) : EqOn (G n).symm (G N).symm ((G N) '' V) := by
    rintro _ ⟨x,hx,rfl⟩
    rw [(G N).symm_apply_apply]
    exact (G n).symm_apply_eq.mpr (fixed n hn hx).symm
  simpa only [Homeomorph.preimage_image] using stable_inverse_patch G lim ((G N).isOpenMap V op) N inv

end RauzyN4.BingStableLimitPatch

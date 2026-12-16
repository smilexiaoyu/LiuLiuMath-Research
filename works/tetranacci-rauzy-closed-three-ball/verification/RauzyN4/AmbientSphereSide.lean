import RauzyN4.CompactSphereSide

/-! The SAME ambient boundary-standardizing homeomorphism also standardizes
the compact regular closed body. No new homeomorphism is assumed or chosen. -/
noncomputable section
open Set Topology Metric
namespace RauzyN4.AmbientSphereSide
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {X E:Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem same_homeomorph_image_body (K:Set X) (hK:IsCompact K) (hne:K.Nonempty)
    (hreg:closure (interior K)=K) (h:X≃ₜE) (r:ℝ) (hr:0<r)
    (hbd:h '' frontier K⊆sphere (0:E) r) : h '' K=closedBall (0:E) r := by
  have hrK:closure (interior (h '' K))=h '' K:=by
    rw [←h.image_interior,←h.image_closure,hreg]
  apply CompactSphereSide.compact_regular_eq_closedBall (h '' K) (hK.image h.continuous)
    (hne.image h) hrK r hr
  rw [←h.image_frontier]
  exact hbd

theorem same_homeomorph_image_interior (K:Set X) (hK:IsCompact K) (hne:K.Nonempty)
    (hreg:closure (interior K)=K) (h:X≃ₜE) (r:ℝ) (hr:0<r)
    (hbd:h '' frontier K⊆sphere (0:E) r) : h '' interior K=ball (0:E) r := by
  rw [h.image_interior,same_homeomorph_image_body K hK hne hreg h r hr hbd,
    interior_closedBall _ hr.ne']

theorem same_homeomorph_image_complement (K:Set X) (hK:IsCompact K) (hne:K.Nonempty)
    (hreg:closure (interior K)=K) (h:X≃ₜE) (r:ℝ) (hr:0<r)
    (hbd:h '' frontier K⊆sphere (0:E) r) : h '' Kᶜ=(closedBall (0:E) r)ᶜ := by
  rw [h.image_compl,same_homeomorph_image_body K hK hne hreg h r hr hbd]

theorem body_preimage_is_exact (K:Set X) (hK:IsCompact K) (hne:K.Nonempty)
    (hreg:closure (interior K)=K) (h:X≃ₜE) (r:ℝ) (hr:0<r)
    (hbd:h '' frontier K⊆sphere (0:E) r) :
    K=h ⁻¹' closedBall (0:E) r := by
  rw [←same_homeomorph_image_body K hK hne hreg h r hr hbd,preimage_image_eq _ h.injective]

end RauzyN4.AmbientSphereSide

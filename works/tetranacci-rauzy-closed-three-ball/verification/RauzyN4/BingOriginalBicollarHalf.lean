import RauzyN4.BingSphereSingularBicollar
import RauzyN4.OriginalComplementOneULCCertified

noncomputable section
open Set Metric Topology
open scoped ContinuousMap

namespace RauzyN4.BingOriginalBicollarHalf
open R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

/-- Select the half of the actual singular bicollar associated with the
component of the anchor. Reparametrize only time, orienting the half toward
its trace on the original boundary at time one. -/
theorem exists_actual_component_half (a : Space3) (ha : a ∈ (range boundaryEmbedding)ᶜ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : C(StandardSphere, Space3)) (H : C(unitInterval × StandardSphere, Space3)),
      range F ⊆ connectedComponentIn (range boundaryEmbedding)ᶜ a ∧
      (∀ q, dist (F q) (boundaryEmbedding q) < ε) ∧
      (∀ q, H (0, q) = F q) ∧
      (∀ q, H (1, q) = boundaryEmbedding q) ∧
      (∀ t q, t < 1 → H (t, q) ∈ connectedComponentIn (range boundaryEmbedding)ᶜ a) ∧
      ∀ z, dist (H z) (boundaryEmbedding z.2) < ε := by
  obtain ⟨b, c, hb, hc, hdis, B, hmid, hleft, hright, _, hnear⟩ :=
    BingSphereSingularBicollar.exists_original_sphere_singular_bicollar boundaryEmbedding
      boundaryEmbedding_isClosedEmbedding.isEmbedding
      OriginalComplementOneULCCertified.boundary_embedding_small_circle_filling hε
  have hne : connectedComponentIn (range boundaryEmbedding)ᶜ b ≠
      connectedComponentIn (range boundaryEmbedding)ᶜ c := by
    intro heq
    have hmem := mem_connectedComponentIn hb
    exact Set.disjoint_left.mp hdis hmem (heq ▸ hmem)
  have hcases (x : Space3) (hx : x ∈ (range boundaryEmbedding)ᶜ) :
      connectedComponentIn (range boundaryEmbedding)ᶜ x = euclideanInside ∨
      connectedComponentIn (range boundaryEmbedding)ᶜ x = euclideanOutside := by
    rw [boundaryEmbedding_range] at hx ⊢
    exact every_complement_component hx
  have hside : connectedComponentIn (range boundaryEmbedding)ᶜ a =
        connectedComponentIn (range boundaryEmbedding)ᶜ b ∨
      connectedComponentIn (range boundaryEmbedding)ᶜ a =
        connectedComponentIn (range boundaryEmbedding)ᶜ c := by
    rcases hcases b hb with hi | ho
    · have hco := (hcases c hc).resolve_left (fun hci => hne (hi.trans hci.symm))
      exact (hcases a ha).imp (fun h => h.trans hi.symm) (fun h => h.trans hco.symm)
    · have hci := (hcases c hc).resolve_right (fun hco => hne (ho.trans hco.symm))
      exact (hcases a ha).elim (fun h => Or.inr (h.trans hci.symm)) (fun h => Or.inl (h.trans ho.symm))
  let m : unitInterval := ⟨(1 : ℝ) / 2, by constructor <;> norm_num⟩
  have hselect : ∃ τ : C(unitInterval, unitInterval), τ 1 = m ∧
      ∀ t q, t < 1 → B (τ t, q) ∈ connectedComponentIn (range boundaryEmbedding)ᶜ a := by
    rcases hside with hs | hs
    · let τ : C(unitInterval, unitInterval) :=
        ⟨fun t => ⟨(t : ℝ) / 2, ⟨by linarith [t.property.1], by linarith [t.property.2]⟩⟩,
          (continuous_subtype_val.div_const (2 : ℝ)).subtype_mk _⟩
      refine ⟨τ, Subtype.ext rfl, ?_⟩
      intro t q ht
      rw [hs]
      apply hleft
      change (t : ℝ) / 2 < 1 / 2
      linarith only [show (t : ℝ) < 1 from ht]
    · let τ : C(unitInterval, unitInterval) :=
        ⟨fun t => ⟨1 - (t : ℝ) / 2, ⟨by linarith [t.property.2], by linarith [t.property.1]⟩⟩,
          (continuous_const.sub (continuous_subtype_val.div_const (2 : ℝ))).subtype_mk _⟩
      refine ⟨τ, ?_, ?_⟩
      · apply Subtype.ext
        change 1 - (1 : ℝ) / 2 = 1 / 2
        norm_num
      · intro t q ht
        rw [hs]
        apply hright
        change 1 / 2 < 1 - (t : ℝ) / 2
        linarith only [show (t : ℝ) < 1 from ht]
  obtain ⟨τ, hτ, hτside⟩ := hselect
  let H : C(unitInterval × StandardSphere, Space3) :=
    B.comp ⟨fun z => (τ z.1, z.2), (τ.continuous.comp continuous_fst).prodMk continuous_snd⟩
  let F : C(StandardSphere, Space3) :=
    ⟨fun q => H (0, q), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hH (t : unitInterval) (q : StandardSphere) (ht : t < 1) :
      H (t, q) ∈ connectedComponentIn (range boundaryEmbedding)ᶜ a := hτside t q ht
  have hHNear (z : unitInterval × StandardSphere) :
      dist (H z) (boundaryEmbedding z.2) < ε := hnear (τ z.1, z.2)
  have hzero : (0 : unitInterval) < 1 := by
    change (0 : ℝ) < 1
    norm_num
  refine ⟨F, H, ?_, fun q => hHNear (0, q), fun _ => rfl, ?_, hH, hHNear⟩
  · rintro _ ⟨q, rfl⟩
    exact hH 0 q hzero
  · intro q
    change B (τ 1, q) = boundaryEmbedding q
    rw [hτ]
    exact hmid q

/-- The bounded component of the actual original sphere supplies the inward
half, at the original scale and on the full original parameter sphere. -/
theorem exists_actual_inner_half {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : C(StandardSphere, Space3)) (H : C(unitInterval × StandardSphere, Space3)),
      range F ⊆ euclideanInside ∧
      (∀ q, dist (F q) (boundaryEmbedding q) < ε) ∧
      (∀ q, H (0, q) = F q) ∧
      (∀ q, H (1, q) = boundaryEmbedding q) ∧
      (∀ t q, t < 1 → H (t, q) ∈ euclideanInside) ∧
      ∀ z, dist (H z) (boundaryEmbedding z.2) < ε := by
  obtain ⟨a, ha⟩ := euclideanInside_isConnected.nonempty
  have hac : a ∈ (range boundaryEmbedding)ᶜ := by
    rw [boundaryEmbedding_range]
    exact actualComplementPair.left_subset_compl ha
  obtain ⟨F, H, hF, hnear, h0, h1, hside, hclose⟩ := exists_actual_component_half a hac hε
  rw [boundaryEmbedding_range, connectedComponentIn_eq_inside ha] at hF hside
  exact ⟨F, H, hF, hnear, h0, h1, hside, hclose⟩

end RauzyN4.BingOriginalBicollarHalf

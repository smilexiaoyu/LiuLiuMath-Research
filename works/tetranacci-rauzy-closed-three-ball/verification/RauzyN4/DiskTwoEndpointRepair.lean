import RauzyN4.ActualDiskEndpointRepair

/-!
Both endpoints are repaired inside internally chosen disjoint open
neighbourhoods.  The second actual ambient move leaves the first repaired
germ unchanged.  All original boundary values are retained throughout.
-/
noncomputable section

open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.DiskTwoEndpointRepair

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

structure Data (K F : Geometry.SimplicialComplex ℝ E) (Q : Set E) (x y : E)
    extends ActualDiskEndpointRepair.Data K F Q x univ where
  otherEndpoint : E
  otherEndpoint_ne : otherEndpoint ≠ y
  other_intersection_germ : ∀ᶠ z in 𝓝 y,
    z ∈ (motion '' Q) ∩ F.space ↔ z ∈ segment ℝ y otherEndpoint

/-- Only the original proper disk, split carriers, and marked rim arcs
are input.  Disjoint supports, both new crosscuts, and both ambient
motions are all chosen internally. -/
theorem exists_actual_two_endpoint_repair
    (hdim : Module.finrank ℝ E = 3)
    (K F : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite F.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hF : IsCombinatorialManifoldWithBoundary 2 F)
    {X Y : Set E} (hX : IsPolyhedron X) (hY : IsPolyhedron Y)
    (hcover : K.space = X ∪ Y) (hmeet : X ∩ Y = F.space)
    {Q : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) Q)
    (hQK : Q ⊆ K.space)
    (hQproper : Q ∩ (boundaryComplex 3 K).space = r '' stdSimplexBoundary 2)
    {A B : Set E} {α β : ℝ → E}
    (hα : IsPLHomeomorphOn α (Icc (0 : ℝ) 1) A)
    (hβ : IsPLHomeomorphOn β (Icc (0 : ℝ) 1) B)
    (hrim : r '' stdSimplexBoundary 2 = A ∪ B)
    (hAX : A ⊆ X) (hBY : B ⊆ Y)
    {x y : E} (hxy : x ≠ y)
    (hα0 : α 0 = x) (hα1 : α 1 = y) (hβ0 : β 0 = x) (hβ1 : β 1 = y)
    (hAF : A ∩ F.space = {x, y}) (hBF : B ∩ F.space = {x, y})
    (hxFbd : x ∈ (boundaryComplex 2 F).space)
    (hyFbd : y ∈ (boundaryComplex 2 F).space)
    (hxproper : ∀ᶠ z in 𝓝 x,
      (z ∈ F.space ∧ z ∈ (boundaryComplex 3 K).space) ↔
        z ∈ (boundaryComplex 2 F).space)
    (hyproper : ∀ᶠ z in 𝓝 y,
      (z ∈ F.space ∧ z ∈ (boundaryComplex 3 K).space) ↔
        z ∈ (boundaryComplex 2 F).space) :
    Nonempty (Data K F Q x y) := by
  classical
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hxy
  obtain ⟨first⟩ := ActualDiskEndpointRepair.exists_actual_endpoint_repair hdim K F hK hF
    hX hY hcover hmeet hr hQK hQproper hα hβ hrim hAX hBY hxy
    hα0 hα1 hβ0 hβ1 hAF hBF hxFbd hxproper hU hxU
  obtain ⟨hr₁, hQ₁K, hmark₁, hproper₁⟩ := first.preserves_disk hr hQK hQproper
  have hrim₁ : (first.motion ∘ r) '' stdSimplexBoundary 2 = r '' stdSimplexBoundary 2 := by
    apply EqOn.image_eq
    intro t ht
    exact hmark₁ t ht
  have hproper₁' : (first.motion '' Q) ∩ (boundaryComplex 3 K).space =
      (first.motion ∘ r) '' stdSimplexBoundary 2 := hproper₁.trans hrim₁.symm
  have hrim₁' : (first.motion ∘ r) '' stdSimplexBoundary 2 = A ∪ B := hrim₁.trans hrim
  have hαr : IsPLHomeomorphOn (fun t => α (1 - t)) (Icc (0 : ℝ) 1) A :=
    isPLHomeomorphOn_comp_one_sub hα
  have hβr : IsPLHomeomorphOn (fun t => β (1 - t)) (Icc (0 : ℝ) 1) B :=
    isPLHomeomorphOn_comp_one_sub hβ
  obtain ⟨second⟩ := ActualDiskEndpointRepair.exists_actual_endpoint_repair hdim K F hK hF
    hX hY hcover hmeet hr₁ hQ₁K hproper₁' hαr hβr hrim₁' hAX hBY hxy.symm
    (by simpa only [sub_zero] using hα1)
    (by simpa only [sub_self] using hα0)
    (by simpa only [sub_zero] using hβ1)
    (by simpa only [sub_self] using hβ0)
    (hAF.trans (pair_comm x y)) (hBF.trans (pair_comm x y)) hyFbd hyproper hV hyV
  let h : E ≃ₜ E := first.motion.trans second.motion
  have himage : h '' Q = second.motion '' (first.motion '' Q) := by
    rw [image_image]
    rfl
  have hh : IsPLHomeomorphOn h univ univ := first.motion_pl.trans second.motion_pl
  have hhK : IsPLHomeomorphOn h K.space K.space := first.carrier_pl.trans second.carrier_pl
  have hfix : EqOn h id (boundaryComplex 3 K).space := by
    intro z hz
    change second.motion (first.motion z) = z
    rw [first.boundary_fixed hz]
    change second.motion z = z
    exact second.boundary_fixed hz
  have hsecondU : EqOn second.motion id U := by
    intro z hz
    exact second.outside ((Set.disjoint_left.mp hUV) hz)
  have hleft : ∀ᶠ z in 𝓝 x,
      z ∈ (h '' Q) ∩ F.space ↔ z ∈ segment ℝ x first.endpoint := by
    filter_upwards [hU.mem_nhds hxU, first.intersection_germ] with z hzU hzg
    have hmem : z ∈ second.motion '' (first.motion '' Q) ↔ z ∈ first.motion '' Q := by
      constructor
      · rintro ⟨w, hw, hwz⟩
        have heq : w = z := second.motion.injective (hwz.trans (hsecondU hzU).symm)
        exact heq ▸ hw
      · intro hz
        exact ⟨z, hz, hsecondU hzU⟩
    rw [himage, mem_inter_iff, hmem]
    exact hzg
  have hright : ∀ᶠ z in 𝓝 y,
      z ∈ (h '' Q) ∩ F.space ↔ z ∈ segment ℝ y second.endpoint := by
    rw [himage]
    exact second.intersection_germ
  refine ⟨{
    motion := h
    motion_pl := hh
    outside := fun z hz => (hz (mem_univ z)).elim
    carrier_pl := hhK
    boundary_fixed := hfix
    fixed := ?_
    endpoint := first.endpoint
    endpoint_ne := first.endpoint_ne
    intersection_germ := hleft
    otherEndpoint := second.endpoint
    otherEndpoint_ne := second.endpoint_ne
    other_intersection_germ := hright }⟩
  change second.motion (first.motion x) = x
  rw [first.fixed]
  exact hsecondU hxU

end RauzyN4.DiskTwoEndpointRepair

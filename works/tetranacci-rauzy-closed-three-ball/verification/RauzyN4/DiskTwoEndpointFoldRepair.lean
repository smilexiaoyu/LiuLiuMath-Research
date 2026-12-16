import RauzyN4.DiskEndpointFoldRepair
import RauzyN4.DiskTwoEndpointRepair

/-!
Two actual endpoint motions with genuine folds.  The two support
neighborhoods are chosen disjointly.  The first whole short fold segment
lies in the first open support, so the second motion preserves all of
its local fold germs, as well as the endpoint intersection germ.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.DiskTwoEndpointFoldRepair

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local instance twoEndpointFoldDecidableEq : DecidableEq E3 := Classical.decEq _
open TwoEndpointProtectedTransversality

structure Data (K F : Geometry.SimplicialComplex ℝ E3) (Q : Set E3) (x y : E3)
    extends toTwoEndpointData : DiskTwoEndpointRepair.Data K F Q x y where
  first_fold : ∀ z ∈ segment ℝ x endpoint, z ≠ x → z ≠ endpoint →
    HasFoldGerm (motion '' Q) F.space z
  second_fold : ∀ z ∈ segment ℝ y otherEndpoint, z ≠ y → z ≠ otherEndpoint →
    HasFoldGerm (motion '' Q) F.space z

/-- Both real endpoint folds are produced from the original marked
disk and split carrier, with every point of the original rim fixed. -/
theorem exists_actual_two_endpoint_fold_repair
    (K F : Geometry.SimplicialComplex ℝ E3) [Finite K.faces] [Finite F.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hF : IsCombinatorialManifoldWithBoundary 2 F)
    {X Y : Set E3} (hX : IsPolyhedron X) (hY : IsPolyhedron Y)
    (hcover : K.space = X ∪ Y) (hmeet : X ∩ Y = F.space)
    {Q : Set E3} {r : (Fin 3 → ℝ) → E3}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) Q)
    (hQK : Q ⊆ K.space)
    (hQproper : Q ∩ (boundaryComplex 3 K).space = r '' stdSimplexBoundary 2)
    {A B : Set E3} {α β : ℝ → E3}
    (hα : IsPLHomeomorphOn α (Icc (0 : ℝ) 1) A)
    (hβ : IsPLHomeomorphOn β (Icc (0 : ℝ) 1) B)
    (hrim : r '' stdSimplexBoundary 2 = A ∪ B)
    (hAX : A ⊆ X) (hBY : B ⊆ Y)
    {x y : E3} (hxy : x ≠ y)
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
  obtain ⟨first⟩ := DiskEndpointFoldRepair.exists_actual_endpoint_fold_repair K F hK hF
    hX hY hcover hmeet hr hQK hQproper hα hβ hrim hAX hBY hxy
    hα0 hα1 hβ0 hβ1 hAF hBF hxFbd hxproper hU hxU
  obtain ⟨hr₁, hQ₁K, hmark₁, hproper₁⟩ :=
    first.toData.preserves_disk hr hQK hQproper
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
  obtain ⟨second⟩ := DiskEndpointFoldRepair.exists_actual_endpoint_fold_repair K F hK hF
    hX hY hcover hmeet hr₁ hQ₁K hproper₁' hαr hβr hrim₁' hAX hBY hxy.symm
    (by simpa only [sub_zero] using hα1)
    (by simpa only [sub_self] using hα0)
    (by simpa only [sub_zero] using hβ1)
    (by simpa only [sub_self] using hβ0)
    (hAF.trans (pair_comm x y)) (hBF.trans (pair_comm x y)) hyFbd hyproper hV hyV
  let h : E3 ≃ₜ E3 := first.motion.trans second.motion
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
  have hmemU (z : E3) (hzU : z ∈ U) : z ∈ h '' Q ↔ z ∈ first.motion '' Q := by
    rw [himage]
    constructor
    · rintro ⟨w, hw, hwz⟩
      have heq : w = z := second.motion.injective (hwz.trans (hsecondU hzU).symm)
      exact heq ▸ hw
    · intro hz
      exact ⟨z, hz, hsecondU hzU⟩
  have hleft : ∀ᶠ z in 𝓝 x,
      z ∈ (h '' Q) ∩ F.space ↔ z ∈ segment ℝ x first.endpoint := by
    filter_upwards [hU.mem_nhds hxU, first.intersection_germ] with z hzU hzg
    rw [mem_inter_iff, hmemU z hzU]
    exact hzg
  have hright : ∀ᶠ z in 𝓝 y,
      z ∈ (h '' Q) ∩ F.space ↔ z ∈ segment ℝ y second.endpoint := by
    rw [himage]
    exact second.intersection_germ
  have hleftFold : ∀ z ∈ segment ℝ x first.endpoint, z ≠ x → z ≠ first.endpoint →
      HasFoldGerm (h '' Q) F.space z := by
    intro z hz hzx hzc
    have hzU := first.segment_subset hz
    apply EndpointFoldLocalization.fold_germ_congr (first.fold_germ z hz hzx hzc)
    · filter_upwards [hU.mem_nhds hzU] with w hw
      exact hmemU w hw
    · exact Filter.Eventually.of_forall (fun _ => Iff.rfl)
  have hrightFold : ∀ z ∈ segment ℝ y second.endpoint, z ≠ y → z ≠ second.endpoint →
      HasFoldGerm (h '' Q) F.space z := by
    rw [himage]
    exact second.fold_germ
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
    other_intersection_germ := hright
    first_fold := hleftFold
    second_fold := hrightFold }⟩
  change second.motion (first.motion x) = x
  rw [first.fixed]
  exact hsecondU hxU

end RauzyN4.DiskTwoEndpointFoldRepair

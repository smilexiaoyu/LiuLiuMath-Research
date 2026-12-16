import RauzyN4.R148PathArcExtraction
import DifferentialGeometry.Topology.Connected.LastIntersection
import Mathlib.Topology.Connected.LocallyPathConnected

/-! Access arcs into a specified actual complementary component. The arc
meets the closed obstacle only at its initial endpoint and stays in the
prescribed original path image. No surface chart or accessible-point
assumption is used in the local open-patch existence theorem. -/
noncomputable section
open Set Topology Filter
open DifferentialGeometry.Topology
namespace RauzyN4.R148ComponentAccessArcs
open R148PathArcExtraction
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {X : Type*} [MetricSpace X]

/-- Cut at the last actual obstacle hit, then remove returns without adding
points. Injectivity ensures that no positive parameter returns to the hit. -/
theorem embedded_access_from_path (F : Set X) (hF : IsClosed F)
    (p x y : X) (hx : x ∈ F) (hy : y ∈ connectedComponentIn Fᶜ p)
    (γ : Path x y) :
    ∃ a ∈ F, ∃ η : Path a y, IsClosedEmbedding η ∧ range η ⊆ range γ ∧
      (∀ t : unitInterval, t ≠ 0 → η t ∈ connectedComponentIn Fᶜ p) ∧
      range η ∩ F = {a} := by
  have hyF : y ∉ F := connectedComponentIn_subset _ _ hy
  obtain ⟨c,hc,hcF,htail,hcomp⟩ := exists_last_intersection_segment hF
    (show (0 : ℝ) < 1 by norm_num) γ.extend γ.continuous_extend.continuousOn
    (by simpa only [γ.extend_zero] using hx)
    (by simpa only [γ.extend_one] using hyF)
  let ci : unitInterval := ⟨c,hc.1,hc.2.le⟩
  let a := γ ci
  have haF : a ∈ F := by
    change γ.extend (ci:ℝ) ∈ F at hcF
    rw [γ.extend_apply ci.property] at hcF
    exact hcF
  let β : Path a y := (γ.subpath ci 1).cast rfl γ.target.symm
  have hβimage : range β ⊆ range γ := by
    change range (γ.subpath ci 1) ⊆ range γ
    rw [Path.range_subpath]
    exact image_subset_range _ _
  have hβtail (t : unitInterval) (ht : t ≠ 0) :
      β t ∈ connectedComponentIn Fᶜ p := by
    let z : unitInterval := Icc.convexComb ci 1 t
    have htpos : 0 < (t : ℝ) :=
      lt_of_le_of_ne t.property.1 (fun h => ht (Subtype.ext h.symm))
    have hcz : c < (z : ℝ) := by
      change c < (1-(t:ℝ))*c+(t:ℝ)*1
      nlinarith [hc.2]
    have he : γ.extend (z : ℝ) = β t := γ.extend_apply z.property
    have hh : γ.extend (z : ℝ) ∈ connectedComponentIn Fᶜ (γ.extend 1) :=
      hcomp ⟨(z:ℝ),⟨hcz,z.property.2⟩,rfl⟩
    rw [γ.extend_one,← connectedComponentIn_eq hy] at hh
    exact he ▸ hh
  have hay : a ≠ y := fun he => hyF (he ▸ haF)
  obtain ⟨η,hη,hηβ⟩ := exists_embedded_path β hay
  have hηtail (t : unitInterval) (ht : t ≠ 0) :
      η t ∈ connectedComponentIn Fᶜ p := by
    obtain ⟨s,hs⟩ := hηβ (mem_range_self t)
    have hs0 : s ≠ 0 := by
      intro he
      have hta : η t = η 0 := by simpa only [he,β.source,η.source] using hs.symm
      exact ht (hη.injective hta)
    exact hs ▸ hβtail s hs0
  refine ⟨a,haF,η,hη,hηβ.trans hβimage,hηtail,?_⟩
  ext z
  constructor
  · rintro ⟨⟨t,rfl⟩,hz⟩
    by_cases ht : t = 0
    · simpa only [ht,η.source,mem_singleton_iff]
    · exact False.elim ((connectedComponentIn_subset _ _ (hηtail t ht)) hz)
  · intro hz
    change z = a at hz
    subst z
    exact ⟨⟨0,η.source⟩,haF⟩

/-- Accessible endpoints are dense in the full frontier, with their entire
short access arc in the supplied open patch. The endpoint is chosen in that
patch; it is not asserted equal to the prescribed frontier center x. -/
theorem exists_access_in_patch [LocallyPathConnectedSpace X]
    (F : Set X) (hF : IsClosed F) (p : X) (N : Set X) (hN : IsOpen N)
    (x : X) (hxF : x ∈ F) (hxV : x ∈ closure (connectedComponentIn Fᶜ p))
    (hxN : x ∈ N) :
    ∃ a ∈ F ∩ N, ∃ y ∈ connectedComponentIn Fᶜ p,
      ∃ η : Path a y, IsClosedEmbedding η ∧ range η ⊆ N ∧
        (∀ t : unitInterval, t ≠ 0 → η t ∈ connectedComponentIn Fᶜ p) ∧
        range η ∩ F = {a} := by
  obtain ⟨M,⟨hM,hxM,hMc⟩,hMN⟩ :=
    (isOpen_isPathConnected_basis x).mem_iff.mp (hN.mem_nhds hxN)
  obtain ⟨y,hyM,hyV⟩ := (mem_closure_iff.mp hxV) M hM hxM
  obtain ⟨γ,hγ⟩ := hMc.joinedIn x hxM y hyM
  obtain ⟨a,haF,η,hη,hsub,htail,hinter⟩ :=
    embedded_access_from_path F hF p x y hxF hyV γ
  have himage : range η ⊆ N := hsub.trans ((range_subset_iff.mpr hγ).trans hMN)
  exact ⟨a,⟨haF,himage ⟨0,η.source⟩⟩,y,hyV,η,hη,himage,htail,hinter⟩

end RauzyN4.R148ComponentAccessArcs

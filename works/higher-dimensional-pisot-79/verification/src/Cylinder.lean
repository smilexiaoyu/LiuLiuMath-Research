/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

Nonempty open geometric cylinders in the actual original-length flow.
-/
import Rectangularization

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Pisot79.Native

open Pisot79.Rule
open Pisot79.Rule.Letter
open LiuLiuMath.CRC
open LiuLiuMath.CRC.RealSubstitution
open Set Filter Topology

def middleWindow : Set ℝ := Ioo (-2 * phi / 3) (-phi / 3)

def centralCylinder (g : G) : Set X :=
  {x | ∃ u, OccX x u (A,g) ∧ u ∈ middleWindow}

def centralD : Set X := centralCylinder 1

theorem centralCylinder_nonempty (g : G) : (centralCylinder g).Nonempty := by
  obtain ⟨x,hx⟩ := VTile.realizes (S := cover) flowX cover_primitive expansion_gt_one (A,g)
  have hx' : OccX x 0 (A,g) := hx
  refine ⟨flowX (phi/2) x,-phi/2,?_,?_,?_⟩
  · simpa only [zero_sub,neg_div] using hx'.flow (phi/2)
  · linarith [phi_pos]
  · linarith [phi_pos]

theorem centralCylinder_isOpen (g : G) : IsOpen (centralCylinder g) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨u,hu,hul,hur⟩
  let ε := min (u - (-2 * phi / 3)) ((-phi / 3) - u)
  have hε : 0 < ε := lt_min (sub_pos.mpr hul) (sub_pos.mpr hur)
  have hl : ε ≤ u - (-2 * phi / 3) := min_le_left _ _
  have hr : ε ≤ (-phi / 3) - u := min_le_right _ _
  filter_upwards [VTile.localMatch flowX_physical hu ε hε] with y hy
  obtain ⟨w,hw,he⟩ := hy
  obtain ⟨he₁,he₂⟩ := abs_lt.mp he
  refine ⟨w,hw,?_,?_⟩ <;> change _ < _ <;> linarith

theorem centralCylinder_deck (g h : G) :
    deck g '' centralCylinder h = centralCylinder (g*h) := by
  ext x
  constructor
  · rintro ⟨y,⟨u,hu,hw⟩,rfl⟩
    exact ⟨u,hu.deck g,hw⟩
  · rintro ⟨u,hu,hw⟩
    refine ⟨deck g⁻¹ x,?_,?_⟩
    · refine ⟨u,?_,hw⟩
      simpa [deckLetter,mul_assoc] using hu.deck g⁻¹
    · rw [← deck_mul,mul_inv_cancel,deck_one]

theorem centralCylinder_disjoint {g h : G} (hne : g ≠ h) :
    Disjoint (centralCylinder g) (centralCylinder h) := by
  rw [disjoint_left]
  rintro x ⟨u,hu,hul,hur⟩ ⟨v,hv,hvl,hvr⟩
  have e := OccX.unique hu hv (t := 0)
    ⟨by change u ≤ 0; linarith [phi_pos], by change 0 < u + phi; linarith [phi_pos]⟩
    ⟨by change v ≤ 0; linarith [phi_pos], by change 0 < v + phi; linarith [phi_pos]⟩
  exact hne (congrArg Prod.snd e.2)

theorem centralD_nonempty : centralD.Nonempty := centralCylinder_nonempty 1
theorem centralD_isOpen : IsOpen centralD := centralCylinder_isOpen 1

theorem centralD_deck_pairwise_disjoint :
    Pairwise (fun g h : G => Disjoint (deck g '' centralD) (deck h '' centralD)) := by
  intro g h hne
  simpa only [centralD,centralCylinder_deck,mul_one] using centralCylinder_disjoint hne

def centralRectangle (T : RectanglePatch) : Prop :=
  ∃ u v, ((A,A,1),(u,v)) ∈ T ∧ u ∈ middleWindow ∧ v ∈ middleWindow

theorem centralRectangle_iff (p : X × X) :
    centralRectangle (rectanglePatch p) ↔
      ∃ g : G, p.1 ∈ centralCylinder g ∧ p.2 ∈ centralCylinder g := by
  constructor
  · rintro ⟨u,v,⟨g,h,hg,hh,he⟩,hu,hv⟩
    have eh : g = h := by
      change g⁻¹ * h = 1 at he
      exact inv_mul_eq_one.mp he
    subst h
    exact ⟨g,⟨u,hg,hu⟩,⟨v,hh,hv⟩⟩
  · rintro ⟨g,⟨u,hu,hw⟩,⟨v,hv,hz⟩⟩
    exact ⟨u,v,⟨g,g,hu,hv,by simp [relative]⟩,hw,hz⟩

#print axioms centralD_nonempty
#print axioms centralD_isOpen
#print axioms centralD_deck_pairwise_disjoint
#print axioms centralRectangle_iff

end Pisot79.Native

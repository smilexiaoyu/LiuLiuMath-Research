-- Modified for the Tetranacci Rauzy formalization. See third-party/README.md.
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.Separation.Hausdorff

open Set Topology

namespace RauzyN4.BrownConjugate

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

open Classical in
noncomputable def conjugateMap (e : _root_.OpenPartialHomeomorph X Y)
    (h : Y → Y) : X → X := e.source.piecewise (e.symm ∘ h ∘ e) id

theorem conjugateMap_of_mem (e : _root_.OpenPartialHomeomorph X Y)
    (h : Y → Y) {x : X} (hx : x ∈ e.source) : conjugateMap e h x = e.symm (h (e x)) := by
  classical
  exact piecewise_eq_of_mem e.source (e.symm ∘ h ∘ e) id hx

theorem conjugateMap_of_notMem (e : _root_.OpenPartialHomeomorph X Y)
    (h : Y → Y) {x : X} (hx : x ∉ e.source) : conjugateMap e h x = x := by
  classical
  exact piecewise_eq_of_notMem e.source (e.symm ∘ h ∘ e) id hx

theorem conjugateMap_eqOn_compl (e : _root_.OpenPartialHomeomorph X Y)
    {h : Y → Y} {C : Set Y} (hfix : EqOn h id Cᶜ) :
    EqOn (conjugateMap e h) id (e.symm '' C)ᶜ := by
  classical
  intro x hx
  by_cases hxsource : x ∈ e.source
  · have hxC : e x ∉ C := fun heC => hx ⟨e x, heC, e.left_inv hxsource⟩
    rw [conjugateMap_of_mem e h hxsource, hfix hxC, id_eq, e.left_inv hxsource]
    rfl
  · exact conjugateMap_of_notMem e h hxsource

theorem continuous_conjugateMap [T2Space X]
    (e : _root_.OpenPartialHomeomorph X Y) {h : Y → Y} (hh : ContinuousOn h e.target)
    (hmap : MapsTo h e.target e.target) {C : Set Y} (hC : IsCompact C) (hCt : C ⊆ e.target)
    (hfix : EqOn h id Cᶜ) : Continuous (conjugateMap e h) := by
  classical
  have hclosed : IsClosed (e.symm '' C) :=
    (hC.image_of_continuousOn (e.continuousOn_symm.mono hCt)).isClosed
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ e.source
  · have hc : ContinuousAt (e.symm ∘ h ∘ e) x :=
      ((e.continuousAt_symm (hmap (e.map_source hx))).comp
        (hh.continuousAt (e.open_target.mem_nhds (e.map_source hx)))).comp (e.continuousAt hx)
    apply hc.congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hx] with z hz
    exact conjugateMap_of_mem e h hz
  · have hxC : x ∉ e.symm '' C := by
      rintro ⟨y, hy, rfl⟩
      exact hx (e.map_target (hCt hy))
    apply continuousAt_id.congr_of_eventuallyEq
    filter_upwards [hclosed.isOpen_compl.mem_nhds hxC] with z hz
    exact conjugateMap_eqOn_compl e hfix hz

noncomputable def conjugateHomeomorph [T2Space X]
    (e : _root_.OpenPartialHomeomorph X Y) (h : Y ≃ₜ Y)
    {C : Set Y} (hC : IsCompact C) (hCt : C ⊆ e.target) (hfix : EqOn h id Cᶜ) : X ≃ₜ X := by
  have hmaps : ∀ k : Y ≃ₜ Y, EqOn k id Cᶜ → MapsTo k e.target e.target := by
    intro k hk y hy
    by_contra hnot
    have hyC : k y ∉ C := fun hky => hnot (hCt hky)
    have heq : k y = y := k.injective (hk hyC)
    exact hnot (by rwa [heq])
  have hsymfix : EqOn h.symm id Cᶜ := by
    intro y hy
    have heq := congrArg h.symm (hfix hy)
    simpa only [Homeomorph.symm_apply_apply, id_eq] using heq.symm
  refine
    { toFun := conjugateMap e h
      invFun := conjugateMap e h.symm
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := continuous_conjugateMap e h.continuous.continuousOn (hmaps h hfix) hC hCt
          hfix
      continuous_invFun := continuous_conjugateMap e h.symm.continuous.continuousOn
        (hmaps h.symm hsymfix) hC hCt hsymfix }
  · intro x
    by_cases hx : x ∈ e.source
    · rw [conjugateMap_of_mem e h hx,
        conjugateMap_of_mem e h.symm (e.map_target (hmaps h hfix (e.map_source hx))),
        e.right_inv (hmaps h hfix (e.map_source hx)), h.symm_apply_apply, e.left_inv hx]
    · rw [conjugateMap_of_notMem e h hx, conjugateMap_of_notMem e h.symm hx]
  · intro x
    by_cases hx : x ∈ e.source
    · rw [conjugateMap_of_mem e h.symm hx,
        conjugateMap_of_mem e h (e.map_target (hmaps h.symm hsymfix (e.map_source hx))),
        e.right_inv (hmaps h.symm hsymfix (e.map_source hx)), h.apply_symm_apply, e.left_inv hx]
    · rw [conjugateMap_of_notMem e h.symm hx, conjugateMap_of_notMem e h hx]

theorem conjugateHomeomorph_apply [T2Space X]
    (e : _root_.OpenPartialHomeomorph X Y) (h : Y ≃ₜ Y)
    {C : Set Y} (hC : IsCompact C) (hCt : C ⊆ e.target) (hfix : EqOn h id Cᶜ) (x : X) :
    conjugateHomeomorph e h hC hCt hfix x = conjugateMap e h x := rfl

theorem conjugateHomeomorph_symm_apply [T2Space X]
    (e : _root_.OpenPartialHomeomorph X Y) (h : Y ≃ₜ Y)
    {C : Set Y} (hC : IsCompact C) (hCt : C ⊆ e.target) (hfix : EqOn h id Cᶜ) (x : X) :
    (conjugateHomeomorph e h hC hCt hfix).symm x = conjugateMap e h.symm x := rfl

end RauzyN4.BrownConjugate

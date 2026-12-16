import RauzyN4.R148AmbientMacroCover

/-! At every depth a body is the closure of points belonging to it alone.
This yields nonoverlap and the exact frontier of any marked union. -/

noncomputable section
open Set Filter Topology

namespace RauzyN4.R148MacroTilingFrontier

open R148SteppedSurfaceProjection R148LiteralMacroVertexOracle R148GlobalFacetParents
open R148SteppedSurfaceHomeomorph R148SteppedSurfaceLocallyFinite R148AmbientMacroCover

set_option autoImplicit false

private def Strict (t : R148LiteralMacroVertexOracle.Address) (x : R4) : Prop :=
  x t.2 = (t.1 t.2 : ℝ) ∧ ∀ k, k ≠ t.2 → (t.1 k : ℝ) < x k ∧ x k < (t.1 k : ℝ)+1

private theorem strict_mem {t : R148LiteralMacroVertexOracle.Address} {x : R4} (h : Strict t x) : x ∈ facet t.1 t.2 := by
  refine ⟨fun k => ?_, h.1⟩
  by_cases he : k = t.2
  · subst k
    rw [h.1]
    exact ⟨le_rfl, by linarith⟩
  · exact ⟨(h.2 k he).1.le, (h.2 k he).2.le⟩

private theorem strict_unique {t u : R148LiteralMacroVertexOracle.Address} {x : R4} (h : Strict t x)
    (hu : x ∈ facet u.1 u.2) : u = t := by
  have dirs : u.2 = t.2 := by
    by_contra hn
    obtain ⟨hl, hh⟩ := h.2 u.2 hn
    rw [hu.2] at hl hh
    have l : t.1 u.2 < u.1 u.2 := by exact_mod_cast hl
    have r : u.1 u.2 < t.1 u.2 + 1 := by exact_mod_cast hh
    omega
  refine Prod.ext ?_ dirs
  funext k
  by_cases hk : k = t.2
  · have hk' : k = u.2 := hk.trans dirs.symm
    have ha : x k = (u.1 k : ℝ) := by simpa only [hk'] using hu.2
    have hb : x k = (t.1 k : ℝ) := by simpa only [hk] using h.1
    exact_mod_cast ha.symm.trans hb
  · obtain ⟨hl, hh⟩ := h.2 k hk
    obtain ⟨ul, uh⟩ := hu.1 k
    have a : u.1 k < t.1 k + 1 := by exact_mod_cast ul.trans_lt hh
    have b : t.1 k < u.1 k + 1 := by exact_mod_cast hl.trans_le uh
    omega

private def proj (x : R4) : stablePlane := ⟨P x, total_P x⟩

private def uniqueFacet (t : R148LiteralMacroVertexOracle.Address) : Set stablePlane := {y |
  y ∈ projectedCarrier t ∧ ∀ u, y ∈ projectedCarrier u → u = t}

private theorem strict_projects {t : R148LiteralMacroVertexOracle.Address} (hv : ValidFacet t.1 t.2)
    {x : R4} (h : Strict t x) : proj x ∈ uniqueFacet t := by
  have hf := strict_mem h
  have hs : x ∈ surface := ⟨t.1, t.2, hv, hf⟩
  constructor
  · exact ⟨⟨x, hs⟩, ⟨hv, hf⟩, rfl⟩
  · rintro u ⟨w, hw, he⟩
    have hwu : w.val ∈ facet u.1 u.2 := hw.2
    have eqn : w.val = x := projection_injOn_surface w.property hs (congrArg Subtype.val he)
    exact strict_unique h (eqn ▸ hwu)

private theorem facet_dense (t : R148LiteralMacroVertexOracle.Address) : projectedCarrier t ⊆ closure (uniqueFacet t) := by
  rintro y ⟨w, hw, rfl⟩
  have ht : ValidFacet t.1 t.2 ∧ w.val ∈ facet t.1 t.2 := hw
  let c : R4 := fun k => (t.1 k : ℝ) + if k = t.2 then 0 else 1/2
  let mix (r : ℝ) : R4 := (1-r) • w.val + r • c
  let f (r : ℝ) := proj (mix r)
  have cont : Continuous f := by
    have hm : Continuous mix := by dsimp [mix]; fun_prop
    exact (continuous_P.comp hm).subtype_mk _
  have h0 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl, zero_le_one⟩
  have contained : f '' Ioo (0 : ℝ) 1 ⊆ uniqueFacet t := by
    rintro _ ⟨r, hr, rfl⟩
    apply strict_projects ht.1
    constructor
    · change (1-r) * w.val t.2 + r * c t.2 = _
      have fixed : c t.2 = (t.1 t.2 : ℝ) := by simp [c]
      rw [fixed, ht.2.2]
      ring
    · intro k hk
      have nonneg : 0 ≤ 1-r := by linarith [hr.2]
      have hl := mul_le_mul_of_nonneg_left (ht.2.1 k).1 nonneg
      have hh := mul_le_mul_of_nonneg_left (ht.2.1 k).2 nonneg
      change _ < (1-r) * w.val k + r * c k ∧ (1-r) * w.val k + r * c k < _
      simp only [c, if_neg hk]
      constructor <;> nlinarith [hr.1]
  have near := closure_mono contained (mem_closure_image cont.continuousAt h0)
  have same : f 0 = onSurface w := by
    apply Subtype.ext
    change P ((1-(0:ℝ)) • w.val + 0 • c) = P w.val
    simp
  exact same ▸ near

def exclusive (n : ℕ) (s : R148LiteralMacroVertexOracle.Address) : Set stablePlane := {y |
  y ∈ body n s ∧ ∀ t, y ∈ body n t → t = s}

theorem dense_exclusive (n : ℕ) (s : R148LiteralMacroVertexOracle.Address) : body n s ⊆ closure (exclusive n s) := by
  rintro y ⟨t, ht, hy⟩
  refine closure_mono (s := uniqueFacet t) ?_ (facet_dense t hy)
  rintro x ⟨hx, unique⟩
  refine ⟨⟨t, ht, hx⟩, ?_⟩
  rintro s' ⟨u, hu, hxu⟩
  rw [unique u hxu] at hu
  exact hu.symm.trans ht

private theorem some_body (n : ℕ) (x : stablePlane) : ∃ s, x ∈ body n s := by
  apply mem_iUnion.mp
  rw [iUnion_body]
  trivial

theorem exclusive_interior (n : ℕ) (s : R148LiteralMacroVertexOracle.Address) : exclusive n s ⊆ interior (body n s) := by
  intro x hx
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(body_locallyFinite n).eventually_subset (isClosed_body n) x] with y hy
  obtain ⟨t, ht⟩ := some_body n y
  exact hx.2 t (hy ht) ▸ ht

theorem body_regular_closed (n : ℕ) (s : R148LiteralMacroVertexOracle.Address) : closure (interior (body n s)) = body n s :=
  (closure_minimal interior_subset (isClosed_body n s)).antisymm
    ((dense_exclusive n s).trans (closure_mono (exclusive_interior n s)))

theorem body_disjoint_interior (n : ℕ) {s t : R148LiteralMacroVertexOracle.Address} (hne : s ≠ t) :
    Disjoint (body n s) (interior (body n t)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨y, hyt, hys⟩ := mem_closure_iff.mp (dense_exclusive n s hx)
    (interior (body n t)) isOpen_interior hy
  exact hne (hys.2 t (interior_subset hyt)).symm

def group (n : ℕ) (J : Set R148LiteralMacroVertexOracle.Address) : Set stablePlane := {x | ∃ s ∈ J, x ∈ body n s}

theorem isClosed_group (n : ℕ) (J : Set R148LiteralMacroVertexOracle.Address) : IsClosed (group n J) := by
  have he : group n J = ⋃ s : J, body n s.val := by
    ext x
    constructor
    · rintro ⟨s, hs, hx⟩
      exact mem_iUnion.mpr ⟨⟨s, hs⟩, hx⟩
    · intro hx
      obtain ⟨s, hs⟩ := mem_iUnion.mp hx
      exact ⟨s.val, s.property, hs⟩
  rw [he]
  exact ((body_locallyFinite n).comp_injective
    (Subtype.val_injective : Function.Injective (fun s : J => s.val))).isClosed_iUnion
      (fun s => isClosed_body n s.val)

theorem closure_compl_group (n : ℕ) (J : Set R148LiteralMacroVertexOracle.Address) :
    closure (group n J)ᶜ = group n Jᶜ := by
  apply Subset.antisymm
  · refine closure_minimal ?_ (isClosed_group n Jᶜ)
    intro x hx
    obtain ⟨s, hs⟩ := some_body n x
    exact ⟨s, fun h => hx ⟨s, h, hs⟩, hs⟩
  · rintro x ⟨s, hs, hx⟩
    refine closure_mono (s := exclusive n s) ?_ (dense_exclusive n s hx)
    rintro y hy ⟨t, ht, hyt⟩
    exact hs (hy.2 t hyt ▸ ht)

/-- Marking can be the children of one root, the descendants in a frozen
parent, or any other family in the complete ambient tiling. -/
theorem frontier_group (n : ℕ) (J : Set R148LiteralMacroVertexOracle.Address) :
    frontier (group n J) = group n J ∩ group n Jᶜ := by
  rw [frontier_eq_closure_inter_closure, (isClosed_group n J).closure_eq, closure_compl_group]

end RauzyN4.R148MacroTilingFrontier

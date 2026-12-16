import RauzyN4.BingRelativeFaceGeometry

/-!
A common point of any nonempty finite family of projected closed macro
carriers for the actual original seven-edge rule exists precisely when a
computed finite set of lattice corners is nonempty. Root addresses and
depths may differ. This candidate has no Python table as a hypothesis.
-/

noncomputable section

namespace RauzyN4.R148LiteralMacroVertexOracle

open Set R148SteppedSurfaceProjection Coloured

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

abbrev Address := Z4 × Fin 4

def outgoing (s : Address) : Finset Address :=
  ((Finset.univ : Finset (Fin 7)).filter fun e => edgeSource e = s.2).image
    fun e => (step s.1 e, edgeTarget e)

noncomputable def tiles (s : Address) : ℕ → Finset Address
  | 0 => {s}
  | n + 1 => (tiles s n).biUnion outgoing

theorem mem_outgoing_iff (s t : Address) : t ∈ outgoing s ↔
    ∃ e : Fin 7, edgeSource e = s.2 ∧ (step s.1 e, edgeTarget e) = t := by
  simp [outgoing]

theorem mem_tiles_iff (s t : Address) (n : ℕ) :
    t ∈ tiles s n ↔ Descendant s n t := by
  constructor
  · induction n generalizing t with
    | zero =>
      intro ht
      have eq : t = s := by simpa [tiles] using ht
      subst t
      exact Descendant.start (s := s)
    | succ n ih =>
      intro ht
      obtain ⟨u, hu, he⟩ := Finset.mem_biUnion.mp ht
      obtain ⟨e, hsrc, hdest⟩ := (mem_outgoing_iff u t).mp he
      rw [← hdest]
      exact Descendant.next (s := s) (ih u hu) e hsrc
  · intro ht
    induction ht with
    | start => simp [tiles]
    | next hu e hsrc ih =>
      exact Finset.mem_biUnion.mpr ⟨_, ih, (mem_outgoing_iff _ _).mpr ⟨e, hsrc, rfl⟩⟩

def bitVertex (s : Address) (bits : Fin 4 → Bool) : Z4 :=
  fun k => s.1 k + if k = s.2 then 0 else if bits k then 1 else 0

def vertices (s : Address) : Finset Z4 :=
  (Finset.univ : Finset (Fin 4 → Bool)).image (bitVertex s)

def IsCorner (w : Z4) (s : Address) : Prop :=
  (∀ k, s.1 k ≤ w k ∧ w k ≤ s.1 k + 1) ∧ w s.2 = s.1 s.2

theorem mem_vertices_iff (w : Z4) (s : Address) :
    w ∈ vertices s ↔ IsCorner w s := by
  simp only [vertices, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨bits, rfl⟩
    constructor
    · intro k
      by_cases h : k = s.2
      · simp [bitVertex, h] <;> omega
      · cases hb : bits k <;> simp [bitVertex, h, hb] <;> omega
    · simp [bitVertex]
  · rintro ⟨bounds, fixed⟩
    let bits : Fin 4 → Bool := fun k => decide (w k = s.1 k + 1)
    refine ⟨bits, ?_⟩
    funext k
    by_cases h : k = s.2
    · subst k
      simpa [bitVertex] using fixed.symm
    · by_cases hw : w k = s.1 k + 1
      · simp [bitVertex, h, bits, hw]
      · have hz : w k = s.1 k := by
          obtain ⟨hl, hg⟩ := bounds k
          omega
        simp [bitVertex, h, bits, hw, hz]

noncomputable def floorVertex (x : R4) : Z4 := fun k => ⌊x k⌋

theorem floorVertex_mem {x : R4} {s : Address} (hx : x ∈ facet s.1 s.2) :
    floorVertex x ∈ vertices s := by
  apply (mem_vertices_iff _ _).mpr
  constructor
  · intro k
    obtain ⟨hl, hg⟩ := hx.1 k
    constructor
    · exact Int.le_floor.mpr hl
    · have bound : (↑⌊x k⌋ : ℝ) ≤ (s.1 k : ℝ) + 1 := (Int.floor_le (x k)).trans hg
      change ⌊x k⌋ ≤ s.1 k + 1
      exact_mod_cast bound
  · simp [floorVertex, hx.2]

theorem latticeVec_mem_facet {w : Z4} {s : Address} (hw : w ∈ vertices s) :
    latticeVec w ∈ facet s.1 s.2 := by
  obtain ⟨bounds, fixed⟩ := (mem_vertices_iff _ _).mp hw
  constructor
  · intro k
    change (s.1 k : ℝ) ≤ (w k : ℝ) ∧ (w k : ℝ) ≤ (s.1 k : ℝ) + 1
    obtain ⟨hl, hg⟩ := bounds k
    constructor
    · exact_mod_cast hl
    · exact_mod_cast hg
  · change (w s.2 : ℝ) = (s.1 s.2 : ℝ)
    exact_mod_cast fixed

def macroVertices (s : Address) (n : ℕ) : Finset Z4 :=
  (tiles s n).biUnion vertices

def macroCarrier (s : Address) (n : ℕ) : Set R4 :=
  {x | ∃ t ∈ tiles s n, x ∈ facet t.1 t.2}

theorem macroCarrier_subset_surface {s : Address} (hs : ValidFacet s.1 s.2) (n : ℕ) :
    macroCarrier s n ⊆ surface := by
  rintro x ⟨t, ht, hx⟩
  exact ⟨t.1, t.2, descendant_valid hs ((mem_tiles_iff s t n).mp ht), hx⟩

theorem macroCarrier_zero (n : ℕ) (i : Fin 4) :
    macroCarrier (0, i) n = generatedCarrier n i := by
  ext x
  constructor
  · rintro ⟨⟨z, j⟩, ht, hx⟩
    exact ⟨z, j, (mem_tiles_iff _ _ _).mp ht, hx⟩
  · rintro ⟨z, j, ht, hx⟩
    exact ⟨(z, j), (mem_tiles_iff _ _ _).mpr ht, hx⟩

/-- A finite corner set for every arity at least one. -/
def commonVertices {m : ℕ} (roots : Fin (m + 1) → Address) (depth : Fin (m + 1) → ℕ) :
    Finset Z4 :=
  (macroVertices (roots 0) (depth 0)).filter fun w =>
    ∀ i, w ∈ macroVertices (roots i) (depth i)

theorem projected_macro_common_iff {m : ℕ} (roots : Fin (m + 1) → Address)
    (depth : Fin (m + 1) → ℕ) (hs : ∀ i, ValidFacet (roots i).1 (roots i).2) :
    (⋂ i, P '' macroCarrier (roots i) (depth i)).Nonempty ↔
      (commonVertices roots depth).Nonempty := by
  constructor
  · rintro ⟨y, hy⟩
    have each := mem_iInter.mp hy
    obtain ⟨x, hx, he⟩ := each 0
    have corners (i : Fin (m + 1)) : floorVertex x ∈ macroVertices (roots i) (depth i) := by
      obtain ⟨u, hu, hue⟩ := each i
      have ux : u = x := projection_injOn_surface
        (macroCarrier_subset_surface (hs i) _ hu)
        (macroCarrier_subset_surface (hs 0) _ hx) (hue.trans he.symm)
      subst u
      obtain ⟨t, ht, hxt⟩ := hu
      exact Finset.mem_biUnion.mpr ⟨t, ht, floorVertex_mem hxt⟩
    exact ⟨floorVertex x, Finset.mem_filter.mpr ⟨corners 0, corners⟩⟩
  · rintro ⟨w, hw⟩
    have each : ∀ i, w ∈ macroVertices (roots i) (depth i) := (Finset.mem_filter.mp hw).2
    refine ⟨P (latticeVec w), mem_iInter.mpr ?_⟩
    intro i
    obtain ⟨t, ht, hwt⟩ := Finset.mem_biUnion.mp (each i)
    exact ⟨latticeVec w, ⟨t, ht, latticeVec_mem_facet hwt⟩, rfl⟩

set_option maxRecDepth 16000 in
theorem all_colours_three_common_corner :
    commonVertices (m := 3) (fun i => (0, i)) (fun _ => 3) =
      {(![0, 1, 0, 0] : Z4)} := by decide

/-- Genuine simultaneous projected contact for the four literal macro-three prototypes. -/
theorem all_colours_three_contact :
    (⋂ i : Fin 4, P '' generatedCarrier 3 i).Nonempty := by
  have h := (projected_macro_common_iff (m := 3) (fun i => ((0 : Z4), i))
    (fun _ => 3) (fun i => valid_zero i)).mpr
    (by rw [all_colours_three_common_corner]; exact Finset.singleton_nonempty _)
  simpa only [macroCarrier_zero] using h

end RauzyN4.R148LiteralMacroVertexOracle

import RauzyN4.R148EqualDepthMacroTranslation
import RauzyN4.R148OriginalStripTable

/-! The actual physical 441 families and every compatible original carry pair
have the same common-point truth as the complete projected macro-three bodies. -/

noncomputable section

namespace RauzyN4.R148OriginalProjectedCornerRanks

open Set Coloured R148SteppedSurfaceProjection R148LiteralMacroVertexOracle
open R148MacroThreeCornerTables R148EqualDepthMacroTranslation
open R148OriginalCornerRanks R148OriginalStripTable

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

theorem linearIter_three (q : Z4) : linearIter q 3 = shift3 q := by
  funext k
  fin_cases k <;> simp [linearIter, linearStep, shift3, carryNext,
    Matrix.cons_val_two, Matrix.cons_val_three] <;> ring

theorem mem_macro_three (i : Fin 4) (q w : Z4) :
    w ∈ macroVertices (q,i) 3 ↔ w - shift3 q ∈ tableVertices i := by
  have h := mem_macroVertices_translate q ((0 : Z4),i) 3 w
  simpa only [translateRoot, add_zero, linearIter_three, macro_three_vertices] using h

def LiteralCornerFamily (F : R148MacroThreeCornerTables.Family) : Prop :=
  F ≠ [] ∧ ∃ w, ∀ p ∈ F, w ∈ macroVertices (p.2,p.1) 3

def ProjectedFamily (F : R148MacroThreeCornerTables.Family) : Prop :=
  F ≠ [] ∧ ∃ y, ∀ p ∈ F, y ∈ P '' macroCarrier (p.2,p.1) 3

theorem raw_iff_literal (F : R148MacroThreeCornerTables.Family) :
    RawFamily F ↔ LiteralCornerFamily F := by
  constructor
  · rintro ⟨ne,w,hw⟩
    exact ⟨ne,w,fun p hp => (mem_macro_three p.1 p.2 w).mpr (hw p hp)⟩
  · rintro ⟨ne,w,hw⟩
    exact ⟨ne,w,fun p hp => (mem_macro_three p.1 p.2 w).mp (hw p hp)⟩

theorem projected_iff_literal_of_valid_translate (F : R148MacroThreeCornerTables.Family)
    (t : Z4) (ht : ∀ p ∈ F, ValidFacet (t+p.2) p.1) :
    ProjectedFamily F ↔ LiteralCornerFamily F := by
  constructor
  · rintro ⟨hne,y,hy⟩
    cases F with
    | nil => exact (hne rfl).elim
    | cons p tail =>
      let z := y + P (latticeVec (linearIter t 3))
      have each (a : Fin 4 × Z4) (ha : a ∈ p::tail) :
          z ∈ P '' macroCarrier (translateRoot t (a.2,a.1)) 3 := by
        apply (projected_translate_mem t (a.2,a.1) 3 _).mpr
        have e : z - P (latticeVec (linearIter t 3)) = y := by dsimp [z]; abel
        rw [e]
        exact hy a ha
      have hbase : p ∈ p::tail := by simp
      obtain ⟨x,hx,he⟩ := each p hbase
      have hs : x ∈ surface :=
        macroCarrier_subset_surface (s := translateRoot t (p.2,p.1)) (ht p hbase) 3 hx
      refine ⟨hne, floorVertex x - linearIter t 3, ?_⟩
      intro a ha
      obtain ⟨u,hu,hue⟩ := each a ha
      have hsu : u ∈ surface :=
        macroCarrier_subset_surface (s := translateRoot t (a.2,a.1)) (ht a ha) 3 hu
      have hux : u = x := projection_injOn_surface hsu hs (hue.trans he.symm)
      subst u
      obtain ⟨f,hf,hxf⟩ := hu
      apply (mem_macroVertices_translate t (a.2,a.1) 3 (floorVertex x)).mp
      exact Finset.mem_biUnion.mpr ⟨f,hf,floorVertex_mem hxf⟩
  · rintro ⟨hne,w,hw⟩
    refine ⟨hne,P (latticeVec w),?_⟩
    intro p hp
    obtain ⟨f,hf,hfw⟩ := Finset.mem_biUnion.mp (hw p hp)
    exact ⟨latticeVec w, ⟨f,hf,latticeVec_mem_facet hfw⟩,rfl⟩

/-- No realizability assumptions remain on the 441 actual family rows. -/
theorem original_common_contact_iff_projected (s : Common.Data.StateId) :
    (Common.contact s).Nonempty ↔ ProjectedFamily (Common.Data.config s) := by
  obtain ⟨t,ht⟩ := original_family_has_valid_translate s
  exact (originalCommon_iff_raw s).trans ((raw_iff_literal _).trans
    (projected_iff_literal_of_valid_translate _ t ht).symm)

theorem pair_valid_translate (s : Kernel.StateId) (hc : PairHasCommonHeight s) :
    ∃ t : Z4, ∀ p ∈ pairFamily s, ValidFacet (t+p.2) p.1 := by
  obtain ⟨h, h0, h1⟩ := hc
  let roots : Fin 2 → R148LiteralMacroVertexOracle.Address := ![((0 : Z4),s.1),(Kernel.carryVector s.2.1,s.2.2)]
  have hh (i : Fin 2) :
      0 ≤ h + height (roots i).1 ∧ h + height (roots i).1 < R148SteppedSurfaceProjection.weight (roots i).2 := by
    fin_cases i
    · simpa [roots, height_zero] using h0
    · simpa [roots] using h1
  obtain ⟨t,ht⟩ := exists_valid_translate (m := 1) roots h hh
  refine ⟨t,?_⟩
  intro p hp
  simp only [pairFamily,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · simpa [translateRoot,roots] using ht 0
  · simpa [translateRoot,roots] using ht 1

/-- This forward-and-backward projected statement is restricted to actual
compatible placements. Their live count is exactly 112. -/
theorem original_compatible_pair_iff_projected (s : Kernel.StateId) (hc : PairHasCommonHeight s) :
    (Coloured.pairSet (Kernel.state s)).Nonempty ↔ ProjectedFamily (pairFamily s) := by
  obtain ⟨t,ht⟩ := pair_valid_translate s hc
  exact (originalPair_iff_raw s).trans ((raw_iff_literal _).trans
    (projected_iff_literal_of_valid_translate _ t ht).symm)

end RauzyN4.R148OriginalProjectedCornerRanks

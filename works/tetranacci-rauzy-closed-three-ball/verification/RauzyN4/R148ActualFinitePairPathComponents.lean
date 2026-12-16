import RauzyN4.R148AllStoppingPairModelsLPC
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Tactic

/-!
Actual finite path-component infrastructure for complete stopping-cell pairs.

This module consumes the actual all-threshold pair compact/LPC theorem.  It
uses Mathlib's genuine `ZerothHomotopy` quotient, not an atlas graph or a
finite component label.  The predicate version derives finiteness of the
complete stopping domain internally from `stoppingWords_finite`; the caller
supplies only the actual predicate and the actual `StopsAt` field of the new
cell.  No open-cut or interior finiteness is asserted here.

The source is staging-only.  Native compilation belongs to the root agent.
-/

noncomputable section

open Set Topology

namespace RauzyN4.R148ActualFinitePairPathComponents

open OriginalStopping
open R148ActualSecondMacroLiteralCells
open R148ActualSecondMacroWholePredecessorContacts
open R148ActualSecondMacroPredecessorFiltering

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

/-! A genuine quotient-level connector: equality of `ZerothHomotopy` classes
is exactly existence of a path in the represented topological space. -/
theorem zerothHomotopy_mk_eq_iff_joined
    {X : Type*} [TopologicalSpace X] (x y : X) :
    ZerothHomotopy.mk x = ZerothHomotopy.mk y ↔ Joined x y := by
  exact Quotient.eq

/-! The representative API is deliberately quotient-based.  A consumer gets
one actual point of the actual subtype and a proof that it represents the
requested actual component. -/
noncomputable def componentRepresentative
    {X : Type*} [TopologicalSpace X] (c : ZerothHomotopy X) : X :=
  Classical.choose (ZerothHomotopy.mk_surjective c)

theorem componentRepresentative_spec
    {X : Type*} [TopologicalSpace X] (c : ZerothHomotopy X) :
    ZerothHomotopy.mk (componentRepresentative c) = c := by
  exact Classical.choose_spec (ZerothHomotopy.mk_surjective c)

theorem joined_to_componentRepresentative
    {X : Type*} [TopologicalSpace X] (c : ZerothHomotopy X) (x : X)
    (hxc : ZerothHomotopy.mk x = c) :
    Joined x (componentRepresentative c) := by
  apply (zerothHomotopy_mk_eq_iff_joined x (componentRepresentative c)).mp
  exact hxc.trans (componentRepresentative_spec c).symm

theorem joinedIn_of_zerothHomotopy_mk_eq
    {X : Type*} [TopologicalSpace X] {S : Set X} {x y : X}
    (hx : x ∈ S) (hy : y ∈ S)
    (hxy : ZerothHomotopy.mk (⟨x, hx⟩ : S) =
      ZerothHomotopy.mk (⟨y, hy⟩ : S)) :
    JoinedIn S x y := by
  apply (joinedIn_iff_joined hx hy).mpr
  exact (zerothHomotopy_mk_eq_iff_joined
    (⟨x, hx⟩ : S) (⟨y, hy⟩ : S)).mp hxy

theorem joinedIn_to_componentRepresentative
    {X : Type*} [TopologicalSpace X] {S : Set X}
    (c : ZerothHomotopy S) (x : X) (hx : x ∈ S)
    (hxc : ZerothHomotopy.mk (⟨x, hx⟩ : S) = c) :
    JoinedIn S x (componentRepresentative c).val := by
  apply (joinedIn_iff_joined hx (componentRepresentative c).property).mpr
  exact joined_to_componentRepresentative c ⟨x, hx⟩ hxc

/-! The finite union topology proof is copied locally so GB exposes no
private FS helper as part of its contract.  It does not require intersections
to be connected: the finite disjoint sigma carrier maps onto the actual
union. -/
private theorem finite_union_locallyPathConnected
    {X : Type*} {ι : Type*} [TopologicalSpace X] [T2Space X]
    [Finite ι] (C : ι → Set X) (hc : ∀ i, IsCompact (C i))
    (hl : ∀ i, LocallyPathConnectedSpace ↥(C i)) :
    LocallyPathConnectedSpace ↥(⋃ i, C i) := by
  classical
  letI : ∀ i, CompactSpace ↥(C i) :=
    fun i => isCompact_iff_compactSpace.mp (hc i)
  letI : ∀ i, LocallyPathConnectedSpace ↥(C i) := hl
  let f : (Σ i, ↥(C i)) → ↥(⋃ i, C i) :=
    fun z => ⟨z.2.val, mem_iUnion.mpr ⟨z.1, z.2.property⟩⟩
  have hv : Continuous (fun z : Σ i, ↥(C i) => z.2.val) :=
    continuous_sigma fun _ => continuous_subtype_val
  have hf : Continuous f := hv.subtype_mk _
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
    exact ⟨⟨i, ⟨x.val, hi⟩⟩, rfl⟩
  exact (Topology.IsQuotientMap.of_surjective_continuous hs hf).locallyPathConnectedSpace

/-! Compact + LPC for every complete pair at every actual stopping threshold
gives a finite *real* quotient of path components. -/
theorem actual_stopping_pair_path_components_finite
    (q : ℕ) (b c : Blocks) (hb : StopsAt q b) (hc : StopsAt q c) :
    Finite (ZerothHomotopy ↥(planeCell b ∩ planeCell c)) := by
  obtain ⟨hcompact, hlpc⟩ :=
    R148AllStoppingPairModelsLPC.actual_stopping_pair_compact_locallyPathConnected
      q b c hb hc
  letI : CompactSpace ↥(planeCell b ∩ planeCell c) :=
    isCompact_iff_compactSpace.mp hcompact
  letI : LocallyPathConnectedSpace ↥(planeCell b ∩ planeCell c) := hlpc
  infer_instance

theorem actual_stopping_pair_components_finite
    (q : ℕ) (b c : Blocks) (hb : StopsAt q b) (hc : StopsAt q c) :
    Finite (ZerothHomotopy ↥(planeCell b ∩ planeCell c)) ∧
      Finite (ConnectedComponents ↥(planeCell b ∩ planeCell c)) := by
  letI : Finite (ZerothHomotopy ↥(planeCell b ∩ planeCell c)) :=
    actual_stopping_pair_path_components_finite q b c hb hc
  exact ⟨inferInstance, Finite.of_surjective
    (ZerothHomotopy.toConnectedComponents
      (X := ↥(planeCell b ∩ planeCell c)))
    (ZerothHomotopy.toConnectedComponents_surjective
      (X := ↥(planeCell b ∩ planeCell c)))⟩

/-! The finite full-predicate attachment.  `P` is an arbitrary member
predicate; no finite-domain, component-index, or topology certificate is an
input.  Finiteness comes from the actual complete `StopsAt q` carrier. -/
theorem full_predicate_attachment_path_components_finite
    (q : ℕ) (P : Blocks → Prop) (newCell : Blocks)
    (hn : StopsAt q newCell) :
    Finite (ZerothHomotopy ↥((⋃ b : {b : Blocks // StopsAt q b ∧ P b},
      planeCell b.val) ∩ planeCell newCell)) := by
  classical
  have hfinite : {b : Blocks | StopsAt q b ∧ P b}.Finite :=
    (stoppingWords_finite q).subset (fun _ hb => hb.1)
  letI : Finite {b : Blocks // StopsAt q b ∧ P b} := hfinite.to_subtype
  let C : {b : Blocks // StopsAt q b ∧ P b} → Set stablePlane :=
    fun b => planeCell b.val ∩ planeCell newCell
  have he :
      (⋃ b : {b : Blocks // StopsAt q b ∧ P b}, planeCell b.val) ∩
          planeCell newCell = ⋃ b, C b := by
    ext x
    constructor
    · rintro ⟨hx, hn'⟩
      obtain ⟨b, hb⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨b, hb, hn'⟩
    · intro hx
      obtain ⟨b, hb⟩ := mem_iUnion.mp hx
      exact ⟨mem_iUnion.mpr ⟨b, hb.1⟩, hb.2⟩
  have hgeometry (b : {b : Blocks // StopsAt q b ∧ P b}) :
      IsCompact (C b) ∧ LocallyPathConnectedSpace ↥(C b) :=
    R148AllStoppingPairModelsLPC.actual_stopping_pair_compact_locallyPathConnected
      q b.val newCell b.property.1 hn
  rw [he]
  have hcompact : IsCompact (⋃ b, C b) :=
    isCompact_iUnion (fun b => (hgeometry b).1)
  letI : CompactSpace ↥(⋃ b, C b) :=
    isCompact_iff_compactSpace.mp hcompact
  letI : LocallyPathConnectedSpace ↥(⋃ b, C b) :=
    finite_union_locallyPathConnected C (fun b => (hgeometry b).1)
      (fun b => (hgeometry b).2)
  infer_instance

theorem full_predicate_attachment_components_finite
    (q : ℕ) (P : Blocks → Prop) (newCell : Blocks)
    (hn : StopsAt q newCell) :
    Finite (ZerothHomotopy ↥((⋃ b : {b : Blocks // StopsAt q b ∧ P b},
      planeCell b.val) ∩ planeCell newCell)) ∧
      Finite (ConnectedComponents ↥((⋃ b :
        {b : Blocks // StopsAt q b ∧ P b}, planeCell b.val) ∩
        planeCell newCell)) := by
  letI : Finite (ZerothHomotopy ↥((⋃ b :
      {b : Blocks // StopsAt q b ∧ P b}, planeCell b.val) ∩
      planeCell newCell)) :=
    full_predicate_attachment_path_components_finite q P newCell hn
  exact ⟨inferInstance, Finite.of_surjective
    (ZerothHomotopy.toConnectedComponents
      (X := ↥((⋃ b : {b : Blocks // StopsAt q b ∧ P b},
        planeCell b.val) ∩ planeCell newCell)))
    (ZerothHomotopy.toConnectedComponents_surjective
      (X := ↥((⋃ b : {b : Blocks // StopsAt q b ∧ P b},
        planeCell b.val) ∩ planeCell newCell)))⟩

/-! Literal actual-second specialization.  The equality below expands the
actual domain definition; it does not replace the full predicate by the
frozen endpoint family. -/
theorem actual_second_cell_path_components_finite (i : Fin 2) :
    Finite (ZerothHomotopy ↥(actualSecondPredecessorUnion ∩
      planeCell (secondNewCell i))) := by
  have hn : StopsAt 15 (secondNewCell i) :=
    second_cut_cells_stopsAt_fifteen (secondNewIndex i)
  have heq :
      (⋃ b : {b : Blocks // StopsAt 15 b ∧ actualSecondPredecessor b},
        planeCell b.val) = actualSecondPredecessorUnion := by
    ext x
    constructor
    · intro hx
      obtain ⟨b, hxb⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨b.val, b.property, hxb⟩
    · intro hx
      obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨⟨b, hb⟩, hxb⟩
  rw [← heq]
  exact full_predicate_attachment_path_components_finite
    15 actualSecondPredecessor (secondNewCell i) hn

end RauzyN4.R148ActualFinitePairPathComponents

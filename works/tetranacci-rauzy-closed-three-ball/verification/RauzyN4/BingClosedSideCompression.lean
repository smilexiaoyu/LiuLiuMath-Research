import RauzyN4.PathDiskExtension
import RauzyN4.FiniteClosedPasting
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.Separation.Regular
import Mathlib.Tactic

/-!
Actual closed-side compression from an embedded target disk.

The wrong-side part of P is mapped into the literal target disk by
Tietze extension and finite closed pasting.  No continuous closed-side
map, collar, disk repair, or sphere straightening map is an input.

The main padded-core theorem constructs an open neighborhood V of the
compact rim C, with closure V contained in U, and takes K = P minus V.
The actual wrong-side part P minus U lies in the relative interior of K.
The resulting map preserves the support and retained trace and maps the
compact core disjointly from the old rim.  A smaller unpadded core is also
provided as an auxiliary result.

This module produces a closed-side map.  It does not assert an open-side
relative push, matched side approximation, or Bing straightening.
-/

noncomputable section
open Set Topology Metric Classical
open scoped ContinuousMap

namespace RauzyN4.BingClosedSideCompression

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

variable {Y : Type} [MetricSpace Y]

/-- The extension target is an actual topological closed disk. -/
theorem disk_patch_tietze {E : Set Y} (e : E ≃ₜ PathDisk.Disk) :
    TietzeExtension.{0,0} E := by
  letI : TietzeExtension.{0,0} PathDisk.Disk :=
    Set.instTietzeExtensionUnitClosedBall (𝕜 := ℂ) (E := ℂ)
  exact TietzeExtension.of_homeo e

/-- Retract the wrong-side part of P into E, fixing the complete closed-
side part of P.  The construction needs only an open U, the frontier
contact condition, and an absolute extension target E.  The following
theorem supplies the latter from a literal disk homeomorphism. -/
theorem exists_closed_side_compression
    (P E U : Set Y) (hU : IsOpen U)
    (hcontact : P ∩ frontier U ⊆ E) (hE : E ⊆ closure U)
    [TietzeExtension.{0,0} E] :
    ∃ g : C(P, Y),
      range g ⊆ closure U ∧
      (∀ x : P, x.val ∈ closure U → g x = x.val) ∧
      ∀ x : P, g x = x.val ∨ g x ∈ E := by
  let A : Set P := Subtype.val ⁻¹' frontier U
  have hA : IsClosed A := isClosed_frontier.preimage continuous_subtype_val
  let a : C(A, E) :=
    ⟨fun x => ⟨x.val.val, hcontact ⟨x.val.property, x.property⟩⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨r, hr⟩ := a.exists_restrict_eq hA
  have hrfix : ∀ x : P, x.val ∈ frontier U → (r x).val = x.val := by
    intro x hx
    have hh := congrArg (fun k : C(A, E) => (k ⟨x, hx⟩).val) hr
    exact hh
  let pieces : Bool → Set P
    | false => Subtype.val ⁻¹' closure U
    | true => Subtype.val ⁻¹' Uᶜ
  have hpieces : ∀ b, IsClosed (pieces b) := by
    intro b
    cases b
    · exact isClosed_closure.preimage continuous_subtype_val
    · exact hU.isClosed_compl.preimage continuous_subtype_val
  have hcover : (⋃ b, pieces b) = univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    by_cases hx : x.val ∈ U
    · exact mem_iUnion.mpr ⟨false, subset_closure hx⟩
    · exact mem_iUnion.mpr ⟨true, hx⟩
  let maps : ∀ b, C(pieces b, Y)
    | false =>
        ⟨fun x => x.val.val, continuous_subtype_val.comp continuous_subtype_val⟩
    | true =>
        ⟨fun x => (r x.val).val,
          continuous_subtype_val.comp (r.continuous.comp continuous_subtype_val)⟩
  have hfrontier : ∀ x : P, x.val ∈ closure U → x.val ∉ U →
      x.val ∈ frontier U := by
    intro x hx hn
    exact ⟨hx, fun hi => hn (interior_subset hi)⟩
  have hagree : ∀ i j x (hi : x ∈ pieces i) (hj : x ∈ pieces j),
      maps i ⟨x, hi⟩ = maps j ⟨x, hj⟩ := by
    intro i j x hi hj
    cases i <;> cases j
    · rfl
    · exact (hrfix x (hfrontier x hi hj)).symm
    · exact hrfix x (hfrontier x hj hi)
    · rfl
  let g := ClosedPasting.paste pieces hpieces hcover maps hagree
  have hgclosed : ∀ x : P, x.val ∈ closure U → g x = x.val := by
    intro x hx
    exact ClosedPasting.paste_on pieces hpieces hcover maps hagree false ⟨x, hx⟩
  have hgother : ∀ x : P, x.val ∉ U → g x = (r x).val := by
    intro x hx
    exact ClosedPasting.paste_on pieces hpieces hcover maps hagree true ⟨x, hx⟩
  refine ⟨g, ?_, hgclosed, ?_⟩
  · rintro y ⟨x, rfl⟩
    by_cases hx : x.val ∈ closure U
    · rw [hgclosed x hx]
      exact hx
    · have hxU : x.val ∉ U := fun h => hx (subset_closure h)
      rw [hgother x hxU]
      exact hE (r x).property
  · intro x
    by_cases hx : x.val ∈ closure U
    · exact Or.inl (hgclosed x hx)
    · have hxU : x.val ∉ U := fun h => hx (subset_closure h)
      exact Or.inr ((hgother x hxU).symm ▸ (r x).property)

/-- A genuine closed-side map with the rim and retained trace required
before applying the small relative push.  In the matching application,
E is the original sphere patch and P is its approximating PL disk.

K is only the compact support set chosen later by the caller; compactness
is not needed for this algebraic avoidance conclusion.  No already clean
map appears in any hypothesis. -/
theorem exists_clean_closed_side_compression
    (P E U K C R N : Set Y) (hU : IsOpen U)
    (e : E ≃ₜ PathDisk.Disk)
    (hcontact : P ∩ frontier U ⊆ E) (hE : E ⊆ closure U)
    (hfixed : P \ K ⊆ closure U)
    (hCK : Disjoint C K) (hCE : Disjoint C E)
    (hPR : P ∩ R ⊆ C) (hER : E ∩ R ⊆ C)
    (hPN : P ⊆ N) (hEN : E ⊆ N) :
    ∃ g : C(P, Y),
      range g ⊆ closure U ∧ range g ⊆ N ∧
      (∀ x : P, x.val ∉ K → g x = x.val) ∧
      Disjoint C (g '' (Subtype.val ⁻¹' K)) ∧
      range g ∩ R ⊆ C := by
  letI : TietzeExtension.{0,0} E := disk_patch_tietze e
  obtain ⟨g, hgU, hgfix, hgchoice⟩ :=
    exists_closed_side_compression P E U hU hcontact hE
  refine ⟨g, hgU, ?_, ?_, ?_, ?_⟩
  · rintro y ⟨x, rfl⟩
    rcases hgchoice x with hx | hx
    · rw [hx]
      exact hPN x.property
    · exact hEN hx
  · intro x hxK
    exact hgfix x (hfixed ⟨x.property, hxK⟩)
  · apply disjoint_left.mpr
    rintro y hyC ⟨x, hxK, rfl⟩
    rcases hgchoice x with hx | hx
    · exact disjoint_left.mp hCK (hx ▸ hyC) hxK
    · exact disjoint_left.mp hCE hyC hx
  · rintro y ⟨⟨x, rfl⟩, hxR⟩
    rcases hgchoice x with hx | hx
    · exact hx.symm ▸ hPR ⟨x.property, hx ▸ hxR⟩
    · exact hER ⟨hx, hxR⟩

/-- The ambient-function form matches the continuous-map hypotheses of
the existing continuous compact-core disk-repair theorem, except that its
range is still in closure U.  A subsequent open-side relative push is
needed before repair can be called with support N intersect U.

Outside P the auxiliary function is set to the identity.  No continuity
there is required or asserted; the full restriction to P is continuous. -/
theorem exists_clean_closed_side_compression_ambient
    (P E U K C R N : Set Y) (hU : IsOpen U)
    (e : E ≃ₜ PathDisk.Disk)
    (hcontact : P ∩ frontier U ⊆ E) (hE : E ⊆ closure U)
    (hKP : K ⊆ P) (hfixed : P \ K ⊆ closure U)
    (hCK : Disjoint C K) (hCE : Disjoint C E)
    (hPR : P ∩ R ⊆ C) (hER : E ∩ R ⊆ C)
    (hPN : P ⊆ N) (hEN : E ⊆ N) :
    ∃ f : Y → Y,
      ContinuousOn f P ∧ EqOn f id (P \ K) ∧
      MapsTo f P (closure U) ∧ MapsTo f P N ∧
      Disjoint C (f '' K) ∧ (f '' P) ∩ R ⊆ C := by
  obtain ⟨g, hgU, hgN, hgfix, hgK, hgR⟩ :=
    exists_clean_closed_side_compression P E U K C R N hU e
      hcontact hE hfixed hCK hCE hPR hER hPN hEN
  let f : Y → Y := fun y => if hy : y ∈ P then g ⟨y, hy⟩ else y
  have hfg : ∀ x : P, f x.val = g x := by
    intro x
    simp only [f, dif_pos x.property]
  have hres : P.domRestrict f = g := by
    funext x
    exact hfg x
  have hfcont : ContinuousOn f P := by
    rw [continuousOn_iff_continuous_domRestrict, hres]
    exact g.continuous
  have hfimage : f '' P = range g := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, (hfg ⟨x, hx⟩).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, hfg x⟩
  refine ⟨f, hfcont, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (hfg ⟨x, hx.1⟩).trans (hgfix ⟨x, hx.1⟩ hx.2)
  · intro x hx
    rw [hfg ⟨x, hx⟩]
    exact hgU ⟨⟨x, hx⟩, rfl⟩
  · intro x hx
    rw [hfg ⟨x, hx⟩]
    exact hgN ⟨⟨x, hx⟩, rfl⟩
  · apply disjoint_left.mpr
    rintro y hyC ⟨x, hxK, rfl⟩
    have hxP := hKP hxK
    have hxCg : g ⟨x, hxP⟩ ∈ C := (hfg ⟨x, hxP⟩) ▸ hyC
    exact disjoint_left.mp hgK hxCg (mem_image_of_mem g
      (show (⟨x, hxP⟩ : P) ∈ Subtype.val ⁻¹' K from hxK))
  · rw [hfimage]
    exact hgR

/-- The caller can supply the literal original disk embedding, rather
than separately manufacturing the extension-property instance. -/
theorem exists_clean_closed_side_compression_of_disk_embedding
    (P U K C R N : Set Y) (hU : IsOpen U)
    (d : C(PathDisk.Disk, Y)) (hd : IsEmbedding d)
    (hcontact : P ∩ frontier U ⊆ range d) (hdU : range d ⊆ closure U)
    (hKP : K ⊆ P) (hfixed : P \ K ⊆ closure U)
    (hCK : Disjoint C K) (hCd : Disjoint C (range d))
    (hPR : P ∩ R ⊆ C) (hdR : range d ∩ R ⊆ C)
    (hPN : P ⊆ N) (hdN : range d ⊆ N) :
    ∃ f : Y → Y,
      ContinuousOn f P ∧ EqOn f id (P \ K) ∧
      MapsTo f P (closure U) ∧ MapsTo f P N ∧
      Disjoint C (f '' K) ∧ (f '' P) ∩ R ⊆ C :=
  exists_clean_closed_side_compression_ambient P (range d) U K C R N hU
    hd.toHomeomorph.symm hcontact hdU hKP hfixed hCK hCd hPR hdR hPN hdN

/-- Produce the compact core as well as the closed-side map.  The core
is the actual closed subset P minus U; its compactness, inclusion, rim
avoidance, and fixed-complement condition are proved internally.

The input contains only the source compact set, its rim in U, the literal
embedded target disk, matching/contact and retained-trace conditions,
and the common support.  It contains no candidate core or pushed map. -/
theorem exists_compact_core_compression
    (P U C R N : Set Y) (hP : IsCompact P) (hU : IsOpen U)
    (hC : C ⊆ P ∩ U)
    (d : C(PathDisk.Disk, Y)) (hd : IsEmbedding d)
    (hcontact : P ∩ frontier U ⊆ range d) (hdU : range d ⊆ closure U)
    (hCd : Disjoint C (range d))
    (hPR : P ∩ R ⊆ C) (hdR : range d ∩ R ⊆ C)
    (hPN : P ⊆ N) (hdN : range d ⊆ N) :
    ∃ (K : Set Y) (f : Y → Y),
      IsCompact K ∧ K ⊆ P ∧ Disjoint C K ∧
      ContinuousOn f P ∧ EqOn f id (P \ K) ∧
      MapsTo f P (closure U) ∧ MapsTo f P N ∧
      Disjoint C (f '' K) ∧ (f '' P) ∩ R ⊆ C := by
  let K : Set Y := P \ U
  have hK : IsCompact K := hP.diff hU
  have hKP : K ⊆ P := fun _ hx => hx.1
  have hCK : Disjoint C K := by
    apply disjoint_left.mpr
    intro x hxC hxK
    exact hxK.2 (hC hxC).2
  have hfixed : P \ K ⊆ closure U := by
    intro x hx
    apply subset_closure
    by_contra hxU
    exact hx.2 ⟨hx.1, hxU⟩
  obtain ⟨f, hf, hfix, hfU, hfN, hCfK, hfR⟩ :=
    exists_clean_closed_side_compression_of_disk_embedding P U K C R N hU d hd
      hcontact hdU hKP hfixed hCK hCd hPR hdR hPN hdN
  exact ⟨K, f, hK, hKP, hCK, hf, hfix, hfU, hfN, hCfK, hfR⟩

/-- When the retained set contains the rim, the constructed map has
exactly that retained trace.  The reverse inclusion is proved from the
actual fixed rim; it is not an additional trace hypothesis. -/
theorem exists_compact_core_compression_exact_trace
    (P U C R N : Set Y) (hP : IsCompact P) (hU : IsOpen U)
    (hC : C ⊆ P ∩ U) (hCR : C ⊆ R)
    (d : C(PathDisk.Disk, Y)) (hd : IsEmbedding d)
    (hcontact : P ∩ frontier U ⊆ range d) (hdU : range d ⊆ closure U)
    (hCd : Disjoint C (range d))
    (hPR : P ∩ R ⊆ C) (hdR : range d ∩ R ⊆ C)
    (hPN : P ⊆ N) (hdN : range d ⊆ N) :
    ∃ (K : Set Y) (f : Y → Y),
      IsCompact K ∧ K ⊆ P ∧ Disjoint C K ∧
      ContinuousOn f P ∧ EqOn f id (P \ K) ∧
      MapsTo f P (closure U) ∧ MapsTo f P N ∧
      Disjoint C (f '' K) ∧ (f '' P) ∩ R = C := by
  obtain ⟨K, f, hK, hKP, hCK, hf, hfix, hfU, hfN, hCfK, hfR⟩ :=
    exists_compact_core_compression P U C R N hP hU hC d hd hcontact hdU
      hCd hPR hdR hPN hdN
  refine ⟨K, f, hK, hKP, hCK, hf, hfix, hfU, hfN, hCfK, ?_⟩
  apply Subset.antisymm hfR
  intro x hxC
  have hxP := (hC hxC).1
  have hxK : x ∉ K := fun hx => disjoint_left.mp hCK hxC hx
  exact ⟨⟨x, hxP, hfix ⟨hxP, hxK⟩⟩, hCR hxC⟩

/-- Construct a genuinely padded compact core and its closed-side map.
The open rim neighborhood V is chosen internally by normal separation;
its closure lies in U.  Consequently P minus U lies in the relative
interior of K = P minus V, leaving room for a later relative adjustment.

This theorem still produces only a closed-side map; it does not perform
the later open-side push. -/
theorem exists_padded_core_compression
    (P U C R N : Set Y) (hP : IsCompact P) (hU : IsOpen U)
    (hCcompact : IsCompact C) (hC : C ⊆ P ∩ U)
    (d : C(PathDisk.Disk, Y)) (hd : IsEmbedding d)
    (hcontact : P ∩ frontier U ⊆ range d) (hdU : range d ⊆ closure U)
    (hCd : Disjoint C (range d))
    (hPR : P ∩ R ⊆ C) (hdR : range d ∩ R ⊆ C)
    (hPN : P ⊆ N) (hdN : range d ⊆ N) :
    ∃ (V K : Set Y) (f : Y → Y),
      IsOpen V ∧ C ⊆ V ∧ closure V ⊆ U ∧ K = P \ V ∧
      IsCompact K ∧ K ⊆ P ∧ Disjoint C K ∧
      (Subtype.val ⁻¹' Uᶜ : Set P) ⊆ interior (Subtype.val ⁻¹' K : Set P) ∧
      ContinuousOn f P ∧ EqOn f id (P \ K) ∧
      MapsTo f P (closure U) ∧ MapsTo f P N ∧
      Disjoint C (f '' K) ∧ (f '' P) ∩ R ⊆ C := by
  obtain ⟨V, hV, hCV, hVU⟩ :=
    normal_exists_closure_subset hCcompact.isClosed hU (fun x hx => (hC hx).2)
  let K : Set Y := P \ V
  have hK : IsCompact K := hP.diff hV
  have hKP : K ⊆ P := fun _ hx => hx.1
  have hCK : Disjoint C K := by
    apply disjoint_left.mpr
    intro x hxC hxK
    exact hxK.2 (hCV hxC)
  have hfixed : P \ K ⊆ closure U := by
    intro x hx
    have hxV : x ∈ V := by
      by_contra hn
      exact hx.2 ⟨hx.1, hn⟩
    exact subset_closure (hVU (subset_closure hxV))
  have hpadded : (Subtype.val ⁻¹' Uᶜ : Set P) ⊆
      interior (Subtype.val ⁻¹' K : Set P) := by
    let O : Set P := Subtype.val ⁻¹' (closure V)ᶜ
    have hO : IsOpen O := isClosed_closure.isOpen_compl.preimage continuous_subtype_val
    have hOK : O ⊆ (Subtype.val ⁻¹' K : Set P) := by
      intro x hx
      exact ⟨x.property, fun hxV => hx (subset_closure hxV)⟩
    intro x hxU
    have hxO : x ∈ O := fun hxV => hxU (hVU hxV)
    have hix : x ∈ interior O := by
      rw [hO.interior_eq]
      exact hxO
    exact interior_mono hOK hix
  obtain ⟨f, hf, hfix, hfU, hfN, hCfK, hfR⟩ :=
    exists_clean_closed_side_compression_of_disk_embedding P U K C R N hU d hd
      hcontact hdU hKP hfixed hCK hCd hPR hdR hPN hdN
  exact ⟨V, K, f, hV, hCV, hVU, rfl, hK, hKP, hCK, hpadded,
    hf, hfix, hfU, hfN, hCfK, hfR⟩

/-- The padded-core producer with exact retained trace. -/
theorem exists_padded_core_compression_exact_trace
    (P U C R N : Set Y) (hP : IsCompact P) (hU : IsOpen U)
    (hCcompact : IsCompact C) (hC : C ⊆ P ∩ U) (hCR : C ⊆ R)
    (d : C(PathDisk.Disk, Y)) (hd : IsEmbedding d)
    (hcontact : P ∩ frontier U ⊆ range d) (hdU : range d ⊆ closure U)
    (hCd : Disjoint C (range d))
    (hPR : P ∩ R ⊆ C) (hdR : range d ∩ R ⊆ C)
    (hPN : P ⊆ N) (hdN : range d ⊆ N) :
    ∃ (V K : Set Y) (f : Y → Y),
      IsOpen V ∧ C ⊆ V ∧ closure V ⊆ U ∧ K = P \ V ∧
      IsCompact K ∧ K ⊆ P ∧ Disjoint C K ∧
      (Subtype.val ⁻¹' Uᶜ : Set P) ⊆ interior (Subtype.val ⁻¹' K : Set P) ∧
      ContinuousOn f P ∧ EqOn f id (P \ K) ∧
      MapsTo f P (closure U) ∧ MapsTo f P N ∧
      Disjoint C (f '' K) ∧ (f '' P) ∩ R = C := by
  obtain ⟨V, K, f, hV, hCV, hVU, hKeq, hK, hKP, hCK, hpadded,
      hf, hfix, hfU, hfN, hCfK, hfR⟩ :=
    exists_padded_core_compression P U C R N hP hU hCcompact hC d hd hcontact hdU
      hCd hPR hdR hPN hdN
  refine ⟨V, K, f, hV, hCV, hVU, hKeq, hK, hKP, hCK, hpadded,
    hf, hfix, hfU, hfN, hCfK, ?_⟩
  apply Subset.antisymm hfR
  intro x hxC
  have hxP := (hC hxC).1
  have hxK : x ∉ K := fun hx => disjoint_left.mp hCK hxC hx
  exact ⟨⟨x, hxP, hfix ⟨hxP, hxK⟩⟩, hCR hxC⟩

end RauzyN4.BingClosedSideCompression

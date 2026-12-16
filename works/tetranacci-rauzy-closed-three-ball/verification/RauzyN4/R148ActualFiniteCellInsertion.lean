import RauzyN4.R148AllThresholdSingleCellPathSegmentation
import RauzyN4.R148ActualClosedSidesSimplyConnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Subpath
import Mathlib.Tactic

/-!
UNCOMPILED WORKSPACE CANDIDATE.  The author has not run Lean, lake, native,
audit or lease, and has not written to n4.

Arbitrary stopping thresholds and arbitrary finite actual complete-cell
families.  The true connected attachment is the only geometric input to
single-cell endpoint-fixed path replacement and ordinary inclusion pi1
surjectivity.  Cell simple connectivity and finite single-cell segmentation
are derived from the accepted actual whole-cell theorems.

The necessary generic private path/homotopy implementation is copied
verbatim from the accepted R148ActualSecondMacroPi1Surjectivity source into
this new namespace.  No private external declaration name is referenced.
The special second macro, its old-domain list, graph and FreeGroup maps are
not used.  All constructed homotopies take values in the literal actual
union subtype.

The later insertion and finite-sequence interfaces are conditional actual
topology tools.  They do not instantiate all-q attachments or establish any
all-q loop elimination, local-core image-zero, or ball statement.
-/

noncomputable section
open Set Topology
open scoped Classical unitInterval

namespace RauzyN4.R148ActualFiniteCellInsertion

open OriginalStopping
open R148ActualStoppingLayerHit
open R148AllThresholdSingleCellPathSegmentation
open R148ActualClosedSidesSimplyConnected

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private abbrev UnionSpace (A B : Set stablePlane) := ↥(A ∪ B)

private def Within {A B : Set stablePlane} (K : Set stablePlane)
    {x y : UnionSpace A B} (p : Path x y) : Prop :=
  ∀ t : I, (p t : stablePlane) ∈ K

private theorem within_source {A B K : Set stablePlane}
    {x y : UnionSpace A B} (p : Path x y) (hp : Within K p) :
    (x : stablePlane) ∈ K := by
  have h := hp 0
  rw [p.source] at h
  exact h

private theorem within_target {A B K : Set stablePlane}
    {x y : UnionSpace A B} (p : Path x y) (hp : Within K p) :
    (y : stablePlane) ∈ K := by
  have h := hp 1
  rw [p.target] at h
  exact h

private theorem within_trans {A B K : Set stablePlane}
    {x y z : UnionSpace A B} {p : Path x y} {q : Path y z}
    (hp : Within K p) (hq : Within K q) : Within K (p.trans q) := by
  intro t
  have ht : (p.trans q) t ∈ range (p.trans q) := mem_range_self t
  rw [Path.trans_range] at ht
  rcases ht with ht | ht
  · obtain ⟨u, hu⟩ := ht
    rw [← hu]
    exact hp u
  · obtain ⟨u, hu⟩ := ht
    rw [← hu]
    exact hq u

private def inclusionIntoUnion (A B K : Set stablePlane) (hK : K ⊆ A ∪ B) :
    C(↥K, UnionSpace A B) := ContinuousMap.inclusion hK

private def liftCarrier {A B : Set stablePlane} (K : Set stablePlane)
    {x y : UnionSpace A B} (hx : (x : stablePlane) ∈ K)
    (hy : (y : stablePlane) ∈ K) (p : Path x y) (hp : Within K p) :
    Path (⟨x.val, hx⟩ : ↥K) ⟨y.val, hy⟩ where
  toFun t := ⟨(p t).val, hp t⟩
  continuous_toFun := (continuous_subtype_val.comp p.continuous).subtype_mk _
  source' := Subtype.ext (congrArg (fun z : UnionSpace A B => z.val) p.source)
  target' := Subtype.ext (congrArg (fun z : UnionSpace A B => z.val) p.target)

private theorem b_paths_homotopic {A B : Set stablePlane}
    (hB : SimplyConnectedSpace ↥B) {x y : UnionSpace A B}
    (p q : Path x y) (hp : Within B p) (hq : Within B q) :
    p.Homotopic q := by
  letI : SimplyConnectedSpace ↥B := hB
  let xB : ↥B := ⟨x.val, within_source p hp⟩
  let yB : ↥B := ⟨y.val, within_target p hp⟩
  let pB : Path xB yB :=
    liftCarrier B (within_source p hp) (within_target p hp) p hp
  let qB : Path xB yB :=
    liftCarrier B (within_source p hp) (within_target p hp) q hq
  let incB : C(↥B, UnionSpace A B) :=
    inclusionIntoUnion A B B subset_union_right
  let pm : Path x y := pB.map incB.continuous
  let qm : Path x y := qB.map incB.continuous
  have hm : pm.Homotopic qm :=
    (SimplyConnectedSpace.paths_homotopic pB qB).map incB
  have hpm : pm = p := by
    apply Path.ext
    funext t
    rfl
  have hqm : qm = q := by
    apply Path.ext
    funext t
    rfl
  rwa [hpm, hqm] at hm

private theorem intersection_connector {A B : Set stablePlane}
    (hJ : IsPathConnected (A ∩ B)) {x y : UnionSpace A B}
    (hx : (x : stablePlane) ∈ A ∩ B) (hy : (y : stablePlane) ∈ A ∩ B) :
    ∃ p : Path x y, Within A p ∧ Within B p := by
  letI : PathConnectedSpace ↥(A ∩ B) :=
    isPathConnected_iff_pathConnectedSpace.mp hJ
  let pJ : Path (⟨x.val, hx⟩ : ↥(A ∩ B)) ⟨y.val, hy⟩ :=
    PathConnectedSpace.somePath _ _
  let incJ : C(↥(A ∩ B), UnionSpace A B) :=
    inclusionIntoUnion A B (A ∩ B) (fun _ h => Or.inl h.1)
  let p : Path x y := pJ.map incJ.continuous
  refine ⟨p, ?_, ?_⟩
  · intro t
    exact (pJ t).property.1
  · intro t
    exact (pJ t).property.2

/- A finite prefix can have one unfinished B tail. The tail's START is an
actual intersection point; its current endpoint need not belong to A. -/
private def PrefixState (A B : Set stablePlane) {x y : UnionSpace A B}
    (g : Path.Homotopic.Quotient x y) : Prop :=
  (∃ p : Path x y, Within A p ∧ Path.Homotopic.Quotient.mk p = g) ∨
  ∃ u : UnionSpace A B, (u : stablePlane) ∈ A ∩ B ∧
    ∃ p : Path x u, Within A p ∧
      ∃ q : Path u y, Within B q ∧
        (Path.Homotopic.Quotient.mk p).trans
          (Path.Homotopic.Quotient.mk q) = g

private theorem prefix_state_trans {A B : Set stablePlane}
    (hJ : IsPathConnected (A ∩ B)) (hB : SimplyConnectedSpace ↥B)
    {x y z : UnionSpace A B} {g : Path.Homotopic.Quotient x y}
    (hg : PrefixState A B g) (r : Path y z)
    (hr : Within A r ∨ Within B r) :
    PrefixState A B (g.trans (Path.Homotopic.Quotient.mk r)) := by
  rcases hg with ⟨p, hp, he⟩ | ⟨u, hu, p, hp, q, hq, he⟩
  · rcases hr with hr | hr
    · left
      refine ⟨p.trans r, within_trans hp hr, ?_⟩
      rw [Path.Homotopic.Quotient.mk_trans, he]
    · right
      refine ⟨y, ⟨within_target p hp, within_source r hr⟩,
        p, hp, r, hr, ?_⟩
      rw [he]
  · rcases hr with hr | hr
    · obtain ⟨c, hcA, hcB⟩ := intersection_connector hJ hu
        ⟨within_source r hr, within_target q hq⟩
      have hqc : Path.Homotopic.Quotient.mk q =
          Path.Homotopic.Quotient.mk c :=
        Path.Homotopic.Quotient.eq.mpr (b_paths_homotopic hB q c hq hcB)
      left
      refine ⟨(p.trans c).trans r, within_trans (within_trans hp hcA) hr, ?_⟩
      rw [Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_trans, ← he, hqc]
    · right
      refine ⟨u, hu, p, hp, q.trans r, within_trans hq hr, ?_⟩
      rw [Path.Homotopic.Quotient.mk_trans, ← he,
        Path.Homotopic.Quotient.trans_assoc]

private theorem concat_prefix_state {A B : Set stablePlane}
    (hJ : IsPathConnected (A ∩ B)) (hB : SimplyConnectedSpace ↥B)
    {n : ℕ} (v : Fin (n + 1) → UnionSpace A B)
    (P : (j : Fin n) → Path (v j.castSucc) (v j.succ))
    (hsegments : ∀ j : Fin n, Within A (P j) ∨ Within B (P j))
    (hx : (v 0 : stablePlane) ∈ A) :
    PrefixState A B (Path.Homotopic.Quotient.mk (Path.concat v P)) := by
  induction n with
  | zero =>
    rw [Path.concat_zero]
    left
    exact ⟨Path.refl (v 0), fun _ => hx, rfl⟩
  | succ n ih =>
    rw [Path.concat_succ, Path.Homotopic.Quotient.mk_trans]
    exact prefix_state_trans hJ hB
      (ih (v := v ∘ Fin.castSucc) (P := fun j => P j.castSucc)
        (hsegments := fun j => hsegments j.castSucc) (hx := hx))
      (P (Fin.last n)) (hsegments (Fin.last n))

private theorem prefix_state_close {A B : Set stablePlane}
    (hJ : IsPathConnected (A ∩ B)) (hB : SimplyConnectedSpace ↥B)
    {x y : UnionSpace A B} {g : Path.Homotopic.Quotient x y}
    (hy : (y : stablePlane) ∈ A) (hg : PrefixState A B g) :
    ∃ p : Path x y, Within A p ∧ Path.Homotopic.Quotient.mk p = g := by
  rcases hg with h | ⟨u, hu, p, hp, q, hq, he⟩
  · exact h
  · obtain ⟨c, hcA, hcB⟩ := intersection_connector hJ hu
      ⟨hy, within_target q hq⟩
    have hqc : Path.Homotopic.Quotient.mk q =
        Path.Homotopic.Quotient.mk c :=
      Path.Homotopic.Quotient.eq.mpr (b_paths_homotopic hB q c hq hcB)
    refine ⟨p.trans c, within_trans hp hcA, ?_⟩
    rw [Path.Homotopic.Quotient.mk_trans, ← he, hqc]

private theorem segmented_path_replacement {A B : Set stablePlane}
    (hJ : IsPathConnected (A ∩ B)) (hB : SimplyConnectedSpace ↥B)
    {x y : UnionSpace A B} (p : Path x y)
    (hx : (x : stablePlane) ∈ A) (hy : (y : stablePlane) ∈ A)
    (n : ℕ) (s : Fin (n + 2) → I)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (n + 1)) = 1)
    (hsegments : ∀ j : Fin (n + 1),
      Within A (p.subpath (s j.castSucc) (s j.succ)) ∨
      Within B (p.subpath (s j.castSucc) (s j.succ))) :
    ∃ q : Path x y, Within A q ∧ p.Homotopic q := by
  let v : Fin (n + 2) → UnionSpace A B := fun j => p (s j)
  let P : (j : Fin (n + 1)) → Path (v j.castSucc) (v j.succ) :=
    fun j => p.subpath (s j.castSucc) (s j.succ)
  have h0 : x = v 0 := by
    change x = p (s 0)
    rw [hs0, p.source]
  have h1 : y = v (Fin.last (n + 1)) := by
    change y = p (s (Fin.last (n + 1)))
    rw [hs1, p.target]
  have hxv : (v 0 : stablePlane) ∈ A := by rw [← h0]; exact hx
  have hyv : (v (Fin.last (n + 1)) : stablePlane) ∈ A := by
    rw [← h1]
    exact hy
  let cat : Path (v 0) (v (Fin.last (n + 1))) := Path.concat v P
  have hstate : PrefixState A B (Path.Homotopic.Quotient.mk cat) :=
    concat_prefix_state hJ hB v P hsegments hxv
  obtain ⟨r, hr, hclass⟩ := prefix_state_close hJ hB hyv hstate
  have htotal : (p.subpath (s 0) (s (Fin.last (n + 1)))).cast h0 h1 = p := by
    apply Path.ext
    funext t
    change p.subpath (s 0) (s (Fin.last (n + 1))) t = p t
    rw [hs0, hs1]
    exact congrArg (fun q : Path (p 0) (p 1) => q t) (Path.subpath_zero_one p)
  let Hcat : (cat.cast h0 h1).Homotopy p :=
    ((Path.Homotopy.concatSubpath p s).pathCast h0 h1).cast rfl htotal
  have hcr : cat.Homotopic r := (Path.Homotopic.Quotient.eq.mp hclass).symm
  have hpc : p.Homotopic (cat.cast h0 h1) := ⟨Hcat.symm⟩
  exact ⟨r.cast h0 h1, fun t => hr t, hpc.trans (hcr.pathCast h0 h1)⟩

/- The FW output is ambient. These local helpers lift BOTH the target path
and its endpoint-fixed square homotopy into the actual union subtype.
The implementation follows the accepted GA/FW private lift pattern. -/
private def liftTop {A B : Set stablePlane} {x y : UnionSpace A B}
    (p : Path x y) (q : Path (x : stablePlane) (y : stablePlane))
    (H : (p.map continuous_subtype_val).Homotopy q)
    (hH : ∀ z : I × I, H z ∈ A ∪ B) : Path x y where
  toFun t := ⟨q t, by
    have h := hH (1, t)
    rw [H.apply_one] at h
    exact h⟩
  continuous_toFun := q.continuous.subtype_mk _
  source' := Subtype.ext q.source
  target' := Subtype.ext q.target

private def liftHomotopy {A B : Set stablePlane} {x y : UnionSpace A B}
    (p : Path x y) (q : Path (x : stablePlane) (y : stablePlane))
    (H : (p.map continuous_subtype_val).Homotopy q)
    (hH : ∀ z : I × I, H z ∈ A ∪ B) :
    p.Homotopy (liftTop p q H hH) where
  toFun z := ⟨H z, hH z⟩
  continuous_toFun := H.continuous.subtype_mk _
  map_zero_left t := Subtype.ext (H.apply_zero t)
  map_one_left t := Subtype.ext (H.apply_one t)
  prop' u t ht := Subtype.ext (H.prop' u t ht)

private theorem selectedLayer_insert_local (b : Blocks) (S : Finset Blocks) :
    selectedLayer (insert b S) = selectedLayer S ∪ planeCell b := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hx
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact Or.inr hxc
    · exact Or.inl (mem_iUnion₂.mpr ⟨c, hc, hxc⟩)
  · rintro (hx | hx)
    · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨c, Finset.mem_insert_of_mem hc, hxc⟩
    · exact mem_iUnion₂.mpr ⟨b, Finset.mem_insert_self _ _, hx⟩

private theorem selectedLayer_singleton_local (b : Blocks) :
    selectedLayer ({b} : Finset Blocks) = planeCell b := by
  simp [selectedLayer]

/-- The ordinary inclusion of the literal old finite family into its union
with one entire actual complete stopping cell. -/
def actualCellInclusion (S : Finset Blocks) (newCell : Blocks) :
    C(↥(selectedLayer S), ↥(selectedLayer S ∪ planeCell newCell)) :=
  ContinuousMap.inclusion subset_union_left

/-- Every actual path between old endpoints can be moved, endpoint fixed
inside the actual enlarged union, into the old actual finite carrier.
Connectedness of the actual whole attachment is the only geometric input. -/
theorem actual_finite_cell_connected_attachment_path_replacement
    (level : ℕ) (S : Finset Blocks) (newCell : Blocks)
    (hS : ∀ b ∈ S, StopsAt level b) (hn : StopsAt level newCell)
    (hJ : IsPathConnected (selectedLayer S ∩ planeCell newCell))
    (x y : ↥(selectedLayer S))
    (p : Path (actualCellInclusion S newCell x)
      (actualCellInclusion S newCell y)) :
    ∃ r : Path x y,
      p.Homotopic (r.map (actualCellInclusion S newCell).continuous) := by
  classical
  let T : Finset Blocks := insert newCell S
  have hT (b : Blocks) (hb : b ∈ T) : StopsAt level b := by
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hn
    · exact hS b hb
  have he : (⋃ b ∈ T, planeCell b) = selectedLayer S ∪ planeCell newCell :=
    selectedLayer_insert_local newCell S
  let f : ↥(selectedLayer S ∪ planeCell newCell) →
      ↥(⋃ b ∈ T, planeCell b) :=
    fun z => ⟨z.val, he.symm.subset z.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  let pF : Path (f (actualCellInclusion S newCell x))
      (f (actualCellInclusion S newCell y)) := p.map hf
  obtain ⟨q, H, n, s, _, hs0, hs1, hsegments, hH⟩ :=
    all_threshold_finite_cell_open_region_path_segmentation level T hT
      univ isOpen_univ (f (actualCellInclusion S newCell x))
      (f (actualCellInclusion S newCell y)) pF (fun _ => mem_univ _)
  have hsource : pF.map continuous_subtype_val = p.map continuous_subtype_val := by
    apply Path.ext
    funext t
    rfl
  let H' : (p.map continuous_subtype_val).Homotopy q := H.cast hsource rfl
  have hH' (z : I × I) : H' z ∈ selectedLayer S ∪ planeCell newCell :=
    he.subset (hH z).1
  let qX : Path (actualCellInclusion S newCell x)
      (actualCellInclusion S newCell y) :=
    liftTop (A := selectedLayer S) (B := planeCell newCell) p q H' hH'
  have htwo (j : Fin (n + 1)) :
      Within (selectedLayer S) (qX.subpath (s j.castSucc) (s j.succ)) ∨
      Within (planeCell newCell) (qX.subpath (s j.castSucc) (s j.succ)) := by
    obtain ⟨b, hb, hp⟩ := hsegments j
    rcases Finset.mem_insert.mp hb with hbn | hb
    · right
      intro t
      change (q.subpath (s j.castSucc) (s j.succ)) t ∈ planeCell newCell
      simpa only [hbn] using (hp ⟨t, rfl⟩).1
    · left
      intro t
      exact mem_iUnion₂.mpr ⟨b, hb, (hp ⟨t, rfl⟩).1⟩
  obtain ⟨r, hr, hqr⟩ := segmented_path_replacement
    (A := selectedLayer S) (B := planeCell newCell) hJ
    (originalStoppingCell_simplyConnectedSpace newCell)
    qX x.property y.property n s hs0 hs1 htwo
  let rA : Path x y := liftCarrier (selectedLayer S) x.property y.property r hr
  have hrmap : rA.map (actualCellInclusion S newCell).continuous = r := by
    apply Path.ext
    funext t
    rfl
  refine ⟨rA, ?_⟩
  rw [hrmap]
  exact (show p.Homotopic qX from
    ⟨liftHomotopy (A := selectedLayer S) (B := planeCell newCell)
      p q H' hH'⟩).trans hqr

/-- The actual ordinary inclusion induces a surjection on the genuine
fundamental group at every old basepoint, for every stopping threshold. -/
theorem actual_finite_cell_connected_attachment_inclusion_pi1_surjective
    (level : ℕ) (S : Finset Blocks) (newCell : Blocks)
    (hS : ∀ b ∈ S, StopsAt level b) (hn : StopsAt level newCell)
    (hJ : IsPathConnected (selectedLayer S ∩ planeCell newCell))
    (base : ↥(selectedLayer S)) :
    Function.Surjective
      (FundamentalGroup.mapOfEq (actualCellInclusion S newCell)
        (show actualCellInclusion S newCell base =
          actualCellInclusion S newCell base from rfl)) := by
  intro g
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  obtain ⟨r, hpr⟩ := actual_finite_cell_connected_attachment_path_replacement
    level S newCell hS hn hJ base base p
  refine ⟨Path.Homotopic.Quotient.mk r, ?_⟩
  rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
    Path.Homotopic.Quotient.cast_rfl_rfl]
  exact Path.Homotopic.Quotient.eq.mpr hpr.symm

/-- A simply connected actual finite carrier remains simply connected when
one actual stopping cell is inserted along its true connected attachment.
The new cell's simple connectivity is derived, rather than a caller premise. -/
theorem actual_finite_cell_insert_simplyConnectedSpace
    (level : ℕ) (S : Finset Blocks) (newCell : Blocks)
    (hS : ∀ b ∈ S, StopsAt level b) (hn : StopsAt level newCell)
    (hJ : IsPathConnected (selectedLayer S ∩ planeCell newCell))
    (hOld : SimplyConnectedSpace ↥(selectedLayer S)) :
    SimplyConnectedSpace ↥(selectedLayer (insert newCell S)) := by
  classical
  letI : SimplyConnectedSpace ↥(selectedLayer S) := hOld
  have hApc : IsPathConnected (selectedLayer S) :=
    isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have hBpc : IsPathConnected (planeCell newCell) := by
    letI : SimplyConnectedSpace ↥(planeCell newCell) :=
      originalStoppingCell_simplyConnectedSpace newCell
    exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  letI : PathConnectedSpace ↥(selectedLayer S ∪ planeCell newCell) :=
    isPathConnected_iff_pathConnectedSpace.mp (hApc.union hBpc hJ.nonempty)
  obtain ⟨a, haA, _⟩ := hJ.nonempty
  let baseA : ↥(selectedLayer S) := ⟨a, haA⟩
  let baseU : ↥(selectedLayer S ∪ planeCell newCell) :=
    actualCellInclusion S newCell baseA
  let F : FundamentalGroup ↥(selectedLayer S) baseA →*
      FundamentalGroup ↥(selectedLayer S ∪ planeCell newCell) baseU :=
    FundamentalGroup.mapOfEq (actualCellInclusion S newCell)
      (show actualCellInclusion S newCell baseA = baseU from rfl)
  have hF : Function.Surjective F :=
    actual_finite_cell_connected_attachment_inclusion_pi1_surjective
      level S newCell hS hn hJ baseA
  letI : Subsingleton
      (FundamentalGroup ↥(selectedLayer S ∪ planeCell newCell) baseU) :=
    ⟨fun g h => by
      obtain ⟨g0, hg0⟩ := hF g
      obtain ⟨h0, hh0⟩ := hF h
      calc
        g = F g0 := hg0.symm
        _ = F h0 := congrArg F (Subsingleton.elim g0 h0)
        _ = h := hh0⟩
  have hUnion : SimplyConnectedSpace ↥(selectedLayer S ∪ planeCell newCell) := by
    apply simply_connected_iff_loops_nullhomotopic.mpr
    refine ⟨inferInstance, ?_⟩
    intro x γ
    let e := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
      (X := ↥(selectedLayer S ∪ planeCell newCell)) x baseU
    have hclass :
        (Path.Homotopic.Quotient.mk γ :
          FundamentalGroup ↥(selectedLayer S ∪ planeCell newCell) x) =
        Path.Homotopic.Quotient.mk (Path.refl x) :=
      e.injective (Subsingleton.elim _ _)
    exact Path.Homotopic.Quotient.eq.mp hclass
  rw [selectedLayer_insert_local]
  exact hUnion

/-- The literal actual finite family before slot k in a finite insertion
sequence.  Duplicate labels are handled by the Finset image itself. -/
def finiteCellPrefix {n : ℕ} (cells : Fin (n + 1) → Blocks) (k : ℕ) :
    Finset Blocks :=
  ((Finset.univ : Finset (Fin (n + 1))).filter (fun i => i.val < k)).image cells

private theorem finiteCellPrefix_one {n : ℕ} (cells : Fin (n + 1) → Blocks) :
    finiteCellPrefix cells 1 = {cells 0} := by
  classical
  ext b
  constructor
  · intro hb
    obtain ⟨i, hi, hbi⟩ := Finset.mem_image.mp hb
    have hi0 : i = 0 := by
      apply Fin.ext
      have hlt := (Finset.mem_filter.mp hi).2
      change i.val = 0
      omega
    exact Finset.mem_singleton.mpr (hbi.symm.trans (congrArg cells hi0))
  · intro hb
    have hb0 : b = cells 0 := Finset.mem_singleton.mp hb
    apply Finset.mem_image.mpr
    exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change (0 : ℕ) < 1; omega⟩, hb0.symm⟩

private theorem finiteCellPrefix_succ {n : ℕ}
    (cells : Fin (n + 1) → Blocks) (k : ℕ) (hk : k < n + 1) :
    finiteCellPrefix cells (k + 1) =
      insert (cells ⟨k, hk⟩) (finiteCellPrefix cells k) := by
  classical
  ext b
  constructor
  · intro hb
    obtain ⟨i, hi, hbi⟩ := Finset.mem_image.mp hb
    have hilt : i.val < k + 1 := (Finset.mem_filter.mp hi).2
    by_cases hik : i.val = k
    · have hie : i = (⟨k, hk⟩ : Fin (n + 1)) := Fin.ext hik
      exact Finset.mem_insert.mpr
        (Or.inl (hbi.symm.trans (congrArg cells hie)))
    · apply Finset.mem_insert.mpr
      apply Or.inr
      exact Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hbi⟩
  · intro hb
    rcases Finset.mem_insert.mp hb with hb | hb
    · exact Finset.mem_image.mpr
        ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change k < k + 1; omega⟩, hb.symm⟩
    · obtain ⟨i, hi, hbi⟩ := Finset.mem_image.mp hb
      have hilt : i.val < k := (Finset.mem_filter.mp hi).2
      exact Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hbi⟩

private theorem finiteCellPrefix_all {n : ℕ} (cells : Fin (n + 1) → Blocks) :
    finiteCellPrefix cells (n + 1) = Finset.univ.image cells := by
  classical
  have hfilter : (Finset.univ : Finset (Fin (n + 1))).filter
      (fun i => i.val < n + 1) = Finset.univ := by
    apply Finset.filter_eq_self.mpr
    intro i _
    exact i.isLt
  simp only [finiteCellPrefix, hfilter]

private theorem finiteCellPrefix_stopsAt {n : ℕ} (level : ℕ)
    (cells : Fin (n + 1) → Blocks) (hCells : ∀ i, StopsAt level (cells i))
    (k : ℕ) : ∀ b ∈ finiteCellPrefix cells k, StopsAt level b := by
  intro b hb
  obtain ⟨i, _, hbi⟩ := Finset.mem_image.mp hb
  rw [← hbi]
  exact hCells i

/-- A nonempty finite sequence of actual stopping cells has simply
connected entire union when each later cell has a true path-connected
attachment to all preceding cells.  All single-cell SC facts are derived. -/
theorem actual_finite_cell_sequence_simplyConnectedSpace
    (level n : ℕ) (cells : Fin (n + 1) → Blocks)
    (hCells : ∀ i, StopsAt level (cells i))
    (hAttach : ∀ i : Fin (n + 1), 0 < i.val →
      IsPathConnected
        (selectedLayer (finiteCellPrefix cells i.val) ∩ planeCell (cells i))) :
    SimplyConnectedSpace ↥(selectedLayer (Finset.univ.image cells)) := by
  classical
  have hSC : ∀ k : ℕ, 1 ≤ k → k ≤ n + 1 →
      SimplyConnectedSpace ↥(selectedLayer (finiteCellPrefix cells k)) := by
    intro k
    induction k with
    | zero =>
        intro hpos _
        omega
    | succ k ih =>
        intro _ hle
        by_cases hk0 : k = 0
        · subst k
          rw [finiteCellPrefix_one, selectedLayer_singleton_local]
          exact originalStoppingCell_simplyConnectedSpace (cells 0)
        · have hkpos : 1 ≤ k := by omega
          have hklt : k < n + 1 := by omega
          let i : Fin (n + 1) := ⟨k, hklt⟩
          have hOld := ih hkpos (by omega)
          have hJ : IsPathConnected
              (selectedLayer (finiteCellPrefix cells k) ∩ planeCell (cells i)) :=
            hAttach i (by dsimp [i]; omega)
          have hInserted := actual_finite_cell_insert_simplyConnectedSpace
            level (finiteCellPrefix cells k) (cells i)
            (finiteCellPrefix_stopsAt level cells hCells k)
            (hCells i) hJ hOld
          rw [finiteCellPrefix_succ cells k hklt]
          exact hInserted
  have hFinal := hSC (n + 1) (by omega) le_rfl
  exact Eq.mp
    (congrArg (fun T : Finset Blocks => SimplyConnectedSpace ↥(selectedLayer T))
      (finiteCellPrefix_all (n := n) cells)) hFinal

end RauzyN4.R148ActualFiniteCellInsertion


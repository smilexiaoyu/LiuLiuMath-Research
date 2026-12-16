import RauzyN4.R148AllThresholdSingleCellPathSegmentation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Subpath
import Mathlib.Tactic

/-!
UNCOMPILED WORKSPACE CANDIDATE.  The author has not run Lean, lake, native,
audit or lease, and has not written to n4 or changed any frozen earlier file.

Actual finite macro insertion at every stopping threshold.  Both old and
new families consist of actual whole StopsAt-level cells.  The new support
is the ENTIRE selectedLayer T.  Only its whole simple connectivity and the
true whole attachment's path connectedness are geometric inputs.

Accepted all-threshold single-cell segmentation is applied to S union T
internally.  Every actual resulting segment is marked old or macro using
actual Finset membership.  The generic GL finite-prefix implementation,
copied verbatim into this namespace, then constructs endpoint-fixed actual
path replacement inside the literal enlarged union subtype.  No caller
segmentation, point sample, graph, FreeGroup map, or per-new-cell attachment
connectedness is used.

These conditional actual topology interfaces do not instantiate all-q
scheduled attachments and do not assert local-core image zero or a ball.
-/

noncomputable section
open Set Topology
open scoped Classical unitInterval

namespace RauzyN4.R148ActualFiniteMacroInsertion

open OriginalStopping R148ActualStoppingLayerHit
open R148AllThresholdSingleCellPathSegmentation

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

private theorem selectedLayer_union_local (S T : Finset Blocks) :
    selectedLayer (S ∪ T) = selectedLayer S ∪ selectedLayer T := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hx
    rcases Finset.mem_union.mp hb with hbS | hbT
    · exact Or.inl (mem_iUnion₂.mpr ⟨b, hbS, hxb⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨b, hbT, hxb⟩)
  · rintro (hx | hx)
    · obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨b, Finset.mem_union.mpr (Or.inl hb), hxb⟩
    · obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨b, Finset.mem_union.mpr (Or.inr hb), hxb⟩

/-- Ordinary inclusion from the entire actual old finite carrier into its
union with the ENTIRE actual new finite macro support. -/
def actualMacroInclusion (S T : Finset Blocks) :
    C(↥(selectedLayer S), ↥(selectedLayer S ∪ selectedLayer T)) :=
  ContinuousMap.inclusion subset_union_left

/-- Any actual continuous path between old endpoints can be replaced by an
actual old-carrier path, endpoint fixed within the enlarged actual union.
The new family's SC and connected attachment are WHOLE-support hypotheses;
individual new cells are not required to attach along connected sets. -/
theorem actual_finite_macro_connected_attachment_path_replacement
    (level : ℕ) (S T : Finset Blocks)
    (hS : ∀ b ∈ S, StopsAt level b) (hT : ∀ b ∈ T, StopsAt level b)
    (hNew : SimplyConnectedSpace ↥(selectedLayer T))
    (hJ : IsPathConnected (selectedLayer S ∩ selectedLayer T))
    (x y : ↥(selectedLayer S))
    (p : Path (actualMacroInclusion S T x) (actualMacroInclusion S T y)) :
    ∃ r : Path x y,
      p.Homotopic (r.map (actualMacroInclusion S T).continuous) := by
  classical
  let F : Finset Blocks := S ∪ T
  have hF (b : Blocks) (hb : b ∈ F) : StopsAt level b := by
    rcases Finset.mem_union.mp hb with hbS | hbT
    · exact hS b hbS
    · exact hT b hbT
  have he : (⋃ b ∈ F, planeCell b) = selectedLayer S ∪ selectedLayer T :=
    selectedLayer_union_local S T
  let f : ↥(selectedLayer S ∪ selectedLayer T) →
      ↥(⋃ b ∈ F, planeCell b) :=
    fun z => ⟨z.val, he.symm.subset z.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  let pF : Path (f (actualMacroInclusion S T x))
      (f (actualMacroInclusion S T y)) := p.map hf
  obtain ⟨q, H, n, s, _, hs0, hs1, hsegments, hH⟩ :=
    all_threshold_finite_cell_open_region_path_segmentation level F hF
      univ isOpen_univ (f (actualMacroInclusion S T x))
      (f (actualMacroInclusion S T y)) pF (fun _ => mem_univ _)
  have hsource : pF.map continuous_subtype_val = p.map continuous_subtype_val := by
    apply Path.ext
    funext t
    rfl
  let H' : (p.map continuous_subtype_val).Homotopy q := H.cast hsource rfl
  have hH' (z : I × I) : H' z ∈ selectedLayer S ∪ selectedLayer T :=
    he.subset (hH z).1
  let qX : Path (actualMacroInclusion S T x) (actualMacroInclusion S T y) :=
    liftTop (A := selectedLayer S) (B := selectedLayer T) p q H' hH'
  have htwo (j : Fin (n + 1)) :
      Within (selectedLayer S) (qX.subpath (s j.castSucc) (s j.succ)) ∨
      Within (selectedLayer T) (qX.subpath (s j.castSucc) (s j.succ)) := by
    obtain ⟨b, hb, hp⟩ := hsegments j
    rcases Finset.mem_union.mp hb with hbS | hbT
    · left
      intro t
      exact mem_iUnion₂.mpr ⟨b, hbS, (hp ⟨t, rfl⟩).1⟩
    · right
      intro t
      exact mem_iUnion₂.mpr ⟨b, hbT, (hp ⟨t, rfl⟩).1⟩
  obtain ⟨r, hr, hqr⟩ := segmented_path_replacement
    (A := selectedLayer S) (B := selectedLayer T) hJ hNew
    qX x.property y.property n s hs0 hs1 htwo
  let rA : Path x y := liftCarrier (selectedLayer S) x.property y.property r hr
  have hrmap : rA.map (actualMacroInclusion S T).continuous = r := by
    apply Path.ext
    funext t
    rfl
  refine ⟨rA, ?_⟩
  rw [hrmap]
  exact (show p.Homotopic qX from
    ⟨liftHomotopy (A := selectedLayer S) (B := selectedLayer T)
      p q H' hH'⟩).trans hqr

/-- The genuine ordinary inclusion map on pi1 is surjective at EVERY old
basepoint.  New cells need only attach as one entire simply connected macro. -/
theorem actual_finite_macro_connected_attachment_inclusion_pi1_surjective
    (level : ℕ) (S T : Finset Blocks)
    (hS : ∀ b ∈ S, StopsAt level b) (hT : ∀ b ∈ T, StopsAt level b)
    (hNew : SimplyConnectedSpace ↥(selectedLayer T))
    (hJ : IsPathConnected (selectedLayer S ∩ selectedLayer T))
    (base : ↥(selectedLayer S)) :
    Function.Surjective
      (FundamentalGroup.mapOfEq (actualMacroInclusion S T)
        (show actualMacroInclusion S T base = actualMacroInclusion S T base from rfl)) := by
  intro g
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  obtain ⟨r, hpr⟩ := actual_finite_macro_connected_attachment_path_replacement
    level S T hS hT hNew hJ base base p
  refine ⟨Path.Homotopic.Quotient.mk r, ?_⟩
  rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
    Path.Homotopic.Quotient.cast_rfl_rfl]
  exact Path.Homotopic.Quotient.eq.mpr hpr.symm

/-- Actual finite old and macro carriers, each simply connected, have simply
connected whole union when their true whole attachment is path connected. -/
theorem actual_finite_macro_union_simplyConnectedSpace
    (level : ℕ) (S T : Finset Blocks)
    (hS : ∀ b ∈ S, StopsAt level b) (hT : ∀ b ∈ T, StopsAt level b)
    (hOld : SimplyConnectedSpace ↥(selectedLayer S))
    (hNew : SimplyConnectedSpace ↥(selectedLayer T))
    (hJ : IsPathConnected (selectedLayer S ∩ selectedLayer T)) :
    SimplyConnectedSpace ↥(selectedLayer S ∪ selectedLayer T) := by
  classical
  letI : SimplyConnectedSpace ↥(selectedLayer S) := hOld
  letI : SimplyConnectedSpace ↥(selectedLayer T) := hNew
  have hApc : IsPathConnected (selectedLayer S) :=
    isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have hBpc : IsPathConnected (selectedLayer T) :=
    isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  letI : PathConnectedSpace ↥(selectedLayer S ∪ selectedLayer T) :=
    isPathConnected_iff_pathConnectedSpace.mp (hApc.union hBpc hJ.nonempty)
  obtain ⟨a, haA, _⟩ := hJ.nonempty
  let baseA : ↥(selectedLayer S) := ⟨a, haA⟩
  let baseU : ↥(selectedLayer S ∪ selectedLayer T) := actualMacroInclusion S T baseA
  let G : FundamentalGroup ↥(selectedLayer S) baseA →*
      FundamentalGroup ↥(selectedLayer S ∪ selectedLayer T) baseU :=
    FundamentalGroup.mapOfEq (actualMacroInclusion S T)
      (show actualMacroInclusion S T baseA = baseU from rfl)
  have hG : Function.Surjective G :=
    actual_finite_macro_connected_attachment_inclusion_pi1_surjective
      level S T hS hT hNew hJ baseA
  letI : Subsingleton
      (FundamentalGroup ↥(selectedLayer S ∪ selectedLayer T) baseU) :=
    ⟨fun g h => by
      obtain ⟨g0, hg0⟩ := hG g
      obtain ⟨h0, hh0⟩ := hG h
      calc
        g = G g0 := hg0.symm
        _ = G h0 := congrArg G (Subsingleton.elim g0 h0)
        _ = h := hh0⟩
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance, ?_⟩
  intro x γ
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
    (X := ↥(selectedLayer S ∪ selectedLayer T)) x baseU
  have hclass :
      (Path.Homotopic.Quotient.mk γ :
        FundamentalGroup ↥(selectedLayer S ∪ selectedLayer T) x) =
      Path.Homotopic.Quotient.mk (Path.refl x) :=
    e.injective (Subsingleton.elim _ _)
  exact Path.Homotopic.Quotient.eq.mp hclass

end RauzyN4.R148ActualFiniteMacroInsertion


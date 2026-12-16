import RauzyN4.R148AllThresholdSingleCellPathSegmentation
import RauzyN4.R148ActualFinitePairPathComponents
import RauzyN4.R148ActualClosedSidesSimplyConnected
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Topology.Subpath

/-!
UNCOMPILED_SPECIALIST_CANDIDATE

Finite actual generators for the fundamental group of a whole union of
original cells with one stopping threshold. Real pair path components are
used as edge indices. Contact representatives, component connectors, cell
spokes, and base-component anchors are actual continuous paths. FW provides
the complete finite SINGLE-cell segmentation of every continuous loop.
Whole closed-cell simple connectivity identifies its cell subpaths with
spoke paths, yielding a finite FreeGroup homomorphism onto the actual union
fundamental group. This is not an ordinary old-to-new inclusion surjection,
an H1 argument, a presentation, or an open-side nullhomotopy claim.
Native compilation and audits are exclusively owned by the root agent.
-/

noncomputable section
open Set Topology
open scoped Classical unitInterval

namespace RauzyN4.R148ActualFiniteCellPi1Generators

open OriginalStopping R148ActualCofinalStoppingCores
open R148ActualClosedSidesSimplyConnected
open R148ActualFinitePairPathComponents
open R148AllThresholdSingleCellPathSegmentation

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private abbrev Whole (S : Set Blocks) := ↥(⋃ b ∈ S, planeCell b)
private abbrev Member (S : Set Blocks) := {b : Blocks // b ∈ S}

private def center {S : Set Blocks} (b : Member S) : ↥(planeCell b.val) := by
  letI : SimplyConnectedSpace ↥(planeCell b.val) :=
    originalStoppingCell_simplyConnectedSpace b.val
  exact Classical.choice (PathConnectedSpace.nonempty : Nonempty ↥(planeCell b.val))

private def cellInclusion {S : Set Blocks} (b : Member S) :
    C(↥(planeCell b.val), Whole S) := {
  toFun := fun x => ⟨x.val, mem_iUnion₂.mpr ⟨b.val, b.property, x.property⟩⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _ }

/- Only cells in the ACTUAL base path component are used. No connectedness
of the whole union or classifier for its components is a premise. -/
private abbrev Vertex {S : Set Blocks} (base : Whole S) :=
  {b : Member S // Joined base (cellInclusion b (center b))}

private def anchor {S : Set Blocks} {base : Whole S} (b : Vertex base) :
    Path base (cellInclusion b.val (center b.val)) := b.property.somePath

private def cellSpoke {S : Set Blocks} {base : Whole S} (b : Vertex base)
    (x : Whole S) (hx : (x : stablePlane) ∈ planeCell b.val.val) :
    Path (center b.val) (⟨x.val, hx⟩ : ↥(planeCell b.val.val)) := by
  letI : SimplyConnectedSpace ↥(planeCell b.val.val) :=
    originalStoppingCell_simplyConnectedSpace b.val.val
  exact PathConnectedSpace.somePath _ _

private def spoke {S : Set Blocks} {base : Whole S} (b : Vertex base)
    (x : Whole S) (hx : (x : stablePlane) ∈ planeCell b.val.val) :
    Path (cellInclusion b.val (center b.val)) x :=
  (cellSpoke b x hx).map (cellInclusion b.val).continuous

private def travel {S : Set Blocks} {base : Whole S} (b : Vertex base)
    (x : Whole S) (hx : (x : stablePlane) ∈ planeCell b.val.val) : Path base x :=
  (anchor b).trans (spoke b x hx)

private abbrev Pair {S : Set Blocks} {base : Whole S} (b c : Vertex base) :=
  ↥(planeCell b.val.val ∩ planeCell c.val.val)

private abbrev Edge {S : Set Blocks} (base : Whole S) :=
  Σ b : Vertex base, Σ c : Vertex base, ZerothHomotopy (Pair b c)

private def pairRepresentative {S : Set Blocks} {base : Whole S}
    (b c : Vertex base) (k : ZerothHomotopy (Pair b c)) : Pair b c :=
  componentRepresentative k

private def pairInclusion {S : Set Blocks} {base : Whole S}
    (b c : Vertex base) : C(Pair b c, Whole S) := {
  toFun := fun x => ⟨x.val,
    mem_iUnion₂.mpr ⟨b.val.val, b.val.property, x.property.1⟩⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _ }

private def edgeLoop {S : Set Blocks} {base : Whole S} (e : Edge base) : Path base base :=
  let x := pairRepresentative e.1 e.2.1 e.2.2
  let xY := pairInclusion e.1 e.2.1 x
  (travel e.1 xY x.property.1).trans (travel e.2.1 xY x.property.2).symm

private abbrev BaseVertex {S : Set Blocks} (base : Whole S) :=
  {b : Vertex base // (base : stablePlane) ∈ planeCell b.val.val}

private abbrev Generator {S : Set Blocks} (base : Whole S) :=
  BaseVertex base ⊕ Edge base

private def generatorLoop {S : Set Blocks} {base : Whole S} :
    Generator base → Path base base
  | .inl b => travel b.val base b.property
  | .inr e => edgeLoop e

private def generatorMap {S : Set Blocks} {base : Whole S} :
    FreeGroup (Generator base) →* FundamentalGroup (Whole S) base :=
  FreeGroup.lift (fun j => Path.Homotopic.Quotient.mk (generatorLoop j))

private def generated {S : Set Blocks} {base : Whole S} :
    Subgroup (FundamentalGroup (Whole S) base) := (generatorMap (base := base)).range

private theorem generator_mem {S : Set Blocks} {base : Whole S} (j : Generator base) :
    Path.Homotopic.Quotient.mk (generatorLoop j) ∈ generated (base := base) := by
  exact ⟨FreeGroup.of j, FreeGroup.lift_apply_of⟩

/-! Actual path-quotient algebra. Multiplication in FundamentalGroup is
reverse path composition, so its order is kept explicit. -/
private theorem subgroup_trans_mem {X : Type*} [TopologicalSpace X] {base : X}
    (H : Subgroup (FundamentalGroup X base))
    {p q : FundamentalGroup X base} (hp : p ∈ H) (hq : q ∈ H) : p.trans q ∈ H :=
  H.mul_mem hq hp

private theorem quotient_reverse_trans {X : Type*} [TopologicalSpace X]
    {a b c : X} (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) :
    (p.trans q).symm = q.symm.trans p.symm := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
    Path.trans_symm]
  rfl

private theorem quotient_cancel_middle {X : Type*} [TopologicalSpace X]
    {a b c d : X} (p : Path.Homotopic.Quotient a b)
    (q : Path.Homotopic.Quotient b c) (r : Path.Homotopic.Quotient b d) :
    (p.trans q).trans (q.symm.trans r) = p.trans r := by
  calc
    _ = p.trans ((q.trans q.symm).trans r) := by
      simp only [Path.Homotopic.Quotient.trans_assoc]
    _ = p.trans r := by
      rw [Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

private theorem quotient_cancel_back {X : Type*} [TopologicalSpace X]
    {a b c d : X} (p : Path.Homotopic.Quotient a b)
    (q : Path.Homotopic.Quotient c b) (r : Path.Homotopic.Quotient b d) :
    (p.trans q.symm).trans (q.trans r) = p.trans r := by
  calc
    _ = p.trans ((q.symm.trans q).trans r) := by
      simp only [Path.Homotopic.Quotient.trans_assoc]
    _ = p.trans r := by
      rw [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

private theorem cell_path_spokes {S : Set Blocks} {base : Whole S}
    (b : Vertex base) {x y : Whole S}
    (hx : (x : stablePlane) ∈ planeCell b.val.val)
    (hy : (y : stablePlane) ∈ planeCell b.val.val)
    (p : Path x y) (hp : ∀ t : I, (p t : stablePlane) ∈ planeCell b.val.val) :
    Path.Homotopic.Quotient.mk p =
      (Path.Homotopic.Quotient.mk (spoke b x hx)).symm.trans
        (Path.Homotopic.Quotient.mk (spoke b y hy)) := by
  letI : SimplyConnectedSpace ↥(planeCell b.val.val) :=
    originalStoppingCell_simplyConnectedSpace b.val.val
  let pc : Path (⟨x.val, hx⟩ : ↥(planeCell b.val.val)) ⟨y.val, hy⟩ := {
    toFun := fun t => ⟨(p t).val, hp t⟩
    continuous_toFun := (continuous_subtype_val.comp p.continuous).subtype_mk _
    source' := Subtype.ext (congrArg (fun z : Whole S => z.val) p.source)
    target' := Subtype.ext (congrArg (fun z : Whole S => z.val) p.target) }
  let pm : Path x y := pc.map (cellInclusion b.val).continuous
  let qm : Path x y :=
    ((cellSpoke b x hx).symm.trans (cellSpoke b y hy)).map
      (cellInclusion b.val).continuous
  have hmapped : pm.Homotopic qm :=
    (SimplyConnectedSpace.paths_homotopic pc
      ((cellSpoke b x hx).symm.trans (cellSpoke b y hy))).map (cellInclusion b.val)
  have hpm : pm = p := by
    apply Path.ext
    funext t
    rfl
  have htrans : qm =
      ((cellSpoke b x hx).symm.map (cellInclusion b.val).continuous).trans
        (spoke b y hy) :=
    Path.map_trans (cellSpoke b x hx).symm (cellSpoke b y hy)
      (cellInclusion b.val).continuous
  have hsymm : (cellSpoke b x hx).symm.map (cellInclusion b.val).continuous =
      (spoke b x hx).symm :=
    (Path.map_symm (cellSpoke b x hx) (cellInclusion b.val).continuous).symm
  have hqm : qm = (spoke b x hx).symm.trans (spoke b y hy) :=
    htrans.trans (congrArg
      (fun r : Path x (cellInclusion b.val (center b.val)) =>
        r.trans (spoke b y hy)) hsymm)
  calc
    Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk pm :=
      congrArg (fun r : Path x y => Path.Homotopic.Quotient.mk r) hpm.symm
    _ = Path.Homotopic.Quotient.mk qm := Path.Homotopic.Quotient.eq.mpr hmapped
    _ = Path.Homotopic.Quotient.mk ((spoke b x hx).symm.trans (spoke b y hy)) :=
      congrArg (fun r : Path x y => Path.Homotopic.Quotient.mk r) hqm
    _ = (Path.Homotopic.Quotient.mk (spoke b x hx)).symm.trans
        (Path.Homotopic.Quotient.mk (spoke b y hy)) := by
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]

private theorem cell_path_travel {S : Set Blocks} {base : Whole S}
    (b : Vertex base) {x y : Whole S}
    (hx : (x : stablePlane) ∈ planeCell b.val.val)
    (hy : (y : stablePlane) ∈ planeCell b.val.val)
    (p : Path x y) (hp : ∀ t : I, (p t : stablePlane) ∈ planeCell b.val.val) :
    Path.Homotopic.Quotient.mk p =
      (Path.Homotopic.Quotient.mk (travel b x hx)).symm.trans
        (Path.Homotopic.Quotient.mk (travel b y hy)) := by
  rw [cell_path_spokes b hx hy p hp]
  simp only [travel, Path.Homotopic.Quotient.mk_trans]
  rw [quotient_reverse_trans, quotient_cancel_back]

private def transition {S : Set Blocks} {base : Whole S} (b c : Vertex base)
    (x : Whole S) (hb : (x : stablePlane) ∈ planeCell b.val.val)
    (hc : (x : stablePlane) ∈ planeCell c.val.val) : FundamentalGroup (Whole S) base :=
  (Path.Homotopic.Quotient.mk (travel b x hb)).trans
    (Path.Homotopic.Quotient.mk (travel c x hc)).symm

/- A transition at ANY actual contact point has the same based class as
the generator at its real whole-pair path component representative. -/
private theorem transition_mem {S : Set Blocks} {base : Whole S}
    (b c : Vertex base) (x : Whole S)
    (hb : (x : stablePlane) ∈ planeCell b.val.val)
    (hc : (x : stablePlane) ∈ planeCell c.val.val) :
    transition b c x hb hc ∈ generated (base := base) := by
  let xc : Pair b c := ⟨x.val, hb, hc⟩
  let k : ZerothHomotopy (Pair b c) := ZerothHomotopy.mk xc
  let r : Pair b c := pairRepresentative b c k
  have hr : Joined r xc :=
    (joined_to_componentRepresentative k xc rfl).symm
  let connector : Path (pairInclusion b c r) x :=
    hr.somePath.map (pairInclusion b c).continuous
  have hcb (t : I) : (connector t : stablePlane) ∈ planeCell b.val.val :=
    (hr.somePath t).property.1
  have hcc (t : I) : (connector t : stablePlane) ∈ planeCell c.val.val :=
    (hr.somePath t).property.2
  have tb : Path.Homotopic.Quotient.mk (travel b x hb) =
      (Path.Homotopic.Quotient.mk (travel b (pairInclusion b c r) r.property.1)).trans
        (Path.Homotopic.Quotient.mk connector) := by
    have h := cell_path_travel b r.property.1 hb connector hcb
    calc
      _ = (Path.Homotopic.Quotient.mk (travel b (pairInclusion b c r) r.property.1)).trans
            ((Path.Homotopic.Quotient.mk (travel b (pairInclusion b c r) r.property.1)).symm.trans
              (Path.Homotopic.Quotient.mk (travel b x hb))) := by
        rw [← Path.Homotopic.Quotient.trans_assoc,
          Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
      _ = _ := by rw [← h]
  have tc : Path.Homotopic.Quotient.mk (travel c x hc) =
      (Path.Homotopic.Quotient.mk (travel c (pairInclusion b c r) r.property.2)).trans
        (Path.Homotopic.Quotient.mk connector) := by
    have h := cell_path_travel c r.property.2 hc connector hcc
    calc
      _ = (Path.Homotopic.Quotient.mk (travel c (pairInclusion b c r) r.property.2)).trans
            ((Path.Homotopic.Quotient.mk (travel c (pairInclusion b c r) r.property.2)).symm.trans
              (Path.Homotopic.Quotient.mk (travel c x hc))) := by
        rw [← Path.Homotopic.Quotient.trans_assoc,
          Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
      _ = _ := by rw [← h]
  have he : transition b c x hb hc =
      Path.Homotopic.Quotient.mk (edgeLoop ⟨b, c, k⟩) := by
    change (Path.Homotopic.Quotient.mk (travel b x hb)).trans
        (Path.Homotopic.Quotient.mk (travel c x hc)).symm = _
    rw [tb, tc, quotient_reverse_trans, quotient_cancel_middle]
    rfl
  rw [he]
  exact generator_mem (.inr ⟨b, c, k⟩)

private def normalized {S : Set Blocks} {base : Whole S}
    {x y : Whole S} (b c : Vertex base)
    (hx : (x : stablePlane) ∈ planeCell b.val.val)
    (hy : (y : stablePlane) ∈ planeCell c.val.val) (p : Path x y) :
    FundamentalGroup (Whole S) base :=
  ((Path.Homotopic.Quotient.mk (travel b x hx)).trans
    (Path.Homotopic.Quotient.mk p)).trans
      (Path.Homotopic.Quotient.mk (travel c y hy)).symm

private theorem normalized_cell_mem {S : Set Blocks} {base : Whole S}
    {x y : Whole S} (b c d : Vertex base)
    (hx : (x : stablePlane) ∈ planeCell b.val.val)
    (hy : (y : stablePlane) ∈ planeCell c.val.val)
    (px : (x : stablePlane) ∈ planeCell d.val.val)
    (py : (y : stablePlane) ∈ planeCell d.val.val)
    (p : Path x y) (hp : ∀ t : I, (p t : stablePlane) ∈ planeCell d.val.val) :
    normalized b c hx hy p ∈ generated (base := base) := by
  have he : normalized b c hx hy p =
      (transition b d x hx px).trans (transition d c y py hy) := by
    unfold normalized transition
    rw [cell_path_travel d px py p hp]
    simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [he]
  exact subgroup_trans_mem _ (transition_mem b d x hx px) (transition_mem d c y py hy)

private theorem normalized_trans {S : Set Blocks} {base : Whole S}
    {x y z : Whole S} (b c d : Vertex base)
    (hx : (x : stablePlane) ∈ planeCell b.val.val)
    (hy : (y : stablePlane) ∈ planeCell c.val.val)
    (hz : (z : stablePlane) ∈ planeCell d.val.val)
    (p : Path x y) (q : Path y z) :
    normalized b d hx hz (p.trans q) =
      (normalized b c hx hy p).trans (normalized c d hy hz q) := by
  unfold normalized
  rw [Path.Homotopic.Quotient.mk_trans]
  symm
  calc
    _ = ((Path.Homotopic.Quotient.mk (travel b x hx)).trans
          (Path.Homotopic.Quotient.mk p)).trans
        ((Path.Homotopic.Quotient.mk (travel c y hy)).symm.trans
          ((Path.Homotopic.Quotient.mk (travel c y hy)).trans
            ((Path.Homotopic.Quotient.mk q).trans
              (Path.Homotopic.Quotient.mk (travel d z hz)).symm))) := by
      simp only [Path.Homotopic.Quotient.trans_assoc]
    _ = _ := by
      rw [← Path.Homotopic.Quotient.trans_assoc
          (Path.Homotopic.Quotient.mk (travel c y hy)).symm,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
      simp only [Path.Homotopic.Quotient.trans_assoc]

private theorem normalized_concat_mem {S : Set Blocks} {base : Whole S} {n : ℕ}
    (v : Fin (n + 1) → Whole S)
    (P : (j : Fin n) → Path (v j.castSucc) (v j.succ))
    (owners : Fin n → Vertex base)
    (hp : ∀ j, ∀ t : I, (P j t : stablePlane) ∈ planeCell (owners j).val.val)
    (b c : Vertex base)
    (hb : (v 0 : stablePlane) ∈ planeCell b.val.val)
    (hc : (v (Fin.last n) : stablePlane) ∈ planeCell c.val.val) :
    normalized b c hb hc (Path.concat v P) ∈ generated (base := base) := by
  induction n generalizing b c with
  | zero =>
      rw [Path.concat_zero]
      simp only [normalized, Path.Homotopic.Quotient.mk_refl,
        Path.Homotopic.Quotient.trans_refl]
      change transition b c (v 0) hb hc ∈ generated (base := base)
      exact transition_mem b c (v 0) hb hc
  | succ n ih =>
      let d : Vertex base := owners (Fin.last n)
      have hd : (v (Fin.last n).castSucc : stablePlane) ∈ planeCell d.val.val := by
        have h := hp (Fin.last n) 0
        rw [(P (Fin.last n)).source] at h
        exact h
      have hd' : (v (Fin.last n).succ : stablePlane) ∈ planeCell d.val.val := by
        have h := hp (Fin.last n) 1
        rw [(P (Fin.last n)).target] at h
        exact h
      rw [Path.concat_succ, normalized_trans b d c hb hd hc]
      apply subgroup_trans_mem
      · exact ih (v := v ∘ Fin.castSucc) (P := fun j => P j.castSucc)
          (owners := fun j => owners j.castSucc) (hp := fun j t => hp j.castSucc t)
          (b := b) (c := d) (hb := hb) (hc := hd)
      · exact normalized_cell_mem d c d hd hc hd hd' (P (Fin.last n))
          (hp (Fin.last n))

private def vertexOfPoint {S : Set Blocks} {base x : Whole S}
    (b : Member S) (hx : (x : stablePlane) ∈ planeCell b.val)
    (hj : Joined base x) : Vertex base := by
  letI : SimplyConnectedSpace ↥(planeCell b.val) :=
    originalStoppingCell_simplyConnectedSpace b.val
  let p : Path x (cellInclusion b (center b)) :=
    (PathConnectedSpace.somePath (⟨x.val, hx⟩ : ↥(planeCell b.val)) (center b)).map
      (cellInclusion b).continuous
  exact ⟨b, hj.trans ⟨p⟩⟩

private theorem normalized_pathCast {S : Set Blocks} {base : Whole S}
    {x y x' y' : Whole S} (b c : Vertex base)
    (hx : (x : stablePlane) ∈ planeCell b.val.val)
    (hy : (y : stablePlane) ∈ planeCell c.val.val)
    (hx' : (x' : stablePlane) ∈ planeCell b.val.val)
    (hy' : (y' : stablePlane) ∈ planeCell c.val.val)
    (p : Path x y) (h0 : x' = x) (h1 : y' = y) :
    normalized b c hx' hy' (p.cast h0 h1) = normalized b c hx hy p := by
  subst x'
  subst y'
  rfl

private theorem segmented_loop_mem {S : Set Blocks} {base : Whole S}
    (p : Path base base) (n : ℕ) (s : Fin (n + 2) → I)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (n + 1)) = 1)
    (hsegments : ∀ j : Fin (n + 1), ∃ b ∈ S,
      ∀ t : I, (p.subpath (s j.castSucc) (s j.succ) t : stablePlane) ∈ planeCell b) :
    Path.Homotopic.Quotient.mk p ∈ generated (base := base) := by
  classical
  obtain ⟨b0, hb0, hbase0⟩ := mem_iUnion₂.mp base.property
  let v0 : Vertex base := vertexOfPoint ⟨b0, hb0⟩ hbase0 (Joined.refl base)
  let v : Fin (n + 2) → Whole S := fun j => p (s j)
  let P : (j : Fin (n + 1)) → Path (v j.castSucc) (v j.succ) :=
    fun j => p.subpath (s j.castSucc) (s j.succ)
  have howners (j : Fin (n + 1)) :
      ∃ b : Vertex base, ∀ t : I, (P j t : stablePlane) ∈ planeCell b.val.val := by
    obtain ⟨b, hb, hP⟩ := hsegments j
    have hx : (v j.castSucc : stablePlane) ∈ planeCell b := by
      have ht := hP 0
      rw [(P j).source] at ht
      exact ht
    have hj : Joined base (v j.castSucc) :=
      ⟨(p.subpath 0 (s j.castSucc)).cast p.source.symm rfl⟩
    exact ⟨vertexOfPoint ⟨b, hb⟩ hx hj, hP⟩
  let owners (j : Fin (n + 1)) : Vertex base := Classical.choose (howners j)
  have hp (j : Fin (n + 1)) (t : I) :
      (P j t : stablePlane) ∈ planeCell (owners j).val.val :=
    Classical.choose_spec (howners j) t
  have h0 : base = v 0 := by
    change base = p (s 0)
    rw [hs0, p.source]
  have h1 : base = v (Fin.last (n + 1)) := by
    change base = p (s (Fin.last (n + 1)))
    rw [hs1, p.target]
  have hx : (v 0 : stablePlane) ∈ planeCell v0.val.val := by rw [← h0]; exact hbase0
  have hy : (v (Fin.last (n + 1)) : stablePlane) ∈ planeCell v0.val.val := by
    rw [← h1]
    exact hbase0
  let cat : Path (v 0) (v (Fin.last (n + 1))) := Path.concat v P
  let cat' : Path base base := cat.cast h0 h1
  have hn := normalized_concat_mem v P owners hp v0 v0 hx hy
  have hn' : normalized v0 v0 hbase0 hbase0 cat' ∈ generated (base := base) := by
    change normalized v0 v0 hbase0 hbase0 (cat.cast h0 h1) ∈ generated (base := base)
    rw [normalized_pathCast v0 v0 hx hy hbase0 hbase0 cat h0 h1]
    exact hn
  have htotal : (p.subpath (s 0) (s (Fin.last (n + 1)))).cast h0 h1 = p := by
    apply Path.ext
    funext t
    change p.subpath (s 0) (s (Fin.last (n + 1))) t = p t
    rw [hs0, hs1]
    exact congrArg (fun q : Path (p 0) (p 1) => q t) (Path.subpath_zero_one p)
  let Hcat : cat'.Homotopy p :=
    ((Path.Homotopy.concatSubpath p s).pathCast h0 h1).cast rfl htotal
  have hcat : Path.Homotopic.Quotient.mk cat' = Path.Homotopic.Quotient.mk p :=
    Path.Homotopic.Quotient.eq.mpr ⟨Hcat⟩
  have hnP : normalized v0 v0 hbase0 hbase0 p ∈ generated (base := base) := by
    unfold normalized at hn' ⊢
    rw [hcat] at hn'
    exact hn'
  let g : FundamentalGroup (Whole S) base :=
    Path.Homotopic.Quotient.mk (travel v0 base hbase0)
  have hg : g ∈ generated (base := base) := generator_mem (.inl ⟨v0, hbase0⟩)
  have hm := subgroup_trans_mem (generated (base := base))
    (subgroup_trans_mem (generated (base := base))
      ((generated (base := base)).inv_mem hg) hnP) hg
  have he : (g.symm.trans (normalized v0 v0 hbase0 hbase0 p)).trans g =
      Path.Homotopic.Quotient.mk p := by
    unfold normalized
    change (g.symm.trans ((g.trans (Path.Homotopic.Quotient.mk p)).trans g.symm)).trans g = _
    calc
      _ = (g.symm.trans g).trans
            ((Path.Homotopic.Quotient.mk p).trans (g.symm.trans g)) := by
        simp only [Path.Homotopic.Quotient.trans_assoc]
      _ = _ := by
        rw [Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
  have hm' : (g.symm.trans (normalized v0 v0 hbase0 hbase0 p)).trans g ∈
      generated (base := base) := by
    simpa only [FundamentalGroup.inv_def] using hm
  rw [he] at hm'
  exact hm'

private def liftTop {S : Set Blocks} {base : Whole S} (p : Path base base)
    (q : Path (base : stablePlane) (base : stablePlane))
    (H : (p.map continuous_subtype_val).Homotopy q)
    (hH : ∀ z : I × I, H z ∈ ⋃ b ∈ S, planeCell b) : Path base base where
  toFun t := ⟨q t, by
    have h := hH (1, t)
    rw [H.apply_one] at h
    exact h⟩
  continuous_toFun := q.continuous.subtype_mk _
  source' := Subtype.ext q.source
  target' := Subtype.ext q.target

private def liftHomotopy {S : Set Blocks} {base : Whole S} (p : Path base base)
    (q : Path (base : stablePlane) (base : stablePlane))
    (H : (p.map continuous_subtype_val).Homotopy q)
    (hH : ∀ z : I × I, H z ∈ ⋃ b ∈ S, planeCell b) :
    p.Homotopy (liftTop p q H hH) where
  toFun z := ⟨H z, hH z⟩
  continuous_toFun := H.continuous.subtype_mk _
  map_zero_left t := Subtype.ext (H.apply_zero t)
  map_one_left t := Subtype.ext (H.apply_one t)
  prop' u t ht := Subtype.ext (H.prop' u t ht)

private theorem every_loop_mem (level : ℕ) (S : Set Blocks)
    (hS : ∀ b ∈ S, StopsAt level b) (base : Whole S) (p : Path base base) :
    Path.Homotopic.Quotient.mk p ∈ generated (base := base) := by
  classical
  have hfinite : S.Finite := (stoppingWords_finite level).subset (by intro b hb; exact hS b hb)
  let F : Finset Blocks := hfinite.toFinset
  have hm (b : Blocks) : b ∈ F ↔ b ∈ S := hfinite.mem_toFinset
  have he : (⋃ b ∈ F, planeCell b) = ⋃ b ∈ S, planeCell b := by
    ext x
    constructor
    · intro hx
      obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨b, (hm b).mp hb, hxb⟩
    · intro hx
      obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨b, (hm b).mpr hb, hxb⟩
  let f : Whole S → ↥(⋃ b ∈ F, planeCell b) :=
    fun x => ⟨x.val, by rw [he]; exact x.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  let pF : Path (f base) (f base) := p.map hf
  obtain ⟨q, H, n, s, hs, hs0, hs1, hsegments, hH⟩ :=
    all_threshold_finite_cell_open_region_path_segmentation level F
      (fun b hb => hS b ((hm b).mp hb)) univ isOpen_univ
      (f base) (f base) pF (fun _ => mem_univ _)
  have hsource : pF.map continuous_subtype_val = p.map continuous_subtype_val := by
    apply Path.ext
    funext t
    rfl
  let H' : (p.map continuous_subtype_val).Homotopy q := H.cast hsource rfl
  have hH' (z : I × I) : H' z ∈ ⋃ b ∈ S, planeCell b := by
    have h := (hH z).1
    exact he.subset h
  let qY : Path base base := liftTop p q H' hH'
  have hq := segmented_loop_mem qY n s hs0 hs1 (by
    intro j
    obtain ⟨b, hb, hp⟩ := hsegments j
    exact ⟨b, (hm b).mp hb, fun t => (hp ⟨t, rfl⟩).1⟩)
  have hpq : Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk qY :=
    Path.Homotopic.Quotient.eq.mpr ⟨liftHomotopy p q H' hH'⟩
  rw [hpq]
  exact hq

private theorem generatorMap_surjective (level : ℕ) (S : Set Blocks)
    (hS : ∀ b ∈ S, StopsAt level b) (base : Whole S) :
    Function.Surjective (generatorMap (base := base)) := by
  intro g
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  exact MonoidHom.mem_range.mp (every_loop_mem level S hS base p)

/-! Finiteness is real topology: compact + LPC makes the whole pair π₀
discrete compact and hence finite. No frozen label count is substituted. -/
private theorem generators_finite (level : ℕ) (S : Set Blocks)
    (hS : ∀ b ∈ S, StopsAt level b) (base : Whole S) : Finite (Generator base) := by
  have hfinite : S.Finite := (stoppingWords_finite level).subset (by intro b hb; exact hS b hb)
  letI : Fintype (Member S) := hfinite.fintype
  letI : ∀ b c : Vertex base, Finite (ZerothHomotopy (Pair b c)) := fun b c =>
    actual_stopping_pair_path_components_finite level b.val.val c.val.val
      (hS b.val.val b.val.property) (hS c.val.val c.val.property)
  infer_instance

/-- Every threshold and every COMPLETE actual predicate subfamily: a finite
list of actual based continuous loops generates the actual whole union group.
Family finiteness, real pair π₀ finiteness, contact representatives, component
connectors, spokes, and arbitrary-loop coverage are all derived internally.
The target is the CLOSED whole union, not an open cut of its cells. -/
theorem all_threshold_actual_finite_cell_pi1_generators_surjective
    (level : ℕ) (S : Set Blocks) (hS : ∀ b ∈ S, StopsAt level b)
    (base : ↥(⋃ b ∈ S, planeCell b)) :
    ∃ (n : ℕ) (loops : Fin n → Path base base),
      Function.Surjective
        (FreeGroup.lift (β := FundamentalGroup (↥(⋃ b ∈ S, planeCell b)) base) (fun j =>
          (Path.Homotopic.Quotient.mk (loops j) :
            FundamentalGroup ↥(⋃ b ∈ S, planeCell b) base))) := by
  classical
  letI : Finite (Generator base) := generators_finite level S hS base
  letI : Fintype (Generator base) := Fintype.ofFinite (Generator base)
  let n : ℕ := Fintype.card (Generator base)
  let e : Fin n ≃ Generator base := (Fintype.equivFin (Generator base)).symm
  let loops : Fin n → Path base base := fun j => generatorLoop (e j)
  let f : FreeGroup (Fin n) →* FundamentalGroup (Whole S) base :=
    FreeGroup.lift (fun j => Path.Homotopic.Quotient.mk (loops j))
  have he : f.comp (FreeGroup.map e.symm) = generatorMap (base := base) := by
    apply FreeGroup.ext_hom
    intro j
    simp only [MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.lift_apply_of,
      f, generatorMap, loops, e.apply_symm_apply]
  refine ⟨n, loops, ?_⟩
  intro g
  obtain ⟨w, hw⟩ := generatorMap_surjective level S hS base g
  refine ⟨FreeGroup.map e.symm w, ?_⟩
  exact (DFunLike.congr_fun he w).trans hw

open R148ActualSecondMacroPredecessorFiltering

/-- DIRECT literal full predecessor-domain instance. Its complete original
word/tail/address predicate is retained; there is no P12/literal61 restriction,
ordinary D→D∪Ci assertion, or nullhomotopy conclusion. -/
theorem actual_second_full_predecessor_pi1_generators_surjective
    (base : ↥actualSecondPredecessorUnion) :
    ∃ (n : ℕ) (loops : Fin n → Path base base),
      Function.Surjective
        (FreeGroup.lift (β := FundamentalGroup (↥actualSecondPredecessorUnion) base) (fun j =>
          (Path.Homotopic.Quotient.mk (loops j) :
            FundamentalGroup ↥actualSecondPredecessorUnion base))) := by
  exact all_threshold_actual_finite_cell_pi1_generators_surjective 15
    actualSecondPredecessorDomain (fun _ hb => hb.1) base

end RauzyN4.R148ActualFiniteCellPi1Generators

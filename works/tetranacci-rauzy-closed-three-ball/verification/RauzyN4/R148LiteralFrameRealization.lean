import RauzyN4.R148AmbientMacroCover
import RauzyN4.R148AmbientCellAttachment
import Mathlib.Data.Set.Card

/-! The labels, skeletons and attaching sets below are defined directly
from the two original global macro covers. The remaining finite geometric
input concerns each *individual* occurrence in one tiling. There are no
shared edge, face, solid or ambient maps in the base input. -/

noncomputable section
open Set Filter Topology Metric

namespace RauzyN4.R148LiteralFrameRealization

open R148LiteralMacroVertexOracle R148AmbientMacroCover R148AmbientCellAttachment

set_option autoImplicit false

def name (k : ℕ) (x : stablePlane) : Set R148LiteralMacroVertexOracle.Address := {s | x ∈ body k s}
def rank (L : Set R148LiteralMacroVertexOracle.Address) : ℕ := 4 - L.ncard
def common (k : ℕ) (L : Set R148LiteralMacroVertexOracle.Address) : Set stablePlane := {x | L ⊆ name k x}
def skeleton (k m : ℕ) : Set stablePlane := {x | rank (name k x) < m}
def lower (k d : ℕ) : Set (skeleton k (d+1)) := Subtype.val ⁻¹' skeleton k d
abbrev Row (d : ℕ) := {L : Set R148LiteralMacroVertexOracle.Address // (∃ x, name 3 x = L) ∧ rank L = d}
def cell (k d : ℕ) (i : Row d) : Set (skeleton k (d+1)) := Subtype.val ⁻¹' common k i.val

theorem name_finite (k : ℕ) (x : stablePlane) : (name k x).Finite :=
  (body_locallyFinite k).point_finite x

theorem rank_lt_four (k : ℕ) (x : stablePlane) : rank (name k x) < 4 := by
  have h : x ∈ ⋃ s, body k s := by rw [iUnion_body]; trivial
  have hp := (Set.ncard_pos (name_finite k x)).mpr (mem_iUnion.mp h)
  unfold rank
  omega

theorem closed_common (k : ℕ) (L : Set R148LiteralMacroVertexOracle.Address) : IsClosed (common k L) := by
  have eqn : common k L = ⋂ s : L, body k s.val := by
    ext x
    exact ⟨fun h => mem_iInter.mpr (fun s => h s.property),
      fun h s hs => mem_iInter.mp h (⟨s, hs⟩ : L)⟩
  rw [eqn]
  exact isClosed_iInter (fun s => isClosed_body k s.val)

theorem locallyFinite_common (k : ℕ) : LocallyFinite (common k) := by
  intro x
  obtain ⟨U, hU, hfin⟩ := body_locallyFinite k x
  refine ⟨U, hU, hfin.finite_subsets.subset ?_⟩
  rintro L ⟨y, hy, hyU⟩ s hs
  exact ⟨y, hy hs, hyU⟩

theorem closed_skeleton (k m : ℕ) : IsClosed (skeleton k m) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  filter_upwards [(body_locallyFinite k).eventually_subset (isClosed_body k) x] with y hy
  have hle : (name k y).ncard ≤ (name k x).ncard :=
    Set.ncard_le_ncard hy (name_finite k x)
  change ¬ 4 - (name k x).ncard < m at hx
  change ¬ 4 - (name k y).ncard < m
  omega

/-- These are single-space, single-label assertions. The incidence test
also covers the case of several vertex valences at dimension zero. -/
structure FrameGeometry (k : ℕ) where
  occurs : ∀ x, ∃ z, name 3 z = name k x
  sameRank : ∀ d (i : Row d) x, rank (name k x) = d → i.val ⊆ name k x → name k x = i.val
  chart : ∀ d, d < 4 → ∀ i : Row d, Ball (Fin d → ℝ) ≃ₜ cell k d i
  chartBoundary : ∀ d (hd : d < 4) (i : Row d) (p : Ball (Fin d → ℝ)),
    (chart d hd i p).val ∈ lower k d ↔ p.val ∈ Rim (Fin d → ℝ)

private def rimInBall (V : Type*) [NormedAddCommGroup V] :
    Rim V ≃ₜ {p : Ball V // p.val ∈ Rim V} where
  toFun p := ⟨includeRim p, p.property⟩
  invFun p := ⟨p.val.val, p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _)
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private def swapTrace {X : Type*} [TopologicalSpace X] (S T : Set X) :
    {x : S // x.val ∈ T} ≃ₜ {y : T // y.val ∈ S} where
  toFun x := ⟨⟨x.val.val, x.property⟩, x.val.property⟩
  invFun y := ⟨⟨y.val.val, y.property⟩, y.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

def actualLayer (k : ℕ) (g : FrameGeometry k) (d : ℕ) (hd : d < 4) :
    Layer (skeleton k (d+1)) (Row d) (Fin d → ℝ) where
  lower := lower k d
  cell := cell k d
  lowerClosed := (closed_skeleton k d).preimage continuous_subtype_val
  cellClosed i := (closed_common k i.val).preimage continuous_subtype_val
  locallyFinite := ((locallyFinite_common k).comp_injective
    (Subtype.val_injective : Function.Injective (fun i : Row d => i.val))).preimage_continuous
      continuous_subtype_val
  covers x := by
    by_cases h : rank (name k x.val) < d
    · exact Or.inl h
    · have hx : rank (name k x.val) < d+1 := x.property
      exact Or.inr ⟨⟨name k x.val, g.occurs x.val, by omega⟩, Subset.rfl⟩
  meet i j hne := by
    rintro x ⟨hi, hj⟩
    by_contra hn
    change ¬ rank (name k x.val) < d at hn
    have hx : rank (name k x.val) < d + 1 := x.property
    have he : rank (name k x.val) = d := by omega
    exact hne (Subtype.ext ((g.sameRank d i x.val he hi).symm.trans (g.sameRank d j x.val he hj)))
  chart := g.chart d hd
  rim i := ((rimInBall _).trans ((g.chart d hd i).subtype
    (fun p => (g.chartBoundary d hd i p).symm))).trans (swapTrace _ _)
  chart_rim _ _ := rfl

private def previous (k d : ℕ) : lower k d ≃ₜ skeleton k d where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, Nat.lt_trans x.property (Nat.lt_succ_self d)⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- A marked patch can be empty. Its point values are required only on
the indicated closed cells. Marking the lower cells of their boundaries
supplies the condition at their points on the corresponding rank. -/
structure Prescription where
  domain : Set stablePlane
  value : stablePlane → stablePlane
  marked : ∀ d, Set (Row d)
  contained : ∀ d (i : Row d), i ∈ marked d → ∀ x : cell 3 d i, x.val.val ∈ domain
  atRank : ∀ d (i : Row d) x, name 3 x = i.val → x ∈ domain → i ∈ marked d
  map : ∀ d (i : Row d), i ∈ marked d → cell 3 d i ≃ₜ cell 4 d i
  point : ∀ d (i : Row d) (hi : i ∈ marked d) (x : cell 3 d i),
    (map d i hi x).val.val = value x.val.val

def emptyPrescription : Prescription where
  domain := ∅
  value := id
  marked _ := ∅
  contained _ _ hi := False.elim hi
  atRank _ _ _ _ hx := False.elim hx
  map _ _ hi := False.elim hi
  point _ _ hi := False.elim hi

private theorem matchingSkeleton (g3 : FrameGeometry 3) (g4 : FrameGeometry 4)
    (p : Prescription) (m : ℕ) (hm : m ≤ 4) :
    ∃ e : skeleton 3 m ≃ₜ skeleton 4 m,
      (∀ x, name 4 (e x).val = name 3 x.val) ∧
      ∀ x, x.val ∈ p.domain → (e x).val = p.value x.val := by
  induction m with
  | zero =>
    letI : IsEmpty (skeleton 3 0) := ⟨fun x => Nat.not_lt_zero _ x.property⟩
    letI : IsEmpty (skeleton 4 0) := ⟨fun x => Nat.not_lt_zero _ x.property⟩
    exact ⟨Homeomorph.empty, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  | succ d ih =>
    have hd : d < 4 := by omega
    obtain ⟨old, oldName, oldValue⟩ := ih (by omega)
    let A := actualLayer 3 g3 d hd
    let B := actualLayer 4 g4 d hd
    let e : A.lower ≃ₜ B.lower := ((previous 3 d).trans old).trans (previous 4 d).symm
    have inherited (z : A.lower) : name 4 (e z).val.val = name 3 z.val.val :=
      oldName (previous 3 d z)
    have prescribed (z : A.lower) (hz : z.val.val ∈ p.domain) :
        (e z).val.val = p.value z.val.val := oldValue (previous 3 d z) hz
    have trace (i : Row d) (x : A.lower) : x.val ∈ A.cell i ↔ (e x).val ∈ B.cell i := by
      change i.val ⊆ name 3 x.val.val ↔ i.val ⊆ name 4 (e x).val.val
      rw [inherited]
    have givenRim (i : Row d) (hi : i ∈ p.marked d) (x : skeleton 3 (d+1))
        (hx : x ∈ A.lower) (hc : x ∈ A.cell i) :
        (p.map d i hi ⟨x, hc⟩).val = (e ⟨x, hx⟩).val := by
      apply Subtype.ext
      exact (p.point d i hi ⟨x, hc⟩).trans
        (prescribed ⟨x, hx⟩ (p.contained d i hi ⟨x, hc⟩)).symm
    obtain ⟨H, Hlo, Hcell, Hmark⟩ :=
      extendLayer A B e trace (p.marked d) (p.map d) givenRim
    have reflects (x : skeleton 3 (d+1)) (hy : H x ∈ B.lower) : x ∈ A.lower := by
      let y : B.lower := ⟨H x, hy⟩
      let t := e.symm y
      have hh : H t.val = H x := (Hlo t).trans (congrArg Subtype.val (e.apply_symm_apply y))
      exact H.injective hh ▸ t.property
    have own (x : skeleton 3 (d+1)) (hx : x ∉ A.lower) :
        ∃ i : Row d, name 3 x.val = i.val := by
      have hu : rank (name 3 x.val) < d + 1 := x.property
      change ¬ rank (name 3 x.val) < d at hx
      exact ⟨⟨name 3 x.val, ⟨x.val, rfl⟩, by omega⟩, rfl⟩
    refine ⟨H, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ A.lower
      · rw [Hlo ⟨x, hx⟩]
        exact inherited ⟨x, hx⟩
      · obtain ⟨i, hname⟩ := own x hx
        have hxi : x ∈ A.cell i := hname.symm.subset
        have hyi : H x ∈ B.cell i := Hcell i ▸ mem_image_of_mem H hxi
        have hn : H x ∉ B.lower := fun h => hx (reflects x h)
        change ¬ rank (name 4 (H x).val) < d at hn
        have hu : rank (name 4 (H x).val) < d+1 := (H x).property
        exact (g4.sameRank d i (H x).val (by omega) hyi).trans hname.symm
    · intro x hw
      by_cases hx : x ∈ A.lower
      · rw [Hlo ⟨x, hx⟩]
        exact prescribed ⟨x, hx⟩ hw
      · obtain ⟨i, hname⟩ := own x hx
        have hxi : x ∈ A.cell i := hname.symm.subset
        have hi := p.atRank d i x.val hname hw
        exact (congrArg Subtype.val (Hmark i hi ⟨x, hxi⟩)).trans (p.point d i hi ⟨x, hxi⟩)

private def totalSpace (k : ℕ) : skeleton k 4 ≃ₜ stablePlane where
  toFun := Subtype.val
  invFun x := ⟨x, rank_lt_four k x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

/-- Relative realization on the entire original stable plane. Every family
of addresses is allowed in the common-intersection statement. -/
theorem realize (g3 : FrameGeometry 3) (g4 : FrameGeometry 4) (p : Prescription) :
    ∃ H : stablePlane ≃ₜ stablePlane,
      (∀ x, name 4 (H x) = name 3 x) ∧
      (∀ L : Set R148LiteralMacroVertexOracle.Address, H '' common 3 L = common 4 L) ∧ EqOn H p.value p.domain := by
  obtain ⟨e, he, hp⟩ := matchingSkeleton g3 g4 p 4 (by decide)
  let H := ((totalSpace 3).symm.trans e).trans (totalSpace 4)
  have hname (x : stablePlane) : name 4 (H x) = name 3 x := he ((totalSpace 3).symm x)
  refine ⟨H, hname, ?_, fun x hx => hp ((totalSpace 3).symm x) hx⟩
  intro L
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change L ⊆ name 4 (H x)
    rw [hname]
    exact hx
  · intro hy
    refine ⟨H.symm y, ?_, H.apply_symm_apply y⟩
    change L ⊆ name 3 (H.symm y)
    rw [← hname, H.apply_symm_apply]
    exact hy

theorem realize_bodies (g3 : FrameGeometry 3) (g4 : FrameGeometry 4) :
    ∃ H : stablePlane ≃ₜ stablePlane, ∀ s : R148LiteralMacroVertexOracle.Address, H '' body 3 s = body 4 s := by
  obtain ⟨H, _, hc, _⟩ := realize g3 g4 emptyPrescription
  refine ⟨H, fun s => ?_⟩
  have hsingle (k : ℕ) : common k {s} = body k s := by
    ext x
    exact Set.singleton_subset_iff
  simpa only [hsingle] using hc {s}

end RauzyN4.R148LiteralFrameRealization

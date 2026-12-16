import RauzyN4.BingActualCapErasure
import RauzyN4.BingErasurePhysicalBudget

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap
namespace RauzyN4.BingBudgetedCapErasure
open BingOriginalSphereRetraction BingOriginalGlobalSeam BingOriginalTargetSeam
open BingInnermostExtraSeam BingActualCapErasure BingTargetBandTransport BingErasurePhysicalBudget
open R148ActualEuclideanBoundarySphere
set_option autoImplicit false
set_option Elab.async false

variable {a : E} {ε κ : ℝ} {w : GlobalSeam a ε κ}

theorem exists_work_in_open_height_strip (I : Innermost w) {τ : ℝ}
    (hD : ∀ x : w.s.P.space, x.val ∈ I.disk → |height w.A (w.D.q x)-w.T.t| < τ) :
    ∃ V : Work w I, ∀ x : w.s.P.space, x.val ∈ V.support → |height w.A (w.D.q x)-w.T.t| < τ := by
  let f := (height w.A).comp w.D.q
  have ho : IsOpen {x : w.s.P.space | |f x - w.T.t| < τ} :=
    isOpen_lt ((f.continuous.sub continuous_const).abs) continuous_const
  obtain ⟨Ω,hΩ,hpre⟩ := isOpen_induced_iff.mp ho
  have hDΩ : I.disk ⊆ Ω := fun x hx => hpre.symm.subset (hD ⟨x,I.disk_on hx⟩ hx)
  obtain ⟨V,hs⟩ := I.exists_work Ω hΩ hDΩ
  exact ⟨V,fun x hx => hpre.subset (show x.val ∈ Ω from hs hx)⟩

/-- The alternative witness is an actual interior point of the selected disk
attaining the maximum height deviation on that entire disk. -/
def HasDeepMaximum (I : Innermost w) (τ : ℝ) : Prop :=
  ∃ x : w.s.P.space, x.val ∈ I.disk \ I.K ∧ τ ≤ |height w.A (w.D.q x)-w.T.t| ∧
    ∀ y : w.s.P.space, y.val ∈ I.disk → |height w.A (w.D.q y)-w.T.t| ≤ |height w.A (w.D.q x)-w.T.t|

theorem strip_work_or_deep_maximum (I : Innermost w) {τ : ℝ} (hτ : 0 < τ) :
    (∃ V : Work w I, ∀ x : w.s.P.space, x.val ∈ V.support → |height w.A (w.D.q x)-w.T.t| < τ) ∨
    HasDeepMaximum I τ := by
  obtain ⟨x,hx,hmax⟩ := disk_height_max w (show IsPLBall 2 I.disk from ⟨I.chart,I.disk_chart⟩) I.disk_on
  by_cases shallow : |height w.A (w.D.q x)-w.T.t| < τ
  · exact Or.inl (exists_work_in_open_height_strip I fun y hy => (hmax y hy).trans_lt shallow)
  · refine Or.inr ⟨x,⟨hx,?_⟩,le_of_not_gt shallow,hmax⟩
    intro hk
    have he := (height_q w.D x).trans (I.clean.symm.subset hk).2
    rw [he,sub_self,abs_zero] at shallow
    exact shallow hτ


private theorem clip_coordinates (w : GlobalSeam a ε κ) {τ : ℝ} (hτ : 0 < τ)
    (hl : w.T.l ≤ w.T.t-τ) (hu : w.T.t+τ ≤ w.T.u)
    {B : Set E} (hc : IsCompact ((Subtype.val : w.s.P.space → E) ⁻¹' B))
    (hs : (∀ x : w.s.P.space, x.val ∈ B → height w.A (w.D.q x) < w.T.t) ∨
          (∀ x : w.s.P.space, x.val ∈ B → w.T.t < height w.A (w.D.q x))) :
    ∃ G : C(Icc w.T.l w.T.u, Icc w.T.l w.T.u),
      (∀ b : Icc w.T.l w.T.u, |b.val-w.T.t| < τ → |(G b).val-b.val| < 2*τ) ∧
      (∀ x : w.s.P.space, x.val ∈ B → ∀ b : Icc w.T.l w.T.u, b.val = height w.A (w.D.q x) → G b = b) ∧
      ((∀ b : Icc w.T.l w.T.u, (G b).val < w.T.t) ∨ (∀ b : Icc w.T.l w.T.u, w.T.t < (G b).val)) := by
  let f := (height w.A).comp w.D.q
  rcases hs with hs | hs
  · obtain ⟨c₀,_,hc₀,hB⟩ := choose_below_cut hc f (by linarith [w.T.lower,w.T.l_lt] : 0 < w.T.t) hs
    let c := max c₀ (w.T.t-τ/2)
    have hc : c < w.T.t := max_lt hc₀ (by linarith)
    have htc : w.T.t-τ < c := lt_of_lt_of_le (by linarith) (le_max_right c₀ (w.T.t-τ/2))
    let G : C(Icc w.T.l w.T.u,Icc w.T.l w.T.u) :=
      ⟨fun b => ⟨min b.val c,le_min b.property.1 (by linarith), (min_le_left _ _).trans b.property.2⟩,
        (continuous_subtype_val.min continuous_const).subtype_mk _⟩
    refine ⟨G,?_,?_,Or.inl fun b => (min_le_right b.val c).trans_lt hc⟩
    · intro b hb
      change |min b.val c - b.val| < 2*τ
      rcases le_total b.val c with h|h
      · rw [min_eq_left h,sub_self,abs_zero]; linarith
      · rw [min_eq_right h,abs_lt]
        obtain ⟨a₁,a₂⟩ := abs_lt.mp hb
        constructor <;> linarith
    · intro x hx b he
      apply Subtype.ext
      exact min_eq_left ((he.trans_le (hB x hx)).trans (le_max_left _ _))
  · obtain ⟨c₀,hc₀,_,hB⟩ := choose_above_cut hc f (by linarith [w.T.t_lt,w.T.upper] : w.T.t < 1) hs
    let c := min c₀ (w.T.t+τ/2)
    have hc : w.T.t < c := lt_min hc₀ (by linarith)
    have htc : c < w.T.t+τ := lt_of_le_of_lt (min_le_right c₀ (w.T.t+τ/2)) (by linarith)
    let G : C(Icc w.T.l w.T.u,Icc w.T.l w.T.u) :=
      ⟨fun b => ⟨max b.val c,b.property.1.trans (le_max_left _ _),max_le b.property.2 (by linarith)⟩,
        (continuous_subtype_val.max continuous_const).subtype_mk _⟩
    refine ⟨G,?_,?_,Or.inr fun b => hc.trans_le (le_max_right b.val c)⟩
    · intro b hb
      change |max b.val c - b.val| < 2*τ
      rcases le_total c b.val with h|h
      · rw [max_eq_left h,sub_self,abs_zero]; linarith
      · rw [max_eq_right h,abs_lt]
        obtain ⟨a₁,a₂⟩ := abs_lt.mp hb
        constructor <;> linarith
    · intro x hx b he
      apply Subtype.ext
      exact max_eq_left ((min_le_left _ _).trans ((hB x hx).trans_eq he.symm))

/-- A single continuous height change in the target cylinder, with the angular
coordinate of every old label retained on the entire closed working disk. -/
def VerticalOnWork {I : Innermost w} {V : Work w I} (Z : Erasure V) : Prop :=
  ∃ G : C(Icc w.T.l w.T.u,Icc w.T.l w.T.u), ∀ x : w.s.P.space, x.val ∈ V.support →
    ∃ (z : level w.A w.T.t) (b : Icc w.T.l w.T.u),
      w.D.q x = (targetChart w.T (z,b)).val ∧ Z.q x = (targetChart w.T (z,G b)).val

/-- On the supplied work disk a shallow original map can be clamped vertically
in the given closed target cylinder while the physical source and angular coordinate stay fixed. -/
theorem exists_on_work_with_coordinates (w : GlobalSeam a ε κ) {β : ℝ} (hβ : 0 < β) :
    ∃ τ > (0:ℝ), ∀ {I : Innermost w} (V : Work w I),
      (∀ x : w.s.P.space, x.val ∈ V.support → |height w.A (w.D.q x)-w.T.t| < τ) →
      ∃ Z : Erasure V, VerticalOnWork Z ∧ ∀ x : w.s.P.space, dist (e (w.D.q x)) (e (Z.q x)) < β := by
  classical
  obtain ⟨d,hd,hmod⟩ := vertical_physical_modulus w.T hβ
  let τ := min (d/4) (min (w.T.t-w.T.l) (w.T.u-w.T.t))
  have hτ : 0 < τ := lt_min (by positivity) (lt_min (sub_pos.mpr w.T.l_lt) (sub_pos.mpr w.T.t_lt))
  have hτd : τ ≤ d/4 := min_le_left _ _
  have hl : w.T.l ≤ w.T.t - τ := by linarith [(min_le_right (d/4) _).trans (min_le_left (w.T.t-w.T.l) (w.T.u-w.T.t))]
  have hu : w.T.t + τ ≤ w.T.u := by linarith [(min_le_right (d/4) _).trans (min_le_right (w.T.t-w.T.l) (w.T.u-w.T.t))]
  refine ⟨τ,hτ,?_⟩
  intro I V shallow
  let v : w.s.P.space → E := Subtype.val
  let S := v ⁻¹' V.support
  let R := v ⁻¹' (V.param '' stdSimplexBoundary 2)
  obtain ⟨B,b,hBp,hBS,hBN,hBpl,hBcenter,hBD,_,hs⟩ := V.outer_bicollar
  let : CompactSpace w.s.P.space := isCompact_iff_compactSpace.mp w.s.pl_sphere.isPolyhedron.isCompact
  have hc : IsCompact (v ⁻¹' B) := (hBp.isClosed.preimage continuous_subtype_val).isCompact
  obtain ⟨G,hchange,hfix,hsign⟩ := clip_coordinates w hτ hl hu hc hs
  have oldB (x : S) : w.D.q x.val ∈ band w.A w.T.l w.T.u := by
    obtain ⟨a₁,a₂⟩ := abs_lt.mp (shallow x.val x.property)
    change height w.A (w.D.q x.val) ∈ Icc w.T.l w.T.u
    exact ⟨by linarith,by linarith⟩
  let old : C(S,band w.A w.T.l w.T.u) :=
    ⟨fun x => ⟨w.D.q x.val,oldB x⟩,(w.D.q.continuous.comp continuous_subtype_val).subtype_mk oldB⟩
  let coord : C(S,level w.A w.T.t × Icc w.T.l w.T.u) :=
    ((targetChart w.T).symm : C(_, _)).comp old
  have orig (x : S) : (targetChart w.T (coord x)).val = w.D.q x.val :=
    congrArg Subtype.val ((targetChart w.T).apply_symm_apply (old x))
  have bh (x : S) : (coord x).2.val = height w.A (w.D.q x.val) :=
    (targetChart_height w.T (coord x).1 (coord x).2).symm.trans (congrArg (height w.A) (orig x))
  let patch : C(S,S2) := ⟨fun x => (targetChart w.T ((coord x).1,G (coord x).2)).val,
    continuous_subtype_val.comp ((targetChart w.T).continuous.comp
      (coord.continuous.fst.prodMk (G.continuous.comp coord.continuous.snd)))⟩
  have pheight (x : S) : height w.A (patch x) = (G (coord x).2).val :=
    targetChart_height w.T (coord x).1 (G (coord x).2)
  have pfix (x : S) (hx : x.val.val ∈ B) : patch x = w.D.q x.val := by
    change (targetChart w.T ((coord x).1,G (coord x).2)).val = _
    rw [hfix x.val hx (coord x).2 (bh x)]
    exact orig x
  have hRB : ∀ x ∈ V.param '' stdSimplexBoundary 2, x ∈ B := by
    intro z hz
    have h := hBpl.bijOn.mapsTo (show (z,(0:ℝ)) ∈ (V.param '' stdSimplexBoundary 2) ×ˢ Icc (-1:ℝ) 1 from ⟨hz,by norm_num⟩)
    rwa [hBcenter z hz] at h
  have hSc : IsClosed S := ((show IsPLBall 2 V.support from ⟨V.param,V.param_disk⟩).isPolyhedron.isClosed).preimage continuous_subtype_val
  have hO : IsOpen (S \ R) := V.relativeOpen
  obtain ⟨q',hIn,hOut⟩ := paste_on_closed_disk_patch w.D.q hSc hO patch (fun x hx => pfix x (hRB _ hx))
  have hfixed : EqOn q' w.D.q (v ⁻¹' B) := by
    intro x hx
    by_cases h : x ∈ S
    · exact (hIn ⟨x,h⟩).trans (pfix ⟨x,h⟩ hx)
    · exact hOut (fun hs => h hs.1)
  have newSign : (∀ x : w.s.P.space, x.val ∈ V.support → height w.A (q' x) < w.T.t) ∨
      (∀ x : w.s.P.space, x.val ∈ V.support → w.T.t < height w.A (q' x)) := by
    rcases hsign with sg|sg
    · exact Or.inl fun x hx => (congrArg (height w.A) (hIn ⟨x,hx⟩)).trans_lt
        ((pheight ⟨x,hx⟩).trans_lt (sg (coord ⟨x,hx⟩).2))
    · exact Or.inr fun x hx => ((sg (coord ⟨x,hx⟩).2).trans_eq (pheight ⟨x,hx⟩).symm).trans_eq
        (congrArg (height w.A) (hIn ⟨x,hx⟩)).symm
  obtain ⟨Z,hq⟩ := assemble_erasure V hBp hBS hBN hBpl hBcenter hBD q' hfixed hOut newSign
  refine ⟨Z,⟨G,?_⟩,?_⟩
  · intro x hx
    let u : S := ⟨x,hx⟩
    exact ⟨(coord u).1,(coord u).2,(orig u).symm,(congrArg (fun m : C(w.s.P.space,S2) => m x) hq).trans (hIn u)⟩
  intro x
  rw [hq]
  by_cases hx : x ∈ S
  · let u : S := ⟨x,hx⟩
    have hs : |(coord u).2.val-w.T.t| < τ := (bh u).symm ▸ shallow x hx
    have hm := (hchange (coord u).2 hs).trans_le (show 2*τ ≤ d by linarith)
    rw [abs_sub_comm] at hm
    rw [show q' x = patch u from hIn u,← orig u]
    exact hmod (coord u).1 (coord u).2 (G (coord u).2) hm
  · rw [hOut (fun h => hx h.1),dist_self]
    exact hβ

theorem exists_on_work (w : GlobalSeam a ε κ) {β : ℝ} (hβ : 0 < β) :
    ∃ τ > (0:ℝ), ∀ {I : Innermost w} (V : Work w I),
      (∀ x : w.s.P.space, x.val ∈ V.support → |height w.A (w.D.q x)-w.T.t| < τ) →
      ∃ Z : Erasure V, ∀ x : w.s.P.space, dist (e (w.D.q x)) (e (Z.q x)) < β := by
  obtain ⟨τ,hτ,h⟩ := exists_on_work_with_coordinates w hβ
  refine ⟨τ,hτ,?_⟩
  intro I V shallow
  obtain ⟨Z,_,hZ⟩ := h V shallow
  exact ⟨Z,hZ⟩

/-- Every proposed physical change budget yields an actual full erasure within
budget, or an interior maximizer on the original innermost disk at positive depth. -/
theorem erasure_or_deep_maximum (w : GlobalSeam a ε κ) {β : ℝ} (hβ : 0 < β) :
    ∃ τ > (0:ℝ), ∀ I : Innermost w,
      (∃ V : Work w I, ∃ Z : Erasure V, ∀ x : w.s.P.space, dist (e (w.D.q x)) (e (Z.q x)) < β) ∨
      HasDeepMaximum I τ := by
  obtain ⟨τ,hτ,hwork⟩ := exists_on_work w hβ
  refine ⟨τ,hτ,?_⟩
  intro I
  rcases strip_work_or_deep_maximum I hτ with ⟨V,hV⟩ | hd
  · obtain ⟨Z,hZ⟩ := hwork V hV
    exact Or.inl ⟨V,Z,hZ⟩
  · exact Or.inr hd

end RauzyN4.BingBudgetedCapErasure

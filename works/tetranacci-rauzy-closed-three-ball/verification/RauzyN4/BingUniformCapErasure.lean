import RauzyN4.BingBudgetedCapErasure

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap
namespace RauzyN4.BingUniformCapErasure
open BingOriginalSphereRetraction BingOriginalGlobalSeam BingOriginalTargetSeam
open BingInnermostExtraSeam BingActualCapErasure BingBudgetedCapErasure
open BingR148PullbackFaces BingOriginalFineSideFaces R148ActualEuclideanBoundarySphere
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2800000

abbrev FixedInterval := ↥(Icc (1/4:ℝ) (3/4))
abbrev Triangle := ↥(stdSimplexBoundary 2)

/-- Lift a normalized angular coordinate at the specified original tetrahedral height. -/
def fixedLabel (z : FixedInterval × Triangle) : S2 :=
  BingSphereSidePush.standardSphereComplexHomeomorph
    ⟨lift z.1.val z.2.val, (simplexBoundary_stdVertices_space 2).symm.subset
      (lift_mem_stdBoundary ((by norm_num : (0:ℝ) ≤ 1/4).trans z.1.property.1)
        (z.1.property.2.trans (by norm_num)) z.2.property)⟩

def fixedChart (A : AdjacentFaces) :=
  bandHomeomorph A (show 0 < (1/4:ℝ) by norm_num) (show (3/4:ℝ) < 1 by norm_num)

theorem fixedChart_label (A : AdjacentFaces) (z : FixedInterval × Triangle) :
    (fixedChart A z).val = fixedLabel z := rfl

theorem fixedChart_height (A : AdjacentFaces) (z : FixedInterval × Triangle) :
    height A (fixedChart A z).val = z.1.val :=
  (height_parameter A _).trans (lift_zero _ _)

theorem continuous_fixedLabel : Continuous fixedLabel := by
  apply BingSphereSidePush.standardSphereComplexHomeomorph.continuous.comp
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  let X := FixedInterval × Triangle
  have hb : Continuous (fun z : X => z.1.val) := continuous_subtype_val.comp continuous_fst
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [lift_zero] using hb
  · change Continuous (fun z : X => lift z.1.val z.2.val j.succ)
    simp only [lift_succ]
    exact (continuous_const.sub hb).mul
      ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))

theorem uniform_vertical_modulus {β : ℝ} (hβ : 0 < β) :
    ∃ d > 0, ∀ (z : Triangle) (b c : FixedInterval), |b.val-c.val| < d →
      dist (e (fixedLabel (b,z))) (e (fixedLabel (c,z))) < β := by
  let : CompactSpace BingOriginalTargetSeam.Circle := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let : CompactSpace Triangle := triangleBoundaryCircle.symm.compactSpace
  let : CompactSpace FixedInterval := isCompact_iff_compactSpace.mp isCompact_Icc
  let F (z : FixedInterval × Triangle) : E := e (fixedLabel z)
  have hF : UniformContinuous F := CompactSpace.uniformContinuous_of_continuous
    (e.continuous.comp continuous_fixedLabel)
  obtain ⟨d,hd,h⟩ := Metric.uniformContinuous_iff.mp hF β hβ
  refine ⟨d,hd,fun z b c hb => h ?_⟩
  rw [dist_prod_same_right]
  change dist b.val c.val < d
  rwa [Real.dist_eq]

variable {a : E} {ε κ : ℝ} {w : GlobalSeam a ε κ}

/-- A full closed outer bicollar inside any supplied open neighborhood of the work rim. -/
theorem outer_bicollar_in {I : Innermost w} (V : Work w I) (Ω : Set E) (hΩ : IsOpen Ω)
    (hRΩ : V.param '' stdSimplexBoundary 2 ⊆ Ω) :
    let C := V.param '' stdSimplexBoundary 2
    ∃ (B : Set E) (b : E × ℝ → E), IsPolyhedron B ∧ B ⊆ w.s.P.space ∧ B ⊆ Ω ∧
      B ∈ 𝓝ˢ[w.s.P.space] C ∧ IsPLHomeomorphOn b (C ×ˢ Icc (-1:ℝ) 1) B ∧
      (∀ z ∈ C, b (z,0) = z) ∧ Disjoint B I.disk ∧ Disjoint B (⋃₀ w.family) ∧
      ((∀ z : w.s.P.space, z.val ∈ B → height w.A (w.D.q z) < w.T.t) ∨
       (∀ z : w.s.P.space, z.val ∈ B → w.T.t < height w.A (w.D.q z))) := by
  dsimp only
  obtain ⟨B₀,_,_,_,hN,_,_,hD,hF,hsgn⟩ := V.outer_bicollar
  obtain ⟨U,hU,hRU,hUB⟩ := mem_nhdsSetWithin.mp hN
  have hRS : V.param '' stdSimplexBoundary 2 ⊆ w.s.P.space := by
    apply Subset.trans _ V.on_sphere
    rw [← V.param_disk.image_eq]
    exact image_mono fun _ h => h.1
  obtain ⟨B,b,hp,hBS,hBO,hn,hPL,hfix⟩ := w.s.pl_sphere.exists_bicollar_of_isPLSphere_one
    V.param_disk.isPLSphere_image_stdSimplexBoundary hRS
    (mem_nhdsSetWithin.mpr ⟨Ω ∩ U,hΩ.inter hU,subset_inter hRΩ hRU,inter_subset_left⟩)
  have hsub : B ⊆ B₀ := fun z hz => hUB ⟨(hBO hz).2,hBS hz⟩
  refine ⟨B,b,hp,hBS,hBO.trans inter_subset_left,hn,hPL,hfix,hD.mono_left hsub,
    hF.mono_left hsub,hsgn.imp (fun h z hz => h z (hsub hz)) (fun h z hz => h z (hsub hz))⟩

private theorem clip_coordinates (w : GlobalSeam a ε κ) {τ : ℝ} (hτ : 0 < τ)
    (hl : (1/4:ℝ) ≤ w.T.t-τ) (hu : w.T.t+τ ≤ (3/4:ℝ))
    {B : Set E} (hc : IsCompact ((Subtype.val : w.s.P.space → E) ⁻¹' B))
    (hs : (∀ x : w.s.P.space, x.val ∈ B → height w.A (w.D.q x) < w.T.t) ∨
          (∀ x : w.s.P.space, x.val ∈ B → w.T.t < height w.A (w.D.q x))) :
    ∃ G : C(FixedInterval, FixedInterval),
      (∀ b : FixedInterval, |b.val-w.T.t| < τ → |(G b).val-b.val| < 2*τ) ∧
      (∀ x : w.s.P.space, x.val ∈ B → ∀ b : FixedInterval, b.val = height w.A (w.D.q x) → G b = b) ∧
      ((∀ b : FixedInterval, (G b).val < w.T.t) ∨ (∀ b : FixedInterval, w.T.t < (G b).val)) := by
  let f := (height w.A).comp w.D.q
  rcases hs with hs | hs
  · obtain ⟨c₀,_,hc₀,hB⟩ := choose_below_cut hc f (by linarith [w.T.lower,w.T.l_lt] : 0 < w.T.t) hs
    let c := max c₀ (w.T.t-τ/2)
    have hc : c < w.T.t := max_lt hc₀ (by linarith)
    have htc : w.T.t-τ < c := lt_of_lt_of_le (by linarith) (le_max_right c₀ (w.T.t-τ/2))
    let G : C(FixedInterval,FixedInterval) :=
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
    let G : C(FixedInterval,FixedInterval) :=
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

/-- A common scalar clipping function in the original height cylinder retains
the angular coordinate of every old label on the entire work disk. -/
def FixedVertical {I : Innermost w} {V : Work w I} (Z : Erasure V) : Prop :=
  ∃ G : C(FixedInterval,FixedInterval), ∀ x : w.s.P.space, x.val ∈ V.support →
    ∃ (z : Triangle) (b : FixedInterval),
      w.D.q x = fixedLabel (b,z) ∧ Z.q x = fixedLabel (G b,z)

/-- The height threshold is chosen before the stage, its target subdivision,
the protected disk, and the open set requested for the outer bicollar. -/
theorem uniform_erasure_on_work_in {β : ℝ} (hβ : 0 < β) :
    ∃ τ > (0:ℝ), ∀ {a : E} {ε κ : ℝ} (w : GlobalSeam a ε κ) {I : Innermost w}
      (V : Work w I) (Ω : Set E) (_ : IsOpen Ω) (_ : V.param '' stdSimplexBoundary 2 ⊆ Ω),
      (∀ x : w.s.P.space, x.val ∈ V.support → |height w.A (w.D.q x)-w.T.t| < τ) →
      ∃ Z : Erasure V, Z.outerAnnulus ⊆ Ω ∧ FixedVertical Z ∧
        ∀ x : w.s.P.space, dist (e (w.D.q x)) (e (Z.q x)) < β := by
  classical
  obtain ⟨d,hd,hmod⟩ := uniform_vertical_modulus hβ
  let τ := min (d/4) (1/12)
  have hτ : 0 < τ := lt_min (by positivity) (by norm_num)
  have hτd : τ ≤ d/4 := min_le_left _ _
  have hτs : τ ≤ 1/12 := min_le_right _ _
  refine ⟨τ,hτ,?_⟩
  intro a ε κ w I V Ω hΩ hRΩ shallow
  have hl : (1/4:ℝ) ≤ w.T.t - τ := by linarith [w.T.lower,w.T.l_lt]
  have hu : w.T.t + τ ≤ (3/4:ℝ) := by linarith [w.T.t_lt,w.T.upper]
  let v : w.s.P.space → E := Subtype.val
  let S := v ⁻¹' V.support
  let R := v ⁻¹' (V.param '' stdSimplexBoundary 2)
  obtain ⟨B,b,hBp,hBS,hBO,hBN,hBpl,hBcenter,hBD,_,hs⟩ := outer_bicollar_in V Ω hΩ hRΩ
  let : CompactSpace w.s.P.space := isCompact_iff_compactSpace.mp w.s.pl_sphere.isPolyhedron.isCompact
  have hc : IsCompact (v ⁻¹' B) := (hBp.isClosed.preimage continuous_subtype_val).isCompact
  obtain ⟨G,hchange,hfix,hsign⟩ := clip_coordinates w hτ hl hu hc hs
  have oldB (x : S) : w.D.q x.val ∈ band w.A (1/4) (3/4) := by
    obtain ⟨a₁,a₂⟩ := abs_lt.mp (shallow x.val x.property)
    change height w.A (w.D.q x.val) ∈ Icc (1/4:ℝ) (3/4)
    exact ⟨by linarith,by linarith⟩
  let old : C(S,band w.A (1/4) (3/4)) :=
    ⟨fun x => ⟨w.D.q x.val,oldB x⟩,(w.D.q.continuous.comp continuous_subtype_val).subtype_mk oldB⟩
  let coord : C(S,FixedInterval × Triangle) :=
    ((fixedChart w.A).symm : C(_, _)).comp old
  have orig (x : S) : (fixedChart w.A (coord x)).val = w.D.q x.val :=
    congrArg Subtype.val ((fixedChart w.A).apply_symm_apply (old x))
  have bh (x : S) : (coord x).1.val = height w.A (w.D.q x.val) :=
    (fixedChart_height w.A (coord x)).symm.trans (congrArg (height w.A) (orig x))
  let patch : C(S,S2) := ⟨fun x => (fixedChart w.A (G (coord x).1,(coord x).2)).val,
    continuous_subtype_val.comp ((fixedChart w.A).continuous.comp
      ((G.continuous.comp coord.continuous.fst).prodMk coord.continuous.snd))⟩
  have pheight (x : S) : height w.A (patch x) = (G (coord x).1).val :=
    fixedChart_height w.A (G (coord x).1,(coord x).2)
  have pfix (x : S) (hx : x.val.val ∈ B) : patch x = w.D.q x.val := by
    change (fixedChart w.A (G (coord x).1,(coord x).2)).val = _
    rw [hfix x.val hx (coord x).1 (bh x)]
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
        ((pheight ⟨x,hx⟩).trans_lt (sg (coord ⟨x,hx⟩).1))
    · exact Or.inr fun x hx => ((sg (coord ⟨x,hx⟩).1).trans_eq (pheight ⟨x,hx⟩).symm).trans_eq
        (congrArg (height w.A) (hIn ⟨x,hx⟩)).symm
  obtain ⟨Z,hq⟩ := assemble_erasure V hBp hBS hBN hBpl hBcenter hBD q' hfixed hOut newSign
  let Z' : Erasure V := { Z with
    outerAnnulus := B, outerChart := b, outerPoly := hBp, outerOn := hBS,
    outerNhd := hBN, outerPL := hBpl, outerCenter := hBcenter, outerAvoids := hBD,
    fixed_outer_annulus := by rw [hq]; exact hfixed }
  refine ⟨Z',hBO,⟨G,?_⟩,?_⟩
  · intro x hx
    let u : S := ⟨x,hx⟩
    exact ⟨(coord u).2,(coord u).1,(orig u).symm,(congrArg (fun m : C(w.s.P.space,S2) => m x) hq).trans (hIn u)⟩
  intro x
  change dist (e (w.D.q x)) (e (Z.q x)) < β
  rw [hq]
  by_cases hx : x ∈ S
  · let u : S := ⟨x,hx⟩
    have hs : |(coord u).1.val-w.T.t| < τ := (bh u).symm ▸ shallow x hx
    have hm := (hchange (coord u).1 hs).trans_le (show 2*τ ≤ d by linarith)
    rw [abs_sub_comm] at hm
    rw [show q' x = patch u from hIn u,← orig u]
    exact hmod (coord u).2 (coord u).1 (G (coord u).1) hm
  · rw [hOut (fun h => hx h.1),dist_self]
    exact hβ

/-- For the same innermost disk, failure at the uniform scale supplies an actual
interior maximizer of the absolute old height deviation. -/
theorem uniform_erasure_or_deep_maximum {β : ℝ} (hβ : 0 < β) :
    ∃ τ > (0:ℝ), ∀ {a : E} {ε κ : ℝ} (w : GlobalSeam a ε κ) (I : Innermost w),
      (∃ (V : Work w I) (Z : Erasure V), FixedVertical Z ∧
        ∀ x : w.s.P.space, dist (e (w.D.q x)) (e (Z.q x)) < β) ∨
      HasDeepMaximum I τ := by
  obtain ⟨τ,hτ,H⟩ := uniform_erasure_on_work_in hβ
  refine ⟨τ,hτ,?_⟩
  intro a ε κ w I
  rcases strip_work_or_deep_maximum I hτ with ⟨V,hV⟩ | h
  · obtain ⟨Z,_,hv,hZ⟩ := H w V univ isOpen_univ (subset_univ _) hV
    exact Or.inl ⟨V,Z,hv,hZ⟩
  · exact Or.inr h

end RauzyN4.BingUniformCapErasure

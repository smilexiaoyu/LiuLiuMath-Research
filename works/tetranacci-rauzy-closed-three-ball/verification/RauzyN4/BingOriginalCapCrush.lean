import RauzyN4.BingCapCrush
import RauzyN4.BingActualPoleDetour
import RauzyN4.BingInnermostExtraSeam

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.LocalDegree DifferentialGeometry.Homology
open scoped ContinuousMap
namespace RauzyN4.BingOriginalCapCrush
open BingOriginalSphereRetraction BingOriginalGlobalSeam BingWholeSeamSides
open BingOriginalTargetSeam BingTargetSeamPunctures BingActualPoleDetour BingInnermostExtraSeam
open R148ActualEuclideanBoundarySphere
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

variable {a : E} {ε κ : ℝ}

private theorem south_lt (w : GlobalSeam a ε κ) : height w.A (south w.A) < w.T.t := by
  rw [south_height]
  linarith [w.T.lower,w.T.l_lt]

private theorem lt_north (w : GlobalSeam a ε κ) : w.T.t < height w.A (north w.A) := by
  rw [north_height]
  linarith [w.T.t_lt,w.T.upper]

private theorem fixed (w : GlobalSeam a ε κ) :
    ∀ q : ↥{q : S2 | q ≠ south w.A ∧ q ≠ north w.A}, height w.A q.val = w.T.t →
      (retract_away_poles w.T q).val = q.val := by
  intro q hq
  exact retract_away_poles_fixed w.T q.val hq

private theorem seam_level (w : GlobalSeam a ε κ) (x : w.s.P.space) (hx : x.val ∈ w.J) :
    height w.A (w.D.q x) = w.T.t := by
  have hm : w.D.q x ∈ level w.A w.T.t := w.essential.range_eq.subset ⟨⟨x.val,hx⟩,rfl⟩
  exact hm

private theorem family_level (w : GlobalSeam a ε κ) (x : w.s.P.space) {H : Set E}
    (hH : H ∈ w.family) (hx : x.val ∈ H) : height w.A (w.D.q x) = w.T.t :=
  (height_q w.D x).trans (w.complete.symm.subset (mem_sUnion_of_mem hx hH)).2

/-- The new label differs from the old one only by the fixed retraction of the twice
punctured target onto the central level. -/
def Retracted (w : GlobalSeam a ε κ) (g : C(w.s.P.space,S2)) (x : w.s.P.space) : Prop :=
  ∃ hx : w.D.q x ∈ punctured w.A, g x = (retract_away_poles w.T ⟨w.D.q x,hx⟩).val

/-- One replacement of the actual label on the whole original PL sphere which sends the two
complete complementary disks of the chosen seam into the two closed target caps. -/
structure TwoCapCrush (w : GlobalSeam a ε κ) {η : ℝ}
    (W : SignedCollar w.D heightCoordinate w.T.t w.J η) where
  q : C(w.s.P.space,S2)
  high : Set E
  low : Set E
  sides : (high = W.disks.upper ∧ low = W.disks.lower) ∨
    (high = W.disks.lower ∧ low = W.disks.upper)
  high_cap : ∀ x : w.s.P.space, x.val ∈ high → w.T.t ≤ height w.A (q x)
  low_cap : ∀ x : w.s.P.space, x.val ∈ low → height w.A (q x) ≤ w.T.t
  high_kept : ∀ x : w.s.P.space, x.val ∈ high → w.T.t ≤ height w.A (w.D.q x) → q x = w.D.q x
  low_kept : ∀ x : w.s.P.space, x.val ∈ low → height w.A (w.D.q x) ≤ w.T.t → q x = w.D.q x
  moved : ∀ x : w.s.P.space, q x ≠ w.D.q x → Retracted w q x
  homotopy : w.D.q.Homotopy q
  stationary : ∀ x : w.s.P.space, q x = w.D.q x → ∀ t : unitInterval, homotopy (t,x) = w.D.q x

section TwoCaps
variable {η : ℝ} {w : GlobalSeam a ε κ} {W : SignedCollar w.D heightCoordinate w.T.t w.J η}

private theorem build (high low : Set E) (ch : IsClosed high) (cl : IsClosed low)
    (cover : high ∪ low = w.s.P.space) (meet : high ∩ low = w.J)
    (sides : (high = W.disks.upper ∧ low = W.disks.lower) ∨
      (high = W.disks.lower ∧ low = W.disks.upper))
    (souths : ∀ x : w.s.P.space, w.D.q x = south w.A → x.val ∈ low)
    (norths : ∀ x : w.s.P.space, w.D.q x = north w.A → x.val ∈ high) :
    Nonempty (TwoCapCrush w W) := by
  let A : Set w.s.P.space := Subtype.val ⁻¹' high
  let B : Set w.s.P.space := Subtype.val ⁻¹' low
  have hA : IsClosed A := ch.preimage continuous_subtype_val
  have hB : IsClosed B := cl.preimage continuous_subtype_val
  have hcover : A ∪ B = univ := by
    apply eq_univ_of_forall
    intro x
    exact cover.symm.subset x.property
  have fA (x : w.s.P.space) (hx : x ∈ A) : w.D.q x ≠ south w.A := by
    intro e
    have hl := seam_level w x (meet.subset ⟨hx,souths x e⟩)
    rw [e] at hl
    exact (south_lt w).ne hl
  have fB (x : w.s.P.space) (hx : x ∈ B) : w.D.q x ≠ north w.A := by
    intro e
    have hl := seam_level w x (meet.subset ⟨norths x e,hx⟩)
    rw [e] at hl
    exact (lt_north w).ne' hl
  have seam (x : w.s.P.space) (hx : x ∈ A ∩ B) : height w.A (w.D.q x) = w.T.t :=
    seam_level w x (meet.subset hx)
  obtain ⟨g,gA,gB,H,hH⟩ := BingCapCrush.exists_two_cap_crush (h := height w.A) (r := w.T.t)
    (N := north w.A) (S := south w.A) (R := retract_away_poles w.T)
    w.D.q A B hA hB hcover (south_lt w) (lt_north w) (fixed w) fA fB seam
  refine ⟨⟨g,high,low,sides,?_,?_,?_,?_,?_,H,hH⟩⟩
  · intro x hx
    rw [gA x hx]
    exact BingCapCrush.up_height (lt_north w) _ (fA x hx)
  · intro x hx
    rw [gB x hx]
    exact BingCapCrush.down_height (south_lt w) _ (fB x hx)
  · intro x hx hle
    rw [gA x hx]
    exact BingCapCrush.up_of_le _ hle
  · intro x hx hle
    rw [gB x hx]
    exact BingCapCrush.down_of_le _ hle
  · intro x hne
    rcases cover.symm.subset x.property with hx | hx
    · have hm : BingCapCrush.up (height w.A) w.T.t (north w.A) (south w.A)
          (retract_away_poles w.T) (w.D.q x) ≠ w.D.q x := by rwa [← gA x hx]
      obtain ⟨_,hy,he⟩ := BingCapCrush.up_moved _ hm
      exact ⟨hy,(gA x hx).trans he⟩
    · have hm : BingCapCrush.down (height w.A) w.T.t (north w.A) (south w.A)
          (retract_away_poles w.T) (w.D.q x) ≠ w.D.q x := by rwa [← gB x hx]
      obtain ⟨_,hy,he⟩ := BingCapCrush.down_moved _ hm
      exact ⟨hy,(gB x hx).trans he⟩

/-- If the complete polar fibres lie on opposite sides of the selected seam, the whole
label can be replaced, on this same original sphere, by one whose two complementary disks
go to the two closed caps. Every extra level circle and every crossing of the level away
from the seam is removed at once; the seam, and each point already on the correct side,
keep their old labels. -/
theorem exists_two_cap_crush (hs : FullPoleSides w W) : Nonempty (TwoCapCrush w W) := by
  have lo : IsPLBall 2 W.disks.lower := ⟨_,W.disks.lower_disk⟩
  have hi : IsPLBall 2 W.disks.upper := ⟨_,W.disks.upper_disk⟩
  rcases hs with ⟨nl,su⟩ | ⟨sl,nu⟩
  · exact build W.disks.lower W.disks.upper lo.isPolyhedron.isClosed hi.isPolyhedron.isClosed
      W.disks.covers W.disks.meets (Or.inr ⟨rfl,rfl⟩) su nl
  · exact build W.disks.upper W.disks.lower hi.isPolyhedron.isClosed lo.isPolyhedron.isClosed
      ((union_comm _ _).trans W.disks.covers) ((inter_comm _ _).trans W.disks.meets)
      (Or.inl ⟨rfl,rfl⟩) sl nu

namespace TwoCapCrush
variable (C : TwoCapCrush w W)
include C

theorem cover : C.high ∪ C.low = w.s.P.space := by
  rcases C.sides with ⟨h,l⟩ | ⟨h,l⟩
  · rw [h,l,union_comm]; exact W.disks.covers
  · rw [h,l]; exact W.disks.covers

theorem meet : C.high ∩ C.low = w.J := by
  rcases C.sides with ⟨h,l⟩ | ⟨h,l⟩
  · rw [h,l,inter_comm]; exact W.disks.meets
  · rw [h,l]; exact W.disks.meets

/-- The selected seam keeps its old label pointwise. -/
theorem on_seam (x : w.s.P.space) (hx : x.val ∈ w.J) : C.q x = w.D.q x :=
  C.high_kept x (C.meet.symm.subset hx).1 (seam_level w x hx).ge

/-- After the replacement the strict upper and lower parts of the whole sphere are separated
by the seam alone: no further sign change of the level function remains on either disk. -/
theorem strict_sides (x : w.s.P.space) :
    (w.T.t < height w.A (C.q x) → x.val ∈ C.high \ w.J) ∧
      (height w.A (C.q x) < w.T.t → x.val ∈ C.low \ w.J) := by
  constructor
  · intro hx
    rcases C.cover.symm.subset x.property with hh | hl
    · refine ⟨hh,fun hJ => ?_⟩
      rw [C.on_seam x hJ,seam_level w x hJ] at hx
      exact lt_irrefl _ hx
    · exact absurd (C.low_cap x hl) (not_le.mpr hx)
  · intro hx
    rcases C.cover.symm.subset x.property with hh | hl
    · exact absurd (C.high_cap x hh) (not_le.mpr hx)
    · refine ⟨hl,fun hJ => ?_⟩
      rw [C.on_seam x hJ,seam_level w x hJ] at hx
      exact lt_irrefl _ hx

/-- The two complete polar fibres of the new label are on opposite closed disks. -/
theorem poles (x : w.s.P.space) :
    (C.q x = north w.A → x.val ∈ C.high \ w.J) ∧ (C.q x = south w.A → x.val ∈ C.low \ w.J) :=
  ⟨fun e => (C.strict_sides x).1 (by rw [e]; exact lt_north w),
    fun e => (C.strict_sides x).2 (by rw [e]; exact south_lt w)⟩

theorem closed : IsClosed C.high ∧ IsClosed C.low := by
  have lo : IsPLBall 2 W.disks.lower := ⟨_,W.disks.lower_disk⟩
  have hi : IsPLBall 2 W.disks.upper := ⟨_,W.disks.upper_disk⟩
  rcases C.sides with ⟨h,l⟩ | ⟨h,l⟩
  · rw [h,l]; exact ⟨hi.isPolyhedron.isClosed,lo.isPolyhedron.isClosed⟩
  · rw [h,l]; exact ⟨lo.isPolyhedron.isClosed,hi.isPolyhedron.isClosed⟩

/-- The old label already omits the opposite pole on each of the two complete disks. -/
theorem old_poles (x : w.s.P.space) :
    (x.val ∈ C.high → w.D.q x ≠ south w.A) ∧ (x.val ∈ C.low → w.D.q x ≠ north w.A) := by
  constructor
  · intro hx e
    have hne : C.q x ≠ w.D.q x := by
      intro he
      have hh := C.high_cap x hx
      rw [he,e] at hh
      exact absurd hh (not_le.mpr (south_lt w))
    obtain ⟨hp,_⟩ := C.moved x hne
    exact (show w.D.q x ≠ south w.A ∧ w.D.q x ≠ north w.A from hp).1 e
  · intro hx e
    have hne : C.q x ≠ w.D.q x := by
      intro he
      have hh := C.low_cap x hx
      rw [he,e] at hh
      exact absurd hh (not_le.mpr (lt_north w))
    obtain ⟨hp,_⟩ := C.moved x hne
    exact (show w.D.q x ≠ south w.A ∧ w.D.q x ≠ north w.A from hp).2 e

/-- The homotopy class, and so the whole two-dimensional degree, of the actual label is
carried by its restriction to the seam: every continuous label of the same sphere with the
same values on J and with its two polar fibres in the same two closed disks is homotopic to
q, by a homotopy fixing all common values, and has the same unit degree. -/
theorem homotopic_of_same_seam (g : C(w.s.P.space,S2))
    (hJ : ∀ x : w.s.P.space, x.val ∈ w.J → g x = w.D.q x)
    (gn : ∀ x : w.s.P.space, g x = north w.A → x.val ∈ C.high)
    (gs : ∀ x : w.s.P.space, g x = south w.A → x.val ∈ C.low) :
    ∃ H : w.D.q.Homotopy g, (∀ x : w.s.P.space, g x = w.D.q x →
        ∀ t : unitInterval, H (t,x) = w.D.q x) ∧
      ∀ p : S2 ≃ₜ w.s.P.space,
        euclideanSphereDegree (g.comp (p : C(S2,w.s.P.space))) =
          euclideanSphereDegree (w.D.q.comp (p : C(S2,w.s.P.space))) ∧
        (euclideanSphereDegree (g.comp (p : C(S2,w.s.P.space))) = 1 ∨
          euclideanSphereDegree (g.comp (p : C(S2,w.s.P.space))) = -1) := by
  let A : Set w.s.P.space := Subtype.val ⁻¹' C.high
  let B : Set w.s.P.space := Subtype.val ⁻¹' C.low
  have hA : IsClosed A := C.closed.1.preimage continuous_subtype_val
  have hB : IsClosed B := C.closed.2.preimage continuous_subtype_val
  have hcover : A ∪ B = univ := by
    apply eq_univ_of_forall
    intro x
    exact C.cover.symm.subset x.property
  have gA (x : w.s.P.space) (hx : x ∈ A) : g x ≠ south w.A := by
    intro e
    have hxJ : x.val ∈ w.J := C.meet.subset ⟨hx,gs x e⟩
    have hl := seam_level w x hxJ
    rw [← hJ x hxJ,e] at hl
    exact (south_lt w).ne hl
  have gB (x : w.s.P.space) (hx : x ∈ B) : g x ≠ north w.A := by
    intro e
    have hxJ : x.val ∈ w.J := C.meet.subset ⟨gn x e,hx⟩
    have hl := seam_level w x hxJ
    rw [← hJ x hxJ,e] at hl
    exact (lt_north w).ne' hl
  obtain ⟨H,hH⟩ := BingClosedCoverPoleHomotopy.homotopy_of_closed_cover w.D.q g A B hA hB hcover
    (south w.A) (north w.A) (fun x hx => (C.old_poles x).1 hx) gA
    (fun x hx => (C.old_poles x).2 hx) gB (fun x hx => hJ x (C.meet.subset hx))
  refine ⟨H,hH,fun p => ?_⟩
  have same := (euclideanSphereDegree_eq_of_homotopy
    (H.compContinuousMap (p : C(S2,w.s.P.space)))).symm
  exact ⟨same,same.symm ▸ (BingOriginalLabelDegree.finite_degree w.s w.D p).2⟩

/-- The whole two-dimensional degree is unchanged, hence still a unit. -/
theorem degree (p : S2 ≃ₜ w.s.P.space) :
    euclideanSphereDegree (C.q.comp (p : C(S2,w.s.P.space))) =
        euclideanSphereDegree (w.D.q.comp (p : C(S2,w.s.P.space))) ∧
      (euclideanSphereDegree (C.q.comp (p : C(S2,w.s.P.space))) = 1 ∨
        euclideanSphereDegree (C.q.comp (p : C(S2,w.s.P.space))) = -1) := by
  have same := (euclideanSphereDegree_eq_of_homotopy
    (C.homotopy.compContinuousMap (p : C(S2,w.s.P.space)))).symm
  exact ⟨same,same.symm ▸ (BingOriginalLabelDegree.finite_degree w.s w.D p).2⟩

/-- For a physical budget fixed in advance, either the whole replacement is paid, or an
actual source point of one complete disk has its old label on the wrong side of the level at
physical depth at least the budget, measured along the fixed retraction. -/
theorem paid_or_deep {β : ℝ} (hβ : 0 < β) :
    (∀ x : w.s.P.space, dist (e (C.q x)) (e (w.D.q x)) < β) ∨
      ∃ (x : w.s.P.space) (hx : w.D.q x ∈ punctured w.A),
        β ≤ dist (e (retract_away_poles w.T ⟨w.D.q x,hx⟩).val) (e (w.D.q x)) ∧
        ((x.val ∈ C.high ∧ height w.A (w.D.q x) < w.T.t) ∨
          (x.val ∈ C.low ∧ w.T.t < height w.A (w.D.q x))) := by
  by_cases all : ∀ x : w.s.P.space, dist (e (C.q x)) (e (w.D.q x)) < β
  · exact Or.inl all
  right
  simp only [not_forall,not_lt] at all
  obtain ⟨x,hx⟩ := all
  have hne : C.q x ≠ w.D.q x := by
    intro he
    rw [he,dist_self] at hx
    linarith
  obtain ⟨hp,he⟩ := C.moved x hne
  refine ⟨x,hp,by rwa [← he],?_⟩
  rcases C.cover.symm.subset x.property with hh | hl
  · left
    refine ⟨hh,?_⟩
    by_contra hn
    exact hne (C.high_kept x hh (not_lt.mp hn))
  · right
    refine ⟨hl,?_⟩
    by_contra hn
    exact hne (C.low_kept x hl (not_lt.mp hn))

end TwoCapCrush
end TwoCaps

/-- One complete innermost old disk is sent into the central level and every source point
of the original sphere outside its interior keeps its label. -/
structure PocketCrush (w : GlobalSeam a ε κ) (I : Innermost w) where
  q : C(w.s.P.space,S2)
  on_disk : ∀ x : w.s.P.space, x.val ∈ I.disk → Retracted w q x
  level : ∀ x : w.s.P.space, x.val ∈ I.disk → height w.A (q x) = w.T.t
  outside : ∀ x : w.s.P.space, x.val ∈ closure (w.s.P.space \ I.disk) → q x = w.D.q x
  homotopy : w.D.q.Homotopy q
  stationary : ∀ x : w.s.P.space, q x = w.D.q x → ∀ t : unitInterval, homotopy (t,x) = w.D.q x

section Pocket
variable {w : GlobalSeam a ε κ} {I : Innermost w}

private theorem rim_in_disk (I : Innermost w) : I.K ⊆ I.disk := by
  have hh : I.chart '' stdSimplexBoundary 2 ⊆ I.disk := by
    rw [← I.disk_chart.image_eq]
    exact image_mono fun z hz => hz.1
  exact I.rim ▸ hh

/-- A complete innermost disk whose old labels miss both poles can always be crushed, with
no bound on its width. The entire outside, in particular every protecting collar of the
disk and the selected seam, is fixed pointwise. -/
theorem exists_pocket_crush (free : ∀ x : w.s.P.space, x.val ∈ I.disk → w.D.q x ∈ punctured w.A) :
    Nonempty (PocketCrush w I) := by
  let A : Set w.s.P.space := Subtype.val ⁻¹' I.disk
  let B : Set w.s.P.space := Subtype.val ⁻¹' closure (w.s.P.space \ I.disk)
  have hD : IsPLBall 2 I.disk := ⟨I.chart,I.disk_chart⟩
  have hA : IsClosed A := hD.isPolyhedron.isClosed.preimage continuous_subtype_val
  have hB : IsClosed B := isClosed_closure.preimage continuous_subtype_val
  have hcover : A ∪ B = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x.val ∈ I.disk
    · exact Or.inl hx
    · exact Or.inr (subset_closure ⟨x.property,hx⟩)
  have meet : I.disk ∩ closure (w.s.P.space \ I.disk) = I.K :=
    (w.s.pl_sphere.inter_closure_sdiff_eq_image_stdSimplexBoundary I.disk_chart I.disk_on).trans I.rim
  have seam (x : w.s.P.space) (hx : x ∈ A ∩ B) : height w.A (w.D.q x) = w.T.t :=
    family_level w x I.K_mem (meet.subset hx)
  obtain ⟨g,gA,lev,gB,H,hH⟩ := BingCapCrush.exists_pocket_crush (h := height w.A) (r := w.T.t)
    (N := north w.A) (S := south w.A) (R := retract_away_poles w.T)
    w.D.q A B hA hB hcover (south_lt w) (lt_north w) (fixed w) (fun x hx => free x hx) seam
  refine ⟨⟨g,?_,lev,gB,H,hH⟩⟩
  intro x hx
  exact ⟨free x hx,(gA x hx).trans (BingCapCrush.total_eq _ (free x hx))⟩

namespace PocketCrush
variable (C : PocketCrush w I)
include C

/-- The complete level of the new label is the old disk together with exactly the old
circles other than its rim. The rim has been absorbed and no other circle is touched. -/
theorem level_iff (x : w.s.P.space) :
    height w.A (C.q x) = w.T.t ↔ x.val ∈ I.disk ∨ ∃ H ∈ w.family, H ≠ I.K ∧ x.val ∈ H := by
  constructor
  · intro hx
    by_cases hd : x.val ∈ I.disk
    · exact Or.inl hd
    right
    rw [C.outside x (subset_closure ⟨x.property,hd⟩),height_q w.D x] at hx
    obtain ⟨H,hH,hxH⟩ := w.complete.subset ⟨x.property,hx⟩
    exact ⟨H,hH,fun he => hd (rim_in_disk I (he ▸ hxH)),hxH⟩
  · rintro (hd | ⟨H,hH,hne,hxH⟩)
    · exact C.level x hd
    · have hd : x.val ∉ I.disk := fun hd => disjoint_left.mp (I.avoids H hH hne) hd hxH
      rw [C.outside x (subset_closure ⟨x.property,hd⟩)]
      exact family_level w x hH hxH

/-- The selected essential seam is fixed pointwise. -/
theorem on_seam (x : w.s.P.space) (hx : x.val ∈ w.J) : C.q x = w.D.q x :=
  C.outside x (subset_closure ⟨x.property,
    fun hd => disjoint_left.mp (I.avoids w.J w.member (Ne.symm I.K_ne)) hd hx⟩)

theorem degree (p : S2 ≃ₜ w.s.P.space) :
    euclideanSphereDegree (C.q.comp (p : C(S2,w.s.P.space))) =
        euclideanSphereDegree (w.D.q.comp (p : C(S2,w.s.P.space))) ∧
      (euclideanSphereDegree (C.q.comp (p : C(S2,w.s.P.space))) = 1 ∨
        euclideanSphereDegree (C.q.comp (p : C(S2,w.s.P.space))) = -1) := by
  have same := (euclideanSphereDegree_eq_of_homotopy
    (C.homotopy.compContinuousMap (p : C(S2,w.s.P.space)))).symm
  exact ⟨same,same.symm ▸ (BingOriginalLabelDegree.finite_degree w.s w.D p).2⟩

/-- Either the crush of the whole disk is paid by the given budget, or a point of this very
disk has an old label at physical depth at least the budget below or above the level. -/
theorem paid_or_deep {β : ℝ} (hβ : 0 < β) :
    (∀ x : w.s.P.space, dist (e (C.q x)) (e (w.D.q x)) < β) ∨
      ∃ (x : w.s.P.space) (hx : w.D.q x ∈ punctured w.A), x.val ∈ I.disk ∧
        β ≤ dist (e (retract_away_poles w.T ⟨w.D.q x,hx⟩).val) (e (w.D.q x)) := by
  by_cases all : ∀ x : w.s.P.space, dist (e (C.q x)) (e (w.D.q x)) < β
  · exact Or.inl all
  right
  simp only [not_forall,not_lt] at all
  obtain ⟨x,hx⟩ := all
  have hd : x.val ∈ I.disk := by
    by_contra hd
    rw [C.outside x (subset_closure ⟨x.property,hd⟩),dist_self] at hx
    linarith
  obtain ⟨hp,he⟩ := C.on_disk x hd
  exact ⟨x,hp,hd,by rwa [← he]⟩

end PocketCrush

/-- For every complete innermost old disk of the same stage and every budget: a pole of the
target has a preimage in this disk, or the disk is crushed within the budget while its whole
outside is fixed, or the disk contains an actual label at depth at least the budget. -/
theorem pocket_crush_or_obstruction (I : Innermost w) {β : ℝ} (hβ : 0 < β) :
    (∃ x : w.s.P.space, x.val ∈ I.disk ∧ (w.D.q x = south w.A ∨ w.D.q x = north w.A)) ∨
      ∃ C : PocketCrush w I,
        (∀ x : w.s.P.space, dist (e (C.q x)) (e (w.D.q x)) < β) ∨
          ∃ (x : w.s.P.space) (hx : w.D.q x ∈ punctured w.A), x.val ∈ I.disk ∧
            β ≤ dist (e (retract_away_poles w.T ⟨w.D.q x,hx⟩).val) (e (w.D.q x)) := by
  by_cases pole : ∃ x : w.s.P.space, x.val ∈ I.disk ∧ (w.D.q x = south w.A ∨ w.D.q x = north w.A)
  · exact Or.inl pole
  right
  have free (x : w.s.P.space) (hx : x.val ∈ I.disk) : w.D.q x ∈ punctured w.A :=
    ⟨fun e => pole ⟨x,hx,Or.inl e⟩,fun e => pole ⟨x,hx,Or.inr e⟩⟩
  obtain ⟨C⟩ := exists_pocket_crush free
  exact ⟨C,C.paid_or_deep hβ⟩

end Pocket

/-- The second replacement inherits the first. On a complete innermost old disk the two-cap
label either still is the old label or is exactly the pocket label of that disk. -/
theorem crush_agrees_on_innermost {η : ℝ} {w : GlobalSeam a ε κ}
    {W : SignedCollar w.D heightCoordinate w.T.t w.J η} (C : TwoCapCrush w W)
    {I : Innermost w} (P : PocketCrush w I) (x : w.s.P.space) (hx : x.val ∈ I.disk) :
    C.q x = w.D.q x ∨ C.q x = P.q x := by
  by_cases he : C.q x = w.D.q x
  · exact Or.inl he
  · obtain ⟨_,e1⟩ := C.moved x he
    obtain ⟨_,e2⟩ := P.on_disk x hx
    exact Or.inr (e1.trans e2.symm)

end RauzyN4.BingOriginalCapCrush

import RauzyN4.BingActualPaidCapModulus
import RauzyN4.BingOriginalSeamMesh
import RauzyN4.BingEssentialSeamPoles

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingCapFiberDetour
open BingOriginalGlobalSeam BingOriginalSphereRetraction BingWholeSeamSides
open BingOriginalTargetSeam BingTargetSeamPunctures BingActualPoleDetour
open BingOriginalCapCrush BingOriginalLabelDegree BingEssentialSeamPoles
open BingActualPaidCapModulus R148ActualEuclideanBoundarySphere
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000

variable {a : E} {ε κ : ℝ} {w : GlobalSeam a ε κ} {θ : ℝ}
variable {W : SignedCollar w.D heightCoordinate w.T.t w.J θ}

/-- Membership in opposite complementary disks of this very circle. -/
def Opposite (W : SignedCollar w.D heightCoordinate w.T.t w.J θ)
    (x y : w.s.P.space) : Prop :=
  (x.val ∈ W.disks.lower ∧ y.val ∈ W.disks.upper) ∨
  (x.val ∈ W.disks.upper ∧ y.val ∈ W.disks.lower)

private theorem poles_or_fiber (W : SignedCollar w.D heightCoordinate w.T.t w.J θ) :
    FullPoleSides w W ∨ ∃ x y : w.s.P.space, Opposite W x y ∧ w.D.q x = w.D.q y ∧
      (w.D.q x = north w.A ∨ w.D.q x = south w.A) := by
  classical
  by_cases cross : ∃ x y : w.s.P.space, Opposite W x y ∧ w.D.q x = w.D.q y ∧
      (w.D.q x = north w.A ∨ w.D.q x = south w.A)
  · exact Or.inr cross
  left
  have lo (p : S2) (hp : p = north w.A ∨ p = south w.A) (x : w.s.P.space)
      (hx : x.val ∈ W.disks.lower) (ex : w.D.q x = p) (y : w.s.P.space) (ey : w.D.q y = p) :
      y.val ∈ W.disks.lower :=
    (W.disks.covers.symm.subset y.property).resolve_right
      (fun hy => cross ⟨x,y,Or.inl ⟨hx,hy⟩,ex.trans ey.symm,ex ▸ hp⟩)
  have hi (p : S2) (hp : p = north w.A ∨ p = south w.A) (x : w.s.P.space)
      (hx : x.val ∈ W.disks.upper) (ex : w.D.q x = p) (y : w.s.P.space) (ey : w.D.q y = p) :
      y.val ∈ W.disks.upper :=
    (W.disks.covers.symm.subset y.property).resolve_left
      (fun hy => cross ⟨x,y,Or.inr ⟨hx,hy⟩,ex.trans ey.symm,ex ▸ hp⟩)
  obtain ⟨x,y,hx,hy,hh⟩ := opposite_disks_hit_actual_poles w.T w.essential W.disks
    (finite_not_nullhomotopic w.s w.D)
  rcases hh with ⟨hN,hS⟩ | ⟨hS,hN⟩
  · exact Or.inl ⟨lo _ (Or.inl rfl) x hx.1 hN,hi _ (Or.inr rfl) y hy.1 hS⟩
  · exact Or.inr ⟨lo _ (Or.inr rfl) x hx.1 hS,hi _ (Or.inl rfl) y hy.1 hN⟩

private theorem opposite_of_caps (C : TwoCapCrush w W) {x y : w.s.P.space}
    (hx : x.val ∈ C.high) (hy : y.val ∈ C.low) : Opposite W x y := by
  rcases C.sides with ⟨h,l⟩ | ⟨h,l⟩
  · exact Or.inr ⟨h ▸ hx,l ▸ hy⟩
  · exact Or.inl ⟨h ▸ hx,l ▸ hy⟩

/-- Each label strictly beyond the center level has an old preimage on its correct side.
This uses degree on the whole repaired sphere. -/
theorem correct_side_preimage (C : TwoCapCrush w W) (p : S2)
    (hp : height w.A p ≠ w.T.t) :
    ∃ y : w.s.P.space, w.D.q y = p ∧
      (w.T.t < height w.A p → y.val ∈ C.high) ∧
      (height w.A p < w.T.t → y.val ∈ C.low) := by
  have onto : Function.Surjective C.q := by
    apply surjective_of_not_nullhomotopic
    rintro ⟨b,hb⟩
    exact finite_not_nullhomotopic w.s w.D ⟨b,ContinuousMap.Homotopic.trans ⟨C.homotopy⟩ hb⟩
  obtain ⟨y,hy⟩ := onto p
  have keep : C.q y = w.D.q y := by
    by_contra h
    obtain ⟨hpun,hr⟩ := C.moved y h
    apply hp
    rw [← hy,hr]
    exact (retract_away_poles w.T ⟨w.D.q y,hpun⟩).property
  refine ⟨y,keep.symm.trans hy,?_,?_⟩
  · exact fun ht => ((C.strict_sides y).1 (hy ▸ ht)).1
  · exact fun ht => ((C.strict_sides y).2 (hy ▸ ht)).1

/-- A close pair in a single original fiber, on opposite sides of the actual circle.
Every connected carrier of the pair must leave the specified physical neighborhood. -/
structure FiberDetour (w : GlobalSeam a ε κ)
    (W : SignedCollar w.D heightCoordinate w.T.t w.J θ) (d : ℝ) where
  x : w.s.P.space
  y : w.s.P.space
  opposite : Opposite W x y
  distinct : x ≠ y
  same : w.D.q x = w.D.q y
  near : dist x.val y.val < 4 * w.δ
  away : ∀ p ∈ level w.A w.T.t, d ≤ dist (e (w.D.q x)) (e p)
  detour : ∀ L : Set E, L ⊆ w.s.P.space → IsPreconnected L → x.val ∈ L → y.val ∈ L →
    ∃ z ∈ L ∩ w.J, d - 4 * w.δ < dist x.val z

private theorem detour_of_fiber {d : ℝ} (hd : 0 < d) {x y : w.s.P.space}
    (hop : Opposite W x y) (hxy : w.D.q x = w.D.q y)
    (far : ∀ p ∈ level w.A w.T.t, d ≤ dist (e (w.D.q x)) (e p)) :
    Nonempty (FiberDetour w W d) := by
  have center (z : w.s.P.space) (hz : z.val ∈ w.J) : w.D.q z ∈ level w.A w.T.t :=
    w.essential.range_eq.subset ⟨⟨z.val,hz⟩,rfl⟩
  have xoff : x.val ∉ w.J := by
    intro hx
    have h := far _ (center x hx)
    rw [dist_self] at h
    exact (not_lt_of_ge h) hd
  have different : x ≠ y := by
    rintro rfl
    apply xoff
    apply W.disks.meets.subset
    rcases hop with ⟨h,k⟩ | ⟨h,k⟩
    · exact ⟨h,k⟩
    · exact ⟨k,h⟩
  refine ⟨⟨x,y,hop,different,hxy,w.point_fiber_small x y hxy,far,?_⟩⟩
  intro L hL hc hx hy
  have Lo : IsPLBall 2 W.disks.lower := ⟨_,W.disks.lower_disk⟩
  have Hi : IsPLBall 2 W.disks.upper := ⟨_,W.disks.upper_disk⟩
  have both : (L ∩ W.disks.lower).Nonempty ∧ (L ∩ W.disks.upper).Nonempty := by
    rcases hop with ⟨hl,hr⟩ | ⟨hr,hl⟩
    · exact ⟨⟨x.val,hx,hl⟩,⟨y.val,hy,hr⟩⟩
    · exact ⟨⟨y.val,hy,hl⟩,⟨x.val,hx,hr⟩⟩
  obtain ⟨z,hz,hs⟩ := isPreconnected_closed_iff.mp hc _ _ Lo.isPolyhedron.isClosed
    Hi.isPolyhedron.isClosed (hL.trans W.disks.covers.symm.subset) both.1 both.2
  have hJ := W.disks.meets.subset hs
  let q : w.s.P.space := ⟨z,hL hz⟩
  have hfar := far _ (center q hJ)
  have hdist := (abs_lt.mp (w.distance_distortion x q)).1
  exact ⟨z,⟨hz,hJ⟩,by change d - 4*w.δ < dist x.val q.val; linarith⟩

/-- On every actual stage, both unpaid alternatives (split poles and excessive
displacement) force the same kind of split old fiber far from the whole target level.
The clearance is fixed before choosing any stage, source point, or collar. -/
theorem paid_or_fiber_detour {β : ℝ} (hβ : 0 < β) :
    ∃ d > 0, ∀ {a : E} {ε κ θ : ℝ} (w : GlobalSeam a ε κ)
      (W : SignedCollar w.D heightCoordinate w.T.t w.J θ),
      (∃ C : TwoCapCrush w W, FullPoleSides w W ∧
        ∀ x : w.s.P.space, dist (e (C.q x)) (e (w.D.q x)) < β) ∨
      Nonempty (FiberDetour w W d) := by
  obtain ⟨σ,hσ,control⟩ := uniform_retract_budget hβ
  obtain ⟨d,hd,heightMod⟩ := physical_height_modulus hσ.1
  refine ⟨d,hd,?_⟩
  intro a ε κ θ w W
  have far (x : w.s.P.space) (gap : σ ≤ |height w.A (w.D.q x) - w.T.t|) :
      ∀ p ∈ level w.A w.T.t, d ≤ dist (e (w.D.q x)) (e p) := by
    intro p hp
    by_contra! close
    have H := heightMod w.A (w.D.q x) p close
    change height w.A p = w.T.t at hp
    rw [Real.dist_eq,hp] at H
    exact (not_lt_of_ge gap) H
  rcases poles_or_fiber W with hs | ⟨x,y,hop,same,hp⟩
  · obtain ⟨C⟩ := exists_two_cap_crush hs
    rcases C.paid_or_deep hβ with ok | ⟨x,hpun,depth,wrong⟩
    · exact Or.inl ⟨C,hs,ok⟩
    right
    have gap : σ ≤ |height w.A (w.D.q x) - w.T.t| := by
      apply le_of_not_gt
      intro h
      exact (not_lt_of_ge depth) (control w.A w.T ⟨w.D.q x,hpun⟩ h)
    have ne : height w.A (w.D.q x) ≠ w.T.t := by
      intro he
      rw [he,sub_self,abs_zero] at gap
      exact (not_lt_of_ge gap) hσ.1
    obtain ⟨y,hy,upper,lower⟩ := correct_side_preimage C (w.D.q x) ne
    rcases wrong with ⟨hx,hl⟩ | ⟨hx,hh⟩
    · exact detour_of_fiber hd (opposite_of_caps C hx (lower hl)) hy.symm (far x gap)
    · exact detour_of_fiber hd (opposite_of_caps C (upper hh) hx) hy
        (far y (by simpa only [hy] using gap))
  · right
    apply detour_of_fiber hd hop same
    apply far x
    rcases hp with hp | hp
    · rw [hp,north_height,abs_of_pos (by linarith [w.T.t_lt,w.T.upper] : 0 < 1 - w.T.t)]
      linarith [hσ.2,w.T.t_lt,w.T.upper]
    · rw [hp,south_height,zero_sub,abs_neg,abs_of_pos (by linarith [w.T.lower,w.T.l_lt] : 0 < w.T.t)]
      linarith [hσ.2,w.T.lower,w.T.l_lt]

end RauzyN4.BingCapFiberDetour

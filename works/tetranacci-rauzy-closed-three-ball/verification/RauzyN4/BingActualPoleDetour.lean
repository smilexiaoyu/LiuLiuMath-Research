import RauzyN4.BingOriginalGlobalSeam
import RauzyN4.BingEssentialSeamPoles

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap
namespace RauzyN4.BingActualPoleDetour

open BingOriginalSphereRetraction BingOriginalGlobalSeam BingWholeSeamSides
open BingOriginalTargetSeam BingTargetSeamPunctures BingEssentialSeamPoles
open BingOriginalLabelDegree BingR148PullbackFaces R148ActualEuclideanBoundarySphere
set_option autoImplicit false

variable {a : E} {ε κ η : ℝ} (w : GlobalSeam a ε κ)
  (W : SignedCollar w.D heightCoordinate w.T.t w.J η)

def FullPoleSides : Prop :=
  let inside (p : S2) (D : Set E) := ∀ x : w.s.P.space, w.D.q x = p → x.val ∈ D
  (inside (north w.A) W.disks.lower ∧ inside (south w.A) W.disks.upper) ∨
    (inside (south w.A) W.disks.lower ∧ inside (north w.A) W.disks.upper)

private theorem complete_or_split :
    FullPoleSides w W ∨ ∃ p : S2, (p = north w.A ∨ p = south w.A) ∧
      ∃ u v : w.s.P.space, u.val ∈ W.disks.lower ∧ v.val ∈ W.disks.upper ∧
        w.D.q u = p ∧ w.D.q v = p := by
  classical
  by_cases h : ∃ p : S2, (p = north w.A ∨ p = south w.A) ∧
      ∃ u v : w.s.P.space, u.val ∈ W.disks.lower ∧ v.val ∈ W.disks.upper ∧
        w.D.q u = p ∧ w.D.q v = p
  · exact Or.inr h
  left
  have hl (p : S2) (hp : p = north w.A ∨ p = south w.A) (u : w.s.P.space)
      (hu : u.val ∈ W.disks.lower) (hq : w.D.q u = p) (z : w.s.P.space) (hz : w.D.q z = p) :
      z.val ∈ W.disks.lower :=
    (W.disks.covers.symm.subset z.property).resolve_right (fun hv => h ⟨p,hp,u,z,hu,hv,hq,hz⟩)
  have hr (p : S2) (hp : p = north w.A ∨ p = south w.A) (v : w.s.P.space)
      (hv : v.val ∈ W.disks.upper) (hq : w.D.q v = p) (z : w.s.P.space) (hz : w.D.q z = p) :
      z.val ∈ W.disks.upper :=
    (W.disks.covers.symm.subset z.property).resolve_left (fun hu => h ⟨p,hp,z,v,hu,hv,hz,hq⟩)
  obtain ⟨x,y,hx,hy,hh⟩ := opposite_disks_hit_actual_poles w.T w.essential W.disks
    (finite_not_nullhomotopic w.s w.D)
  rcases hh with ⟨hxN,hyS⟩ | ⟨hxS,hyN⟩
  · exact Or.inl ⟨hl _ (Or.inl rfl) x hx.1 hxN,hr _ (Or.inr rfl) y hy.1 hyS⟩
  · exact Or.inr ⟨hl _ (Or.inr rfl) x hx.1 hxS,hr _ (Or.inl rfl) y hy.1 hyN⟩

private theorem pole_gap :
    ∃ d > 0, ∀ (A : AdjacentFaces) (T : Seam A) (p q : S2),
      (p = north A ∨ p = south A) → q ∈ level A T.t → d ≤ dist (e p) (e q) := by
  obtain ⟨d,hd,modulus⟩ := physical_height_modulus (show 0 < (1:ℝ)/3 by norm_num)
  refine ⟨d,hd,?_⟩
  intro A T p q hp hq
  change height A q = T.t at hq
  by_contra! hh
  have small := modulus A p q hh
  rw [hq,Real.dist_eq,abs_lt] at small
  rcases hp with rfl|rfl
  · rw [north_height] at small
    linarith [T.t_lt,T.upper,small.2]
  · rw [south_height] at small
    linarith [T.lower,T.l_lt,small.1]

/-- Unless the complete polar fibers are on opposite sides, arbitrarily close
original sources force a macroscopic detour in every connected carrier on P. -/
theorem original_poles_or_detour :
    ∃ d > 0, ∃ κ > 0, ∀ a ∈ euclideanInside, ∀ τ : ℝ, 0 < τ →
      ∃ ε ∈ Ioo 0 τ, ∃ w : GlobalSeam a ε κ,
      ∀ η : ℝ, ∀ W : SignedCollar w.D heightCoordinate w.T.t w.J η, FullPoleSides w W ∨
        ∃ p : S2, (p = north w.A ∨ p = south w.A) ∧
          ∃ u v : w.s.P.space, w.D.q u = p ∧ w.D.q v = p ∧ dist u.val v.val < τ ∧
            ∀ C : Set E, C ⊆ w.s.P.space → IsPreconnected C → u.val ∈ C → v.val ∈ C →
              ∃ x ∈ C ∩ w.J, d < dist u.val x := by
  obtain ⟨d,hd,hgap⟩ := pole_gap
  obtain ⟨κ,hκ,chooseStage⟩ := original_global_seams
  refine ⟨d/2,by positivity,κ,hκ,?_⟩
  intro a ha τ hτ
  let ε := min (τ/4) (d/4)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have heτ : ε ≤ τ/4 := min_le_left _ _
  have hed : ε ≤ d/4 := min_le_right _ _
  obtain ⟨w⟩ := chooseStage a ha ε hε
  refine ⟨ε,⟨hε,by linarith⟩,w,?_⟩
  intro η W
  rcases complete_or_split w W with ok|⟨p,hp,u,v,hu,hv,qu,qv⟩
  · exact Or.inl ok
  right
  refine ⟨p,hp,u,v,qu,qv,lt_trans (w.point_fiber_small u v (qu.trans qv.symm)) (by linarith [w.error_lt]),?_⟩
  intro C sub conn uc vc
  have lo : IsPLBall 2 W.disks.lower := ⟨_,W.disks.lower_disk⟩
  have hi : IsPLBall 2 W.disks.upper := ⟨_,W.disks.upper_disk⟩
  obtain ⟨x,hx,hside⟩ := isPreconnected_closed_iff.mp conn _ _ lo.isPolyhedron.isClosed
    hi.isPolyhedron.isClosed (sub.trans W.disks.covers.symm.subset) ⟨u.val,uc,hu⟩ ⟨v.val,vc,hv⟩
  have hxJ : x ∈ w.J := W.disks.meets.subset hside
  let z : w.s.P.space := ⟨x,sub hx⟩
  have qz : w.D.q z ∈ level w.A w.T.t := w.essential.range_eq.subset ⟨⟨x,hxJ⟩,rfl⟩
  have gap := hgap w.A w.T p (w.D.q z) hp qz
  rw [← qu] at gap
  have close := (abs_lt.mp (w.distance_distortion u z)).1
  exact ⟨x,⟨hx,hxJ⟩,by change d/2 < dist u.val z.val; linarith [w.error_lt]⟩

end RauzyN4.BingActualPoleDetour

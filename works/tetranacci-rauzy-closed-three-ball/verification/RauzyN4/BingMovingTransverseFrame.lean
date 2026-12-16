import RauzyN4.BingNestedTerminalFlags
import RauzyN4.BingRelativeConvexCarrier
import RauzyN4.BingTransverseCube
import RauzyN4.BingTransverseMarkedFlags

/-! A relative PL normalization of nested actual solids to two prescribed cubes.
The two selected surface points are sent to the same vertical model fiber. -/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingMovingTransverseFrame

open BingRadialSuccessor (E S2)
open BingTerminalHistory (Frame)
open BingInheritedChart (terminal)
open BingTransverseCube (cube top)
open R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

private theorem preserve_window {W : Set E} (g : E ≃ₜ E)
    (hg : EqOn g id (interior W)ᶜ) : g '' W = W := by
  have fixed : EqOn g id Wᶜ := hg.mono (compl_subset_compl.mpr interior_subset)
  have eq := fixed.image_eq_self
  rw [g.image_compl] at eq
  exact compl_inj_iff.mp eq

private theorem compose_image {P Q S : Set E} (g h : E ≃ₜ E)
    (hg : g '' P = Q) (hh : h '' Q = S) : (g.trans h) '' P = S := by
  change (h ∘ g) '' P = S
  rw [image_comp,hg,hh]

private theorem compose_fixed {U : Set E} (g h : E ≃ₜ E)
    (hg : EqOn g id U) (hh : EqOn h id U) : EqOn (g.trans h) id U :=
  fun _ hx => (congrArg h (hg hx)).trans (hh hx)

/-- The intermediate concentric cube need only contain an interior point of
the old solid. Its center then lies in the interior of the target cube. -/
private theorem move_convex_to_cube {P : Set E} {r R : ℝ}
    (hP : IsHPolytope P) (hPi : (interior P).Nonempty)
    (inP : P ⊆ interior (cube R)) (inQ : cube r ⊆ interior (cube R))
    (hr : 0 < r) (hR : 0 < R) :
    ∃ g : E ≃ₜ E, IsPLHomeomorphOn g univ univ ∧ EqOn g id (interior (cube R))ᶜ ∧
      g '' P = cube r := by
  obtain ⟨p,hp⟩ := hPi
  obtain ⟨m,hmR,hm,hpm⟩ := BingTransverseCube.shrink_inside hR (inP (interior_subset hp))
  have mid : cube m ⊆ interior (cube R) := BingTransverseCube.nest hmR
  obtain ⟨g,hg,hfix,hgP⟩ := BingRelativeConvexCarrier.move_inside
    (BingTransverseCube.poly R) hP (BingTransverseCube.poly m) inP mid hp hpm
  obtain ⟨h,hh,kfix,hhM⟩ := BingRelativeConvexCarrier.move_inside
    (BingTransverseCube.poly R) (BingTransverseCube.poly m) (BingTransverseCube.poly r)
    mid inQ (BingTransverseCube.zero_mem_interior hm) (BingTransverseCube.zero_mem_interior hr)
  exact ⟨g.trans h,hg.trans hh,compose_fixed g h hfix kfix,compose_image g h hgP hhM⟩

/-- Straighten a whole PL three-ball in the interior of an outer cube.
The map fixes the outer boundary pointwise. -/
theorem relative_solid_cube {D : Set E} {r R : ℝ} (hD : IsPLBall 3 D)
    (inD : D ⊆ interior (cube R)) (inQ : cube r ⊆ interior (cube R))
    (hr : 0 < r) (hR : 0 < R) :
    ∃ g : E ≃ₜ E, IsPLHomeomorphOn g univ univ ∧ EqOn g id (interior (cube R))ᶜ ∧
      g '' D = cube r := by
  obtain ⟨h,ph,fix,tet⟩ := BingNestedTerminalFlags.straighten_solid hD
    (BingTransverseCube.poly R).convex.interior isOpen_interior inD
  obtain ⟨vertices,ind,_,eq⟩ := tet
  have poly : IsHPolytope (h '' D) :=
    eq.symm ▸ isHPolytope_convexHull_of_affineIndependent vertices ind
  have inside : h '' D ⊆ interior (cube R) := by
    have himg := image_mono (f := h) inD
    rwa [h.image_interior,preserve_window h fix] at himg
  have hi : (interior (h '' D)).Nonempty := by
    rw [← h.image_interior]
    exact hD.interior_nonempty.image h
  obtain ⟨g,pg,gfix,geq⟩ := move_convex_to_cube poly hi inside inQ hr hR
  exact ⟨h.trans g,ph.trans pg,compose_fixed h g fix gfix,compose_image h g rfl geq⟩

theorem solid_cube {D : Set E} {r : ℝ} (hD : IsPLBall 3 D) (hr : 0 < r) :
    ∃ g : E ≃ₜ E, IsPLHomeomorphOn g univ univ ∧ g '' D = cube r := by
  obtain ⟨R,hR,inside⟩ := BingTransverseCube.compact_enclosure
    (hD.isPolyhedron.isCompact.union (BingTransverseCube.poly r).isCompact)
  obtain ⟨g,pg,_,geq⟩ := relative_solid_cube hD (subset_union_left.trans inside)
    (subset_union_right.trans inside) hr hR
  exact ⟨g,pg,geq⟩

/-- Normalize both solids simultaneously to any prescribed positive radii. -/
theorem nested_cubes {P Q : Set E} {r R : ℝ}
    (hP : IsPLBall 3 P) (hQ : IsPLBall 3 Q) (nest : P ⊆ interior Q)
    (hr : 0 < r) (hR : r < R) :
    ∃ g : E ≃ₜ E, IsPLHomeomorphOn g univ univ ∧ g '' P = cube r ∧ g '' Q = cube R := by
  obtain ⟨h,ph,heq⟩ := solid_cube hQ (hr.trans hR)
  have source : IsPLBall 3 (h '' P) :=
    hP.of_isPLHomeomorphOn (ph.restrict hP.isPolyhedron (subset_univ _))
  have inside : h '' P ⊆ interior (cube R) := by
    have himg := image_mono (f := h) nest
    rwa [h.image_interior,heq] at himg
  obtain ⟨g,pg,gfix,gP⟩ := relative_solid_cube source inside (BingTransverseCube.nest hR)
    hr (hr.trans hR)
  exact ⟨h.trans g,ph.trans pg,compose_image h g rfl gP,
    compose_image h g heq (preserve_window g gfix)⟩

/-- The same chart sends the two named points to the top face centers of
the two model cubes. Their vertical coordinates are prescribed in advance. -/
theorem marked_nested_cubes {P Q : Set E} {r R : ℝ}
    (hP : IsPLBall 3 P) (hQ : IsPLBall 3 Q) (nest : P ⊆ interior Q)
    (hr : 0 < r) (hR : r < R) {x y : E} (hx : x ∈ frontier P) (hy : y ∈ frontier Q) :
    ∃ g : E ≃ₜ E, IsPLHomeomorphOn g univ univ ∧ g '' P = cube r ∧ g '' Q = cube R ∧
      g x = top r ∧ g y = top R := by
  obtain ⟨g,pg,gP,gQ⟩ := nested_cubes hP hQ nest hr hR
  have pfront : g '' frontier P = frontier (cube r) := by rw [g.image_frontier,gP]
  have qfront : g '' frontier Q = frontier (cube R) := by rw [g.image_frontier,gQ]
  obtain ⟨p,hp,gp⟩ := pfront.symm.subset (BingTransverseCube.top_mem_frontier hr)
  obtain ⟨q,hq,gq⟩ := qfront.symm.subset (BingTransverseCube.top_mem_frontier (hr.trans hR))
  obtain ⟨h,ph,_,hpP,hpQ,mx,my⟩ := BingTransverseMarkedFlags.nested_marks
    hP hQ nest isOpen_univ (subset_univ _) hx hy hp hq
  exact ⟨h.trans g,ph.trans pg,compose_image h g hpP gP,compose_image h g hpQ gQ,
    (congrArg g mx).trans gp,(congrArg g my).trans gq⟩

/-- On the given paid inside history, two actual terminals and any two
prescribed points on them share this one ambient PL coordinate system. -/
theorem actual_marked_terminal_chart {a : E} (ha : a ∈ euclideanInside)
    {W : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1)))
    {k l : ℕ} (hkl : k < l) {x y : E}
    (hx : x ∈ terminal s k) (hy : y ∈ terminal s l) :
    ∃ g : E ≃ₜ E, IsPLHomeomorphOn g univ univ ∧
      g '' terminal s k = frontier (cube 1) ∧ g '' terminal s l = frontier (cube 2) ∧
      g x = top 1 ∧ g y = top 2 := by
  obtain ⟨D,hD,fr,_,nest⟩ := BingNestedTerminalFlags.actual_inside_filled_terminals ha s
  change ∀ n, frontier (D n) = terminal s n at fr
  obtain ⟨g,pg,gk,gl,gx,gy⟩ := marked_nested_cubes
    (hD k) (hD l) (nest k l hkl) (by norm_num : (0:ℝ) < 1) (by norm_num : (1:ℝ) < 2)
    ((fr k).symm.subset hx) ((fr l).symm.subset hy)
  exact ⟨g,pg,by rw [← fr k,g.image_frontier,gk],by rw [← fr l,g.image_frontier,gl],gx,gy⟩

end RauzyN4.BingMovingTransverseFrame

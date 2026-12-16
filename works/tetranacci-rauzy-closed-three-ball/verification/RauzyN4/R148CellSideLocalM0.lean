import RauzyN4.R148BoundaryArcEndpointLocal
import RauzyN4.R148LocalCyclicH1ComponentBound
import RauzyN4.R148OpenPunctureCyclicImage
import RauzyN4.R148FiniteBridgeAvoidance

/-!
Actual local M0 on either side of an arbitrary original Cell circle.

The two complete marked circle arcs give actual open two-covers of the
source and target punctures. Endpoint avoidance supplies four paths only
in the source covers. The actual deleted-open inclusion has cyclic H1
image, so three source points cannot have three distinct target-intersection
components. A point on the opposite Cell side removes the two unwanted
pairs. The surviving SAME path remains in the original side and target
open set by preconnectedness of its range.

No chart, disk, cap, small crosscut, whole-target cyclic H1, or local H1
vanishing is an input. This staging file is owned by the seam specialist;
the root agent alone performs native validation.
-/
noncomputable section

open Set Topology
open DifferentialGeometry.Topology

namespace RauzyN4.R148CellSideLocalM0

open R148FiniteJordanProtection R148MarkedCircleArcs
open R148BoundaryArcEndpointLocal R148LocalCyclicH1ComponentBound
open R148OpenPunctureCyclicImage R148BoundaryLocalWindingNaturality

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

/-- Either actual side is disjoint from the complete original circle. -/
theorem inside_subset_circle_compl (P : Cell) :
    P.inside ⊆ (range P.circle)ᶜ :=
  subset_union_left.trans P.sides_cover.subset

theorem outside_subset_circle_compl (P : Cell) :
    P.outside ⊆ (range P.circle)ᶜ :=
  subset_union_right.trans P.sides_cover.subset

/-- Both sides accumulate at every actual parent-circle point. -/
theorem circle_mem_closure_inside (P : Cell) {p : BoundarySpace}
    (hp : p ∈ range P.circle) : p ∈ closure P.inside :=
  frontier_subset_closure (P.inside_frontier.symm ▸ hp)

theorem circle_mem_closure_outside (P : Cell) {p : BoundarySpace}
    (hp : p ∈ range P.circle) : p ∈ closure P.outside :=
  frontier_subset_closure (P.outside_frontier.symm ▸ hp)

theorem exists_inside_point_in_open_neighborhood (P : Cell) {p : BoundarySpace}
    (hp : p ∈ range P.circle) (N : Set BoundarySpace)
    (hN : IsOpen N) (hpN : p ∈ N) :
    ∃ z : BoundarySpace, z ∈ N ∧ z ∈ P.inside :=
  (mem_closure_iff.mp (circle_mem_closure_inside P hp)) N hN hpN

theorem exists_outside_point_in_open_neighborhood (P : Cell) {p : BoundarySpace}
    (hp : p ∈ range P.circle) (N : Set BoundarySpace)
    (hN : IsOpen N) (hpN : p ∈ N) :
    ∃ z : BoundarySpace, z ∈ N ∧ z ∈ P.outside :=
  (mem_closure_iff.mp (circle_mem_closure_outside P hp)) N hN hpN

/-- A specified path avoiding the full circle cannot leave its starting
side. This retains the specified path, rather than choosing another path
in the globally path-connected side. -/
theorem path_in_inside_of_avoiding_circle (P : Cell) {x y : BoundarySpace}
    (γ : Path x y) (hx : x ∈ P.inside)
    (hγ : ∀ t, γ t ∉ range P.circle) : ∀ t, γ t ∈ P.inside := by
  have hpre : _root_.IsPreconnected (range γ) := isPreconnected_range γ.continuous
  have hcover : range γ ⊆ P.inside ∪ P.outside := by
    rintro z ⟨t,rfl⟩
    rw [P.sides_cover]
    exact hγ t
  intro t
  by_contra ht
  have hto : γ t ∈ P.outside := (hcover ⟨t,rfl⟩).resolve_left ht
  obtain ⟨z,hzr,hzi,hzo⟩ := hpre P.inside P.outside
    P.inside_open P.outside_open hcover
    ⟨x,⟨0,γ.source⟩,hx⟩ ⟨γ t,⟨t,rfl⟩,hto⟩
  exact disjoint_left.mp P.sides_disjoint hzi hzo

theorem not_joinedIn_circle_compl_inside_outside (P : Cell)
    {x z : BoundarySpace} (hx : x ∈ P.inside) (hz : z ∈ P.outside) :
    ¬ JoinedIn (range P.circle)ᶜ x z := by
  rintro ⟨γ,hγ⟩
  have hzI := path_in_inside_of_avoiding_circle P γ hx hγ 1
  rw [γ.target] at hzI
  exact disjoint_left.mp P.sides_disjoint hzI hz

section ActualDeletedCoordinates

/-- The literal two subtype projections of an actual open puncture. -/
private def deletedProjection (W : Set BoundarySpace) (p : W) :
    C(({p}ᶜ : Set W),BoundarySpace) :=
  ⟨fun a => a.val.val,continuous_subtype_val.comp continuous_subtype_val⟩

private def deletedObstacleComplement (W : Set BoundarySpace) (p : W)
    (K : Set BoundarySpace) : Set ({p}ᶜ : Set W) :=
  (deletedProjection W p) ⁻¹' Kᶜ

private theorem deletedObstacleComplement_isOpen (W : Set BoundarySpace) (p : W)
    (K : Set BoundarySpace) (hK : IsClosed K) :
    IsOpen (deletedObstacleComplement W p K) :=
  hK.isOpen_compl.preimage (deletedProjection W p).continuous

private def deletedPoint (W : Set BoundarySpace) (p : W) (x : BoundarySpace)
    (hxW : x ∈ W) (hxp : x ≠ p.val) : ({p}ᶜ : Set W) :=
  ⟨⟨x,hxW⟩,by
    intro h
    have he : (⟨x,hxW⟩ : W) = p := mem_singleton_iff.mp h
    exact hxp (congrArg Subtype.val he)⟩

/-- An ambient avoidance path lifts point by point into the specified
actual source puncture. Avoidance of K supplies avoidance of p. -/
private theorem joinedIn_deletedObstacleComplement (W : Set BoundarySpace)
    (p : W) (K : Set BoundarySpace) (hpK : p.val ∈ K)
    (a b : ({p}ᶜ : Set W))
    (hab : JoinedIn (W \ K) a.val.val b.val.val) :
    JoinedIn (deletedObstacleComplement W p K) a b := by
  let γ := hab.somePath
  have hγ : ∀ t, γ t ∈ W \ K := hab.somePath_mem
  have hne (t : unitInterval) : γ t ≠ p.val := by
    intro he
    exact (hγ t).2 (he.symm ▸ hpK)
  let η : Path a b := {
    toFun t := deletedPoint W p (γ t) (hγ t).1 (hne t)
    continuous_toFun := (γ.continuous.subtype_mk _).subtype_mk _
    source' := by
      apply Subtype.ext
      apply Subtype.ext
      exact γ.source
    target' := by
      apply Subtype.ext
      apply Subtype.ext
      exact γ.target }
  refine ⟨η,?_⟩
  intro t
  change γ t ∉ K
  exact (hγ t).2

/-- The intersection path projects to the SAME original open window,
avoiding the union of the two full obstacles. -/
private theorem joinedIn_projected_cover_inter (W : Set BoundarySpace)
    (p : W) (K L : Set BoundarySpace) {a b : ({p}ᶜ : Set W)}
    (hab : JoinedIn (deletedObstacleComplement W p K ∩
      deletedObstacleComplement W p L) a b) :
    JoinedIn (W \ (K ∪ L)) a.val.val b.val.val := by
  apply (hab.map (deletedProjection W p).continuous).mono
  rintro z ⟨v,hv,rfl⟩
  refine ⟨v.val.property,?_⟩
  intro h
  exact h.elim hv.1 hv.2

/-- The only overlap of the complete arcs is the deleted point and one
excluded remote point. Thus their actual open complements cover the
actual punctured window; no cover of an abstract replacement is used. -/
private theorem deletedObstacleComplements_cover (W : Set BoundarySpace)
    (p : W) (q : BoundarySpace) (hqW : q ∉ W)
    (K L : Set BoundarySpace) (hmeet : K ∩ L = {p.val,q}) :
    ∀ a : ({p}ᶜ : Set W),
      a ∈ deletedObstacleComplement W p K ∨
        a ∈ deletedObstacleComplement W p L := by
  intro a
  by_cases ha : a.val.val ∈ K
  · right
    change a.val.val ∉ L
    intro hb
    rcases hmeet.subset ⟨ha,hb⟩ with he | he
    · exact a.property (Subtype.ext he)
    · exact hqW (he ▸ a.val.property)
  · exact Or.inl ha

end ActualDeletedCoordinates

/-- Near every point of an arbitrary original Cell circle, every two
inside points join in the inside of the prescribed original open set.
The neighborhood is chosen before the pair of inside points. -/
theorem exists_inside_controlled_neighborhood (P : Cell) (p : BoundarySpace)
    (hp : p ∈ range P.circle) (W : Set BoundarySpace)
    (hW : IsOpen W) (hpW : p ∈ W) :
    ∃ N : Set BoundarySpace, IsOpen N ∧ p ∈ N ∧ N ⊆ W ∧
      ∀ x y : BoundarySpace, x ∈ P.inside ∩ N → y ∈ P.inside ∩ N →
        JoinedIn (P.inside ∩ W) x y := by
  classical
  letI := boundarySpace_locallyPathConnectedSpace
  obtain ⟨q,hqC,hqG⟩ :=
    R148FiniteBridgeAvoidance.circle_avoiding_finite P ({p} : Finset BoundarySpace)
  have hqp : q ≠ p := by
    intro he
    exact hqG (by simp [he])
  obtain ⟨α,β,hα,hβ,hcov,hmeet⟩ :=
    exists_marked_arcs P.circle P.embedded p q hp hqC hqp.symm
  have hβsymm_injective : Function.Injective β.symm := by
    intro s t he
    apply Subtype.ext
    have h := congrArg Subtype.val (hβ.injective he)
    change 1-(s:ℝ) = 1-(t:ℝ) at h
    linarith
  have hβsymm : IsClosedEmbedding β.symm :=
    IsClosedEmbedding.of_continuous_injective_isClosedMap
      β.symm.continuous hβsymm_injective β.symm.continuous.isClosedMap
  have hKC : range α ⊆ range P.circle := subset_union_left.trans hcov.subset
  have hLC : range β ⊆ range P.circle := subset_union_right.trans hcov.subset
  have hpK : p ∈ range α := ⟨0,α.source⟩
  have hpL : p ∈ range β := ⟨1,β.target⟩
  have hK : IsClosed (range α) := (isCompact_range α.continuous).isClosed
  have hL : IsClosed (range β) := (isCompact_range β.continuous).isClosed

  -- The target remains in W and omits the remote common arc endpoint q.
  let W₁ : Set BoundarySpace := W ∩ ({q}ᶜ : Set BoundarySpace)
  have hW₁ : IsOpen W₁ := hW.inter isOpen_compl_singleton
  have hpW₁ : p ∈ W₁ := ⟨hpW,fun he => hqp he.symm⟩
  have hqW₁ : q ∉ W₁ := fun h => h.2 (mem_singleton q)
  let p₁ : W₁ := ⟨p,hpW₁⟩
  obtain ⟨W₀,hW₀,hpW₀,h01,_hh,_hr,_hi,_hIntegerImage,hRawImage⟩ :=
    exists_open_puncture_cyclic_image W₁ hW₁ p₁
  let p₀ : W₀ := ⟨p,hpW₀⟩
  have hqW₀ : q ∉ W₀ := fun h => hqW₁ (h01 h)
  let X₀ := ({p₀}ᶜ : Set W₀)
  let X₁ := ({p₁}ᶜ : Set W₁)
  letI : LocallyPathConnectedSpace W₁ := hW₁.locallyPathConnectedSpace
  letI : LocallyPathConnectedSpace X₁ :=
    (isOpen_compl_singleton : IsOpen ({p₁}ᶜ : Set W₁)).locallyPathConnectedSpace
  let U₀ : Set X₀ := deletedObstacleComplement W₀ p₀ (range α)
  let V₀ : Set X₀ := deletedObstacleComplement W₀ p₀ (range β)
  let U₁ : Set X₁ := deletedObstacleComplement W₁ p₁ (range α)
  let V₁ : Set X₁ := deletedObstacleComplement W₁ p₁ (range β)
  have hU₀ : IsOpen U₀ := deletedObstacleComplement_isOpen W₀ p₀ _ hK
  have hV₀ : IsOpen V₀ := deletedObstacleComplement_isOpen W₀ p₀ _ hL
  have hU₁ : IsOpen U₁ := deletedObstacleComplement_isOpen W₁ p₁ _ hK
  have hV₁ : IsOpen V₁ := deletedObstacleComplement_isOpen W₁ p₁ _ hL
  have hcover₀ : ∀ a : X₀, a ∈ U₀ ∨ a ∈ V₀ :=
    deletedObstacleComplements_cover W₀ p₀ q hqW₀ _ _ hmeet
  have hcover₁ : ∀ a : X₁, a ∈ U₁ ∨ a ∈ V₁ :=
    deletedObstacleComplements_cover W₁ p₁ q hqW₁ _ _ hmeet
  let f : C(X₀,X₁) := (deletedOpenInclusion h01 p₀).hom
  have hfU : MapsTo f U₀ U₁ := by
    intro a ha
    exact ha
  have hfV : MapsTo f V₀ V₁ := by
    intro a ha
    exact ha
  have himage : ∀ z : integralSingularHomology 1 X₀,
      ∃ n : ℤ, integralSingularHomologyMap 1 f z = rawWindingMap W₁ hW₁ p₁ n :=
    hRawImage

  obtain ⟨Nα,hNα,hpNα,hNαW₀,joinα⟩ :=
    exists_endpoint_avoiding_arc_neighborhood α hα W₀ hW₀ hpW₀
  obtain ⟨Nβ,hNβ,hpNβ,hNβW₀,joinβ⟩ :=
    exists_endpoint_avoiding_arc_neighborhood β.symm hβsymm W₀ hW₀ hpW₀
  let N : Set BoundarySpace := Nα ∩ Nβ
  have hN : IsOpen N := hNα.inter hNβ
  have hpN : p ∈ N := ⟨hpNα,hpNβ⟩
  have hNW₀ : N ⊆ W₀ := inter_subset_left.trans hNαW₀
  have joinK {u v : BoundarySpace} (hu : u ∈ N) (hv : v ∈ N)
      (huC : u ∉ range P.circle) (hvC : v ∉ range P.circle) :
      JoinedIn (W₀ \ range α) u v :=
    joinα u v ⟨hu.1,fun h => huC (hKC h)⟩ ⟨hv.1,fun h => hvC (hKC h)⟩
  have joinL {u v : BoundarySpace} (hu : u ∈ N) (hv : v ∈ N)
      (huC : u ∉ range P.circle) (hvC : v ∉ range P.circle) :
      JoinedIn (W₀ \ range β) u v := by
    have huL : u ∉ range β.symm := by
      rw [Path.symm_range]
      exact fun h => huC (hLC h)
    have hvL : v ∉ range β.symm := by
      rw [Path.symm_range]
      exact fun h => hvC (hLC h)
    simpa only [Path.symm_range] using joinβ u v ⟨hu.2,huL⟩ ⟨hv.2,hvL⟩

  -- This one opposite-side point is fixed before the tested inside pair.
  obtain ⟨z,hzN,hzO⟩ := exists_outside_point_in_open_neighborhood P hp N hN hpN
  have hzC : z ∉ range P.circle := outside_subset_circle_compl P hzO
  let liftPoint (t : BoundarySpace) (htN : t ∈ N) (htC : t ∉ range P.circle) :
      (U₀ ∩ V₀ : Set X₀) :=
    ⟨deletedPoint W₀ p₀ t (hNW₀ htN) (fun he => htC (he.symm ▸ hp)),
      ⟨fun htK => htC (hKC htK),fun htL => htC (hLC htL)⟩⟩
  have project {a b : X₁} (hab : JoinedIn (U₁ ∩ V₁) a b) :
      JoinedIn (W₁ \ range P.circle) a.val.val b.val.val := by
    have h := joinedIn_projected_cover_inter W₁ p₁ (range α) (range β) hab
    simpa only [hcov] using h
  refine ⟨N,hN,hpN,hNW₀.trans (h01.trans inter_subset_left),?_⟩
  intro x y hx hy
  have hxC : x ∉ range P.circle := inside_subset_circle_compl P hx.1
  have hyC : y ∉ range P.circle := inside_subset_circle_compl P hy.1
  let a : (U₀ ∩ V₀ : Set X₀) := liftPoint x hx.2 hxC
  let b : (U₀ ∩ V₀ : Set X₀) := liftPoint y hy.2 hyC
  let c : (U₀ ∩ V₀ : Set X₀) := liftPoint z hzN hzC
  have habU : JoinedIn U₀ a.val b.val :=
    joinedIn_deletedObstacleComplement W₀ p₀ (range α) hpK a.val b.val
      (joinK hx.2 hy.2 hxC hyC)
  have hacU : JoinedIn U₀ a.val c.val :=
    joinedIn_deletedObstacleComplement W₀ p₀ (range α) hpK a.val c.val
      (joinK hx.2 hzN hxC hzC)
  have habV : JoinedIn V₀ a.val b.val :=
    joinedIn_deletedObstacleComplement W₀ p₀ (range β) hpL a.val b.val
      (joinL hx.2 hy.2 hxC hyC)
  have hacV : JoinedIn V₀ a.val c.val :=
    joinedIn_deletedObstacleComplement W₀ p₀ (range β) hpL a.val c.val
      (joinL hx.2 hzN hxC hzC)
  rcases intersection_three_points_after_cyclic_image_joinedIn U₀ V₀ U₁ V₁
    hU₀ hV₀ hcover₀ hU₁ hV₁ hcover₁ f hfU hfV
    (rawWindingMap W₁ hW₁ p₁) himage a b c habU hacU habV hacV with
      hab | hac | hbc
  · have hxy : JoinedIn (W₁ \ range P.circle) x y := project hab
    let γ := hxy.somePath
    have hside : ∀ t, γ t ∈ P.inside :=
      path_in_inside_of_avoiding_circle P γ hx.1 (fun t => (hxy.somePath_mem t).2)
    exact ⟨γ,fun t => ⟨hside t,(hxy.somePath_mem t).1.1⟩⟩
  · have hxz : JoinedIn (W₁ \ range P.circle) x z := project hac
    exact False.elim (not_joinedIn_circle_compl_inside_outside P hx.1 hzO
      (hxz.mono (fun t ht => ht.2)))
  · have hyz : JoinedIn (W₁ \ range P.circle) y z := project hbc
    exact False.elim (not_joinedIn_circle_compl_inside_outside P hy.1 hzO
      (hyz.mono (fun t ht => ht.2)))

/-- Side exchange uses the actual symmetric Cell fields, including both
frontiers and both closures; it adds no topological property. -/
private def swapCell (P : Cell) : Cell where
  circle := P.circle
  embedded := P.embedded
  inside := P.outside
  outside := P.inside
  inside_open := P.outside_open
  outside_open := P.inside_open
  inside_pathConnected := P.outside_pathConnected
  outside_pathConnected := P.inside_pathConnected
  sides_disjoint := P.sides_disjoint.symm
  sides_cover := by rw [union_comm]; exact P.sides_cover
  inside_frontier := P.outside_frontier
  outside_frontier := P.inside_frontier
  inside_closure := P.outside_closure
  outside_closure := P.inside_closure

/-- The same local M0 theorem on the actual outside of the original Cell. -/
theorem exists_outside_controlled_neighborhood (P : Cell) (p : BoundarySpace)
    (hp : p ∈ range P.circle) (W : Set BoundarySpace)
    (hW : IsOpen W) (hpW : p ∈ W) :
    ∃ N : Set BoundarySpace, IsOpen N ∧ p ∈ N ∧ N ⊆ W ∧
      ∀ x y : BoundarySpace, x ∈ P.outside ∩ N → y ∈ P.outside ∩ N →
        JoinedIn (P.outside ∩ W) x y :=
  exists_inside_controlled_neighborhood (swapCell P) p hp W hW hpW

end RauzyN4.R148CellSideLocalM0

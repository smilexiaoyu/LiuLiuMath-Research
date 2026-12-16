import RauzyN4.BingRimPatchCompression
import DifferentialGeometry.Topology.PiecewiseLinear.PlanarBoundaryCollars
import DifferentialGeometry.Topology.PiecewiseLinear.PlanarDiskMove
import DifferentialGeometry.Topology.PiecewiseLinear.Section34PlanarDiskBoundary
import DifferentialGeometry.Topology.PiecewiseLinear.ConvexPolytope
import DifferentialGeometry.Topology.PiecewiseLinear.BallRegularClosed

/-! A prescribed full closed subset and its actual image can be realized
inside a common compact disk. The map fixes the exterior of its interior. -/
noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.BingLocalDiskRealization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

local notation "Plane" => ℝ × ℝ

private theorem linear_coordinates_pl {V Z : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]
    (e : V ≃L[ℝ] Z) : IsPLHomeomorphOn e univ univ := by
  have bij := e.bijective.bijOn_univ
  refine ⟨bij,isPiecewiseAffineOn_of_affine e.toLinearMap.toAffineMap isOpen_univ,
    (isPiecewiseAffineOn_of_affine e.symm.toLinearMap.toAffineMap isOpen_univ).congr fun z hz => ?_⟩
  exact e.injective ((bij.invOn_invFunOn.2 hz).trans (e.apply_symm_apply z).symm)

private theorem inner_disk {B K : Set Plane} (hB : IsPLBall 2 B)
    (hK : IsCompact K) (inside : K ⊆ interior B) :
    ∃ A, IsPLBall 2 A ∧ K ⊆ A ∧ A ⊆ interior B := by
  obtain ⟨q,hq⟩ := hB
  have circle := hq.image_stdSimplexBoundary_eq_frontier_real_prod
  have nh : Kᶜ ∈ 𝓝ˢ[B] (q '' stdSimplexBoundary 2) := by
    apply mem_nhdsSetWithin.mpr
    refine ⟨Kᶜ,hK.isClosed.isOpen_compl,?_,inter_subset_left⟩
    intro x hx hk
    exact (circle.subset hx).2 (inside hk)
  obtain ⟨coll,A,ρ,_,hA,away,hcover,hρ,outer,join,_,_⟩ := hq.exists_disk_boundary_collar nh
  refine ⟨A,hA,fun x hx => ?_,?_⟩
  · have w := hcover.subset (interior_subset (inside hx))
    exact w.resolve_right (fun hc => away hc hx)
  · intro x hx
    have wx := hcover.symm.subset (Or.inl hx)
    by_contra hn
    have front : x ∈ q '' stdSimplexBoundary 2 := circle.symm.subset ⟨subset_closure wx,hn⟩
    have outside := outer x front
    have c : x ∈ coll := outside ▸ hρ.bijOn.mapsTo (show (x,(1:ℝ)) ∈
      (q '' stdSimplexBoundary 2) ×ˢ Icc (0:ℝ) 1 from ⟨front,by simp⟩)
    obtain ⟨⟨z,t⟩,⟨hz,ht⟩,hit⟩ := join.subset ⟨c,hx⟩
    have eq : t = 0 := ht
    subst t
    have pair := hρ.bijOn.injOn (show (z,(0:ℝ)) ∈ (q '' stdSimplexBoundary 2) ×ˢ Icc (0:ℝ) 1
      from ⟨hz,by simp⟩) (show (x,(1:ℝ)) ∈ (q '' stdSimplexBoundary 2) ×ˢ Icc (0:ℝ) 1
      from ⟨front,by simp⟩) (hit.trans outside.symm)
    exact zero_ne_one (congrArg Prod.snd pair)

private theorem plane_disk_move {U A B : Set Plane} (hU : IsOpen U) (hc : IsPreconnected U)
    (hA : IsPLBall 2 A) (hB : IsPLBall 2 B) (hAU : A ⊆ U) (hBU : B ⊆ U) :
    ∃ m : Plane ≃ₜ Plane, IsPLHomeomorphOn m univ univ ∧ EqOn m id Uᶜ ∧ m '' A = B := by
  let e : Plane ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have he : IsPLHomeomorphOn e univ univ := linear_coordinates_pl e
  have a := hA.of_isPLHomeomorphOn (he.restrict hA.isPolyhedron (subset_univ _))
  have b := hB.of_isPLHomeomorphOn (he.restrict hB.isPolyhedron (subset_univ _))
  obtain ⟨g,hg,hfix,him⟩ := exists_isPLHomeomorphOn_map_disk_eqOn_compl a b
    (e.toHomeomorph.isOpenMap U hU) (hc.image e e.continuous.continuousOn) (image_mono hAU) (image_mono hBU)
  let m := (e.toHomeomorph.trans g).trans e.symm.toHomeomorph
  have hinv : IsPLHomeomorphOn e.symm univ univ := linear_coordinates_pl e.symm
  refine ⟨m,(he.trans hg).trans hinv,?_,?_⟩
  · intro x hx
    change e.symm (g (e x)) = x
    have outside : e x ∉ e '' U := fun h => hx ((e.injective.mem_set_image).mp h)
    rw [hfix outside,id_eq,e.symm_apply_apply]
  · change (e.symm ∘ (g ∘ e)) '' A = B
    rw [Set.image_comp,Set.image_comp,him]
    exact e.toEquiv.symm_image_image B

private theorem preserved {U V : Set Plane} {g : Plane ≃ₜ Plane}
    (fixed : EqOn g id Uᶜ) (sub : U ⊆ V) : g '' V = V := by
  have comp : EqOn g id Vᶜ := fixed.mono (compl_subset_compl.mpr sub)
  have eq := g.image_compl Vᶜ
  rw [comp.image_eq,image_id,compl_compl] at eq
  exact eq

/-- If B contains a compact K in its interior, the whole planar disk D
has a PL compression into the interior of B which fixes K pointwise. -/
theorem compress_disk_fixing_compact {D B K : Set Plane} (hD : IsPLBall 2 D)
    (hB : IsPLBall 2 B) (bD : B ⊆ D) (hc : IsCompact K) (inside : K ⊆ interior B) :
    ∃ (e : Plane → Plane) (P : Set Plane), IsPLHomeomorphOn e D P ∧ P ⊆ interior B ∧ EqOn e id K := by
  obtain ⟨A,hA,kA,aB⟩ := inner_disk hB hc inside
  have conn := hB.isConnected_interior_of_finrank (by simp [Module.finrank_prod])
  obtain ⟨z,hz⟩ := conn.nonempty
  obtain ⟨ρ,hρ,ballIn⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  let r := ρ/3
  have hr : 0 < r := by dsimp [r]; positivity
  have wide : ball z (2*r) ⊆ interior B :=
    (ball_subset_ball (by dsimp [r]; linarith : 2*r ≤ ρ)).trans ballIn
  let b := closedBall z (r/2)
  have hb : IsHPolytope b := by
    dsimp [b]
    rw [← closedBall_prod_same z.1 z.2 (r/2),Real.closedBall_eq_Icc,Real.closedBall_eq_Icc]
    exact isHPolytope_Icc.prod isHPolytope_Icc
  have bsmall : b ⊆ ball z r := fun _ hy => (mem_closedBall.mp hy).trans_lt (half_lt_self hr)
  have bin : b ⊆ interior B := bsmall.trans ((ball_subset_ball (by linarith : r ≤ 2*r)).trans wide)
  have bball : IsPLBall 2 b := by
    have nz : (interior b).Nonempty := ⟨z,interior_maximal ball_subset_closedBall isOpen_ball
      (mem_ball_self (half_pos hr))⟩
    simpa [Module.finrank_prod] using hb.isPLBall nz
  obtain ⟨m,hm,mfix,mA⟩ := plane_disk_move isOpen_interior conn.isPreconnected hA bball aB bin
  have mD := preserved mfix (interior_subset.trans bD)
  have mB := preserved mfix (Subset.rfl : interior B ⊆ interior B)
  have smB : m.symm '' interior B = interior B := by
    calc
      m.symm '' interior B = m.symm '' (m '' interior B) := congrArg (Set.image m.symm) mB.symm
      _ = interior B := m.toEquiv.symm_image_image _
  have mDpl := hm.restrict hD.isPolyhedron (subset_univ _)
  rw [mD] at mDpl
  obtain ⟨l,P,hl,pball,lfix⟩ := BingRimPatchCompression.exists_box_compression hD z hr (bD (interior_subset hz))
  have hP : IsPLBall 2 P := hD.of_isPLHomeomorphOn hl
  have hm' := hm.homeomorph_symm.restrict hP.isPolyhedron (subset_univ _)
  refine ⟨m.symm ∘ (l ∘ m),m.symm '' P,(mDpl.trans hl).trans hm',
    (image_mono (pball.trans wide)).trans smB.subset,?_⟩
  intro x hx
  change m.symm (l (m x)) = x
  have mxb : m x ∈ b := mA.subset (mem_image_of_mem m (kA hx))
  rw [lfix ⟨bD (interior_subset (bin mxb)),bsmall mxb⟩,id_eq,m.symm_apply_apply]

/-- The prescribed map is realized pointwise on the entire closed set X
by a PL homeomorphism supported in the interior of B. -/
theorem realize_on_common_disk {D B X : Set Plane} {φ : Plane → Plane} (hD : IsPLBall 2 D)
    (hB : IsPLBall 2 B) (bD : B ⊆ D) (hc : IsCompact (X ∪ φ '' X))
    (inside : X ∪ φ '' X ⊆ interior B) (hφ : IsPLHomeomorphOn φ D D)
    (fixed : EqOn φ id (frontier D)) :
    ∃ g : Plane ≃ₜ Plane, IsPLHomeomorphOn g univ univ ∧ EqOn g φ X ∧
      EqOn g id (interior B)ᶜ ∧ g '' B = B := by
  obtain ⟨e,P,he,pB,efix⟩ := compress_disk_fixing_compact hD hB bD hc inside
  obtain ⟨q,hq⟩ := hD
  obtain ⟨f,hP,_,_,xP,_,hf,agree,boundary⟩ := BingRimPatchCompression.conjugate_on_patch
    hq hφ he pB ((subset_union_left.trans inside).trans (interior_subset.trans bD))
    (fixed.mono hq.image_stdSimplexBoundary_eq_frontier_real_prod.subset)
    (efix.mono subset_union_left) (efix.mono subset_union_right)
  rw [(hq.trans he).image_stdSimplexBoundary_eq_frontier_real_prod] at boundary
  obtain ⟨g,hg,extend,stay⟩ := hf.exists_extension_of_eqOn_frontier hP.isPolyhedron boundary
  have off := stay.mono (compl_subset_compl.mpr pB)
  exact ⟨g,hg,(extend.mono xP).trans agree,off,preserved off interior_subset⟩

end RauzyN4.BingLocalDiskRealization

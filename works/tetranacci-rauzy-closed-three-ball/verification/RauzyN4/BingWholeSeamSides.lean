import RauzyN4.BingWholeSurfaceLevel
import RauzyN4.BingMixedTriangleSections
import DifferentialGeometry.Topology.Connected.SeparatingComponent
import DifferentialGeometry.Topology.FundamentalGroup.Sphere
import DifferentialGeometry.Topology.PiecewiseLinear.SphereSchoenflies
import DifferentialGeometry.Topology.PiecewiseLinear.SphericalCircleBicollar
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap
namespace RauzyN4.BingWholeSeamSides
open BingOriginalSphereRetraction
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

private def stageChart {δ : ℝ} (s : Stage δ) : s.P.space ≃ₜ S2 :=
  let hf := s.pl_sphere.choose_spec
  (hf.homeomorph.symm.trans (Homeomorph.setCongr (simplexBoundary_stdVertices_space 2).symm)).trans
    BingSphereSidePush.standardSphereComplexHomeomorph

private theorem locPath {δ : ℝ} (s : Stage δ) : LocallyPathConnectedSpace s.P.space := by
  let : Fact (Module.finrank ℝ E = 2+1) := ⟨by simp [E]⟩
  let : LocallyPathConnectedSpace S2 := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S2
  exact (stageChart s).isOpenEmbedding.locallyPathConnectedSpace

/-- The two full complementary disks of one circle, ordered by the marked points.
The component equalities concern the complement of this single circle. -/
structure DiskSides {δ : ℝ} (s : Stage δ) (J : Set E) (x y : s.P.space) where
  lower : Set E
  upper : Set E
  lo : (Fin 3 → ℝ) → E
  hi : (Fin 3 → ℝ) → E
  lower_disk : IsPLHomeomorphOn lo (stdSimplex ℝ (Fin 3)) lower
  upper_disk : IsPLHomeomorphOn hi (stdSimplex ℝ (Fin 3)) upper
  lower_rim : lo '' stdSimplexBoundary 2 = J
  upper_rim : hi '' stdSimplexBoundary 2 = J
  covers : lower ∪ upper = s.P.space
  meets : lower ∩ upper = J
  lower_component : connectedComponentIn ((Subtype.val : s.P.space → E) ⁻¹' J)ᶜ x =
    (Subtype.val : s.P.space → E) ⁻¹' upperᶜ
  upper_component : connectedComponentIn ((Subtype.val : s.P.space → E) ⁻¹' J)ᶜ y =
    (Subtype.val : s.P.space → E) ⁻¹' lowerᶜ

private theorem component_of_partition {X : Type*} [TopologicalSpace X] {C U V : Set X} {x : X}
    (h : U ∪ V = Cᶜ) (ho : IsOpen U) (ho' : IsOpen V) (hd : Disjoint U V)
    (hc : IsPreconnected U) (hx : x ∈ U) : connectedComponentIn Cᶜ x = U := by
  have hsub : U ⊆ Cᶜ := subset_union_left.trans h.subset
  apply Subset.antisymm
  · apply isPreconnected_connectedComponentIn.subset_left_of_subset_union ho ho' hd
      ((connectedComponentIn_subset _ _).trans h.symm.subset)
    exact ⟨x,mem_connectedComponentIn (hsub hx),hx⟩
  · exact hc.subset_connectedComponentIn hx hsub

private theorem diskSides_of_separates {δ : ℝ} (s : Stage δ) {J : Set E}
    (hJ : IsPLSphere 1 J) (hs : J ⊆ s.P.space) {H K : Set s.P.space}
    (sep : Separates (Subtype.val ⁻¹' J) H K) {x y : s.P.space} (hx : x ∈ H) (hy : y ∈ K) :
    Nonempty (DiskSides s J x y) := by
  obtain ⟨A,B,a,b,ha,hb,haJ,hbJ,hab,habJ⟩ := exists_isPLBall_pair_of_isPLSphere_two s.pl_sphere hJ hs
  have ballA : IsPLBall 2 A := ⟨a,ha⟩
  have ballB : IsPLBall 2 B := ⟨b,hb⟩
  let v : s.P.space → E := Subtype.val
  let U := v ⁻¹' Bᶜ
  let V := v ⁻¹' Aᶜ
  have hU : IsOpen U := ballB.isPolyhedron.isClosed.isOpen_compl.preimage continuous_subtype_val
  have hV : IsOpen V := ballA.isPolyhedron.isClosed.isOpen_compl.preimage continuous_subtype_val
  have cside {D : Set E} (hD : IsPLBall 2 D) (hDS : D ⊆ s.P.space) : IsPreconnected (v ⁻¹' Dᶜ) := by
    have h := s.pl_sphere.isConnected_sdiff_of_isPLBall_two hD hDS
    have h' := h.preimage_of_isClosedMap Subtype.val_injective
      s.pl_sphere.isPolyhedron.isClosed.isClosedEmbedding_subtypeVal.isClosedMap
      (by simp)
    convert h'.isPreconnected using 1
    ext z
    exact ⟨fun hz => ⟨z.property,hz⟩,fun hz => hz.2⟩
  have hdis : Disjoint U V := by
    apply disjoint_left.mpr
    intro z hu hv
    exact (hab.symm.subset z.property).elim hv hu
  have hcov : U ∪ V = (v ⁻¹' J)ᶜ := by
    ext z
    change (z.val ∉ B ∨ z.val ∉ A) ↔ z.val ∉ J
    rw [← habJ,mem_inter_iff]
    tauto
  have ucomp (z : s.P.space) (hz : z ∈ U) := component_of_partition hcov hU hV hdis
    (cside ballB (subset_union_right.trans hab.subset)) hz
  have vcomp (z : s.P.space) (hz : z ∈ V) := component_of_partition ((union_comm V U).trans hcov) hV hU hdis.symm
    (cside ballA (subset_union_left.trans hab.subset)) hz
  have hxy := sep.not_mem_connectedComponentIn hx hy
  have hxx := hcov.symm.subset (sep.left_subset_compl hx)
  have hyy := hcov.symm.subset (sep.right_subset_compl hy)
  rcases hxx with hu | hv
  · have hyv := hyy.resolve_left (by rwa [ucomp x hu] at hxy)
    exact ⟨⟨A,B,a,b,ha,hb,haJ,hbJ,hab,habJ,ucomp x hu,vcomp y hyv⟩⟩
  · have hyu := hyy.resolve_right (by rwa [vcomp x hv] at hxy)
    exact ⟨⟨B,A,b,a,hb,ha,hbJ,haJ,(union_comm _ _).trans hab,(inter_comm _ _).trans habJ,
      vcomp x hv,ucomp y hyu⟩⟩

/-- One selected full member of the actual level, carrying both closed
complementary disks. The marked sign components can contain other strict points. -/
theorem select_whole_seam {δ : ℝ} (s : Stage δ) (h : C(s.P.space,ℝ)) (r : ℝ)
    (x y : s.P.space) (hx : h x < r) (hy : r < h y)
    (C : Set (Set E)) (hfin : C.Finite) (hd : C.PairwiseDisjoint id)
    (hcir : ∀ J ∈ C, IsPLSphere 1 J)
    (hlevel : ∀ z : s.P.space, h z = r ↔ z.val ∈ ⋃₀ C)
    (hsub : ∀ J ∈ C, J ⊆ s.P.space) :
    ∃ J ∈ C, ∃ W : DiskSides s J x y,
      connectedComponentIn {z | h z < r} x ⊆ (Subtype.val : s.P.space → E) ⁻¹' W.upperᶜ ∧
      connectedComponentIn {z | r < h z} y ⊆ (Subtype.val : s.P.space → E) ⁻¹' W.lowerᶜ ∧
      (∃ a > 0, closedBall x a ⊆ connectedComponentIn {z | h z < r} x) ∧
      (∃ b > 0, closedBall y b ⊆ connectedComponentIn {z | r < h z} y) := by
  classical
  let : SimplyConnectedSpace s.P.space := (stageChart s).toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance
  let : LocallyPathConnectedSpace s.P.space := locPath s
  let : Finite C := hfin.to_subtype
  let v : s.P.space → E := Subtype.val
  let N := {z | h z < r}
  let T := {z | r < h z}
  let L := connectedComponentIn N x
  let R := connectedComponentIn T y
  have hn : IsOpen N := isOpen_lt h.continuous continuous_const
  have ht : IsOpen T := isOpen_lt continuous_const h.continuous
  have hcover : N ∪ T = (⋃ i : C, v ⁻¹' i.val)ᶜ := by
    ext z
    simp only [mem_union,mem_compl_iff,mem_iUnion,mem_preimage]
    change (h z < r ∨ r < h z) ↔ ¬ ∃ i : C, z.val ∈ i.val
    rw [← ne_iff_lt_or_gt,ne_eq,hlevel z]
    simp [Set.mem_sUnion]
  have hsep : Separates (⋃ i : C, v ⁻¹' i.val) L R :=
    ⟨N,T,hn,ht,disjoint_left.mpr (fun z hz hz' => lt_asymm (show h z < r from hz) (show r < h z from hz')),hcover,
      connectedComponentIn_subset _ _,connectedComponentIn_subset _ _⟩
  obtain ⟨j,hj⟩ := exists_separates_of_finite_iUnion (fun _ ho hc => ho.isConnected_iff_isPathConnected.mp hc)
    (fun i : C => v ⁻¹' i.val) (fun i => (hcir _ i.property).isPolyhedron.isClosed.preimage continuous_subtype_val)
    (fun i j hij => (hd i.property j.property (fun heq => hij (Subtype.ext heq))).preimage v)
    (isConnected_connectedComponentIn_iff.mpr hx) (isConnected_connectedComponentIn_iff.mpr hy) hsep
  have hxl : x ∈ L := mem_connectedComponentIn hx
  have hyr : y ∈ R := mem_connectedComponentIn hy
  obtain ⟨W⟩ := diskSides_of_separates s (hcir _ j.property) (hsub _ j.property) hj hxl hyr
  refine ⟨j.val,j.property,W,?_,?_,?_,?_⟩
  · rw [← W.lower_component]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hxl hj.left_subset_compl
  · rw [← W.upper_component]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hyr hj.right_subset_compl
  · exact Metric.nhds_basis_closedBall.mem_iff.mp ((hn.connectedComponentIn).mem_nhds hxl)
  · exact Metric.nhds_basis_closedBall.mem_iff.mp ((ht.connectedComponentIn).mem_nhds hyr)

/-- A true closed PL bicollar of the entire selected circle, inside any given
relative neighborhood and missing every other member of the family. -/
theorem isolated_whole_bicollar {δ : ℝ} (s : Stage δ) {C : Set (Set E)} (hfin : C.Finite)
    (hd : C.PairwiseDisjoint id) (hcir : ∀ J ∈ C, IsPLSphere 1 J)
    {J : Set E} (hj : J ∈ C) (hs : J ⊆ s.P.space) {U : Set E} (hu : U ∈ 𝓝ˢ[s.P.space] J) :
    ∃ (W : Set E) (ρ : E × ℝ → E), IsPolyhedron W ∧ W ⊆ s.P.space ∧ W ⊆ U ∧
      W ∈ 𝓝ˢ[s.P.space] J ∧ IsPLHomeomorphOn ρ (J ×ˢ Icc (-1:ℝ) 1) W ∧
      (∀ x ∈ J, ρ (x,0) = x) ∧ ∀ K ∈ C, K ≠ J → Disjoint W K := by
  classical
  let C' := {i : C // i.val ≠ J}
  let : Finite C := hfin.to_subtype
  let F := ⋃ i : C', (i.val.val : Set E)
  have hF : IsClosed F := isClosed_iUnion_of_finite (fun i : C' => (hcir _ i.val.property).isPolyhedron.isClosed)
  have hav : J ⊆ Fᶜ := by
    intro z hz hzF
    obtain ⟨i,hi⟩ := mem_iUnion.mp hzF
    exact disjoint_left.mp (hd hj i.val.property (Ne.symm i.property)) hz hi
  have hv : Fᶜ ∈ 𝓝ˢ[s.P.space] J :=
    mem_nhdsSetWithin.mpr ⟨_,hF.isOpen_compl,hav,inter_subset_left⟩
  obtain ⟨W,ρ,hp,hW,hsm,hn,home,core⟩ := s.pl_sphere.exists_bicollar_of_isPLSphere_one (hcir _ hj) hs
    (Filter.inter_mem hu hv)
  refine ⟨W,ρ,hp,hW,hsm.trans inter_subset_left,hn,home,core,?_⟩
  intro K hK hne
  exact disjoint_left.mpr fun z hz hzk => (hsm hz).2 (mem_iUnion.mpr ⟨⟨⟨K,hK⟩,hne⟩,hzk⟩)

open BingActualSphereSimplicialMap BingOriginalFineSideFaces BingR148PullbackFaces

/-- A selected component and its complete complementary PL disks on this actual
sphere. Arbitrarily thin closed collars miss every other point of the whole level. -/
structure MarkedLevel {δ : ℝ} {s : Stage δ} {A : AdjacentFaces} {g : C(s.P.space,S2)}
    (D : Approximation s A g) (ℓ : SourceSpace →ₗ[ℝ] ℝ) (r : ℝ) (x y : s.P.space) where
  circle : Set E
  pl : IsPLSphere 1 circle
  on_sphere : circle ⊆ s.P.space
  at_level : ∀ z : s.P.space, z.val ∈ circle → ℓ (D.Q z).val = r
  disks : DiskSides s circle x y
  low_region : connectedComponentIn {z | ℓ (D.Q z).val < r} x ⊆
    (Subtype.val : s.P.space → E) ⁻¹' disks.upperᶜ
  high_region : connectedComponentIn {z | r < ℓ (D.Q z).val} y ⊆
    (Subtype.val : s.P.space → E) ⁻¹' disks.lowerᶜ
  low_ball : ∃ a > 0, closedBall x a ⊆ connectedComponentIn {z | ℓ (D.Q z).val < r} x
  high_ball : ∃ b > 0, closedBall y b ⊆ connectedComponentIn {z | r < ℓ (D.Q z).val} y
  collars : ∀ η > (0:ℝ), ∃ (W : Set E) (ρ : E × ℝ → E), IsPolyhedron W ∧ W ⊆ s.P.space ∧
    W ∈ 𝓝ˢ[s.P.space] circle ∧ IsPLHomeomorphOn ρ (circle ×ˢ Icc (-1:ℝ) 1) W ∧
    (∀ z ∈ circle, ρ (z,0) = z) ∧
    (∀ z : s.P.space, z.val ∈ W → ℓ (D.Q z).val ∈ Ioo (r-η) (r+η)) ∧
    ∀ z : s.P.space, z.val ∈ W → (ℓ (D.Q z).val = r ↔ z.val ∈ circle)

theorem narrow_collar_of_member {δ : ℝ} {s : Stage δ} {A : AdjacentFaces} {g : C(s.P.space,S2)}
    (D : Approximation s A g) (ℓ : SourceSpace →ₗ[ℝ] ℝ) (r : ℝ) (C : Set (Set E))
    (hfin : C.Finite) (hd : C.PairwiseDisjoint id) (hcir : ∀ J ∈ C, IsPLSphere 1 J)
    (hsum : s.P.space ∩ {z | ℓ (simplicialMap D.R D.φ z) = r} = ⋃₀ C)
    (J : Set E) (hj : J ∈ C) (η : ℝ) (hη : 0 < η) :
    ∃ (W : Set E) (ρ : E × ℝ → E), IsPolyhedron W ∧ W ⊆ s.P.space ∧
    W ∈ 𝓝ˢ[s.P.space] J ∧ IsPLHomeomorphOn ρ (J ×ˢ Icc (-1:ℝ) 1) W ∧
    (∀ z ∈ J, ρ (z,0) = z) ∧
    (∀ z : s.P.space, z.val ∈ W → ℓ (D.Q z).val ∈ Ioo (r-η) (r+η)) ∧
    ∀ z : s.P.space, z.val ∈ W → (ℓ (D.Q z).val = r ↔ z.val ∈ J) := by
  let h : C(s.P.space,ℝ) := ⟨fun z => ℓ (D.Q z).val,
    ℓ.continuous_of_finiteDimensional.comp (continuous_subtype_val.comp D.Q.continuous)⟩
  have hl (z : s.P.space) : h z = r ↔ z.val ∈ ⋃₀ C :=
    ⟨fun hz => hsum.subset ⟨z.property,hz⟩,fun hz => (hsum.symm.subset hz).2⟩
  have hs (J : Set E) (hj : J ∈ C) : J ⊆ s.P.space :=
    (subset_sUnion_of_mem hj).trans (hsum.symm.subset.trans inter_subset_left)
  have hJ (z : s.P.space) (hz : z.val ∈ J) : h z = r := (hl z).mpr (mem_sUnion_of_mem hz hj)
  obtain ⟨U,hU,hpre⟩ := isOpen_induced_iff.mp (isOpen_Ioo.preimage h.continuous :
    IsOpen (h ⁻¹' Ioo (r-η) (r+η)))
  have hJU : J ⊆ U := by
    intro z hz
    let z' : s.P.space := ⟨z,hs J hj hz⟩
    have hz' : h z' ∈ Ioo (r-η) (r+η) := by rw [hJ z' hz]; exact ⟨by linarith,by linarith⟩
    exact hpre.symm.subset hz'
  obtain ⟨B,ρ,hp,hBS,hBU,hn,hρ,h0,habs⟩ := isolated_whole_bicollar s hfin hd hcir hj (hs J hj)
    (mem_nhdsSetWithin.mpr ⟨U,hU,hJU,inter_subset_left⟩)
  refine ⟨B,ρ,hp,hBS,hn,hρ,h0,fun z hz => hpre.subset (show z.val ∈ U from hBU hz),?_⟩
  intro z hz
  refine ⟨fun he => ?_,hJ z⟩
  obtain ⟨K,hK,hm⟩ := (hl z).mp he
  by_contra hnot
  exact disjoint_left.mp (habs K hK (fun hKJ => hnot (hKJ ▸ hm))) hz hm

theorem exists_marked_level {δ : ℝ} {s : Stage δ} {A : AdjacentFaces} {g : C(s.P.space,S2)}
    (D : Approximation s A g) (ℓ : SourceSpace →ₗ[ℝ] ℝ) (r : ℝ)
    (hr : ∀ v ∈ D.R.vertices, ℓ (D.φ v) ≠ r)
    (x y : s.P.space) (hx : ℓ (D.Q x).val < r) (hy : r < ℓ (D.Q y).val) :
    Nonempty (MarkedLevel D ℓ r x y) := by
  obtain ⟨C,hfin,hd,hcir,hsum⟩ := BingWholeSurfaceLevel.exists_seam_family D ℓ r hr
  let h : C(s.P.space,ℝ) := ⟨fun z => ℓ (D.Q z).val,
    ℓ.continuous_of_finiteDimensional.comp (continuous_subtype_val.comp D.Q.continuous)⟩
  have hl (z : s.P.space) : h z = r ↔ z.val ∈ ⋃₀ C :=
    ⟨fun hz => hsum.subset ⟨z.property,hz⟩,fun hz => (hsum.symm.subset hz).2⟩
  have hs (J : Set E) (hj : J ∈ C) : J ⊆ s.P.space :=
    (subset_sUnion_of_mem hj).trans (hsum.symm.subset.trans inter_subset_left)
  obtain ⟨J,hj,W,hlo,hhi,ba,bb⟩ := select_whole_seam s h r x y hx hy C hfin hd hcir hl hs
  have hJ (z : s.P.space) (hz : z.val ∈ J) : h z = r := (hl z).mpr (mem_sUnion_of_mem hz hj)
  refine ⟨⟨J,hcir J hj,hs J hj,hJ,W,hlo,hhi,ba,bb,?_⟩⟩
  exact narrow_collar_of_member D ℓ r C hfin hd hcir hsum J hj


private theorem match_halves {X : Type*} {M N U V : Set X} (hd : Disjoint U V)
    (hm : M ⊆ U ∨ M ⊆ V) (hn : N ⊆ U ∨ N ⊆ V)
    (hu : ((M ∪ N) ∩ U).Nonempty) (hv : ((M ∪ N) ∩ V).Nonempty) :
    (M ⊆ U ∧ N ⊆ V) ∨ (N ⊆ U ∧ M ⊆ V) := by
  rcases hm with hm|hm <;> rcases hn with hn|hn
  · obtain ⟨p,hp,hv⟩ := hv
    exact False.elim (disjoint_left.mp hd ((union_subset hm hn) hp) hv)
  · exact Or.inl ⟨hm,hn⟩
  · exact Or.inr ⟨hn,hm⟩
  · obtain ⟨p,hp,hu⟩ := hu
    exact False.elim (disjoint_left.mp hd hu ((union_subset hm hn) hp))

/-- A signed germ belongs to the specified member of the level family.
Its points lie in the actual collar; each sign component is the complete
component of the strict sublevel or superlevel through its point. -/
structure SignedCollar {δ : ℝ} {s : Stage δ} {A : AdjacentFaces} {g : C(s.P.space,S2)}
    (D : Approximation s A g) (ℓ : SourceSpace →ₗ[ℝ] ℝ) (r : ℝ) (J : Set E) (η : ℝ) where
  band : Set E
  ρ : E × ℝ → E
  poly : IsPolyhedron band
  on_sphere : band ⊆ s.P.space
  neighborhood : band ∈ 𝓝ˢ[s.P.space] J
  chart : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1:ℝ) 1) band
  center : ∀ z ∈ J, ρ (z,0) = z
  narrow : ∀ z : s.P.space, z.val ∈ band → ℓ (D.Q z).val ∈ Ioo (r-η) (r+η)
  only_level : ∀ z : s.P.space, z.val ∈ band → (ℓ (D.Q z).val = r ↔ z.val ∈ J)
  x : s.P.space
  y : s.P.space
  lowHalf : Set s.P.space
  highHalf : Set s.P.space
  signed_halves :
    let m := (Subtype.val : s.P.space → E) ⁻¹' (ρ '' (J ×ˢ Ico (-1:ℝ) 0))
    let n := (Subtype.val : s.P.space → E) ⁻¹' (ρ '' (J ×ˢ Ioc (0:ℝ) 1))
    (lowHalf = m ∧ highHalf = n) ∨ (lowHalf = n ∧ highHalf = m)
  low_mem : x ∈ lowHalf
  high_mem : y ∈ highHalf
  disks : DiskSides s J x y
  low_adjacent : lowHalf ⊆ connectedComponentIn {z | ℓ (D.Q z).val < r} x
  high_adjacent : highHalf ⊆ connectedComponentIn {z | r < ℓ (D.Q z).val} y
  low_side : connectedComponentIn {z | ℓ (D.Q z).val < r} x ⊆ (Subtype.val : s.P.space → E) ⁻¹' disks.upperᶜ
  high_side : connectedComponentIn {z | r < ℓ (D.Q z).val} y ⊆ (Subtype.val : s.P.space → E) ⁻¹' disks.lowerᶜ

/-- In the entire closed bicollar the two complete strict pullbacks are the
respective half-collars. This equality includes both outer boundary circles. -/
theorem SignedCollar.strict_preimages {δ : ℝ} {s : Stage δ} {A : AdjacentFaces} {g : C(s.P.space,S2)}
    {D : Approximation s A g} {ℓ : SourceSpace →ₗ[ℝ] ℝ} {r η : ℝ} {J : Set E}
    (W : SignedCollar D ℓ r J η) :
    ((Subtype.val : s.P.space → E) ⁻¹' W.band ∩ {z | ℓ (D.Q z).val < r} = W.lowHalf) ∧
    ((Subtype.val : s.P.space → E) ⁻¹' W.band ∩ {z | r < ℓ (D.Q z).val} = W.highHalf) := by
  let v : s.P.space → E := Subtype.val
  let m := v ⁻¹' (W.ρ '' (J ×ˢ Ico (-1:ℝ) 0))
  let n := v ⁻¹' (W.ρ '' (J ×ˢ Ioc (0:ℝ) 1))
  have hmn : W.lowHalf ∪ W.highHalf = m ∪ n := by
    rcases W.signed_halves with ⟨a,b⟩ | ⟨a,b⟩
    · exact congrArg₂ (· ∪ ·) a b
    · exact (congrArg₂ (· ∪ ·) a b).trans (union_comm _ _)
  have split {z : s.P.space} (hz : z.val ∈ W.band) (hn : ℓ (D.Q z).val ≠ r) :
      z ∈ W.lowHalf ∪ W.highHalf := by
    rw [hmn]
    obtain ⟨⟨q,t⟩,⟨hq,ht⟩,he⟩ := W.chart.bijOn.surjOn hz
    rcases lt_trichotomy t 0 with ht'|heq|ht'
    · exact Or.inl ⟨(q,t),⟨hq,ht.1,ht'⟩,he⟩
    · subst t
      exact False.elim (hn ((W.only_level z hz).mpr (((W.center q hq).symm.trans he) ▸ hq)))
    · exact Or.inr ⟨(q,t),⟨hq,ht',ht.2⟩,he⟩
  have banded {z : s.P.space} (hz : z ∈ W.lowHalf ∪ W.highHalf) : z.val ∈ W.band := by
    rw [hmn] at hz
    rcases hz with ⟨⟨q,t⟩,⟨hq,ht⟩,he⟩ | ⟨⟨q,t⟩,⟨hq,ht⟩,he⟩
    · change W.ρ (q,t) = z.val at he
      rw [← he]
      exact W.chart.bijOn.mapsTo (show (q,t) ∈ J ×ˢ Icc (-1:ℝ) 1 from ⟨hq,ht.1,by linarith [ht.2]⟩)
    · change W.ρ (q,t) = z.val at he
      rw [← he]
      exact W.chart.bijOn.mapsTo (show (q,t) ∈ J ×ˢ Icc (-1:ℝ) 1 from ⟨hq,by linarith [ht.1],ht.2⟩)
  have neg {z : s.P.space} (hz : z ∈ W.lowHalf) : ℓ (D.Q z).val < r := connectedComponentIn_subset {z | ℓ (D.Q z).val < r} W.x (W.low_adjacent hz)
  have pos {z : s.P.space} (hz : z ∈ W.highHalf) : r < ℓ (D.Q z).val := connectedComponentIn_subset {z | r < ℓ (D.Q z).val} W.y (W.high_adjacent hz)
  refine ⟨Subset.antisymm ?_ (fun z hz => ⟨banded (Or.inl hz),neg hz⟩),
    Subset.antisymm ?_ (fun z hz => ⟨banded (Or.inr hz),pos hz⟩)⟩
  · intro z hz
    have h : ℓ (D.Q z).val < r := hz.2
    exact (split hz.1 h.ne).resolve_right (fun hh => lt_asymm h (pos hh))
  · intro z hz
    have h : r < ℓ (D.Q z).val := hz.2
    exact (split hz.1 h.ne').resolve_left (fun hh => lt_asymm h (neg hh))

theorem exists_signed_collar_of_member {δ : ℝ} {s : Stage δ} {A : AdjacentFaces} {g : C(s.P.space,S2)}
    (D : Approximation s A g) (ℓ : SourceSpace →ₗ[ℝ] ℝ) (r : ℝ)
    (hr : ∀ v ∈ D.R.vertices, ℓ (D.φ v) ≠ r) (C : Set (Set E))
    (hfin : C.Finite) (hd : C.PairwiseDisjoint id) (hcir : ∀ J ∈ C, IsPLSphere 1 J)
    (hsum : s.P.space ∩ {z | ℓ (simplicialMap D.R D.φ z) = r} = ⋃₀ C)
    (J : Set E) (hj : J ∈ C) (η : ℝ) (hη : 0 < η) :
    Nonempty (SignedCollar D ℓ r J η) := by
  classical
  obtain ⟨B,ρ,hB,hBS,hn,hρ,h0,hsmall,honly⟩ := narrow_collar_of_member D ℓ r C hfin hd hcir hsum J hj η hη
  have hJS : J ⊆ s.P.space := (subset_sUnion_of_mem hj).trans (hsum.symm.subset.trans inter_subset_left)
  let v : s.P.space → E := Subtype.val
  let half (I : Set ℝ) := v ⁻¹' (ρ '' (J ×ˢ I))
  let M := half (Ico (-1:ℝ) 0)
  let N := half (Ioc (0:ℝ) 1)
  have hmi : Ico (-1:ℝ) 0 ⊆ Icc (-1) 1 := fun t ht => ⟨ht.1,by linarith [ht.2]⟩
  have hni : Ioc (0:ℝ) 1 ⊆ Icc (-1) 1 := fun t ht => ⟨by linarith [ht.1],ht.2⟩
  have halfConn {I : Set ℝ} (hc : IsConnected I) (hs : I ⊆ Icc (-1:ℝ) 1) : IsConnected (half I) := by
    have h := ((hcir J hj).isConnected.prod hc).image ρ
      (hρ.isPiecewiseAffineOn.continuousOn.mono (prod_mono_right hs))
    apply h.preimage_of_isClosedMap Subtype.val_injective s.pl_sphere.isPolyhedron.isClosed.isClosedEmbedding_subtypeVal.isClosedMap
    simpa using ((hρ.bijOn.mapsTo.mono_left (prod_mono_right hs)).image_subset.trans hBS)
  have hM : IsConnected M := halfConn (isConnected_Ico (by norm_num)) hmi
  have hN : IsConnected N := halfConn (isConnected_Ioc (by norm_num)) hni
  have halfSub {I : Set ℝ} (hi : I ⊆ Icc (-1:ℝ) 1) (hnz : 0 ∉ I) :
      half I ⊆ v ⁻¹' (B \ J) := by
    rintro z ⟨⟨q,t⟩,⟨hq,ht⟩,he⟩
    have hqt : (q,t) ∈ J ×ˢ Icc (-1:ℝ) 1 := ⟨hq,hi ht⟩
    refine ⟨he ▸ hρ.bijOn.mapsTo hqt,?_⟩
    intro hz
    have hpair := hρ.bijOn.injOn hqt (show (z.val,(0:ℝ)) ∈ J ×ˢ Icc (-1:ℝ) 1 from ⟨hz,by norm_num⟩)
      (he.trans (h0 z.val hz).symm)
    have heq : t = 0 := congrArg Prod.snd hpair
    exact hnz (heq ▸ ht)
  have hms : M ⊆ v ⁻¹' (B \ J) := halfSub hmi (by simp)
  have hns : N ⊆ v ⁻¹' (B \ J) := halfSub hni (by simp)
  have split : M ∪ N = v ⁻¹' (B \ J) := by
    refine Subset.antisymm (union_subset hms hns) ?_
    rintro z ⟨hz,hzj⟩
    obtain ⟨⟨q,t⟩,⟨hq,ht⟩,he⟩ := hρ.bijOn.surjOn hz
    rcases lt_trichotomy t 0 with ht'|heq|ht'
    · exact Or.inl ⟨(q,t),⟨hq,ht.1,ht'⟩,he⟩
    · subst t
      exact False.elim (hzj (((h0 q hq).symm.trans he) ▸ hq))
    · exact Or.inr ⟨(q,t),⟨hq,ht',ht.2⟩,he⟩
  obtain ⟨O,hO,hJO,hOB⟩ := mem_nhdsSetWithin.mp hn
  obtain ⟨j,hjJ⟩ := (hcir J hj).nonempty
  let p : s.P.space := ⟨j,hJS hjJ⟩
  have hp : ℓ (D.Q p).val = r := (hsum.symm.subset (mem_sUnion_of_mem hjJ hj)).2
  let L := {z : s.P.space | ℓ (D.Q z).val < r}
  let R := {z : s.P.space | r < ℓ (D.Q z).val}
  have hLR : Disjoint L R := disjoint_left.mpr fun z hl hr =>
    lt_asymm (show ℓ (D.Q z).val < r from hl) (show r < ℓ (D.Q z).val from hr)
  have hitSign {T : Set s.P.space} (hc : p ∈ closure T) (hT : ∀ z ∈ T, ℓ (D.Q z).val ≠ r) :
      ((M ∪ N) ∩ T).Nonempty := by
    obtain ⟨z,hzo,hzt⟩ := mem_closure_iff.mp hc (v ⁻¹' O) (hO.preimage continuous_subtype_val) (hJO hjJ)
    have hzb := hOB ⟨hzo,z.property⟩
    exact ⟨z,split.symm.subset ⟨hzb,fun hzj => hT z hzt ((honly z hzb).mpr hzj)⟩,hzt⟩
  have both := BingMixedTriangleSections.level_in_both_closures D ℓ r hr p hp
  have sgn {H : Set s.P.space} (hc : IsConnected H) (hs : H ⊆ v ⁻¹' (B \ J)) : H ⊆ L ∨ H ⊆ R :=
    BingWholeSurfaceLevel.component_sign D ℓ r hc.isPreconnected
      (fun z hz he => (hs hz).2 ((honly z (hs hz).1).mp he))
  have signed := match_halves hLR (sgn hM hms) (sgn hN hns)
    (hitSign both.1 (fun _ hz => ne_of_lt hz)) (hitSign both.2 (fun _ hz => ne_of_gt hz))
  obtain ⟨D₀,D₁,q₀,q₁,hq₀,hq₁,r₀,r₁,hcov,hmeet⟩ :=
    exists_isPLBall_pair_of_isPLSphere_two s.pl_sphere (hcir J hj) hJS
  have b₀ : IsPLBall 2 D₀ := ⟨q₀,hq₀⟩
  have b₁ : IsPLBall 2 D₁ := ⟨q₁,hq₁⟩
  let U := v ⁻¹' D₁ᶜ
  let V := v ⁻¹' D₀ᶜ
  have ou : IsOpen U := b₁.isPolyhedron.isClosed.isOpen_compl.preimage continuous_subtype_val
  have ov : IsOpen V := b₀.isPolyhedron.isClosed.isOpen_compl.preimage continuous_subtype_val
  have duv : Disjoint U V := disjoint_left.mpr fun z hu hv => (hcov.symm.subset z.property).elim hv hu
  have huv : U ∪ V = (v ⁻¹' J)ᶜ := by
    ext z
    change (z.val ∉ D₁ ∨ z.val ∉ D₀) ↔ z.val ∉ J
    rw [← hmeet,mem_inter_iff]
    tauto
  have hitSide {Q : Set E} {q : (Fin 3 → ℝ) → E} (hq : IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) Q)
      (hQS : Q ⊆ s.P.space) (hb : q '' stdSimplexBoundary 2 = J) :
      ((M ∪ N) ∩ (v ⁻¹' Qᶜ)).Nonempty := by
    have hjcl := s.pl_sphere.inter_closure_sdiff_eq_image_stdSimplexBoundary hq hQS
    have hy : j ∈ Q ∩ closure (s.P.space \ Q) := (hjcl.trans hb).symm.subset hjJ
    obtain ⟨z,hzo,hzs,hzq⟩ := mem_closure_iff.mp hy.2 O hO (hJO hjJ)
    have hzb := hOB ⟨hzo,hzs⟩
    exact ⟨⟨z,hzs⟩,split.symm.subset ⟨hzb,fun hzj => hzq (((hjcl.trans hb).symm.subset hzj).1)⟩,hzq⟩
  have dom {H : Set s.P.space} (hc : IsConnected H) (hs : H ⊆ v ⁻¹' (B \ J)) : H ⊆ U ∨ H ⊆ V :=
    hc.isPreconnected.subset_or_subset ou ov duv (fun z hz => huv.symm.subset (hs hz).2)
  have domains := match_halves duv (dom hM hms) (dom hN hns)
    (hitSide hq₁ (subset_union_right.trans hcov.subset) r₁) (hitSide hq₀ (subset_union_left.trans hcov.subset) r₀)
  have make {F G : Set s.P.space} (hm : (F = M ∧ G = N) ∨ (F = N ∧ G = M))
      (hf : IsConnected F) (hg : IsConnected G) (fL : F ⊆ L) (gR : G ⊆ R)
      (sep : Separates (v ⁻¹' J) F G) :
      Nonempty (SignedCollar D ℓ r J η) := by
    obtain ⟨x,hx⟩ := hf.nonempty
    obtain ⟨y,hy⟩ := hg.nonempty
    obtain ⟨W⟩ := diskSides_of_separates s (hcir J hj) hJS sep hx hy
    refine ⟨⟨B,ρ,hB,hBS,hn,hρ,h0,hsmall,honly,x,y,F,G,hm,hx,hy,W,
      hf.isPreconnected.subset_connectedComponentIn hx fL,hg.isPreconnected.subset_connectedComponentIn hy gR,?_,?_⟩⟩
    · rw [← W.lower_component]
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn (fL hx))
        (fun z hz hzj => (ne_of_lt (show ℓ (D.Q z).val < r from connectedComponentIn_subset L x hz))
          (hsum.symm.subset (mem_sUnion_of_mem hzj hj)).2)
    · rw [← W.upper_component]
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn (gR hy))
        (fun z hz hzj => (ne_of_gt (show r < ℓ (D.Q z).val from connectedComponentIn_subset R y hz))
          (hsum.symm.subset (mem_sUnion_of_mem hzj hj)).2)
  have hsep : Separates (v ⁻¹' J) M N := by
    rcases domains with h|h
    · exact ⟨U,V,ou,ov,duv,huv,h.1,h.2⟩
    · exact Separates.symm ⟨U,V,ou,ov,duv,huv,h.1,h.2⟩
  rcases signed with h|h
  · exact make (Or.inl ⟨rfl,rfl⟩) hM hN h.1 h.2 hsep
  · exact make (Or.inr ⟨rfl,rfl⟩) hN hM h.1 h.2 hsep.symm

end RauzyN4.BingWholeSeamSides

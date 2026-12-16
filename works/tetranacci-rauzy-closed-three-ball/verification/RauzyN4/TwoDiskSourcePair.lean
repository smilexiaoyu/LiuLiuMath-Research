import RauzyN4.TwoDiskPlanarSource

/-!
Actual paired source disks for clean seam-circle replacement.  The
first is the literal pullback of the internally selected seam disk.
The second is filled inside the separate planar source of the
original embedded disk.  Its interior is allowed to contain other
intersections with the whole seam.  The boundary-matching map is
extended across the two actual disks by the paid PL boundary theorem.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.TwoDiskSourcePair

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem image_frontier_eq_disk_rim
    {P : Set Plane} {Q : Set E} {f : Plane → E} {r : (Fin 3 → ℝ) → E}
    (hP : IsPLBall 2 P) (hf : IsPLHomeomorphOn f P Q)
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) Q) :
    f '' frontier P = r '' stdSimplexBoundary 2 := by
  classical
  obtain ⟨K, hKfin, hKQ⟩ := (show IsPLBall 2 Q from ⟨r, hr⟩).isPolyhedron.exists_simplicialComplex
  letI : Finite K.faces := hKfin.to_subtype
  have hfK : IsPLHomeomorphOn f P K.space := hKQ.symm ▸ hf
  have hrK : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) K.space := hKQ.symm ▸ hr
  obtain ⟨p, hp⟩ := hP
  calc
    f '' frontier P = (f ∘ p) '' stdSimplexBoundary 2 := by
      simpa only [image_image, Function.comp_def] using
        (congrArg (fun T : Set Plane => f '' T) hp.image_stdSimplexBoundary).symm
    _ = (boundaryComplex 2 K).space :=
      (hp.trans hfK).image_stdSimplexBoundary_eq_boundaryComplex K rfl
    _ = r '' stdSimplexBoundary 2 :=
      (hrK.image_stdSimplexBoundary_eq_boundaryComplex K rfl).symm

structure Data {A B : Set E} (S : TwoDiskPlanarSource.Data A B) (Γ : Set E) where
  firstDisk : Set Plane
  secondDisk : Set Plane
  «match» : Plane → Plane
  first_ball : IsPLBall 2 firstDisk
  second_ball : IsPLBall 2 secondDisk
  first_interior : firstDisk ⊆ interior S.first
  second_interior : secondDisk ⊆ interior S.second
  first_circle_product : IsPLHomeomorphOn S.map (frontier firstDisk) Γ
  second_circle_product : IsPLHomeomorphOn S.map (frontier secondDisk) Γ
  preimage : S.domain ∩ S.map ⁻¹' Γ = frontier firstDisk ∪ frontier secondDisk
  clean : doublePointPreimage S.map S.domain ∩ firstDisk = frontier firstDisk
  match_product : IsPLHomeomorphOn «match» secondDisk firstDisk
  match_boundary : «match» '' frontier secondDisk = frontier firstDisk
  match_values : EqOn S.map (S.map ∘ «match») (frontier secondDisk)

namespace Data

variable {A B Γ : Set E} {S : TwoDiskPlanarSource.Data A B} (P : Data S Γ)

theorem disks_disjoint : Disjoint P.firstDisk P.secondDisk :=
  S.disjoint.mono (P.first_interior.trans interior_subset)
    (P.second_interior.trans interior_subset)

theorem circles_disjoint : Disjoint (frontier P.firstDisk) (frontier P.secondDisk) :=
  P.disks_disjoint.mono P.first_ball.isPolyhedron.isClosed.frontier_subset
    P.second_ball.isPolyhedron.isClosed.frontier_subset

theorem first_in_domain_interior : P.firstDisk ⊆ interior S.domain :=
  P.first_interior.trans (interior_mono subset_union_left)

theorem second_in_domain_interior : P.secondDisk ⊆ interior S.domain :=
  P.second_interior.trans (interior_mono subset_union_right)

theorem rest_closed (hAB : A ∩ B = Γ) :
    IsClosed (doublePointPreimage S.map S.domain \
      (frontier P.firstDisk ∪ frontier P.secondDisk)) := by
  have he : doublePointPreimage S.map S.domain =
      frontier P.firstDisk ∪ frontier P.secondDisk := by
    change S.domain ∩ S.map ⁻¹' doublePointSet S.map S.domain = _
    rw [S.double_locus, hAB]
    exact P.preimage
  rw [he, Set.sdiff_self]
  exact isClosed_empty

end Data

/-- From the actual clean seam disk and the original disk parameter,
produce both source disks and their pointwise boundary pairing.
The second source disk is not assumed clean with respect to the
whole original seam. -/
theorem exists_actual_pair_with_image
    {A B R Γ : Set E} (S : TwoDiskPlanarSource.Data A B)
    {r b : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) R)
    (hRA : R ⊆ A) (hrim : r '' stdSimplexBoundary 2 = Γ)
    (hRint : S.first ∩ S.map ⁻¹' R ⊆ interior S.first)
    (hb : IsPLHomeomorphOn b (stdSimplex ℝ (Fin 3)) B)
    (hΓB : Disjoint Γ (b '' stdSimplexBoundary 2))
    (hAB : A ∩ B = Γ) : ∃ P : Data S Γ, S.map '' P.firstDisk = R := by
  classical
  let g₀ := Function.invFunOn S.map S.first
  let g₁ := Function.invFunOn S.map S.second
  let Q := g₀ '' R
  have hR : IsPLBall 2 R := ⟨r, hr⟩
  have hg₀ : IsPLHomeomorphOn g₀ R Q := S.first_product.symm.restrict hR.isPolyhedron hRA
  have hQ : IsPLBall 2 Q := hR.of_isPLHomeomorphOn hg₀
  have hQfirst : Q ⊆ S.first := by
    rintro x ⟨y, hy, rfl⟩
    exact S.first_product.symm.bijOn.mapsTo (hRA hy)
  have hQint : Q ⊆ interior S.first := by
    rintro x ⟨y, hy, rfl⟩
    have hyR : S.map (g₀ y) ∈ R := by
      rw [S.first_product.bijOn.invOn_invFunOn.2 (hRA hy)]
      exact hy
    exact hRint ⟨S.first_product.symm.bijOn.mapsTo (hRA hy),
      hyR⟩
  have hmapQ : IsPLHomeomorphOn S.map Q R := by
    have hh := S.first_product.restrict hQ.isPolyhedron hQfirst
    have himage : S.map '' Q = R := by
      change S.map '' (g₀ '' R) = R
      rw [image_image]
      exact (show EqOn (S.map ∘ g₀) id R from fun y hy =>
        S.first_product.bijOn.invOn_invFunOn.2 (hRA hy)).image_eq.trans (image_id R)
    rwa [himage] at hh
  have hQrim : S.map '' frontier Q = Γ :=
    (image_frontier_eq_disk_rim hQ hmapQ hr).trans hrim
  have hQfrontfirst : frontier Q ⊆ S.first :=
    hQ.isPolyhedron.isClosed.frontier_subset.trans hQfirst
  have hfQrim : IsPLHomeomorphOn S.map (frontier Q) Γ := by
    have hh := S.first_product.restrict hQ.isPLSphere_frontier.isPolyhedron hQfrontfirst
    rwa [hQrim] at hh
  have hpreQ : S.first ∩ S.map ⁻¹' Γ = frontier Q := by
    apply Subset.antisymm
    · rintro x ⟨hx, hxΓ⟩
      obtain ⟨y, hy, hyx⟩ := hfQrim.bijOn.surjOn hxΓ
      exact (S.first_product.bijOn.injOn (hQfrontfirst hy) hx hyx) ▸ hy
    · intro x hx
      exact ⟨hQfrontfirst hx, hfQrim.bijOn.mapsTo hx⟩
  have hΓ : IsPLSphere 1 Γ := hrim ▸ hr.isPLSphere_image_stdSimplexBoundary
  have hΓsubB : Γ ⊆ B := hAB.symm.subset.trans inter_subset_right
  let T := g₁ '' Γ
  have hg₁ : IsPLHomeomorphOn g₁ Γ T :=
    S.second_product.symm.restrict hΓ.isPolyhedron hΓsubB
  have hT : IsPLSphere 1 T := hΓ.of_isPLHomeomorphOn hg₁
  have hTsecond : T ⊆ S.second := by
    rintro x ⟨y, hy, rfl⟩
    exact S.second_product.symm.bijOn.mapsTo (hΓsubB hy)
  have hTimage : S.map '' T = Γ := by
    change S.map '' (g₁ '' Γ) = Γ
    rw [image_image]
    exact (show EqOn (S.map ∘ g₁) id Γ from fun y hy =>
      S.second_product.bijOn.invOn_invFunOn.2 (hΓsubB hy)).image_eq.trans (image_id Γ)
  have hfrB : S.map '' frontier S.second = b '' stdSimplexBoundary 2 :=
    image_frontier_eq_disk_rim S.second_ball S.second_product hb
  have hTint : T ⊆ interior S.second := by
    intro x hxT
    apply (mem_interior_iff_notMem_frontier (hTsecond hxT)).mpr
    intro hxfr
    exact disjoint_left.mp hΓB (hTimage.subset (mem_image_of_mem S.map hxT))
      (hfrB.subset (mem_image_of_mem S.map hxfr))
  obtain ⟨F, hF, hFrim, -⟩ := isPLBall_of_isPLSphere_one hT
  have hFint : F ⊆ interior S.second :=
    isPLBall_subset_interior_of_frontier_subset_interior hF S.second_ball (hFrim.symm ▸ hTint)
  have hFfrontsecond : frontier F ⊆ S.second :=
    hFrim.subset.trans hTsecond
  have hfFrim : IsPLHomeomorphOn S.map (frontier F) Γ := by
    have hh := S.second_product.restrict hF.isPLSphere_frontier.isPolyhedron hFfrontsecond
    have himage : S.map '' frontier F = Γ := by rw [hFrim, hTimage]
    simpa only [himage] using hh
  have hpreF : S.second ∩ S.map ⁻¹' Γ = frontier F := by
    apply Subset.antisymm
    · rintro x ⟨hx, hxΓ⟩
      obtain ⟨y, hy, hyx⟩ := hfFrim.bijOn.surjOn hxΓ
      exact (S.second_product.bijOn.injOn (hFfrontsecond hy) hx hyx) ▸ hy
    · intro x hx
      exact ⟨hFfrontsecond hx, hfFrim.bijOn.mapsTo hx⟩
  have hpre : S.domain ∩ S.map ⁻¹' Γ = frontier Q ∪ frontier F := by
    rw [TwoDiskPlanarSource.Data.domain, union_inter_distrib_right, hpreQ, hpreF]
  have hdpp : doublePointPreimage S.map S.domain = frontier Q ∪ frontier F := by
    change S.domain ∩ S.map ⁻¹' doublePointSet S.map S.domain = _
    rw [S.double_locus, hAB]
    exact hpre
  have hclean : doublePointPreimage S.map S.domain ∩ Q = frontier Q := by
    rw [hdpp]
    apply Subset.antisymm
    · rintro x ⟨hx | hx, hxQ⟩
      · exact hx
      · exact False.elim (disjoint_left.mp S.disjoint (hQfirst hxQ) (hFfrontsecond hx))
    · intro x hx
      exact ⟨Or.inl hx, hQ.isPolyhedron.isClosed.frontier_subset hx⟩
  let k₀ : Plane → Plane := Function.invFunOn S.map (frontier Q) ∘ S.map
  have hk₀ : IsPLHomeomorphOn k₀ (frontier F) (frontier Q) := hfFrim.trans hfQrim.symm
  have hkvalue : ∀ x ∈ frontier F, S.map (k₀ x) = S.map x :=
    fun x hx => hfQrim.bijOn.invOn_invFunOn.2 (hfFrim.bijOn.mapsTo hx)
  obtain ⟨k, hk, hkfix⟩ := exists_isPLHomeomorphOn_of_frontier hF hQ hk₀
  have hkboundary : k '' frontier F = frontier Q := by
    rw [hkfix.image_eq]
    exact hk₀.image_eq
  have hkcompat : EqOn S.map (S.map ∘ k) (frontier F) := by
    intro x hx
    change S.map x = S.map (k x)
    rw [hkfix hx]
    exact (hkvalue x hx).symm
  exact ⟨⟨Q, F, k, hQ, hF, hQint, hFint, hfQrim, hfFrim,
    hpre, hclean, hk, hkboundary, hkcompat⟩, hmapQ.image_eq⟩

theorem exists_actual_pair
    {A B R Γ : Set E} (S : TwoDiskPlanarSource.Data A B)
    {r b : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) R)
    (hRA : R ⊆ A) (hrim : r '' stdSimplexBoundary 2 = Γ)
    (hRint : S.first ∩ S.map ⁻¹' R ⊆ interior S.first)
    (hb : IsPLHomeomorphOn b (stdSimplex ℝ (Fin 3)) B)
    (hΓB : Disjoint Γ (b '' stdSimplexBoundary 2))
    (hAB : A ∩ B = Γ) : Nonempty (Data S Γ) := by
  obtain ⟨P, -⟩ := exists_actual_pair_with_image S hr hRA hrim hRint hb hΓB hAB
  exact ⟨P⟩

end RauzyN4.TwoDiskSourcePair

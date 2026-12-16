import RauzyN4.ChiZeroCircleAnnulus
import RauzyN4.RootSurfaceCollar

/-!
Push the interior of the actual boundary-surface annulus along its PL
collar, preserving its PL embedding and both end values.  The boundary
carrier is intrinsic, so the result applies to finite PL complexes in
arbitrary ambient dimension as well as actual three-dimensional slabs.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ChiZeroCircleAnnulus

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {S : Type*} {E : Type}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem tent_isPiecewiseAffineOn :
    IsPiecewiseAffineOn (fun t : ℝ => min t (1 - t)) (Icc (0 : ℝ) 1) := by
  have hL : IsPiecewiseAffineOn (id : ℝ → ℝ) (Icc (0 : ℝ) (1 / 2)) :=
    isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id.isPiecewiseAffineOn
  have hR : IsPiecewiseAffineOn (fun t : ℝ => 1 - t) (Icc (1 / 2 : ℝ) 1) := by
    have h := isPiecewiseAffineOn_of_affine_of_isHPolytope (P := Icc (1 / 2 : ℝ) 1)
      ((-1 : ℝ) • AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ 1) isHPolytope_Icc
    exact h.congr (by intro t _; change 1 - t = -1 * t + 1; ring)
  have hEq : EqOn (id : ℝ → ℝ) (fun t : ℝ => 1 - t)
      (Icc (0 : ℝ) (1 / 2) ∩ Icc (1 / 2 : ℝ) 1) := by
    intro t ht
    change t = 1 - t
    linarith [ht.1.2, ht.2.1]
  have h := hL.piecewise_of_isClosed hR isClosed_Icc isClosed_Icc hEq
  have hcover : Icc (0 : ℝ) (1 / 2) ∪ Icc (1 / 2 : ℝ) 1 = Icc (0 : ℝ) 1 := by
    ext t
    constructor
    · rintro (ht | ht) <;> constructor <;> linarith [ht.1, ht.2]
    · intro ht
      by_cases hhalf : t ≤ 1 / 2
      · exact Or.inl ⟨ht.1, hhalf⟩
      · exact Or.inr ⟨(not_le.mp hhalf).le, ht.2⟩
  rw [hcover] at h
  apply h.congr
  intro t ht
  simp only [Set.piecewise]
  split_ifs with hhalf
  · exact min_eq_left (by linarith [hhalf.2])
  · exact min_eq_right (by
      have hgt : (1 / 2 : ℝ) < t := not_le.mp (fun hle => hhalf ⟨ht.1, hle⟩)
      linarith)

/-- The graph of a PL height over an embedded annulus stays embedded;
the collar moves precisely its interior off the boundary carrier. -/
theorem exists_relative_pl_embedding_of_boundary_annulus
    {B : Set S} (hB : IsPolyhedron B)
    {N Bd C A₀ : Set E} {h : S × ℝ → E}
    (hh : IsPLHomeomorphOn h (B ×ˢ Icc (0 : ℝ) 1) A₀)
    (hA₀ : A₀ ⊆ Bd) {ρ : E × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ (Bd ×ˢ Icc (0 : ℝ) 1) C)
    (hCN : C ⊆ N) (hρ0 : ∀ x ∈ Bd, ρ (x, 0) = x)
    (hρpos : MapsTo ρ (Bd ×ˢ Ioc (0 : ℝ) 1) (N \ Bd)) :
    ∃ (A : Set E) (k : S × ℝ → E),
      IsPLHomeomorphOn k (B ×ˢ Icc (0 : ℝ) 1) A ∧ A ⊆ N ∧
      (∀ z ∈ B, k (z, 0) = h (z, 0)) ∧
      (∀ z ∈ B, k (z, 1) = h (z, 1)) ∧
      (∀ p ∈ B ×ˢ Icc (0 : ℝ) 1, k p ∈ Bd ↔ p.2 = 0 ∨ p.2 = 1) := by
  let P : Set (S × ℝ) := B ×ˢ Icc (0 : ℝ) 1
  let G : S × ℝ → E × ℝ := fun p => (h p, min p.2 (1 - p.2))
  let k : S × ℝ → E := ρ ∘ G
  have hP : IsPolyhedron P := hB.prod isHPolytope_Icc.isPolyhedron
  have htime : IsPiecewiseAffineOn (Prod.snd : S × ℝ → ℝ) P := by
    have hall : IsPiecewiseAffineOn (Prod.snd : S × ℝ → ℝ) (univ : Set (S × ℝ)) :=
      isPiecewiseAffineOn_of_affine (LinearMap.snd ℝ S ℝ).toAffineMap isOpen_univ
    exact hall.mono_of_isPolyhedron hP (subset_univ _)
  have hheight : IsPiecewiseAffineOn (fun p : S × ℝ => min p.2 (1 - p.2)) P :=
    (tent_isPiecewiseAffineOn.comp htime).mono_of_isPolyhedron hP (fun p hp => ⟨hp, hp.2⟩)
  have hGpl : IsPiecewiseAffineOn G P := hh.isPiecewiseAffineOn.prod_mk hheight
  have hGinj : InjOn G P := by
    intro p hp q hq hpq
    exact hh.bijOn.injOn hp hq (congrArg Prod.fst hpq)
  have hGmap : MapsTo G P (Bd ×ˢ Icc (0 : ℝ) 1) := by
    intro p hp
    refine ⟨hA₀ (hh.bijOn.mapsTo hp), ?_⟩
    exact ⟨le_min hp.2.1 (sub_nonneg.mpr hp.2.2), (min_le_left _ _).trans hp.2.2⟩
  have hGhomeo : IsPLHomeomorphOn G P (G '' P) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hP hGpl hGinj.bijOn_image
  have hGpoly : IsPolyhedron (G '' P) := hP.image_of_isPiecewiseAffineOn hGpl hGinj
  have hGsub : G '' P ⊆ Bd ×ˢ Icc (0 : ℝ) 1 := image_subset_iff.mpr hGmap
  have hk : IsPLHomeomorphOn k P (ρ '' (G '' P)) := hGhomeo.trans (hρ.restrict hGpoly hGsub)
  refine ⟨ρ '' (G '' P), k, hk, ?_, ?_, ?_, ?_⟩
  · rintro y ⟨p, hp, rfl⟩
    exact hCN (hρ.bijOn.mapsTo (hGsub hp))
  · intro z hz
    have hzBd : h (z, 0) ∈ Bd := hA₀ (hh.bijOn.mapsTo ⟨hz, by norm_num⟩)
    change ρ (h (z, 0), min (0 : ℝ) (1 - 0)) = h (z, 0)
    norm_num
    exact hρ0 _ hzBd
  · intro z hz
    have hzBd : h (z, 1) ∈ Bd := hA₀ (hh.bijOn.mapsTo ⟨hz, by norm_num⟩)
    change ρ (h (z, 1), min (1 : ℝ) (1 - 1)) = h (z, 1)
    norm_num
    exact hρ0 _ hzBd
  · intro p hp
    have hpBd : h p ∈ Bd := hA₀ (hh.bijOn.mapsTo hp)
    constructor
    · intro hkBd
      by_contra hn
      have ht0 : 0 < p.2 := by
        by_contra ht
        exact hn (Or.inl (le_antisymm (le_of_not_gt ht) hp.2.1))
      have ht1 : p.2 < 1 := by
        by_contra ht
        exact hn (Or.inr (le_antisymm hp.2.2 (le_of_not_gt ht)))
      have hpos : 0 < min p.2 (1 - p.2) := lt_min ht0 (sub_pos.mpr ht1)
      exact (hρpos ⟨hpBd, hpos, (min_le_left _ _).trans hp.2.2⟩).2 hkBd
    · rintro (ht | ht)
      · change ρ (h p, min p.2 (1 - p.2)) ∈ Bd
        rw [ht]
        norm_num
        rwa [hρ0 _ hpBd]
      · change ρ (h p, min p.2 (1 - p.2)) ∈ Bd
        rw [ht]
        norm_num
        rwa [hρ0 _ hpBd]

private theorem stdCircle_polyhedron' : IsPolyhedron (stdSimplexBoundary 2) := by
  let _ : Finite (simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)).faces :=
    (simplexBoundary_faces_finite _ _).to_subtype
  rw [← simplexBoundary_stdVertices_space 1]
  exact isPolyhedron_space _

/-- The two actual essential circles in the boundary component produce
an embedded relative PL annulus in the same collared carrier. -/
theorem exists_relative_annulus_of_disjoint_essential_circles
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hconn : IsConnected K.space)
    (hor : IsOrientable 2 K) (hχ : eulerChar K = 0)
    {J L : Set E} (hJ : IsPLSphere 1 J) (hL : IsPLSphere 1 L)
    (hJK : J ⊆ K.space) (hLK : L ⊆ K.space) (hJL : Disjoint J L)
    (hJess : ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ K.space ∧
        r '' stdSimplexBoundary 2 = J)
    (hLess : ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ K.space ∧
        r '' stdSimplexBoundary 2 = L)
    {γ : (Fin 3 → ℝ) → E} (hγ : IsPLHomeomorphOn γ (stdSimplexBoundary 2) J)
    {N Bd C : Set E} (hKBd : K.space ⊆ Bd) {ρ : E × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ (Bd ×ˢ Icc (0 : ℝ) 1) C)
    (hCN : C ⊆ N) (hρ0 : ∀ x ∈ Bd, ρ (x, 0) = x)
    (hρpos : MapsTo ρ (Bd ×ˢ Ioc (0 : ℝ) 1) (N \ Bd)) :
    ∃ (A : Set E) (k : (Fin 3 → ℝ) × ℝ → E),
      IsPLHomeomorphOn k (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) A ∧
      A ⊆ N ∧ k '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}) = L ∧
      (∀ z ∈ stdSimplexBoundary 2, k (z, 1) = γ z) ∧
      (∀ p ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1,
        k p ∈ Bd ↔ p.2 = 0 ∨ p.2 = 1) := by
  obtain ⟨A₀, h, hh, hA₀K, hh0, hh1⟩ :=
    exists_marked_annulus_of_disjoint_essential_circles K hK hconn hor hχ
      hJ hL hJK hLK hJL hJess hLess hγ
  obtain ⟨A, k, hk, hAN, hk0, hk1, hkBd⟩ :=
    exists_relative_pl_embedding_of_boundary_annulus stdCircle_polyhedron' hh
      (hA₀K.trans hKBd) hρ hCN hρ0 hρpos
  refine ⟨A, k, hk, hAN, ?_, fun z hz => (hk1 z hz).trans (hh1 z hz), hkBd⟩
  rw [← hh0]
  apply image_congr
  rintro ⟨z, t⟩ ⟨hz, rfl⟩
  exact hk0 z hz

/-- The actual finite three-manifold supplies its own collar.  Thus
the final consumer assumes only its finite PL geometry and the two
essential circles in the indicated Euler-zero boundary component. -/
theorem exists_relative_annulus_in_finite_three_manifold
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hconn : IsConnected K.space)
    (hor : IsOrientable 2 K) (hχ : eulerChar K = 0)
    (hKBd : K.space ⊆ (boundaryComplex 3 N).space)
    {J L : Set E} (hJ : IsPLSphere 1 J) (hL : IsPLSphere 1 L)
    (hJK : J ⊆ K.space) (hLK : L ⊆ K.space) (hJL : Disjoint J L)
    (hJess : ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ K.space ∧
        r '' stdSimplexBoundary 2 = J)
    (hLess : ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ K.space ∧
        r '' stdSimplexBoundary 2 = L)
    {γ : (Fin 3 → ℝ) → E} (hγ : IsPLHomeomorphOn γ (stdSimplexBoundary 2) J) :
    ∃ (A : Set E) (k : (Fin 3 → ℝ) × ℝ → E),
      IsPLHomeomorphOn k (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) A ∧
      A ⊆ N.space ∧ k '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}) = L ∧
      (∀ z ∈ stdSimplexBoundary 2, k (z, 1) = γ z) ∧
      (∀ p ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1,
        k p ∈ (boundaryComplex 3 N).space ↔ p.2 = 0 ∨ p.2 = 1) := by
  obtain ⟨C, ρ, _, hCN, _, hρ, hρ0, _, hρpos⟩ := hN.exists_collar N
  exact exists_relative_annulus_of_disjoint_essential_circles K hK hconn hor hχ
    hJ hL hJK hLK hJL hJess hLess hγ hKBd hρ hCN hρ0 hρpos

end RauzyN4.ChiZeroCircleAnnulus

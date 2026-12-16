import RauzyN4.FiniteSurfaceMap

/-!
Actual source bicollars of two disjoint disk boundaries in an arbitrary
finite planar surface.  The auxiliary enclosing simplex is used only to
construct a collar confined to the original source interior.
Adapted from paid PinnedVendorUnit388 (DifferentialGeometry contributors,
Apache 2.0).  No disk structure on the whole source is assumed.
-/
noncomputable section
open Set Topology Classical Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularCleanDiskCollar
open AnnularNormalization
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

universe u
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual bicollar retains both disk sides and the exact preimage
of the selected double branch. -/
def IsCleanTwoSidedDiskCollar
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (D : FiniteSurfaceMap M) (Γ : Set M) (J Q C : Set Plane)
    (ρ : Plane × ℝ → Plane) : Prop :=
  D.domain ∩ (⇑D) ⁻¹' Γ = J ∧
  IsPolyhedron C ∧ C ⊆ interior D.domain ∧ J ⊆ C ∧
  (∀ x ∈ J, C ∈ 𝓝 x) ∧
  IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) C ∧
  (∀ x ∈ J, ρ (x, 0) = x) ∧
  doublePointPreimage (⇑D) D.domain ∩ C = J ∧
  C ∩ Q = ρ '' (J ×ˢ Icc (0 : ℝ) 1) ∧
  C \ interior Q = ρ '' (J ×ˢ Icc (-1 : ℝ) 0) ∧
  IsPLHomeomorphOn ρ (J ×ˢ Icc (0 : ℝ) 1) (C ∩ Q) ∧
  IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 0) (C \ interior Q) ∧
  (⇑D) '' (C ∩ Q) ∩ doublePointSet (⇑D) D.domain = (⇑D) '' J

private theorem exists_twoSidedCollar_in_interior {P Q G : Set Plane}
    (hP : IsPolyhedron P) (hQ : IsPLBall 2 Q) (hJP : frontier Q ⊆ interior P)
    (hG : IsOpen G) (hJG : frontier Q ⊆ G) :
    ∃ (W : Set Plane) (ρ : Plane × ℝ → Plane),
      IsPolyhedron W ∧ W ⊆ G ∩ interior P ∧ (∀ x ∈ frontier Q, W ∈ 𝓝 x) ∧
        IsPLHomeomorphOn ρ (frontier Q ×ˢ Icc (-1 : ℝ) 1) W ∧
          (∀ x ∈ frontier Q, ρ (x, 0) = x) ∧
            W ∩ Q = ρ '' (frontier Q ×ˢ Icc (0 : ℝ) 1) ∧
              W \ interior Q = ρ '' (frontier Q ×ˢ Icc (-1 : ℝ) 0) := by
  obtain ⟨Z, hZ, hZcard, hPZ⟩ := exists_affineIndependent_openSimplex_superset
    2 (by simp) hP.isCompact.isBounded
  have hball : IsPLBall 2 (convexHull ℝ (Z : Set Plane)) :=
    isPLBall_convexHull_of_affineIndependent Z hZ hZcard
  have hInt : interior (convexHull ℝ (Z : Set Plane)) = openSimplex Z :=
    interior_convexHull_eq_openSimplex hZ (by simpa using hZcard)
  obtain ⟨W, ρ, hWpoly, hWsub, hWnhds, hρ, hρ0, hWin, hWout⟩ :=
    exists_twoSidedCollar_of_frontier_eq (G := G ∩ interior P) hball hQ
      (fun x hx => by rw [hInt]; exact hPZ (interior_subset (hJP hx)))
      (hG.inter isOpen_interior) (fun x hx => ⟨hJG hx, hJP hx⟩)
  exact ⟨W, ρ, hWpoly, fun x hx => (hWsub hx).1, hWnhds, hρ, hρ0, hWin, hWout⟩

private theorem interior_union_eq_of_isClosed_of_disjoint {X : Type*} [TopologicalSpace X]
    {Q E : Set X} (hQ : IsClosed Q) (hE : IsClosed E) (hQE : Disjoint Q E) :
    interior (Q ∪ E) = interior Q ∪ interior E := by
  apply Subset.antisymm
  · intro x hx
    rcases interior_subset hx with hxQ | hxE
    · have hxE : x ∉ E := Set.disjoint_left.mp hQE hxQ
      have hsub : interior (Q ∪ E) ∩ Eᶜ ⊆ Q := by
        rintro y ⟨hy, hyE⟩
        rcases interior_subset hy with hyQ | hyE'
        · exact hyQ
        · exact absurd hyE' hyE
      exact Or.inl (interior_maximal hsub (isOpen_interior.inter hE.isOpen_compl) ⟨hx, hxE⟩)
    · have hxQ : x ∉ Q := fun hxQ => Set.disjoint_left.mp hQE hxQ hxE
      have hsub : interior (Q ∪ E) ∩ Qᶜ ⊆ E := by
        rintro y ⟨hy, hyQ⟩
        rcases interior_subset hy with hyQ' | hyE
        · exact absurd hyQ' hyQ
        · exact hyE
      exact Or.inr (interior_maximal hsub (isOpen_interior.inter hQ.isOpen_compl) ⟨hx, hxQ⟩)
  · exact union_subset (interior_mono subset_union_left) (interior_mono subset_union_right)

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The actual collar follows from the two disks and closed complementary
source double preimage.  No geometric collar witness is supplied. -/
theorem exists_clean_two_sided_disk_collar
    (D : FiniteSurfaceMap M) {Γ : Set M} {J T Q E : Set Plane}
    (hΓdouble : Γ ⊆ doublePointSet (⇑D) D.domain)
    (hpre : D.domain ∩ (⇑D) ⁻¹' Γ = J ∪ T)
    (hrestclosed : IsClosed (doublePointPreimage (⇑D) D.domain \ (J ∪ T)))
    (hQ : IsPLBall 2 Q) (hQint : Q ⊆ interior D.domain) (hfrontQ : frontier Q = J)
    (hE : IsPLBall 2 E) (hEint : E ⊆ interior D.domain) (hfrontE : frontier E = T)
    (hdisjoint : Disjoint Q E) :
    ∃ (C : Set Plane) (ρ : Plane × ℝ → Plane),
      IsCleanTwoSidedDiskCollar D Γ (J ∪ T) (Q ∪ E) C ρ ∧
        Disjoint (ρ '' (J ×ˢ Icc (-1 : ℝ) 1)) E ∧
        Disjoint (ρ '' (T ×ˢ Icc (-1 : ℝ) 1)) Q := by
  classical
  subst hfrontQ hfrontE
  have hQclosed : IsClosed Q := hQ.isPolyhedron.isCompact.isClosed
  have hEclosed : IsClosed E := hE.isPolyhedron.isCompact.isClosed
  have hJQ : frontier Q ⊆ Q := hQclosed.frontier_subset
  have hTE : frontier E ⊆ E := hEclosed.frontier_subset
  have hJT : Disjoint (frontier Q) (frontier E) := hdisjoint.mono hJQ hTE
  have hJpoly : IsPolyhedron (frontier Q) := hQ.isPLSphere_frontier.isPolyhedron
  have hTpoly : IsPolyhedron (frontier E) := hE.isPLSphere_frontier.isPolyhedron
  have hint : frontier Q ∪ frontier E ⊆ interior D.domain :=
    union_subset (hJQ.trans hQint) (hTE.trans hEint)
  have hJTdpp : frontier Q ∪ frontier E ⊆ doublePointPreimage D D.domain := by
    intro x hx
    have hxpre := hpre.symm.subset hx
    exact ⟨hxpre.1, hΓdouble hxpre.2⟩
  have hrestJ : doublePointPreimage D D.domain \ frontier Q =
      frontier E ∪ (doublePointPreimage D D.domain \ (frontier Q ∪ frontier E)) := by
    ext x
    constructor
    · rintro ⟨hx, hxJ⟩
      by_cases hxT : x ∈ frontier E
      · exact Or.inl hxT
      · exact Or.inr ⟨hx, fun h => h.elim hxJ hxT⟩
    · rintro (hxT | ⟨hx, hxJT⟩)
      · exact ⟨hJTdpp (Or.inr hxT), fun hxJ => Set.disjoint_left.mp hJT hxJ hxT⟩
      · exact ⟨hx, fun hxJ => hxJT (Or.inl hxJ)⟩
  have hrestT : doublePointPreimage D D.domain \ frontier E =
      frontier Q ∪ (doublePointPreimage D D.domain \ (frontier Q ∪ frontier E)) := by
    ext x
    constructor
    · rintro ⟨hx, hxT⟩
      by_cases hxJ : x ∈ frontier Q
      · exact Or.inl hxJ
      · exact Or.inr ⟨hx, fun h => h.elim hxJ hxT⟩
    · rintro (hxJ | ⟨hx, hxJT⟩)
      · exact ⟨hJTdpp (Or.inl hxJ), fun hxT => Set.disjoint_left.mp hJT hxJ hxT⟩
      · exact ⟨hx, fun hxT => hxJT (Or.inr hxT)⟩
  have hrestJclosed : IsClosed (doublePointPreimage D D.domain \ frontier Q) := by
    rw [hrestJ]
    exact hTpoly.isCompact.isClosed.union hrestclosed
  have hrestTclosed : IsClosed (doublePointPreimage D D.domain \ frontier E) := by
    rw [hrestT]
    exact hJpoly.isCompact.isClosed.union hrestclosed
  obtain ⟨U₁, U₂, hU₁, hU₂, hJU₁, hTU₂, hU₁₂⟩ :=
    SeparatedNhds.of_isCompact_isCompact hJpoly.isCompact hTpoly.isCompact hJT
  obtain ⟨WJ, ρJ, hWJpoly, hWJsub, hWJnhd, hρJ, hρJ0, hWJQ, hWJout⟩ :=
    exists_twoSidedCollar_in_interior
      (G := U₁ ∩ (doublePointPreimage D D.domain \ frontier Q)ᶜ ∩ Eᶜ)
      D.domainData.isPolyhedron hQ (fun x hx => hint (Or.inl hx))
      ((hU₁.inter hrestJclosed.isOpen_compl).inter hEclosed.isOpen_compl)
      (fun x hx =>
        ⟨⟨hJU₁ hx, fun h => h.2 hx⟩, fun hxE => Set.disjoint_left.mp hdisjoint (hJQ hx) hxE⟩)
  obtain ⟨WT, ρT, hWTpoly, hWTsub, hWTnhd, hρT, hρT0, hWTE, hWTout⟩ :=
    exists_twoSidedCollar_in_interior
      (G := U₂ ∩ (doublePointPreimage D D.domain \ frontier E)ᶜ ∩ Qᶜ)
      D.domainData.isPolyhedron hE (fun x hx => hint (Or.inr hx))
      ((hU₂.inter hrestTclosed.isOpen_compl).inter hQclosed.isOpen_compl)
      (fun x hx =>
        ⟨⟨hTU₂ hx, fun h => h.2 hx⟩, fun hxQ => Set.disjoint_left.mp hdisjoint hxQ (hTE hx)⟩)
  have hWJWT : Disjoint WJ WT :=
    hU₁₂.mono (fun x hx => (hWJsub hx).1.1.1) fun x hx => (hWTsub hx).1.1.1
  have hWJE : Disjoint WJ E := Set.disjoint_left.mpr fun x hx => (hWJsub hx).1.2
  have hWTQ : Disjoint WT Q := Set.disjoint_left.mpr fun x hx => (hWTsub hx).1.2
  have hPQ : frontier Q ×ˢ Icc (-1 : ℝ) 1 ∩ frontier E ×ˢ Icc (-1 : ℝ) 1 = ∅ := by
    exact Set.eq_empty_iff_forall_notMem.mpr fun p hp =>
      Set.disjoint_left.mp hJT hp.1.1 hp.2.1
  obtain ⟨ρ, hρ, hρJeq, hρTeq⟩ :
      ∃ ρ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2),
        IsPLHomeomorphOn ρ ((frontier Q ∪ frontier E) ×ˢ Icc (-1 : ℝ) 1) (WJ ∪ WT) ∧
          EqOn ρ ρJ (frontier Q ×ˢ Icc (-1 : ℝ) 1) ∧
            EqOn ρ ρT (frontier E ×ˢ Icc (-1 : ℝ) 1) := by
    have hpw := hρJ.piecewise hρT (hJpoly.prod isHPolytope_Icc.isPolyhedron)
      (hTpoly.prod isHPolytope_Icc.isPolyhedron) (by rw [hPQ]; exact eqOn_empty _ _)
      (by rw [hPQ, image_empty]; exact (Set.disjoint_iff_inter_eq_empty.mp hWJWT).symm)
    rw [← union_prod] at hpw
    exact ⟨_, hpw, fun p hp => if_pos hp,
      fun p hp => if_neg fun h => Set.disjoint_left.mp hJT h.1 hp.1⟩
  have himage : ∀ S : Set ℝ, S ⊆ Icc (-1 : ℝ) 1 →
      ρ '' ((frontier Q ∪ frontier E) ×ˢ S) =
        ρJ '' (frontier Q ×ˢ S) ∪ ρT '' (frontier E ×ˢ S) := by
    intro S hS
    rw [union_prod, image_union, (hρJeq.mono (prod_mono Subset.rfl hS)).image_eq,
      (hρTeq.mono (prod_mono Subset.rfl hS)).image_eq]
  have hρ0 : ∀ x ∈ frontier Q ∪ frontier E, ρ (x, 0) = x := by
    rintro x (hx | hx)
    · rw [hρJeq ⟨hx, by norm_num, by norm_num⟩]
      exact hρJ0 x hx
    · rw [hρTeq ⟨hx, by norm_num, by norm_num⟩]
      exact hρT0 x hx
  have hJW : frontier Q ⊆ WJ := by
    intro x hx
    have hmem := hρJ.bijOn.mapsTo
      (⟨hx, by norm_num⟩ : ((x, (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈
        frontier Q ×ˢ Icc (-1 : ℝ) 1)
    rwa [hρJ0 x hx] at hmem
  have hTW : frontier E ⊆ WT := by
    intro x hx
    have hmem := hρT.bijOn.mapsTo
      (⟨hx, by norm_num⟩ : ((x, (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈
        frontier E ×ˢ Icc (-1 : ℝ) 1)
    rwa [hρT0 x hx] at hmem
  have hdpp : doublePointPreimage D D.domain ∩ (WJ ∪ WT) = frontier Q ∪ frontier E := by
    apply Subset.antisymm
    · rintro x ⟨hxd, hxJ | hxT⟩
      · by_contra hxJT
        exact (hWJsub hxJ).1.1.2 ⟨hxd, fun h => hxJT (Or.inl h)⟩
      · by_contra hxJT
        exact (hWTsub hxT).1.1.2 ⟨hxd, fun h => hxJT (Or.inr h)⟩
    · intro x hx
      refine ⟨hJTdpp hx, ?_⟩
      rcases hx with hx | hx
      · exact Or.inl (hJW hx)
      · exact Or.inr (hTW hx)
  have hIcc01 : Icc (0 : ℝ) 1 ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (by norm_num) le_rfl
  have hIcc10 : Icc (-1 : ℝ) 0 ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc le_rfl (by norm_num)
  have hCQ : (WJ ∪ WT) ∩ (Q ∪ E) = ρ '' ((frontier Q ∪ frontier E) ×ˢ Icc (0 : ℝ) 1) := by
    rw [himage _ hIcc01, ← hWJQ, ← hWTE]
    ext x
    constructor
    · rintro ⟨hxJ | hxT, hxQ | hxE⟩
      · exact Or.inl ⟨hxJ, hxQ⟩
      · exact absurd hxE (Set.disjoint_left.mp hWJE hxJ)
      · exact absurd hxQ (Set.disjoint_left.mp hWTQ hxT)
      · exact Or.inr ⟨hxT, hxE⟩
    · rintro (⟨hxJ, hxQ⟩ | ⟨hxT, hxE⟩)
      · exact ⟨Or.inl hxJ, Or.inl hxQ⟩
      · exact ⟨Or.inr hxT, Or.inr hxE⟩
  have hintQE : interior (Q ∪ E) = interior Q ∪ interior E :=
    interior_union_eq_of_isClosed_of_disjoint hQclosed hEclosed hdisjoint
  have hCout : (WJ ∪ WT) \ interior (Q ∪ E) =
      ρ '' ((frontier Q ∪ frontier E) ×ˢ Icc (-1 : ℝ) 0) := by
    rw [himage _ hIcc10, ← hWJout, ← hWTout, hintQE]
    ext x
    constructor
    · rintro ⟨hxJ | hxT, hxint⟩
      · exact Or.inl ⟨hxJ, fun h => hxint (Or.inl h)⟩
      · exact Or.inr ⟨hxT, fun h => hxint (Or.inr h)⟩
    · rintro (⟨hxJ, hxQ⟩ | ⟨hxT, hxE⟩)
      · refine ⟨Or.inl hxJ, ?_⟩
        rintro (h | h)
        · exact hxQ h
        · exact Set.disjoint_left.mp hWJE hxJ (interior_subset h)
      · refine ⟨Or.inr hxT, ?_⟩
        rintro (h | h)
        · exact Set.disjoint_left.mp hWTQ hxT (interior_subset h)
        · exact hxE h
  have hCint : WJ ∪ WT ⊆ interior D.domain :=
    union_subset (fun x hx => (hWJsub hx).2) fun x hx => (hWTsub hx).2
  have hρJimg : ρ '' (frontier Q ×ˢ Icc (-1 : ℝ) 1) = WJ := by
    rw [hρJeq.image_eq, hρJ.image_eq]
  have hρTimg : ρ '' (frontier E ×ˢ Icc (-1 : ℝ) 1) = WT := by
    rw [hρTeq.image_eq, hρT.image_eq]
  refine ⟨WJ ∪ WT, ρ, ⟨hpre, hWJpoly.union hWTpoly, hCint,
    union_subset_union hJW hTW, ?_, hρ, hρ0, hdpp, hCQ, hCout, ?_, ?_, ?_⟩,
    hρJimg ▸ hWJE, hρTimg ▸ hWTQ⟩
  · rintro x (hx | hx)
    · exact Filter.mem_of_superset (hWJnhd x hx) subset_union_left
    · exact Filter.mem_of_superset (hWTnhd x hx) subset_union_right
  · rw [hCQ]
    exact hρ.restrict
      ((hJpoly.union hTpoly).prod (isHPolytope_Icc (a := (0 : ℝ)) (b := 1)).isPolyhedron)
      (prod_mono Subset.rfl hIcc01)
  · rw [hCout]
    exact hρ.restrict
      ((hJpoly.union hTpoly).prod (isHPolytope_Icc (a := (-1 : ℝ)) (b := 0)).isPolyhedron)
      (prod_mono Subset.rfl hIcc10)
  · apply Subset.antisymm
    · rintro y ⟨⟨z, hz, rfl⟩, hydouble⟩
      exact ⟨z, hdpp.subset ⟨⟨interior_subset (hCint hz.1), hydouble⟩, hz.1⟩, rfl⟩
    · rintro y ⟨z, hz, rfl⟩
      refine ⟨⟨z, ⟨?_, ?_⟩, rfl⟩, (hJTdpp hz).2⟩
      · rcases hz with hz | hz
        · exact Or.inl (hJW hz)
        · exact Or.inr (hTW hz)
      · rcases hz with hz | hz
        · exact Or.inl (hJQ hz)
        · exact Or.inr (hTE hz)



end RauzyN4.AnnularCleanDiskCollar

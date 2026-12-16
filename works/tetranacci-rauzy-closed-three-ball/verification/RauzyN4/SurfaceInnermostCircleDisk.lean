import RauzyN4.SurfaceSmallDiskNeighborhood

/-!
An actual innermost disk for a finite disjoint family of circles in
an arbitrary finite PL surface.  Only one circle must initially bound
an actual disk.  The finite planar innermost theorem is used inside
an internally produced disk neighborhood; the surface itself is
never treated as planar.  Connected arcs with boundary anchors are
excluded from the selected disk by its actual relative frontier.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.SurfaceInnermostCircleDisk

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The intrinsic frontier of a disk, not its ambient frontier, is
the separator used in the finite-family argument. -/
theorem disk_inter_closure_complement
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    {R : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) R)
    (hRK : R ⊆ K.space) (hRB : Disjoint R (boundaryComplex 2 K).space) :
    R ∩ closure (K.space \ R) = r '' stdSimplexBoundary 2 := by
  classical
  letI : DecidableEq E := Classical.decEq _
  have hR : IsPLBall 2 R := ⟨r, hr⟩
  obtain ⟨A, hAfin, hAR⟩ := hR.isPolyhedron.exists_simplicialComplex
  letI : Finite A.faces := hAfin.to_subtype
  have hA : IsPLBall 2 A.space := hAR.symm ▸ hR
  have hrA : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) A.space := hAR.symm ▸ hr
  have hAK : A.space ⊆ K.space := hAR.subset.trans hRK
  have hAB : Disjoint A.space (boundaryComplex 2 K).space := hAR.symm ▸ hRB
  have hh := inter_closure_sdiff_eq_boundaryComplex_of_disjoint_boundary K A hK
    hA.isCombinatorialManifoldWithBoundary hAK hAB
  rw [← hrA.image_stdSimplexBoundary_eq_boundaryComplex A rfl, hAR] at hh
  exact hh

theorem connected_subset_or_disjoint_disk
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    {R H : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) R)
    (hRK : R ⊆ K.space) (hRB : Disjoint R (boundaryComplex 2 K).space)
    (hH : IsPreconnected H) (hHK : H ⊆ K.space)
    (hHr : Disjoint H (r '' stdSimplexBoundary 2)) :
    H ⊆ R ∨ Disjoint H R := by
  by_cases hHR : H ⊆ R
  · exact Or.inl hHR
  right
  obtain ⟨y, hyH, hyR⟩ := not_subset.mp hHR
  have hcover : H ⊆ R ∪ closure (K.space \ R) := by
    intro z hz
    by_cases hzR : z ∈ R
    · exact Or.inl hzR
    · exact Or.inr (subset_closure ⟨hHK hz, hzR⟩)
  apply disjoint_left.mpr
  intro x hxH hxR
  obtain ⟨z, hzH, hzR, hzC⟩ := isPreconnected_closed_iff.mp hH R
    (closure (K.space \ R)) (show IsPLBall 2 R from ⟨r, hr⟩).isPolyhedron.isClosed
    isClosed_closure hcover ⟨x, hxH, hxR⟩ ⟨y, hyH, subset_closure ⟨hHK hyH, hyR⟩⟩
  exact disjoint_left.mp hHr hzH
    ((disk_inter_closure_complement K hK hr hRK hRB).subset ⟨hzR, hzC⟩)

/-- Choose the actual clean seam disk internally.  The initial
filling disk is merely used to localize the finite planar choice;
the resulting disk misses every other original circle. -/
theorem exists_actual_innermost_disk
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    {C : Set (Set E)} (hC : C.Finite)
    (hcircle : ∀ J ∈ C, IsPLSphere 1 J)
    (hCK : ∀ J ∈ C, J ⊆ K.space)
    (hdis : C.PairwiseDisjoint id)
    (hseed : ∃ J ∈ C, ∃ (R : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) R ∧ R ⊆ K.space ∧
      r '' stdSimplexBoundary 2 = J ∧ Disjoint R (boundaryComplex 2 K).space) :
    ∃ J ∈ C, ∃ (R : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) R ∧
      R ⊆ K.space \ (boundaryComplex 2 K).space ∧
      r '' stdSimplexBoundary 2 = J ∧ (⋃₀ C) ∩ R = J := by
  classical
  letI : DecidableEq E := Classical.decEq _
  obtain ⟨J₀, hJ₀C, R₀, r₀, hr₀, hR₀K, hR₀rim, hR₀B⟩ := hseed
  have hR₀ : IsPLBall 2 R₀ := ⟨r₀, hr₀⟩
  have hJ₀R₀ : J₀ ⊆ R₀ := by
    rw [← hR₀rim]
    exact image_subset_iff.mpr fun x hx => hr₀.bijOn.mapsTo hx.1
  let C₀ : Set (Set E) := {J | J ∈ C ∧ J ⊆ R₀}
  have hC₀ : C₀.Finite := hC.subset fun _ h => h.1
  have hJ₀ : J₀ ∈ C₀ := ⟨hJ₀C, hJ₀R₀⟩
  have houtside : ∀ J ∈ C \ C₀, Disjoint J R₀ := by
    intro J hJ
    have hne : J ≠ J₀ := fun he => hJ.2 (he.symm ▸ hJ₀)
    have hd : Disjoint J (r₀ '' stdSimplexBoundary 2) := by
      rw [hR₀rim]
      exact hdis hJ.1 hJ₀C hne
    rcases connected_subset_or_disjoint_disk K hK hr₀ hR₀K hR₀B
      (hcircle J hJ.1).isConnected.isPreconnected (hCK J hJ.1) hd with h | h
    · exact False.elim (hJ.2 ⟨hJ.1, h⟩)
    · exact h
  let F := ⋃ J ∈ C \ C₀, J
  have hF : IsClosed F :=
    (hC.subset (sdiff_subset : C \ C₀ ⊆ C)).isClosed_biUnion
      (fun J hJ => (hcircle J hJ.1).isPolyhedron.isClosed)
  let U := Fᶜ
  have hR₀U : R₀ ⊆ U := by
    intro x hx hxF
    obtain ⟨J, hJ, hxJ⟩ := mem_iUnion₂.mp hxF
    exact disjoint_left.mp (houtside J hJ) hxJ hx
  have hR₀int : R₀ ⊆ K.space \ (boundaryComplex 2 K).space :=
    fun _ hx => ⟨hR₀K hx, fun hb => disjoint_left.mp hR₀B hx hb⟩
  obtain ⟨M, P, f, hMfin, hPfin, hM, hP, hf, hMK, hMU, hR₀M, hR₀pre, -⟩ :=
    SurfaceSmallDiskNeighborhood.exists_actual_planar_neighborhood K hK hR₀ hR₀int
      hF.isOpen_compl hR₀U
  let g := Function.invFunOn f P.space
  have hfg (y : E) (hy : y ∈ M.space) : f (g y) = y :=
    hf.bijOn.invOn_invFunOn.2 hy
  have hgf (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ P.space) : g (f x) = x :=
    hf.bijOn.invOn_invFunOn.1 hx
  have hJM (J : Set E) (hJ : J ∈ C₀) : J ⊆ M.space := hJ.2.trans hR₀M
  have hgJ (J : Set E) (hJ : J ∈ C₀) :
      IsPLHomeomorphOn g J (g '' J) :=
    hf.symm.restrict (hcircle J hJ.1).isPolyhedron (hJM J hJ)
  let C' : Set (Set (EuclideanSpace ℝ (Fin 2))) := (fun J => g '' J) '' C₀
  have hC' : C'.Finite := hC₀.image _
  have hC'ne : C'.Nonempty := ⟨g '' J₀, mem_image_of_mem _ hJ₀⟩
  have hC'circle : ∀ L ∈ C', IsPLSphere 1 L := by
    rintro L ⟨J, hJ, rfl⟩
    exact (hcircle J hJ.1).of_isPLHomeomorphOn (hgJ J hJ)
  have hC'int : ∀ L ∈ C', L ⊆ interior P.space := by
    rintro L ⟨J, hJ, rfl⟩ x ⟨y, hyJ, rfl⟩
    have hyR : f (g y) ∈ R₀ := by
      rw [hfg y (hJM J hJ hyJ)]
      exact hJ.2 hyJ
    exact hR₀pre ⟨hf.symm.bijOn.mapsTo (hJM J hJ hyJ),
      hyR⟩
  have hC'dis : C'.PairwiseDisjoint id := by
    rintro L ⟨J, hJ, rfl⟩ L' ⟨J', hJ', rfl⟩ hne
    have hJJ' : J ≠ J' := fun he => hne (congrArg (fun V => g '' V) he)
    apply disjoint_left.mpr
    rintro x ⟨y, hy, hyx⟩ ⟨z, hz, hzx⟩
    have he : y = z := by
      rw [← hfg y (hJM J hJ hy), ← hfg z (hJM J' hJ' hz), hyx, hzx]
    exact disjoint_left.mp (hdis hJ.1 hJ'.1 hJJ') hy (he.symm ▸ hz)
  obtain ⟨L, hLC', S, hS, hSint, hSrim, hSclean, -⟩ :=
    exists_innermost_isPLBall_subset_interior_of_pairwiseDisjoint hP hC' hC'ne
      hC'circle hC'int hC'dis
  obtain ⟨J, hJC₀, hL⟩ := hLC'
  have hSP : S ⊆ P.space := hSint.trans interior_subset
  have hfS : IsPLHomeomorphOn f S (f '' S) := hf.restrict hS.isPolyhedron hSP
  obtain ⟨s, hs⟩ := hS
  have hsf : IsPLHomeomorphOn (f ∘ s) (stdSimplex ℝ (Fin 3)) (f '' S) := hs.trans hfS
  have hJrecover : f '' (g '' J) = J := by
    rw [image_image]
    exact (show EqOn (f ∘ g) id J from fun y hy => hfg y (hJM J hJC₀ hy)).image_eq.trans
      (image_id J)
  have hrim : (f ∘ s) '' stdSimplexBoundary 2 = J := by
    calc
      (f ∘ s) '' stdSimplexBoundary 2 = f '' (s '' stdSimplexBoundary 2) := by
        rw [image_image]
        rfl
      _ = f '' (g '' J) := by
        rw [hs.image_stdSimplexBoundary, hSrim, ← hL]
      _ = J := hJrecover
  have hRM : f '' S ⊆ M.space := image_subset_iff.mpr (hf.bijOn.mapsTo.mono_left hSP)
  have hclean : (⋃₀ C) ∩ (f '' S) = J := by
    apply Subset.antisymm
    · rintro x ⟨hxC, y, hyS, rfl⟩
      obtain ⟨J', hJ'C, hyJ'⟩ := mem_sUnion.mp hxC
      have hJ'C₀ : J' ∈ C₀ := by
        by_contra hnot
        exact hMU (hRM (mem_image_of_mem f hyS))
          (mem_iUnion₂.mpr ⟨J', ⟨hJ'C, hnot⟩, hyJ'⟩)
      have hyC' : y ∈ ⋃₀ C' := mem_sUnion.mpr
        ⟨g '' J', mem_image_of_mem _ hJ'C₀,
          ⟨f y, hyJ', hgf y (hSP hyS)⟩⟩
      have hyL : y ∈ L := hSclean.subset ⟨hyC', hyS⟩
      exact hJrecover.subset (mem_image_of_mem f (hL.symm.subset hyL))
    · intro x hxJ
      refine ⟨mem_sUnion.mpr ⟨J, hJC₀.1, hxJ⟩, ?_⟩
      obtain ⟨z, hz, rfl⟩ := hrim.symm.subset hxJ
      exact hsf.bijOn.mapsTo hz.1
  exact ⟨J, hJC₀.1, f '' S, f ∘ s, hsf, hRM.trans hMK, hrim, hclean⟩

/-- An anchored connected branch cannot enter an actual interior
disk whose rim it avoids. -/
theorem disjoint_disk_of_boundary_anchor
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    {R H : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) R)
    (hRint : R ⊆ K.space \ (boundaryComplex 2 K).space)
    (hH : IsPreconnected H) (hHK : H ⊆ K.space)
    (hHr : Disjoint H (r '' stdSimplexBoundary 2))
    (hanchor : (H ∩ (boundaryComplex 2 K).space).Nonempty) : Disjoint H R := by
  have hRB : Disjoint R (boundaryComplex 2 K).space :=
    disjoint_left.mpr fun _ hx hb => (hRint hx).2 hb
  rcases connected_subset_or_disjoint_disk K hK hr
    (fun _ hx => (hRint hx).1) hRB hH hHK hHr with h | h
  · obtain ⟨x, hxH, hxB⟩ := hanchor
    exact False.elim ((hRint (h hxH)).2 hxB)
  · exact h

end RauzyN4.SurfaceInnermostCircleDisk

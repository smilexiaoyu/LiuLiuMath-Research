/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
The fixed-side prism proof is adapted from DiskPseudoIsotopy and
Section34DiskRelativePseudoIsotopy using only the paid declarations.
-/
import RauzyN4.ProperArcRectangleCoordinates

/-!
A disk crosscut can be changed with the whole boundary fixed, and the
resulting actual disk self-map has an actual PL pseudoisotopy fixing
the entire side wall.  The side condition is retained explicitly for
local ambient modifications at a boundary point.
-/
noncomputable section

open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.FixedSideDiskMotion

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Both proper arcs have the same prescribed endpoint values.  The
entire original disk boundary is fixed pointwise by the produced map. -/
theorem exists_crosscut_move_fixing_boundary
    {D A A' : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    {η η' : ℝ → E}
    (hη : IsPLHomeomorphOn η (Icc (0 : ℝ) 1) A)
    (hη' : IsPLHomeomorphOn η' (Icc (0 : ℝ) 1) A')
    (hAD : A ⊆ D) (hA'D : A' ⊆ D)
    (hmeet : A ∩ (r '' stdSimplexBoundary 2) = {η 0, η 1})
    (hmeet' : A' ∩ (r '' stdSimplexBoundary 2) = {η' 0, η' 1})
    (h0 : η' 0 = η 0) (h1 : η' 1 = η 1) :
    ∃ u : E → E, IsPLHomeomorphOn u D D ∧
      EqOn u id (r '' stdSimplexBoundary 2) ∧
      u '' A = A' ∧ ∀ t ∈ Icc (0 : ℝ) 1, u (η t) = η' t := by
  let B := r '' stdSimplexBoundary 2
  let q := η' ∘ Function.invFunOn η (Icc (0 : ℝ) 1)
  have hq : IsPLHomeomorphOn q A A' := hη.symm.trans hη'
  have hqt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : q (η t) = η' t := by
    change η' (Function.invFunOn η (Icc (0 : ℝ) 1) (η t)) = η' t
    rw [hη.bijOn.invOn_invFunOn.1 ht]
  have hBpoly : IsPolyhedron B := hr.isPLSphere_image_stdSimplexBoundary.isPolyhedron
  have hApoly : IsPolyhedron A := by
    rw [← hη.image_eq]
    exact hη.isPiecewiseAffineOn.isPolyhedron_image isHPolytope_Icc.isPolyhedron
  have hBA : B ∩ A = {η 0, η 1} := (inter_comm _ _).trans hmeet
  have hBA' : B ∩ A' = {η 0, η 1} := by
    rw [inter_comm, hmeet', h0, h1]
  have hfix : EqOn (id : E → E) q (B ∩ A) := by
    intro z hz
    rcases hBA.subset hz with hz | hz
    · have heq : z = η 0 := hz
      rw [heq, hqt 0 (by norm_num), h0]
      rfl
    · have heq : z = η 1 := hz
      rw [heq, hqt 1 (by norm_num), h1]
      rfl
  obtain ⟨f, hf, hfB, hfA⟩ := exists_isPLHomeomorphOn_union hBpoly hApoly
    hBpoly.isPLHomeomorphOn_id hq hfix (fun z hz => by
      refine ⟨z, ?_, rfl⟩
      exact hBA.symm.subset (hBA'.subset hz))
  have hfBI : f '' B = B := hfB.image_eq.trans (image_id B)
  have hfAI : f '' A = A' := hfA.image_eq.trans hq.image_eq
  obtain ⟨u, hu, huf⟩ := exists_isPLHomeomorphOn_eqOn_disk_crosscut
    hr rfl hr rfl hη hAD hmeet hA'D hf hfBI hfAI
  refine ⟨u, hu, fun z hz => (huf (Or.inl hz)).trans (hfB hz), ?_, ?_⟩
  · exact (huf.mono subset_union_right).image_eq.trans hfAI
  · intro t ht
    have hηt := hη.bijOn.mapsTo ht
    exact (huf (Or.inr hηt)).trans ((hfA hηt).trans (hqt t ht))

/-- The actual three-dimensional prism extension fixes every point of
its side wall, as well as the entire bottom disk. -/
theorem exists_disk_pseudoisotopy_fixed_side
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLBall 2 K.space)
    {u : E → E} (hu : IsPLHomeomorphOn u K.space K.space)
    (hbd : EqOn u id (boundaryComplex 2 K).space) :
    ∃ Φ : E × ℝ → E × ℝ,
      IsPLHomeomorphOn Φ (K.space ×ˢ Icc (0 : ℝ) 1) (K.space ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ K.space, Φ (x, 0) = (x, 0)) ∧
      (∀ x ∈ K.space, Φ (x, 1) = (u x, 1)) ∧
      EqOn Φ id ((boundaryComplex 2 K).space ×ˢ Icc (0 : ℝ) 1) := by
  letI : Finite (boundaryComplex 2 K).faces := (boundaryComplex_faces_finite 2 K).to_subtype
  have hQ : IsPLBall 3 (K.space ×ˢ Icc (0 : ℝ) 1) :=
    isPLBall_three_prod hK (isPLBall_Icc zero_lt_one)
  obtain ⟨A, hAfin, hAspace⟩ := hQ.isPolyhedron.exists_simplicialComplex
  letI : Finite A.faces := hAfin.to_subtype
  have hAball : IsPLBall 3 A.space := hAspace ▸ hQ
  have hbdA : (boundaryComplex 3 A).space =
      K.space ×ˢ ({1} : Set ℝ) ∪
        (K.space ×ˢ ({0} : Set ℝ) ∪ (boundaryComplex 2 K).space ×ˢ Icc (0 : ℝ) 1) := by
    rw [boundaryComplex_space_prism K hK zero_lt_one A hAspace]
    ext z
    simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
    tauto
  have hW1poly : IsPolyhedron (K.space ×ˢ ({1} : Set ℝ)) :=
    isPolyhedron_prod_singleton hK.isPolyhedron 1
  have hW0poly : IsPolyhedron
      (K.space ×ˢ ({0} : Set ℝ) ∪ (boundaryComplex 2 K).space ×ˢ Icc (0 : ℝ) 1) :=
    (isPolyhedron_prod_singleton hK.isPolyhedron 0).union
      ((isPolyhedron_space (boundaryComplex 2 K)).prod isHPolytope_Icc.isPolyhedron)
  have hsing : IsPolyhedron ({1} : Set ℝ) := by
    rw [← Icc_self (1 : ℝ)]
    exact isHPolytope_Icc.isPolyhedron
  have hθ1 : IsPLHomeomorphOn (fun z : E × ℝ => if z.2 = 1 then (u z.1, z.2) else z)
      (K.space ×ˢ ({1} : Set ℝ)) (K.space ×ˢ ({1} : Set ℝ)) := by
    refine (hu.prodMap hsing.isPLHomeomorphOn_id).congr ?_
    rintro z ⟨-, hz2⟩
    have hz2' : z.2 = 1 := hz2
    simp only [if_pos hz2']
    rfl
  have hθid : EqOn (fun z : E × ℝ => if z.2 = 1 then (u z.1, z.2) else z) id
      (K.space ×ˢ ({0} : Set ℝ) ∪ (boundaryComplex 2 K).space ×ˢ Icc (0 : ℝ) 1) := by
    rintro z hz
    by_cases hz2 : z.2 = 1
    · simp only [if_pos hz2]
      rcases hz with ⟨-, hzbot⟩ | ⟨hzb, -⟩
      · have hzbot' : z.2 = 0 := hzbot
        exact absurd (hz2.symm.trans hzbot') (by norm_num)
      · exact Prod.ext (hbd hzb) rfl
    · simp only [if_neg hz2]
      rfl
  have hθ0 : IsPLHomeomorphOn (fun z : E × ℝ => if z.2 = 1 then (u z.1, z.2) else z)
      (K.space ×ˢ ({0} : Set ℝ) ∪ (boundaryComplex 2 K).space ×ˢ Icc (0 : ℝ) 1)
      (K.space ×ˢ ({0} : Set ℝ) ∪ (boundaryComplex 2 K).space ×ˢ Icc (0 : ℝ) 1) :=
    hW0poly.isPLHomeomorphOn_id.congr hθid
  have hmeet : (fun z : E × ℝ => if z.2 = 1 then (u z.1, z.2) else z) ''
      (K.space ×ˢ ({1} : Set ℝ) ∩
        (K.space ×ˢ ({0} : Set ℝ) ∪ (boundaryComplex 2 K).space ×ˢ Icc (0 : ℝ) 1)) =
      K.space ×ˢ ({1} : Set ℝ) ∩
        (K.space ×ˢ ({0} : Set ℝ) ∪ (boundaryComplex 2 K).space ×ˢ Icc (0 : ℝ) 1) :=
    ((hθid.mono inter_subset_right).image_eq).trans (image_id _)
  have hθ := hθ1.union hθ0 hW1poly hW0poly hmeet
  rw [← hbdA] at hθ
  obtain ⟨Φ, hΦ, hΦbd⟩ :=
    exists_isPLHomeomorphOn_of_boundaryComplex (n := 2) A A hAball hAball hθ
  refine ⟨Φ, hAspace ▸ hΦ, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have hmem : (x, (0 : ℝ)) ∈ (boundaryComplex 3 A).space := by
      rw [hbdA]
      exact Or.inr (Or.inl ⟨hx, rfl⟩)
    rw [hΦbd hmem]
    exact if_neg (by norm_num)
  · have hmem : (x, (1 : ℝ)) ∈ (boundaryComplex 3 A).space := by
      rw [hbdA]
      exact Or.inl ⟨hx, rfl⟩
    rw [hΦbd hmem]
    exact if_pos rfl
  · intro z hz
    have hmem : z ∈ (boundaryComplex 3 A).space := by
      rw [hbdA]
      exact Or.inr (Or.inr hz)
    exact (hΦbd hmem).trans (hθid (Or.inr hz))

/-- A disk-supported motion of an actual closed surface yields an
actual cylinder self-map fixed on the whole complementary cylinder. -/
theorem exists_disk_supported_pseudoisotopy
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) {N : Set E} {n : (Fin 3 → ℝ) → E}
    (hn : IsPLHomeomorphOn n (stdSimplex ℝ (Fin 3)) N) (hNK : N ⊆ K.space)
    {H : E → E} (hH : IsPLHomeomorphOn H K.space K.space)
    (hfix : EqOn H id (closure (K.space \ N))) (hHN : H '' N = N) :
    ∃ Φ : E × ℝ → E × ℝ,
      IsPLHomeomorphOn Φ (K.space ×ˢ Icc (0 : ℝ) 1) (K.space ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ K.space, Φ (x, 0) = (x, 0)) ∧
      (∀ x ∈ K.space, Φ (x, 1) = (H x, 1)) ∧
      EqOn Φ id ((closure (K.space \ N)) ×ˢ Icc (0 : ℝ) 1) := by
  have hN : IsPLBall 2 N := ⟨n, hn⟩
  let C := closure (K.space \ N)
  have hC : IsPolyhedron C := (isPolyhedron_space K).closure_sdiff hN.isPolyhedron
  have hCK : C ⊆ K.space := closure_minimal sdiff_subset (isPolyhedron_space K).isClosed
  have hNC : N ∩ C = n '' stdSimplexBoundary 2 :=
    hK.inter_closure_sdiff_eq_image_stdSimplexBoundary K hn hNK
  have hcover : N ∪ C = K.space := by
    apply Subset.antisymm (union_subset hNK hCK)
    intro x hx
    by_cases hxN : x ∈ N
    · exact Or.inl hxN
    · exact Or.inr (subset_closure ⟨hx, hxN⟩)
  obtain ⟨R, hRfin, hRspace⟩ := hN.isPolyhedron.exists_simplicialComplex
  letI : Finite R.faces := hRfin.to_subtype
  have hnR : IsPLHomeomorphOn n (stdSimplex ℝ (Fin 3)) R.space := hRspace ▸ hn
  have hbdR : (boundaryComplex 2 R).space = N ∩ C := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex R hnR,
      simplexBoundary_stdVertices_space, hNC]
  have hHR : IsPLHomeomorphOn H R.space R.space := by
    rw [hRspace]
    simpa only [hHN] using hH.restrict hN.isPolyhedron hNK
  have hfixR : EqOn H id (boundaryComplex 2 R).space := by
    rw [hbdR]
    exact hfix.mono inter_subset_right
  obtain ⟨φ, hφ, hφ₀, hφ₁, hφside⟩ :=
    exists_disk_pseudoisotopy_fixed_side R (hRspace ▸ hN) hHR hfixR
  rw [hRspace] at hφ hφ₀ hφ₁
  rw [hbdR] at hφside
  have hmeet : EqOn φ id ((N ×ˢ Icc (0 : ℝ) 1) ∩ C ×ˢ Icc (0 : ℝ) 1) :=
    fun _ hx => hφside ⟨⟨hx.1.1, hx.2.1⟩, hx.1.2⟩
  obtain ⟨Φ, hΦ, hΦφ, hΦC⟩ := exists_isPLHomeomorphOn_union
    (hN.isPolyhedron.prod isHPolytope_Icc.isPolyhedron)
    (hC.prod isHPolytope_Icc.isPolyhedron) hφ
    (hC.prod isHPolytope_Icc.isPolyhedron).isPLHomeomorphOn_id hmeet
    (fun x hx => ⟨x, hx, hmeet hx⟩)
  rw [← union_prod, hcover] at hΦ
  refine ⟨Φ, hΦ, ?_, ?_, hΦC⟩
  · intro x hx
    rcases hcover.symm.subset hx with hx | hx
    · exact (hΦφ ⟨hx, by norm_num⟩).trans (hφ₀ x hx)
    · exact hΦC ⟨hx, by norm_num⟩
  · intro x hx
    rcases hcover.symm.subset hx with hx | hx
    · exact (hΦφ ⟨hx, by norm_num⟩).trans (hφ₁ x hx)
    · exact (hΦC ⟨hx, by norm_num⟩).trans (Prod.ext (hfix hx).symm rfl)

end RauzyN4.FixedSideDiskMotion

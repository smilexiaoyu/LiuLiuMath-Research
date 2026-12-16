import RauzyN4.ActualDoubleCircleCollar
import RauzyN4.AnnularMarkedBranchDisks
import RauzyN4.AnnularMarkedChartsOrientation

/-!
The actual orientation obstruction for a normal double circle.
The source collar, local sheets, four quarter-disks, finite derived
cells, and their marked cap traces are all produced from the original
map.  No circle-splitting or marked-cell data is assumed.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularNormalCircleOrientation

local instance : DecidableEq (ℝ × ℝ) := fun a b => Classical.propDecidable (a = b)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A normal interior double circle of an actual planar orientable
surface cannot have connected full preimage in an orientable target.
The geometric pieces used in the orientation argument are constructed
inside this proof from the actual map and its local normal crossings. -/
theorem not_connected_actual_preimage
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 3 L) (horL : IsOrientable 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ (K : Geometry.SimplicialComplex ℝ (ℝ × ℝ)) [Finite K.faces],
      IsCombinatorialManifoldWithBoundary 2 K → IsOrientable 2 K →
      ∀ (f : (ℝ × ℝ) → L.space),
        ContinuousOn f K.space →
        IsPiecewiseAffineOn (Subtype.val ∘ f) K.space →
        IsLocallyInjective (K.space.domRestrict (Subtype.val ∘ f)) →
        (∀ y, (K.space ∩ (Subtype.val ∘ f) ⁻¹' {y}).encard ≤ 2) →
        ∀ {Γ B : Set E}, IsPLSphere 1 Γ → Γ ⊆ L.space →
          Γ ⊆ doublePointSet (Subtype.val ∘ f) K.space →
          Disjoint Γ B →
          K.space ∩ (Subtype.val ∘ f) ⁻¹' B = (boundaryComplex 2 K).space →
          IsClosed (doublePointSet (Subtype.val ∘ f) K.space \ Γ) →
          (∀ y : L.space, (y : E) ∈ Γ →
            ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) L.space, y ∈ e.source ∧
              HasPLDoubleCrossingAt (⇑e ∘ f) (K.space ∩ f ⁻¹' e.source) (e y)) →
          ¬ ConnectedSpace ↥(K.space ∩ (Subtype.val ∘ f) ⁻¹' Γ) := by
  let _ := combinatorialChartedSpace L hL
  intro K _ hK horK f hf hFpl hloc hcard Γ B hΓ hΓL hΓD hΓB hproper hrest hnormal hconn
  let F : (ℝ × ℝ) → E := Subtype.val ∘ f
  let J : Set (ℝ × ℝ) := K.space ∩ F ⁻¹' Γ
  let Γ' : Set L.space := Subtype.val ⁻¹' Γ
  have hΓimage : Subtype.val '' Γ' = Γ := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hy
      exact ⟨⟨y, hΓL hy⟩, hy, rfl⟩
  have hDval : doublePointSet F K.space =
      Subtype.val '' doublePointSet f K.space :=
    doublePointSet_comp_of_injOn f Subtype.val K.space Subtype.val_injective.injOn
  have hDpp : doublePointPreimage f K.space = doublePointPreimage F K.space := by
    ext x
    change (x ∈ K.space ∧ f x ∈ doublePointSet f K.space) ↔
      (x ∈ K.space ∧ F x ∈ doublePointSet F K.space)
    rw [hDval]
    exact and_congr_right fun _ => Subtype.val_injective.mem_set_image.symm
  have hΓD' : Γ' ⊆ doublePointSet f K.space := by
    intro y hy
    have hyD : (y : E) ∈ doublePointSet F K.space := hΓD hy
    rw [hDval] at hyD
    exact Subtype.val_injective.mem_set_image.mp hyD
  have hcard' : ∀ y : L.space, (K.space ∩ f ⁻¹' {y}).encard ≤ 2 := by
    intro y
    have heq : K.space ∩ f ⁻¹' {y} = K.space ∩ F ⁻¹' {(y : E)} := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, F,
        Function.comp_apply, Subtype.ext_iff]
    rw [heq]
    exact hcard (y : E)
  obtain ⟨hJ, C, ρ, hCpoly, hCsub, hCwithin, hρ, hρ0, hcleanF⟩ :=
    ActualDoubleCircleCollar.exists_clean_bicollar_of_connected_actual_preimage
      K hK horK hFpl hloc hcard hΓ hΓD hΓB hproper hrest hconn
  have hJC : J ⊆ C := by
    intro x hx
    have hxC := hρ.bijOn.mapsTo
      (show (x, (0 : ℝ)) ∈ J ×ˢ Icc (-1 : ℝ) 1 from ⟨hx, by constructor <;> norm_num⟩)
    rwa [hρ0 x hx] at hxC
  have hfront : frontier K.space = (boundaryComplex 2 K).space :=
    frontier_space_eq_boundaryComplex_space_of_finrank
      (by simp [Module.finrank_prod]) K hK
  have hCint : C ⊆ interior K.space := by
    intro x hx
    apply (mem_interior_iff_notMem_frontier (hCsub hx).1).mpr
    rw [hfront]
    exact (hCsub hx).2
  have hCnhds : ∀ x ∈ J, C ∈ 𝓝 x := by
    obtain ⟨O, hO, hJO, hOC⟩ := mem_nhdsSetWithin.mp hCwithin
    intro x hx
    exact Filter.mem_of_superset
      (Filter.inter_mem (hO.mem_nhds (hJO hx))
        (mem_interior_iff_mem_nhds.mp (hCint (hJC hx)))) hOC
  have hclean : doublePointPreimage f K.space ∩ C = J := by
    rw [hDpp]
    exact hcleanF
  have hpre : K.space ∩ f ⁻¹' Γ' = J := rfl
  have hP : IsCompact K.space := (isPolyhedron_space K).isCompact
  have hside : ∀ b, J ⊆ collarHalf J ρ b := by
    intro b x hx
    change x ∈ ρ '' (J ×ˢ (if b then Icc (0 : ℝ) 1 else Icc (-1 : ℝ) 0))
    refine ⟨(x, 0), ⟨hx, ?_⟩, hρ0 x hx⟩
    cases b <;> constructor <;> norm_num
  have hlocal : ∀ z : Γ,
      ∃ (ψ : (ℝ × ℝ) × ℝ → E) (V : Set ((ℝ × ℝ) × ℝ)) (Ω W : Set E)
        (A : Bool → Set (ℝ × ℝ)) (Q : Fin 4 → Set E)
        (q : Fin 4 → (Fin 3 → ℝ) → E),
        IsOpen W ∧ (z : E) ∈ W ∧ W ⊆ Ω ∧
        IsPLHomeomorphOn ψ V (L.space ∩ Ω) ∧
        (∀ p ∈ V, ψ p ∈ Γ ↔ p.1 = 0) ∧
        (∀ b, IsCompact (A b) ∧ A b ⊆ K.space ∧ InjOn F (A b)) ∧
        Disjoint (A false) (A true) ∧
        (∀ x ∈ K.space, F x ∈ W → x ∈ A false ∪ A true) ∧
        (∀ b, ∀ y ∈ Γ, y ∈ W → y ∈ F '' (A b ∩ J)) ∧
        (∀ i, IsPLHomeomorphOn (q i) (stdSimplex ℝ (Fin 3)) (Q i)) ∧
        (∀ i, Q i ⊆ L.space) ∧
        ∀ x ∈ L.space ∩ W, ∀ i,
          (x ∈ Q i ↔ Function.invFunOn ψ V x ∈ crossHalfPlane i) ∧
          (x ∈ Q i ↔ x ∈ F ''
            (A (fourSpokeLabel i).1 ∩ collarHalf J ρ (fourSpokeLabel i).2)) ∧
          (x ∈ q i '' stdSimplexBoundary 2 ↔ x ∈ Γ) := by
    intro z
    let y : L.space := ⟨z.val, hΓL z.property⟩
    obtain ⟨e, he, hye, hcross⟩ := hnormal y z.property
    obtain ⟨ψ, V, Ω, W, A, Q, q, _, _, hW, hyW, hWΩ, hψ, _, hΓchart,
      hA, hAA, hpreW, hAc, hq, hread, hquarter, hbd⟩ :=
      AnnularMarkedBranchDisks.exists_marked_branch_disks L hL
        hP hf hcard' hCpoly hCint hCnhds hρ hρ0 hclean hpre hΓD'
        (show y ∈ Γ' from z.property) he hye hcross
    refine ⟨ψ, V, Ω, W, A, Q, q, hW, hyW, hWΩ, hψ, ?_, ?_, hAA,
      hpreW, ?_, fun i => (hq i).1, fun i => ((hq i).2).trans inter_subset_left, ?_⟩
    · simpa only [hΓimage] using hΓchart
    · intro b
      exact ⟨(hA b).1, (hA b).2.1,
        fun x hx x' hx' heq => (hA b).2.2.2 hx hx' (Subtype.ext heq)⟩
    · intro b y hy hyW
      obtain ⟨x, hx, hxy⟩ := hAc b ⟨y, hΓL hy⟩ hy hyW
      exact ⟨x, hx, congrArg Subtype.val hxy⟩
    · intro x hx i
      refine ⟨hread x hx i, hquarter x hx i, ?_⟩
      simpa only [hΓimage] using hbd x hx i
  choose ψ V Ω W A Q q hW hzW hWΩ hψ hΓchart hA hAA hpreW hAc hq hQL hread using hlocal
  have hcover : Γ ⊆ ⋃ z : Γ, W z := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hzW ⟨z, hz⟩⟩
  exact AnnularMarkedChartsOrientation.not_connected_of_actual_marked_charts
    hP hFpl.continuousOn hloc hcard hΓ hΓD L hL horL hΓL
    ψ V Ω W A Q q (collarHalf J ρ) hside hW hWΩ hcover
    hψ hΓchart hA hAA hpreW hAc hq hQL hread hconn

end RauzyN4.AnnularNormalCircleOrientation


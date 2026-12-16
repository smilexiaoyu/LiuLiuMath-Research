import RauzyN4.AnnularSourceSheets
import RauzyN4.AnnularPairedDiskReplacement
import RauzyN4.PlanarAnnulusSource

/-!
The actual disk-case geometry is chosen internally from the finite
source sheets.  The innermost disk is clean for the full double locus;
late non-nullity supplies its paired disk, and planar separation gives
exactly the nested or disjoint alternatives consumed by the two actual
disk-replacement constructions.
-/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularDiskPairChoice

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι] {X : Type*} [TopologicalSpace X]

private theorem boundaryComplex_eq_canonical
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : DecidableEq F) (n : ℕ) (K : Geometry.SimplicialComplex ℝ F) :
    @boundaryComplex F _ _ d n K = @boundaryComplex F _ _ (Classical.decEq F) n K :=
  congrArg (fun d' : DecidableEq F => @boundaryComplex F _ _ d' n K)
    (Subsingleton.elim d (Classical.decEq F))

private theorem frontier_of_annulus
    {P : Set Plane} (hP : IsPolyhedron P) {κ : (Fin 3 → ℝ) × ℝ → Plane}
    (hκ : IsPLHomeomorphOn κ Cylinder P) :
    frontier P = κ '' (Circle ×ˢ {(0 : ℝ)}) ∪ κ '' (Circle ×ˢ {(1 : ℝ)}) := by
  obtain ⟨K, hKfin, hKspace⟩ := hP.exists_simplicialComplex
  letI : Finite K.faces := hKfin.to_subtype
  have hκK : IsPLHomeomorphOn κ Cylinder K.space := hKspace.symm ▸ hκ
  obtain ⟨hK, hKbd⟩ := PlanarAnnulusSource.finite_manifold_and_boundary_of_standard_annulus K hκK
  have hfr₀ := frontier_space_eq_boundaryComplex_space_of_finrank (by simp) K hK
  simp only [boundaryComplex_eq_canonical] at hfr₀ hKbd
  have hfr := hfr₀.trans hKbd
  rw [hKspace] at hfr
  have he : Circle ×ˢ ({0, 1} : Set ℝ) =
      (Circle ×ˢ {(0 : ℝ)}) ∪ (Circle ×ˢ {(1 : ℝ)}) := by
    ext p
    simp only [mem_prod, mem_insert_iff, mem_singleton_iff, mem_union]
    tauto
  rwa [he, image_union] at hfr

/-- All disks, pairing coordinates, and their positional alternative
are produced internally.  The only non-nullity input refers to the
actual late circle of the original annular map. -/
theorem exists_actual_disk_pair
    {P : Set Plane} (hP : IsPolyhedron P) {f : Plane → E}
    (hf : IsPiecewiseAffineOn f P) {Γ : ι → Set E} {closed : ι → Prop}
    (A : AnnularSourceSheets.Data P f Γ closed)
    {κ : (Fin 3 → ℝ) × ℝ → Plane} (hκ : IsPLHomeomorphOn κ Cylinder P)
    (k : C(P, X)) (hfactor : ∀ x y : P, f (x : Plane) = f (y : Plane) → k x = k y)
    (hlate : ¬ (AnnularEssentialLoop.levelMap hκ k 1).Nullhomotopic)
    (hne : ∃ c, closed c ∧ ∃ b Q, IsPLBall 2 Q ∧ Q ⊆ P ∧ frontier Q = A.sheet c b) :
    ∃ c, closed c ∧ ∃ (b : Bool) (Q R : Set Plane) (g : Plane → Plane),
      IsPLBall 2 Q ∧ Q ⊆ interior P ∧ frontier Q = A.sheet c b ∧
      doublePointPreimage f P ∩ Q = A.sheet c b ∧ InjOn f Q ∧
      IsPLBall 2 R ∧ R ⊆ interior P ∧ frontier R = A.sheet c (!b) ∧
      IsPLHomeomorphOn g R Q ∧ g '' A.sheet c (!b) = A.sheet c b ∧
      EqOn f (f ∘ g) (A.sheet c (!b)) ∧
      Disjoint (A.sheet c b) (A.sheet c (!b)) ∧
      P ∩ f ⁻¹' Γ c = A.sheet c b ∪ A.sheet c (!b) ∧
      (Disjoint Q R ∨ Q ⊆ interior R) := by
  obtain ⟨c, hc, b, Q, hQ, hQP, hQfront, hclean, hfQ, _, _, _⟩ :=
    A.exists_actual_innermost_embedded_disk hf hne
  have hother := A.circle c hc (!b)
  have hCC : Disjoint (A.sheet c b) (A.sheet c (!b)) := by
    cases b
    · exact A.same_disjoint c
    · exact (A.same_disjoint c).symm
  have hpre : P ∩ f ⁻¹' Γ c = A.sheet c b ∪ A.sheet c (!b) := by
    cases b
    · exact A.preimage_eq c
    · exact (A.preimage_eq c).trans (union_comm _ _)
  have hfront := frontier_of_annulus hP hκ
  have hrelative : A.sheet c (!b) ⊆
      P \ (κ '' (Circle ×ˢ {(0 : ℝ)}) ∪ κ '' (Circle ×ˢ {(1 : ℝ)})) := by
    intro x hx
    refine ⟨interior_subset (hother.2 hx), ?_⟩
    rw [← hfront]
    exact (mem_interior_iff_notMem_frontier (interior_subset (hother.2 hx))).mp (hother.2 hx)
  obtain ⟨R, g, hR, hRP, hRfront, hg, hcompat⟩ :=
    AnnularPairedDiskReplacement.exists_actual_paired_disk_replacement hκ f k hfactor hlate
      hother.1 hother.2 hrelative (A.map_pl c b) (A.map_pl c (!b))
      hQ (hQP.trans interior_subset) hQfront
  have hfrontmap : g '' A.sheet c (!b) = A.sheet c b := by
    rw [← hRfront, ← hQfront]
    exact hg.image_frontier rfl hR.isPolyhedron.isClosed hQ.isPolyhedron.isClosed
  have hcompat' : EqOn f (f ∘ g) (A.sheet c (!b)) := by
    rw [← hRfront]
    exact hcompat
  have hQfrontR : Disjoint Q (frontier R) := by
    apply Set.disjoint_left.mpr
    intro x hxQ hxf
    have hxother : x ∈ A.sheet c (!b) := hRfront.subset hxf
    have hxd : x ∈ doublePointPreimage f P := by
      rw [A.source_cover]
      exact mem_iUnion.mpr ⟨(c, !b), hxother⟩
    exact Set.disjoint_left.mp hCC (hclean.subset ⟨hxd, hxQ⟩) hxother
  have hposition : Disjoint Q R ∨ Q ⊆ interior R := by
    by_cases hmeet : (Q ∩ interior R).Nonempty
    · exact Or.inr (IsPreconnected.subset_interior_of_disjoint_frontier
        hQ.isConnected.isPreconnected hQfrontR hmeet)
    · left
      apply Set.disjoint_left.mpr
      intro x hxQ hxR
      have hxint : x ∈ interior R :=
        (mem_interior_iff_notMem_frontier hxR).mpr
          (fun hxf => Set.disjoint_left.mp hQfrontR hxQ hxf)
      exact hmeet ⟨x, hxQ, hxint⟩
  exact ⟨c, hc, b, Q, R, g, hQ, hQP, hQfront, hclean, hfQ.bijOn.injOn,
    hR, hRP, hRfront, hg, hfrontmap, hcompat', hCC, hpre, hposition⟩

end RauzyN4.AnnularDiskPairChoice

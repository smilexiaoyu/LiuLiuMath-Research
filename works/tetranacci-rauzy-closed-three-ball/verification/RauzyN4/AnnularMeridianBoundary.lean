import RauzyN4.ActualAnnularMeridian

/-!
The actual meridian is essential and nonseparating in the actual
boundary torus of the annulus neighborhood.  The proof constructs a
continuous retraction of that whole boundary onto the actual rim:
on each of its two annuli, retain the height and use the chosen
crossing arc.  The two formulas agree on both actual end circles.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularMeridianBoundary

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1

private theorem circle_isPLSphere : IsPLSphere 1 Circle := by
  change IsPLSphere 1 (stdSimplexBoundary 2)
  rw [← simplexBoundary_stdVertices_space 1]
  exact isPLSphere_simplexBoundary_std 1

private theorem inverse_height_of_mem_level
    {A : Set E} {φ : (Fin 3 → ℝ) × ℝ → E}
    (hφ : IsPLHomeomorphOn φ Cylinder A) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {x : E} (hx : x ∈ φ '' (Circle ×ˢ {t})) :
    (Function.invFunOn φ Cylinder x).2 = t := by
  obtain ⟨p, hp, rfl⟩ := hx
  have hpC : p ∈ Cylinder := ⟨hp.1, hp.2.symm ▸ ht⟩
  rw [hφ.bijOn.invOn_invFunOn.1 hpC]
  exact hp.2

variable {N : Geometry.SimplicialComplex ℝ E} {U : Set E}
  {f : (Fin 3 → ℝ) × ℝ → E}
  {C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U}
  {S : RelativeAnnulusSeam.Coordinates C}

theorem rim_subset_boundary (M : ActualAnnularMeridian.Data S) :
    M.parameter '' Circle ⊆ (boundaryComplex 3 C.neighborhood).space :=
  fun _ hx => (M.disk_boundary.symm.subset (M.parameter_boundary.subset hx)).2

def rimInclusion (M : ActualAnnularMeridian.Data S) :
    C(M.parameter '' Circle, (boundaryComplex 3 C.neighborhood).space) :=
  ContinuousMap.inclusion (rim_subset_boundary M)

/-- A genuine continuous retraction from the entire actual boundary
onto the prescribed meridian rim. -/
theorem exists_rim_retraction (M : ActualAnnularMeridian.Data S) :
    ∃ r : C((boundaryComplex 3 C.neighborhood).space, M.parameter '' Circle),
      ∀ x : M.parameter '' Circle, r (rimInclusion M x) = x := by
  letI : Finite S.trace0.faces := S.finite_trace0.to_subtype
  letI : Finite S.complement.faces := S.finite_complement.to_subtype
  let h₀ := Function.invFunOn S.trace0Map Cylinder
  let h₁ := Function.invFunOn S.complementMap Cylinder
  let r₀ : E → E := fun x => M.crossing (h₀ x).2
  let r₁ : E → E := fun x => S.complementMap (M.base, (h₁ x).2)
  let r : E → E := fun x => if x ∈ S.trace0.space then r₀ x else r₁ x
  have htime₀ : MapsTo (fun x => (h₀ x).2) S.trace0.space (Icc (0 : ℝ) 1) :=
    fun _ hx => (S.trace0_product.symm.bijOn.mapsTo hx).2
  have htime₁ : MapsTo (fun x => (h₁ x).2) S.complement.space (Icc (0 : ℝ) 1) :=
    fun _ hx => (S.complement_product.symm.bijOn.mapsTo hx).2
  have hcont₀ : ContinuousOn r₀ S.trace0.space :=
    M.crossing_homeomorph.isPiecewiseAffineOn.continuousOn.comp S.trace0_product.symm.isPiecewiseAffineOn.continuousOn.snd htime₀
  have hcont₁ : ContinuousOn r₁ S.complement.space :=
    (S.crossing_arc M.base_mem).1.isPiecewiseAffineOn.continuousOn.comp
      S.complement_product.symm.isPiecewiseAffineOn.continuousOn.snd htime₁
  have hmatch : EqOn r₀ r₁ (S.trace0.space ∩ S.complement.space) := by
    intro x hx
    rcases S.complement_meet.subset hx with hx0 | hx1
    · have hh₀ := inverse_height_of_mem_level S.trace0_product ⟨le_rfl, zero_le_one⟩
        (S.complement_lower.subset hx0)
      have hh₁ := inverse_height_of_mem_level S.complement_product ⟨le_rfl, zero_le_one⟩ hx0
      change (h₀ x).2 = 0 at hh₀
      change (h₁ x).2 = 0 at hh₁
      change M.crossing (h₀ x).2 = S.complementMap (M.base, (h₁ x).2)
      rw [hh₀, hh₁]
      exact M.crossing_zero
    · have hh₀ := inverse_height_of_mem_level S.trace0_product ⟨zero_le_one, le_rfl⟩
        (S.complement_upper.subset hx1)
      have hh₁ := inverse_height_of_mem_level S.complement_product ⟨zero_le_one, le_rfl⟩ hx1
      change (h₀ x).2 = 1 at hh₀
      change (h₁ x).2 = 1 at hh₁
      change M.crossing (h₀ x).2 = S.complementMap (M.base, (h₁ x).2)
      rw [hh₀, hh₁]
      exact M.crossing_one
  have hr₀ : EqOn r r₀ S.trace0.space := by
    intro x hx
    exact if_pos hx
  have hr₁ : EqOn r r₁ S.complement.space := by
    intro x hx
    by_cases hx₀ : x ∈ S.trace0.space
    · exact (if_pos hx₀).trans (hmatch ⟨hx₀, hx⟩)
    · exact if_neg hx₀
  have hrcont : ContinuousOn r (boundaryComplex 3 C.neighborhood).space := by
    rw [← S.complement_cover]
    exact (hcont₀.congr hr₀).union_of_isClosed (hcont₁.congr hr₁)
      (isPolyhedron_space S.trace0).isClosed (isPolyhedron_space S.complement).isClosed
  have hrmap : MapsTo r (boundaryComplex 3 C.neighborhood).space (M.parameter '' Circle) := by
    intro x hx
    rcases S.complement_cover.symm.subset hx with hx₀ | hx₁
    · rw [hr₀ hx₀]
      exact M.parameter_boundary.symm.subset (Or.inl ⟨(h₀ x).2, htime₀ hx₀, rfl⟩)
    · rw [hr₁ hx₁]
      exact M.parameter_boundary.symm.subset (Or.inr ⟨(h₁ x).2, htime₁ hx₁, rfl⟩)
  let R : C((boundaryComplex 3 C.neighborhood).space, M.parameter '' Circle) :=
    ⟨fun x => ⟨r x, hrmap x.property⟩,
      (continuousOn_iff_continuous_restrict.mp hrcont).subtype_mk _⟩
  refine ⟨R, ?_⟩
  intro x
  apply Subtype.ext
  change r x = (x : E)
  rcases M.parameter_boundary.subset x.property with ⟨t, ht, htx⟩ | ⟨t, ht, htx⟩
  · have hx₀ : (x : E) ∈ S.trace0.space := htx ▸ M.crossing_in_trace ht
    rw [hr₀ hx₀]
    change M.crossing (h₀ x).2 = (x : E)
    have hheight : (h₀ (M.crossing t)).2 = t := M.crossing_height t ht
    rw [← htx, hheight]
  · have hx₁ : (x : E) ∈ S.complement.space :=
      htx ▸ S.complement_product.bijOn.mapsTo ⟨M.base_mem, ht⟩
    rw [hr₁ hx₁]
    change S.complementMap (M.base, (h₁ x).2) = (x : E)
    have hinv : h₁ (S.complementMap (M.base, t)) = (M.base, t) :=
      S.complement_product.bijOn.invOn_invFunOn.1 ⟨M.base_mem, ht⟩
    rw [← htx, hinv]

/-- The actual rim cannot bound a disk in the actual neighborhood
boundary.  A purported disk would contract the circle retract. -/
theorem rim_does_not_bound_boundary_disk (M : ActualAnnularMeridian.Data S) :
    ¬ ∃ (T : Set E) (q : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) T ∧
      T ⊆ (boundaryComplex 3 C.neighborhood).space ∧
      q '' Circle = M.parameter '' Circle := by
  rintro ⟨T, q, hq, hTB, hqb⟩
  letI : ContractibleSpace T := (show IsPLBall 2 T from ⟨q, hq⟩).contractibleSpace
  obtain ⟨R, hR⟩ := exists_rim_retraction M
  have hγ : IsPLHomeomorphOn M.parameter Circle (M.parameter '' Circle) :=
    M.disk_homeomorph.restrict circle_isPLSphere.isPolyhedron (fun _ hx => hx.1)
  have hJT : M.parameter '' Circle ⊆ T := by
    rintro x hx
    obtain ⟨z, hz, rfl⟩ := hqb.symm.subset hx
    exact hq.bijOn.mapsTo hz.1
  let i : C(Circle, T) :=
    ⟨fun z => ⟨M.parameter z, hJT ⟨z, z.property, rfl⟩⟩,
      (continuous_subtype_val.comp hγ.homeomorph.continuous).subtype_mk _⟩
  let j : C(T, (boundaryComplex 3 C.neighborhood).space) := ContinuousMap.inclusion hTB
  let p : C(T, Circle) :=
    (⟨hγ.homeomorph.symm, hγ.homeomorph.symm.continuous⟩ :
      C(M.parameter '' Circle, Circle)).comp (R.comp j)
  have hpi : p.comp i = ContinuousMap.id Circle := by
    apply ContinuousMap.ext
    intro z
    change hγ.homeomorph.symm (R (rimInclusion M (hγ.homeomorph z))) = z
    rw [hR, Homeomorph.symm_apply_apply]
  have hi : i.Nullhomotopic := by
    simpa only [ContinuousMap.id_comp] using (id_nullhomotopic T).comp_left i
  have hnull := hi.comp_right p
  rw [hpi] at hnull
  exact RelativeAnnulusCutBoundary.id_stdCircle_not_nullhomotopic hnull

/-- Nonseparation is now an internal conclusion, using the paid
separating-circle disk theorem for the actual chi-zero boundary. -/
theorem rim_nonseparating
    [Finite N.faces] (hN : IsCombinatorialManifoldWithBoundary 3 N) (hNor : IsOrientable 3 N)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder))
    (hproper : ∀ p ∈ Cylinder,
      f p ∈ (boundaryComplex 3 N).space ↔ p.2 = 0 ∨ p.2 = 1)
    (M : ActualAnnularMeridian.Data S) :
    IsPreconnected ((boundaryComplex 3 C.neighborhood).space \ (M.parameter '' Circle)) := by
  letI : Finite C.neighborhood.faces := C.finite_neighborhood.to_subtype
  letI : Finite (boundaryComplex 3 C.neighborhood).faces :=
    (boundaryComplex_faces_finite 3 C.neighborhood).to_subtype
  obtain ⟨hB, hBc, hBo, hBχ⟩ :=
    RelativeAnnulusCutBoundary.actual_boundary_connected_orientable_euler_zero N hN hNor C hf hproper
  have hJ : IsPLSphere 1 (M.parameter '' Circle) := M.disk_homeomorph.isPLSphere_image_stdSimplexBoundary
  by_contra hsep
  obtain ⟨T, q, hq, hTB, hJq⟩ :=
    hB.exists_isPLHomeomorphOn_disk_of_not_isPreconnected_sdiff
      (boundaryComplex 3 C.neighborhood) hBc hBo (by rw [hBχ]) hJ (rim_subset_boundary M) hsep
  exact rim_does_not_bound_boundary_disk M ⟨T, q, hq, hTB, hJq.symm⟩

end RauzyN4.AnnularMeridianBoundary

import RauzyN4.FiniteSurfaceMap

/-!
Two actual embedded PL disks admit a common finite planar source
with two disjoint components.  Both components and their actual
parameterizations are constructed internally in opposite open
half-planes.  The resulting map has at most two points in every
fiber and its actual double locus is exactly the intersection of
the two original disks.
-/

noncomputable section
open Set Topology Classical Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.TwoDiskPlanarSource

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

structure Data (A B : Set E) where
  first : Set Plane
  second : Set Plane
  first_ball : IsPLBall 2 first
  second_ball : IsPLBall 2 second
  disjoint : Disjoint first second
  map : Plane → E
  first_product : IsPLHomeomorphOn map first A
  second_product : IsPLHomeomorphOn map second B
  piecewiseAffine : IsPiecewiseAffineOn map (first ∪ second)

namespace Data

variable {A B : Set E} (D : Data A B)

abbrev domain : Set Plane := D.first ∪ D.second

theorem domain_polyhedron : IsPolyhedron D.domain :=
  D.first_ball.isPolyhedron.union D.second_ball.isPolyhedron

theorem domain_regular : closure (interior D.domain) = D.domain := by
  apply Subset.antisymm
  · exact closure_minimal interior_subset D.domain_polyhedron.isClosed
  · apply union_subset
    · calc
        D.first = closure (interior D.first) :=
          (IsPLBall.closure_interior_of_finrank (by simp) D.first_ball).symm
        _ ⊆ closure (interior D.domain) := closure_mono (interior_mono subset_union_left)
    · calc
        D.second = closure (interior D.second) :=
          (IsPLBall.closure_interior_of_finrank (by simp) D.second_ball).symm
        _ ⊆ closure (interior D.domain) := closure_mono (interior_mono subset_union_right)

theorem image_domain : D.map '' D.domain = A ∪ B := by
  rw [domain, image_union, D.first_product.image_eq, D.second_product.image_eq]

theorem locallyInjective : ∀ x ∈ D.domain,
    ∃ U ∈ 𝓝[D.domain] x, InjOn D.map U := by
  rintro x (hx | hx)
  · refine ⟨D.first, ?_, D.first_product.bijOn.injOn⟩
    have hn : D.secondᶜ ∈ 𝓝[D.domain] x := mem_nhdsWithin_of_mem_nhds
      (D.second_ball.isPolyhedron.isClosed.isOpen_compl.mem_nhds
        (fun hy => disjoint_left.mp D.disjoint hx hy))
    exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin hn)
      (fun y hy => hy.1.resolve_right hy.2)
  · refine ⟨D.second, ?_, D.second_product.bijOn.injOn⟩
    have hn : D.firstᶜ ∈ 𝓝[D.domain] x := mem_nhdsWithin_of_mem_nhds
      (D.first_ball.isPolyhedron.isClosed.isOpen_compl.mem_nhds
        (fun hy => disjoint_left.mp D.disjoint hy hx))
    exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin hn)
      (fun y hy => hy.1.resolve_left hy.2)

theorem fiber_le_two : ∀ y, (D.domain ∩ D.map ⁻¹' {y}).encard ≤ 2 := by
  intro y
  have h₀ : (D.first ∩ D.map ⁻¹' {y}).encard ≤ 1 := Set.encard_le_one_iff.mpr
    (fun x z hx hz => D.first_product.bijOn.injOn hx.1 hz.1 (hx.2.trans hz.2.symm))
  have h₁ : (D.second ∩ D.map ⁻¹' {y}).encard ≤ 1 := Set.encard_le_one_iff.mpr
    (fun x z hx hz => D.second_product.bijOn.injOn hx.1 hz.1 (hx.2.trans hz.2.symm))
  rw [domain, union_inter_distrib_right]
  calc
    ((D.first ∩ D.map ⁻¹' {y}) ∪ (D.second ∩ D.map ⁻¹' {y})).encard ≤
        (D.first ∩ D.map ⁻¹' {y}).encard + (D.second ∩ D.map ⁻¹' {y}).encard :=
      Set.encard_union_le _ _
    _ ≤ 1 + 1 := add_le_add h₀ h₁
    _ = 2 := by norm_num

theorem double_locus : doublePointSet D.map D.domain = A ∩ B := by
  apply Subset.antisymm
  · rintro y ⟨a, ha, b, hb, hab, hay, hby⟩
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact False.elim (hab (D.first_product.bijOn.injOn ha hb (hay.trans hby.symm)))
    · exact ⟨hay ▸ D.first_product.bijOn.mapsTo ha, hby ▸ D.second_product.bijOn.mapsTo hb⟩
    · exact ⟨hby ▸ D.first_product.bijOn.mapsTo hb, hay ▸ D.second_product.bijOn.mapsTo ha⟩
    · exact False.elim (hab (D.second_product.bijOn.injOn ha hb (hay.trans hby.symm)))
  · rintro y ⟨hyA, hyB⟩
    obtain ⟨a, ha, hay⟩ := D.first_product.bijOn.surjOn hyA
    obtain ⟨b, hb, hby⟩ := D.second_product.bijOn.surjOn hyB
    exact ⟨a, Or.inl ha, b, Or.inr hb,
      (fun he => disjoint_left.mp D.disjoint ha (he.symm ▸ hb)), hay, hby⟩

end Data

private theorem exists_disjoint_plane_disks :
    ∃ P Q : Set Plane, IsPLBall 2 P ∧ IsPLBall 2 Q ∧ Disjoint P Q := by
  let p₀ : Plane := WithLp.toLp 2 (fun _ : Fin 2 => (-1 : ℝ))
  let p₁ : Plane := WithLp.toLp 2 (fun _ : Fin 2 => (1 : ℝ))
  let U₀ : Set Plane := {x | x 0 < 0}
  let U₁ : Set Plane := {x | 0 < x 0}
  have hU₀ : IsOpen U₀ := isOpen_lt (by fun_prop) continuous_const
  have hU₁ : IsOpen U₁ := isOpen_lt continuous_const (by fun_prop)
  have hp₀ : p₀ ∈ U₀ := by change (-1 : ℝ) < 0; norm_num
  have hp₁ : p₁ ∈ U₁ := by change (0 : ℝ) < 1; norm_num
  obtain ⟨Z₀, hZ₀, hcard₀, -, hsub₀, -⟩ :=
    exists_affineIndependent_openSimplex_subset (n := 1) (by simp) p₀ (hU₀.mem_nhds hp₀)
  obtain ⟨Z₁, hZ₁, hcard₁, -, hsub₁, -⟩ :=
    exists_affineIndependent_openSimplex_subset (n := 1) (by simp) p₁ (hU₁.mem_nhds hp₁)
  refine ⟨convexHull ℝ (Z₀ : Set Plane), convexHull ℝ (Z₁ : Set Plane),
    isPLBall_convexHull_of_affineIndependent Z₀ hZ₀ hcard₀,
    isPLBall_convexHull_of_affineIndependent Z₁ hZ₁ hcard₁, ?_⟩
  apply disjoint_left.mpr
  intro x hx hy
  have hx₀ : x 0 < (0 : ℝ) := hsub₀ hx
  have hx₁ : (0 : ℝ) < x 0 := hsub₁ hy
  exact lt_asymm hx₀ hx₁

/-- Both disjoint source disks and both maps are manufactured from
the two actual target disks. -/
theorem exists_actual_source {A B : Set E} (hA : IsPLBall 2 A) (hB : IsPLBall 2 B) :
    Nonempty (Data A B) := by
  classical
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := exists_disjoint_plane_disks
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hq⟩ := hQ
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  let f₀ := a ∘ Function.invFunOn p (stdSimplex ℝ (Fin 3))
  let f₁ := b ∘ Function.invFunOn q (stdSimplex ℝ (Fin 3))
  have hf₀ : IsPLHomeomorphOn f₀ P A := hp.symm.trans ha
  have hf₁ : IsPLHomeomorphOn f₁ Q B := hq.symm.trans hb
  let f := P.piecewise f₀ f₁
  have he₀ : EqOn f f₀ P := fun x hx => if_pos hx
  have he₁ : EqOn f f₁ Q := fun x hx =>
    if_neg (fun hy => disjoint_left.mp hPQ hy hx)
  have hagree : EqOn f₀ f₁ (P ∩ Q) := by
    intro x hx
    exact False.elim (disjoint_left.mp hPQ hx.1 hx.2)
  have hfp : IsPiecewiseAffineOn f (P ∪ Q) :=
    hf₀.isPiecewiseAffineOn.piecewise_of_isClosed hf₁.isPiecewiseAffineOn
      (show IsPLBall 2 P from ⟨p, hp⟩).isPolyhedron.isClosed
      (show IsPLBall 2 Q from ⟨q, hq⟩).isPolyhedron.isClosed hagree
  exact ⟨⟨P, Q, ⟨p, hp⟩, ⟨q, hq⟩, hPQ, f,
    hf₀.congr he₀, hf₁.congr he₁, hfp⟩⟩

end RauzyN4.TwoDiskPlanarSource

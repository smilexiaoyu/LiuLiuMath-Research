import RauzyN4.BingCubeThreeComplex
import RauzyN4.BingFiniteThreeRelativePush
import RauzyN4.BingClosedSideNeighborhoodRetraction
import DifferentialGeometry.Topology.Homotopy.SphereFamilyDescent
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic

/-!
Independent B15 research candidate. Outside the current B14 57-module scope.
Not native validated.

Two actual side-valued maps of the whole standard sphere which are sufficiently
close to the original embedding admit an actual small side-valued homotopy.
The homotopy is constructed, rather than supplied as an input. Its estimate
uses the same original sphere parameter throughout.

The proof constructs the whole cube seed with exact bottom, top, and lateral
boundary values. An actual small closed-side neighborhood retraction puts the
seed in the closed side. The actual finite three-dimensional relative push,
whose path/disk/three-ball fillers come from the original assumptions, pushes
the cube into the open side while fixing all those boundary values. The full
family then descends through the actual cube-to-sphere quotient.
-/

noncomputable section
open Set Metric Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology

namespace RauzyN4.BingSmallSphereHomotopy

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

private abbrev Space3 := EuclideanSpace ℝ (Fin 3)
private abbrev SourceSphere := ↥(Metric.sphere (0 : Space3) 1)
private abbrev Cube2 := Fin 2 → unitInterval
private abbrev Cube3 := unitInterval × Cube2

private theorem exists_cube_push_fixed
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e) (a : Space3)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    (g : C(Cube3, Space3))
    (hgcl : range g ⊆ closure (connectedComponentIn (range e)ᶜ a))
    (A : Set Cube3) (hA : IsClosed A)
    (hgA : MapsTo g A (connectedComponentIn (range e)ᶜ a))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ F : C(Cube3, Space3),
      range F ⊆ connectedComponentIn (range e)ᶜ a ∧
      (∀ z ∈ A, F z = g z) ∧
      ∀ z, dist (F z) (g z) < epsilon := by
  classical
  obtain ⟨K, hK, hdim, ⟨c⟩⟩ :=
    BingCubeThreeComplex.exists_finite_three_complex_cube_model
  letI : Finite K.faces := hK
  let gK : C(K.space, Space3) := g.comp ⟨c, c.continuous⟩
  let gE : (Fin 4 → ℝ) → Space3 :=
    fun x => if hx : x ∈ K.space then gK ⟨x, hx⟩ else 0
  have hgval (x : K.space) : gE x.val = gK x := by
    simp only [gE, dif_pos x.property]
  have hres : K.space.domRestrict gE = gK := by
    funext x
    exact hgval x
  have hgE : ContinuousOn gE K.space := by
    rw [continuousOn_iff_continuous_domRestrict, hres]
    exact gK.continuous
  have hgEcl : MapsTo gE K.space
      (closure (connectedComponentIn (range e)ᶜ a)) := by
    intro x hx
    rw [hgval ⟨x, hx⟩]
    exact hgcl ⟨c ⟨x, hx⟩, rfl⟩
  let B : Set (Fin 4 → ℝ) := (fun z : Cube3 => (c.symm z : Fin 4 → ℝ)) '' A
  have hB : IsClosed B :=
    (hA.isCompact.image (continuous_subtype_val.comp c.symm.continuous)).isClosed
  have hBK : B ⊆ K.space := by
    rintro x ⟨z, hz, rfl⟩
    exact (c.symm z).property
  have hgB : MapsTo gE B (connectedComponentIn (range e)ᶜ a) := by
    rintro x ⟨z, hz, rfl⟩
    rw [hgval (c.symm z)]
    change g (c (c.symm z)) ∈ connectedComponentIn (range e)ᶜ a
    rw [Homeomorph.apply_symm_apply]
    exact hgA hz
  obtain ⟨f, hfU, hffix, hfnear⟩ :=
    BingFiniteThreeRelativePush.sphere_component_relative_push_of_closed_fixed_set
      e he a hfill K hdim gE hgE hgEcl B hB hBK hgB hepsilon
  refine ⟨f.comp ⟨c.symm, c.symm.continuous⟩, ?_, ?_, ?_⟩
  · rintro y ⟨z, rfl⟩
    exact hfU ⟨c.symm z, rfl⟩
  · intro z hz
    have h := hffix (c.symm z) ⟨z, hz, rfl⟩
    rw [hgval (c.symm z)] at h
    change f (c.symm z) = g (c (c.symm z)) at h
    change f (c.symm z) = g z
    simpa only [Homeomorph.apply_symm_apply] using h
  · intro z
    have h := hfnear (c.symm z)
    rw [hgval (c.symm z)] at h
    change dist (f (c.symm z)) (g (c (c.symm z))) < epsilon at h
    change dist (f (c.symm z)) (g z) < epsilon
    simpa only [Homeomorph.apply_symm_apply] using h

private def affineBetween (x y : Space3) (t : unitInterval) : Space3 :=
  (1 - (t : ℝ)) • x + (t : ℝ) • y

private theorem affineBetween_mem_ball
    {x y p : Space3} {eta : ℝ} (hx : x ∈ ball p eta) (hy : y ∈ ball p eta)
    (t : unitInterval) : affineBetween x y t ∈ ball p eta := by
  exact (convex_ball p eta) hx hy (sub_nonneg.mpr t.property.2)
    t.property.1 (sub_add_cancel 1 (t : ℝ))

private theorem dist_seed_correction (x y z : Space3) :
    dist (x + y - z) x = dist y z := by
  simp only [dist_eq_norm]
  congr 1
  abel

/-- From the original embedding and original small-circle filling condition,
construct a uniformly small homotopy in either actual complementary component
between any two sufficiently close whole-sphere maps into that component.
The radius is chosen before both maps, and the complete homotopy stays close
to the original embedding at the same sphere parameter. -/
theorem exists_uniform_small_homotopy_near_original_sphere
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e)
    (a : Space3) (ha : a ∈ (range e)ᶜ)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ epsilon ∧
      ∀ gamma0 gamma1 : C(SourceSphere, Space3),
        range gamma0 ⊆ connectedComponentIn (range e)ᶜ a →
        range gamma1 ⊆ connectedComponentIn (range e)ᶜ a →
        (∀ z, dist (gamma0 z) (e z) < delta) →
        (∀ z, dist (gamma1 z) (e z) < delta) →
        ∃ H : gamma0.Homotopy gamma1,
          ∀ z : unitInterval × SourceSphere,
            H z ∈ connectedComponentIn (range e)ᶜ a ∧
              dist (H z) (e z.2) < epsilon := by
  classical
  let U := connectedComponentIn (range e)ᶜ a
  have hquarter : 0 < epsilon / 4 := by positivity
  obtain ⟨N, hCN, R, hNo, hRfix, hRnear⟩ :=
    BingClosedSideNeighborhoodRetraction.exists_small_open_neighborhood_retraction
      e he a ha hquarter
  have hSC : range e ⊆ closure U :=
    BingSphereSideFrontier.euclidean_range_subset_closure_component e he ha
  obtain ⟨rho, hrho, hbuffer⟩ :=
    (isCompact_range e.continuous).exists_thickening_subset_open hNo (hSC.trans hCN)
  let eta : ℝ := min (epsilon / 8) (rho / 4)
  have heta : 0 < eta := by dsimp [eta]; positivity
  have hetaE : eta ≤ epsilon / 8 := min_le_left _ _
  have hetaR : eta ≤ rho / 4 := min_le_right _ _
  obtain ⟨delta, hdelta, hde, hpaths⟩ :=
    BingEuclideanSphereChart.exists_uniform_small_component_paths_near_compact
      e he (range e) (isCompact_range e.continuous) heta
  refine ⟨delta, hdelta, by linarith, ?_⟩
  intro gamma0 gamma1 hgamma0 hgamma1 hnear0 hnear1
  let b : SourceSphere := cubeSphereBasepoint 1
  obtain ⟨beta, hbeta⟩ := hpaths (e b) ⟨b, rfl⟩ a (gamma0 b) (gamma1 b)
    ⟨hnear0 b, hgamma0 ⟨b, rfl⟩⟩ ⟨hnear1 b, hgamma1 ⟨b, rfl⟩⟩
  have hbetaU (t : unitInterval) : beta t ∈ U := (hbeta t).2
  have hbetaNear (t : unitInterval) : dist (beta t) (e b) < eta := (hbeta t).1
  let L : C(Cube3, Space3) :=
    ⟨fun z => affineBetween (gamma0 (cubeSphereProjection 1 z.2))
      (gamma1 (cubeSphereProjection 1 z.2)) z.1, by
        unfold affineBetween
        fun_prop⟩
  let lb : C(unitInterval, Space3) :=
    ⟨fun t => affineBetween (gamma0 b) (gamma1 b) t, by
      unfold affineBetween
      fun_prop⟩
  let seed : C(Cube3, Space3) :=
    ⟨fun z => L z + beta z.1 - lb z.1, by fun_prop⟩
  have hLnear (z : Cube3) : dist (L z) (e (cubeSphereProjection 1 z.2)) < eta :=
    affineBetween_mem_ball ((hnear0 _).trans_le hde) ((hnear1 _).trans_le hde) z.1
  have hlbNear (t : unitInterval) : dist (lb t) (e b) < eta :=
    affineBetween_mem_ball ((hnear0 b).trans_le hde) ((hnear1 b).trans_le hde) t
  have hseedNear (z : Cube3) :
      dist (seed z) (e (cubeSphereProjection 1 z.2)) < 3 * eta := by
    have hc : dist (seed z) (L z) < 2 * eta := by
      rw [show seed z = L z + beta z.1 - lb z.1 from rfl, dist_seed_correction]
      have ht := dist_triangle (beta z.1) (e b) (lb z.1)
      rw [dist_comm (e b) (lb z.1)] at ht
      linarith [hbetaNear z.1, hlbNear z.1]
    have ht := dist_triangle (seed z) (L z) (e (cubeSphereProjection 1 z.2))
    linarith [hLnear z]
  have hseedN (z : Cube3) : seed z ∈ N := by
    apply hbuffer
    apply Metric.mem_thickening_iff.mpr
    refine ⟨e (cubeSphereProjection 1 z.2), ⟨cubeSphereProjection 1 z.2, rfl⟩, ?_⟩
    linarith [hseedNear z]
  have hseed0 (v : Cube2) : seed (0, v) = gamma0 (cubeSphereProjection 1 v) := by
    simp [seed, L, lb, affineBetween]
  have hseed1 (v : Cube2) : seed (1, v) = gamma1 (cubeSphereProjection 1 v) := by
    simp [seed, L, lb, affineBetween]
  have hseedSide (t : unitInterval) (v : Cube2) (hv : v ∈ Cube.boundary (Fin 2)) :
      seed (t, v) = beta t := by
    have hq := cubeSphereProjection_boundary 1 v hv
    change affineBetween (gamma0 (cubeSphereProjection 1 v))
      (gamma1 (cubeSphereProjection 1 v)) t + beta t - lb t = beta t
    rw [hq]
    change affineBetween (gamma0 b) (gamma1 b) t + beta t -
      affineBetween (gamma0 b) (gamma1 b) t = beta t
    abel
  let A : Set Cube3 := {z | z.1 = 0 ∨ z.1 = 1 ∨ z.2 ∈ Cube.boundary (Fin 2)}
  have hBoundary : IsClosed (Cube.boundary (Fin 2)) := by
    simpa only [cubeInterior_eq_compl_boundary, compl_compl] using
      (isOpen_cubeInterior (Fin 2)).isClosed_compl
  have hA : IsClosed A :=
    (isClosed_eq continuous_fst continuous_const).union
      ((isClosed_eq continuous_fst continuous_const).union
        (hBoundary.preimage continuous_snd))
  have hseedA : MapsTo seed A U := by
    rintro ⟨t, v⟩ (ht | ht | hv)
    · change t = 0 at ht
      subst t
      rw [hseed0]
      exact hgamma0 ⟨cubeSphereProjection 1 v, rfl⟩
    · change t = 1 at ht
      subst t
      rw [hseed1]
      exact hgamma1 ⟨cubeSphereProjection 1 v, rfl⟩
    · rw [hseedSide t v hv]
      exact hbetaU t
  let g : C(Cube3, Space3) :=
    ⟨fun z => (R ⟨seed z, hseedN z⟩ : Space3),
      continuous_subtype_val.comp
        (R.continuous.comp (seed.continuous.subtype_mk hseedN))⟩
  have hgcl : range g ⊆ closure U := by
    rintro y ⟨z, rfl⟩
    exact (R ⟨seed z, hseedN z⟩).property
  have hgfix (z : Cube3) (hz : z ∈ A) : g z = seed z := by
    exact congrArg Subtype.val (hRfix ⟨seed z, subset_closure (hseedA hz)⟩)
  have hgA : MapsTo g A U := by
    intro z hz
    rw [hgfix z hz]
    exact hseedA hz
  have hgnear (z : Cube3) : dist (g z) (seed z) < epsilon / 4 :=
    hRnear ⟨seed z, hseedN z⟩
  obtain ⟨F, hFU, hFfix, hFnear⟩ :=
    exists_cube_push_fixed e he a hfill g hgcl A hA hgA hquarter
  have hF0 (v : Cube2) : F (0, v) = gamma0 (cubeSphereProjection 1 v) := by
    have hz : (0, v) ∈ A := Or.inl rfl
    exact (hFfix (0, v) hz).trans ((hgfix (0, v) hz).trans (hseed0 v))
  have hF1 (v : Cube2) : F (1, v) = gamma1 (cubeSphereProjection 1 v) := by
    have hz : (1, v) ∈ A := Or.inr (Or.inl rfl)
    exact (hFfix (1, v) hz).trans ((hgfix (1, v) hz).trans (hseed1 v))
  have hFside (t : unitInterval) (v : Cube2) (hv : v ∈ Cube.boundary (Fin 2)) :
      F (t, v) = beta t := by
    have hz : (t, v) ∈ A := Or.inr (Or.inr hv)
    exact (hFfix (t, v) hz).trans ((hgfix (t, v) hz).trans (hseedSide t v hv))
  have hFnearOriginal (z : Cube3) :
      dist (F z) (e (cubeSphereProjection 1 z.2)) < epsilon := by
    have h1 := dist_triangle (F z) (g z) (e (cubeSphereProjection 1 z.2))
    have h2 := dist_triangle (g z) (seed z) (e (cubeSphereProjection 1 z.2))
    linarith [hFnear z, hgnear z, hseedNear z]
  let H : gamma0.Homotopy gamma1 :=
    { toFun := sphereFamilyDescendValue 1 F beta.toContinuousMap
      continuous_toFun := continuous_sphereFamilyDescendValue 1 F beta.toContinuousMap hFside
      map_zero_left := by
        intro z
        obtain ⟨v, rfl⟩ := cubeSphereProjection_surjective 1 z
        exact (sphereFamilyDescendValue_projection 1 F beta.toContinuousMap hFside 0 v).trans
          (hF0 v)
      map_one_left := by
        intro z
        obtain ⟨v, rfl⟩ := cubeSphereProjection_surjective 1 z
        exact (sphereFamilyDescendValue_projection 1 F beta.toContinuousMap hFside 1 v).trans
          (hF1 v) }
  refine ⟨H, ?_⟩
  rintro ⟨t, z⟩
  obtain ⟨v, rfl⟩ := cubeSphereProjection_surjective 1 z
  have hH : H (t, cubeSphereProjection 1 v) = F (t, v) :=
    sphereFamilyDescendValue_projection 1 F beta.toContinuousMap hFside t v
  rw [hH]
  exact ⟨hFU ⟨(t, v), rfl⟩, hFnearOriginal (t, v)⟩

end RauzyN4.BingSmallSphereHomotopy

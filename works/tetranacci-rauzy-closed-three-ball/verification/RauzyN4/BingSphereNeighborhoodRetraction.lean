import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic

/-!
Independent G1 research, 2026-11-17. NOT NATIVE VERIFIED.
Not part of the current 24-module checkpoint scope.

An actual continuous embedding of the standard two-sphere produces a
small neighborhood retraction.  The coordinate extension is obtained by
Tietze, and normalization is performed only on its nonzero open locus.
No ambient embedding extension, collar, PL approximation or retraction
certificate is an input.

An actual close side-valued sphere map consequently extends to a close
continuous map of an ambient open neighborhood into that same side.  This
is a continuous map, not an ambient embedding or a relative 3D push.
It is intended for controlled pi_1-kernel constructions before PL surgery;
parameter-matched retained bands are still not produced here.
-/

noncomputable section
open Set Topology Metric
open scoped ContinuousMap

namespace RauzyN4.BingSphereNeighborhoodRetraction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

abbrev Space3 := EuclideanSpace ℝ (Fin 3)
abbrev SourceSphere := ↥(Metric.sphere (0 : Space3) 1)

/-- The inverse coordinates of the original sphere embedding extend to
the ambient Euclidean space.  Only their nonzero locus is normalized. -/
theorem exists_open_neighborhood_retraction
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e) :
    ∃ (V : Set Space3) (hSV : range e ⊆ V) (r : C(V, SourceSphere)),
      IsOpen V ∧ ∀ q : SourceSphere, r ⟨e q, hSV ⟨q, rfl⟩⟩ = q := by
  letI : TietzeExtension Space3 :=
    TietzeExtension.of_homeo (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ))
  let v : C(SourceSphere, Space3) := ⟨Subtype.val, continuous_subtype_val⟩
  have hclosed : IsClosedEmbedding e := e.continuous.isClosedEmbedding he.injective
  obtain ⟨g, hg⟩ := v.exists_extension' hclosed
  have hge (q : SourceSphere) : g (e q) = (q : Space3) := congrFun hg q
  let V : Set Space3 := {x | g x ≠ 0}
  have hVo : IsOpen V :=
    (isClosed_singleton.preimage g.continuous).isOpen_compl
  have hSV : range e ⊆ V := by
    rintro x ⟨q, rfl⟩
    change g (e q) ≠ 0
    rw [hge q]
    intro hq
    have hn := mem_sphere_zero_iff_norm.mp q.property
    rw [hq, norm_zero] at hn
    norm_num at hn
  have hnorm (x : V) : ‖g (x : Space3)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr x.property
  let r : C(V, SourceSphere) :=
    { toFun := fun x =>
        ⟨‖g (x : Space3)‖⁻¹ • g (x : Space3), by
          apply mem_sphere_zero_iff_norm.mpr
          rw [norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (hnorm x)]⟩
      continuous_toFun := by
        have hc : Continuous (fun x : V => g (x : Space3)) :=
          g.continuous.comp continuous_subtype_val
        exact ((hc.norm.inv₀ hnorm).smul hc).subtype_mk _ }
  refine ⟨V, hSV, r, hVo, ?_⟩
  intro q
  apply Subtype.ext
  change ‖g (e q)‖⁻¹ • g (e q) = (q : Space3)
  rw [hge q, mem_sphere_zero_iff_norm.mp q.property, inv_one, one_smul]

/-- The neighborhood is actually chosen so that projection onto the
original embedded sphere moves every ambient point less than epsilon. -/
theorem exists_small_open_neighborhood_retraction
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ (V : Set Space3) (hSV : range e ⊆ V) (r : C(V, SourceSphere)),
      IsOpen V ∧
      (∀ q : SourceSphere, r ⟨e q, hSV ⟨q, rfl⟩⟩ = q) ∧
      ∀ x : V, dist (e (r x)) (x : Space3) < epsilon := by
  obtain ⟨N, hSN, r, hNo, hr⟩ := exists_open_neighborhood_retraction e he
  let W : Set N := {x | dist (e (r x)) (x : Space3) < epsilon}
  have hWo : IsOpen W :=
    isOpen_lt ((e.continuous.comp r.continuous).dist continuous_subtype_val)
      continuous_const
  let V : Set Space3 := Subtype.val '' W
  have hVo : IsOpen V := hNo.isOpenMap_subtype_val W hWo
  have hVN : V ⊆ N := by
    rintro x ⟨y, hy, rfl⟩
    exact y.property
  have hSV : range e ⊆ V := by
    rintro x ⟨q, rfl⟩
    refine ⟨⟨e q, hSN ⟨q, rfl⟩⟩, ?_, rfl⟩
    change dist (e (r ⟨e q, hSN ⟨q, rfl⟩⟩)) (e q) < epsilon
    simpa only [hr q, dist_self] using hepsilon
  let i : C(V, N) := ⟨Set.inclusion hVN, continuous_inclusion hVN⟩
  refine ⟨V, hSV, r.comp i, hVo, ?_, ?_⟩
  · intro q
    exact hr q
  · rintro ⟨x, ⟨y, hy, rfl⟩⟩
    exact hy

/-- A close actual sphere map into an actual set U extends to a close
continuous map from an ambient open neighborhood of the original sphere.
The output map factors through the source sphere, so it is not an
ambient-embedding extension and must not be passed as one. -/
theorem exists_open_neighborhood_extension_of_close_sphere_map
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e)
    (U : Set Space3) (F : C(SourceSphere, Space3)) (hFU : range F ⊆ U)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hclose : ∀ q : SourceSphere, dist (F q) (e q) < epsilon / 2) :
    ∃ (V : Set Space3) (hSV : range e ⊆ V) (P : C(V, Space3)),
      IsOpen V ∧ range P ⊆ U ∧
      (∀ q : SourceSphere, P ⟨e q, hSV ⟨q, rfl⟩⟩ = F q) ∧
      ∀ x : V, dist (P x) (x : Space3) < epsilon := by
  obtain ⟨V, hSV, r, hVo, hr, hsmall⟩ :=
    exists_small_open_neighborhood_retraction e he (half_pos hepsilon)
  refine ⟨V, hSV, F.comp r, hVo, ?_, ?_, ?_⟩
  · rintro y ⟨x, rfl⟩
    exact hFU ⟨r x, rfl⟩
  · intro q
    change F (r ⟨e q, hSV ⟨q, rfl⟩⟩) = F q
    rw [hr q]
  · intro x
    calc
      dist ((F.comp r) x) (x : Space3) ≤
          dist (F (r x)) (e (r x)) + dist (e (r x)) (x : Space3) :=
        dist_triangle _ _ _
      _ < epsilon / 2 + epsilon / 2 := add_lt_add (hclose (r x)) (hsmall x)
      _ = epsilon := add_halves epsilon

end RauzyN4.BingSphereNeighborhoodRetraction

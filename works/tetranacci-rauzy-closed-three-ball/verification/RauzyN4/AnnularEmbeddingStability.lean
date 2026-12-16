import RauzyN4.PinnedLoopCompatible

/-!
Preserve the actual embedded annulus upstairs during normalization.
Uniform local injectivity of the projected map controls nearby source
pairs.  Compactness and the original upstairs embedding control all
remaining pairs.  No assertion that embeddings are open in the bare
uniform topology is used.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularEmbeddingStability

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

/-- A fixed actual embedding has a positive uniform error tolerance
once the perturbation has a fixed source injectivity scale. -/
theorem exists_uniform_error_for_embedding
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {P : Set X} (hP : IsCompact P) {f : X → Y}
    (hf : ContinuousOn f P) (hinj : InjOn f P) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : X → Y,
      (∀ x ∈ P, dist (g x) (f x) < δ) →
      UniformInjectivityScale P g κ → InjOn g P := by
  letI : CompactSpace P := isCompact_iff_compactSpace.mp hP
  let T : Set (P × P) := {p | κ ≤ dist (p.1 : X) (p.2 : X)}
  have hT : IsCompact T :=
    (isClosed_le continuous_const
      ((continuous_subtype_val.comp continuous_fst).dist
        (continuous_subtype_val.comp continuous_snd))).isCompact
  let r : P × P → ℝ := fun p => dist (f p.1) (f p.2)
  have hfc : Continuous (P.domRestrict f) := continuousOn_iff_continuous_domRestrict.mp hf
  have hr : Continuous r := (hfc.comp continuous_fst).dist (hfc.comp continuous_snd)
  have hrpos : ∀ p ∈ T, 0 < r p := by
    intro p hp
    apply dist_pos.mpr
    intro heq
    have hxy : (p.1 : X) = (p.2 : X) := hinj p.1.property p.2.property heq
    have hp' : κ ≤ dist (p.1 : X) (p.2 : X) := hp
    rw [hxy, dist_self] at hp'
    exact (not_le_of_gt hκ) hp'
  obtain ⟨m, hm, hmin⟩ : ∃ m : ℝ, 0 < m ∧ ∀ p ∈ T, m ≤ r p := by
    by_cases hne : T.Nonempty
    · obtain ⟨p, hp, hmin⟩ := hT.exists_isMinOn hne hr.continuousOn
      exact ⟨r p, hrpos p hp, fun q hq => hmin hq⟩
    · exact ⟨1, zero_lt_one, fun p hp => False.elim (hne ⟨p, hp⟩)⟩
  refine ⟨m / 3, by positivity, fun g hclose hlocal x hx z hz hgz => ?_⟩
  by_cases hdist : dist x z < κ
  · exact hlocal x hx z hz hdist hgz
  have hbound : m ≤ dist (f x) (f z) :=
    hmin (⟨x, hx⟩, ⟨z, hz⟩) (not_lt.mp hdist)
  have htri := dist_triangle (f x) (g x) (f z)
  rw [dist_comm (f x) (g x), hgz] at htri
  have hxclose := hclose x hx
  have hzclose := hclose z hz
  rw [hgz] at hxclose
  linarith

/-- The projected normalization's uniform local injectivity is enough
to retain the actual upstairs embedding, provided its actual lift is
within the internally chosen error tolerance. -/
theorem exists_uniform_error_for_lifted_embedding
    {X Y Z : Type*} [MetricSpace X] [MetricSpace Y]
    {P : Set X} (hP : IsCompact P) {f : X → Y}
    (hf : ContinuousOn f P) (hinj : InjOn f P) {κ : ℝ} (hκ : 0 < κ)
    (π : Y → Z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : X → Y,
      (∀ x ∈ P, dist (g x) (f x) < δ) →
      UniformInjectivityScale P (π ∘ g) κ → InjOn g P := by
  obtain ⟨δ, hδ, hstable⟩ := exists_uniform_error_for_embedding hP hf hinj hκ
  refine ⟨δ, hδ, fun g hclose hlocal => hstable g hclose ?_⟩
  intro x hx z hz hdist heq
  exact hlocal x hx z hz hdist (congrArg π heq)


/-- Preserve every singleton fiber over an actual compact protected
source region.  The tolerance is produced from the original map;
the perturbation only supplies the same positive injectivity scale. -/
theorem exists_uniform_error_for_protected_fibers
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {P Z : Set X} (hP : IsCompact P) (hZ : IsCompact Z) (hZP : Z ⊆ P)
    {f : X → Y} (hf : ContinuousOn f P)
    (hclean : ∀ x ∈ Z, ∀ z ∈ P, f x = f z → x = z)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : X → Y,
      (∀ x ∈ P, dist (g x) (f x) < δ) →
      UniformInjectivityScale P g κ →
      ∀ x ∈ Z, ∀ z ∈ P, g x = g z → x = z := by
  letI : CompactSpace P := isCompact_iff_compactSpace.mp hP
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp hZ
  let T : Set (Z × P) := {p | κ ≤ dist (p.1 : X) (p.2 : X)}
  have hT : IsCompact T :=
    (isClosed_le continuous_const
      ((continuous_subtype_val.comp continuous_fst).dist
        (continuous_subtype_val.comp continuous_snd))).isCompact
  let r : Z × P → ℝ := fun p => dist (f p.1) (f p.2)
  have hfc : Continuous (P.domRestrict f) := continuousOn_iff_continuous_domRestrict.mp hf
  have hfZ : Continuous (Z.domRestrict f) :=
    continuousOn_iff_continuous_domRestrict.mp (hf.mono hZP)
  have hr : Continuous r := (hfZ.comp continuous_fst).dist (hfc.comp continuous_snd)
  have hrpos : ∀ p ∈ T, 0 < r p := by
    intro p hp
    apply dist_pos.mpr
    intro heq
    have hxy : (p.1 : X) = (p.2 : X) := hclean p.1 p.1.property p.2 p.2.property heq
    have hp' : κ ≤ dist (p.1 : X) (p.2 : X) := hp
    rw [hxy, dist_self] at hp'
    exact (not_le_of_gt hκ) hp'
  obtain ⟨m, hm, hmin⟩ : ∃ m : ℝ, 0 < m ∧ ∀ p ∈ T, m ≤ r p := by
    by_cases hne : T.Nonempty
    · obtain ⟨p, hp, hmin⟩ := hT.exists_isMinOn hne hr.continuousOn
      exact ⟨r p, hrpos p hp, fun q hq => hmin hq⟩
    · exact ⟨1, zero_lt_one, fun p hp => False.elim (hne ⟨p, hp⟩)⟩
  refine ⟨m / 3, by positivity, fun g hclose hlocal x hx z hz hgz => ?_⟩
  by_cases hdist : dist x z < κ
  · exact hlocal x (hZP hx) z hz hdist hgz
  have hbound : m ≤ dist (f x) (f z) :=
    hmin (⟨x, hx⟩, ⟨z, hz⟩) (not_lt.mp hdist)
  have htri := dist_triangle (f x) (g x) (f z)
  rw [dist_comm (f x) (g x), hgz] at htri
  have hxclose := hclose x (hZP hx)
  have hzclose := hclose z hz
  rw [hgz] at hxclose
  linarith

end RauzyN4.AnnularEmbeddingStability

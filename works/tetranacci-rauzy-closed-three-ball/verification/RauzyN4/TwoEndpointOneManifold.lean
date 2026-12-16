import RauzyN4.AnnularFiniteBranches

/-!
A finite actual one-manifold with exactly two boundary points has one
actual interval component joining them.  Every remaining actual
component is a PL circle.  The full finite family, its disjointness,
closed carriers and whole-cover identity are produced internally.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.TwoEndpointOneManifold

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

structure Data (K : Geometry.SimplicialComplex ℝ E) (p q : E) where
  arcComponent : ConnectedComponents K.space
  parameter : ℝ → E
  embedding : IsPLHomeomorphOn parameter (Icc (0 : ℝ) 1)
    (connectedComponentComplex K arcComponent).space
  zero : parameter 0 = p
  one : parameter 1 = q
  arc_finite : (connectedComponentComplex K arcComponent).faces.Finite
  arc_ball : IsPLBall 1 (connectedComponentComplex K arcComponent).space
  arc_boundary : (boundaryComplex 1 (connectedComponentComplex K arcComponent)).space = {p, q}
  arc_closed : IsClosed (connectedComponentComplex K arcComponent).space
  unique_boundary_component : ∀ c : ConnectedComponents K.space,
    (boundaryComplex 1 (connectedComponentComplex K c)).space.Nonempty ↔ c = arcComponent
  circles : Finset (ConnectedComponents K.space)
  circles_exact : ∀ c, c ∈ circles ↔ c ≠ arcComponent
  circle_finite : ∀ c ∈ circles, (connectedComponentComplex K c).faces.Finite
  circle_sphere : ∀ c ∈ circles, IsPLSphere 1 (connectedComponentComplex K c).space
  circle_closed : ∀ c ∈ circles, IsClosed (connectedComponentComplex K c).space
  circle_boundary_empty : ∀ c ∈ circles,
    (boundaryComplex 1 (connectedComponentComplex K c)).space = ∅
  circles_disjoint_arc : ∀ c ∈ circles,
    Disjoint (connectedComponentComplex K c).space
      (connectedComponentComplex K arcComponent).space
  pairwise_disjoint : Pairwise fun c d : ConnectedComponents K.space =>
    Disjoint (connectedComponentComplex K c).space (connectedComponentComplex K d).space
  cover : (connectedComponentComplex K arcComponent).space ∪
    (⋃ c ∈ circles, (connectedComponentComplex K c).space) = K.space

/-- The interval is the actual connected component of the first
specified endpoint.  Its parameter is oriented internally to run
from p to q.  No classification witness or finite family is supplied. -/
theorem exists_actual_decomposition
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 1 K) {p q : E} (hpq : p ≠ q)
    (hboundary : (boundaryComplex 1 K).space = {p, q}) : Nonempty (Data K p q) := by
  let T : AnnularFiniteBranches.Data K.space ({p, q} : Set E) := {
    complex := K
    finite_faces := Set.toFinite K.faces
    space_eq := rfl
    manifold := hK
    boundary_eq := by
      rw [hboundary]
      apply Subset.antisymm
      · intro x hx
        exact ⟨boundaryComplex_space_subset 1 K (hboundary.symm.subset hx), hx⟩
      · exact fun _ hx => hx.2 }
  have hpK : p ∈ K.space :=
    boundaryComplex_space_subset 1 K (hboundary.symm.subset (Or.inl rfl))
  let c₀ : T.Branch := ConnectedComponents.mk ⟨p, hpK⟩
  have hpC : p ∈ T.carrier c₀ := by
    change p ∈ (connectedComponentComplex K c₀).space
    rw [connectedComponentComplex_space]
    exact ⟨⟨p, hpK⟩, rfl, rfl⟩
  have hball : IsPLBall 1 (T.carrier c₀) :=
    T.branch_isPLBall_of_meets_boundary ⟨p, hpC, Or.inl rfl⟩
  letI : Finite (T.branchComplex c₀).faces := (T.branch_finite c₀).to_subtype
  obtain ⟨γ, hγ⟩ := exists_isPLHomeomorphOn_Icc_of_isPLBall_one hball
  have hends : (boundaryComplex 1 (T.branchComplex c₀)).space = {γ 0, γ 1} :=
    boundaryComplex_space_of_parametrized_Icc (T.branchComplex c₀) zero_lt_one hγ
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hγ0 : γ 0 = p ∨ γ 0 = q :=
    ((T.branch_boundary c₀).subset (hends.symm.subset (Or.inl rfl))).2
  have hγ1 : γ 1 = p ∨ γ 1 = q :=
    ((T.branch_boundary c₀).subset (hends.symm.subset (Or.inr rfl))).2
  have hne : γ 0 ≠ γ 1 := fun h => zero_ne_one (hγ.bijOn.injOn h0 h1 h)
  have hmarked : ∃ β : ℝ → E,
      IsPLHomeomorphOn β (Icc (0 : ℝ) 1) (T.carrier c₀) ∧ β 0 = p ∧ β 1 = q := by
    rcases hγ0 with h0p | h0q
    · have h1q : γ 1 = q := hγ1.resolve_left (fun h1p => hne (h0p.trans h1p.symm))
      exact ⟨γ, hγ, h0p, h1q⟩
    · have h1p : γ 1 = p := hγ1.resolve_right (fun h1q => hne (h0q.trans h1q.symm))
      exact ⟨fun t => γ (1 - t), isPLHomeomorphOn_comp_one_sub hγ,
        by simpa only [sub_zero] using h1p,
        by simpa only [sub_self] using h0q⟩
  obtain ⟨β, hβ, hβ0, hβ1⟩ := hmarked
  have hqC : q ∈ T.carrier c₀ := hβ1 ▸ hβ.bijOn.mapsTo h1
  have hCb : (boundaryComplex 1 (T.branchComplex c₀)).space = {p, q} := by
    rw [boundaryComplex_space_of_parametrized_Icc (T.branchComplex c₀) zero_lt_one hβ, hβ0, hβ1]
  have hother (c : T.Branch) (hc : c ≠ c₀) : Disjoint (T.carrier c) ({p, q} : Set E) := by
    apply disjoint_left.mpr
    intro x hxc hxpq
    rcases hxpq with rfl | rfl
    · exact disjoint_left.mp (T.pairwise_disjoint hc) hxc hpC
    · exact disjoint_left.mp (T.pairwise_disjoint hc) hxc hqC
  have hunique (c : T.Branch) :
      (boundaryComplex 1 (T.branchComplex c)).space.Nonempty ↔ c = c₀ := by
    constructor
    · rintro ⟨x, hx⟩
      by_contra hc
      have hx' := (T.branch_boundary c).subset hx
      exact disjoint_left.mp (hother c hc) hx'.1 hx'.2
    · rintro rfl
      exact ⟨p, hCb.symm.subset (Or.inl rfl)⟩
  letI : Finite T.Branch := finite_connectedComponents_space K
  letI : Fintype T.Branch := Fintype.ofFinite _
  let circles : Finset T.Branch := Finset.univ.erase c₀
  have hcircles (c : T.Branch) : c ∈ circles ↔ c ≠ c₀ := by
    simp only [circles, Finset.mem_erase, Finset.mem_univ, and_true]
  have hcover : T.carrier c₀ ∪ (⋃ c ∈ circles, T.carrier c) = K.space := by
    apply Subset.antisymm
    · intro x hx
      rcases hx with hx | hx
      · exact T.carrier_subset c₀ hx
      · obtain ⟨c, hxc⟩ := mem_iUnion.mp hx
        obtain ⟨_, hxc⟩ := mem_iUnion.mp hxc
        exact T.carrier_subset c hxc
    · intro x hx
      obtain ⟨c, hxc⟩ := mem_iUnion.mp (T.iUnion_carrier.symm.subset hx)
      by_cases hc : c = c₀
      · exact Or.inl (hc ▸ hxc)
      · exact Or.inr (mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨(hcircles c).mpr hc, hxc⟩⟩)
  exact ⟨{
    arcComponent := c₀
    parameter := β
    embedding := hβ
    zero := hβ0
    one := hβ1
    arc_finite := T.branch_finite c₀
    arc_ball := hball
    arc_boundary := hCb
    arc_closed := T.branch_closed c₀
    unique_boundary_component := hunique
    circles := circles
    circles_exact := hcircles
    circle_finite := fun c _ => T.branch_finite c
    circle_sphere := fun c hc => T.branch_isPLSphere_of_disjoint_boundary
      (hother c ((hcircles c).mp hc))
    circle_closed := fun c _ => T.branch_closed c
    circle_boundary_empty := by
      intro c hc
      apply not_nonempty_iff_eq_empty.mp
      intro hb
      exact (hcircles c).mp hc ((hunique c).mp hb)
    circles_disjoint_arc := fun c hc => T.pairwise_disjoint ((hcircles c).mp hc)
    pairwise_disjoint := T.pairwise_disjoint
    cover := hcover }⟩

end RauzyN4.TwoEndpointOneManifold

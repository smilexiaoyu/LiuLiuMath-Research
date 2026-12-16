import RauzyN4.AnnularInnermostDisk

/-!
The exact finite source sheets of a normal annular map, and the
innermost clean-disk selection from those actual sheets.  The record
stores literal preimages and actual PL restrictions, never a surgery
oracle.  Its geometric producer is in ActualAnnularSourceSheets.
-/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularSourceSheets

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

structure Data (P : Set Plane) (f : Plane → E) (Γ : ι → Set E) (closed : ι → Prop) where
  sheet : ι → Bool → Set Plane
  map_pl : ∀ c b, IsPLHomeomorphOn f (sheet c b) (Γ c)
  preimage_eq : ∀ c, P ∩ f ⁻¹' Γ c = sheet c false ∪ sheet c true
  same_disjoint : ∀ c, Disjoint (sheet c false) (sheet c true)
  subset_source : ∀ c b, sheet c b ⊆ P
  circle : ∀ c, closed c → ∀ b, IsPLSphere 1 (sheet c b) ∧ sheet c b ⊆ interior P
  arc : ∀ c, ¬closed c → ∀ b, IsPLBall 1 (sheet c b) ∧
    ∃ a ∈ sheet c b, a ∈ frontier P
  target_cover : doublePointSet f P = ⋃ c, Γ c
  target_disjoint : Pairwise fun c d => Disjoint (Γ c) (Γ d)

namespace Data

variable {P : Set Plane} {f : Plane → E} {Γ : ι → Set E} {closed : ι → Prop}

def source (A : Data P f Γ closed) (i : ι × Bool) : Set Plane := A.sheet i.1 i.2

theorem source_pairwise_disjoint (A : Data P f Γ closed) :
    Pairwise fun i j : ι × Bool => Disjoint (A.source i) (A.source j) := by
  rintro ⟨c, b⟩ ⟨d, b'⟩ hne
  by_cases hcd : c = d
  · subst d
    cases b <;> cases b'
    · exact False.elim (hne rfl)
    · exact A.same_disjoint c
    · exact (A.same_disjoint c).symm
    · exact False.elim (hne rfl)
  · apply Set.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp (A.target_disjoint hcd)
      ((A.map_pl c b).bijOn.mapsTo hx) ((A.map_pl d b').bijOn.mapsTo hy)

theorem source_cover (A : Data P f Γ closed) :
    doublePointPreimage f P = ⋃ i : ι × Bool, A.source i := by
  ext x
  constructor
  · rintro ⟨hxP, hxD⟩
    rw [A.target_cover] at hxD
    obtain ⟨c, hxc⟩ := mem_iUnion.mp hxD
    have hx : x ∈ A.sheet c false ∪ A.sheet c true :=
      (A.preimage_eq c).subset ⟨hxP, hxc⟩
    rcases hx with h0 | h1
    · exact mem_iUnion.mpr ⟨(c, false), h0⟩
    · exact mem_iUnion.mpr ⟨(c, true), h1⟩
  · intro hx
    obtain ⟨⟨c, b⟩, hxc⟩ := mem_iUnion.mp hx
    refine ⟨A.subset_source c b hxc, ?_⟩
    rw [A.target_cover]
    exact mem_iUnion.mpr ⟨c, (A.map_pl c b).bijOn.mapsTo hxc⟩

def circles (A : Data P f Γ closed) : Set (Set Plane) :=
  Set.range (fun i : {i : ι × Bool // closed i.1} => A.source i)

def arcs (A : Data P f Γ closed) (i : {i : ι × Bool // ¬closed i.1}) : Set Plane :=
  A.source i

theorem circles_finite (A : Data P f Γ closed) : A.circles.Finite := Set.finite_range _

theorem circles_sphere (A : Data P f Γ closed) :
    ∀ J ∈ A.circles, IsPLSphere 1 J := by
  rintro J ⟨i, rfl⟩
  exact (A.circle i.1.1 i.property i.1.2).1

theorem circles_interior (A : Data P f Γ closed) :
    ∀ J ∈ A.circles, J ⊆ interior P := by
  rintro J ⟨i, rfl⟩
  exact (A.circle i.1.1 i.property i.1.2).2

theorem circles_pairwise_disjoint (A : Data P f Γ closed) : A.circles.PairwiseDisjoint id := by
  rintro J ⟨i, rfl⟩ H ⟨j, rfl⟩ hne
  exact A.source_pairwise_disjoint (fun h => hne (congrArg A.source h))

theorem circles_injective (A : Data P f Γ closed) : ∀ J ∈ A.circles, InjOn f J := by
  rintro J ⟨i, rfl⟩
  exact (A.map_pl i.1.1 i.1.2).bijOn.injOn

theorem arcs_preconnected (A : Data P f Γ closed)
    (i : {i : ι × Bool // ¬closed i.1}) : IsPreconnected (A.arcs i) :=
  (A.arc i.1.1 i.property i.1.2).1.isConnected.isPreconnected

theorem arcs_disjoint_circles (A : Data P f Γ closed)
    (i : {i : ι × Bool // ¬closed i.1}) : ∀ J ∈ A.circles, Disjoint (A.arcs i) J := by
  rintro J ⟨j, rfl⟩
  apply A.source_pairwise_disjoint
  intro hij
  exact i.property ((congrArg Prod.fst hij).symm ▸ j.property)

theorem arcs_anchor (A : Data P f Γ closed)
    (i : {i : ι × Bool // ¬closed i.1}) : ∃ a ∈ A.arcs i, a ∉ interior P := by
  obtain ⟨a, ha, haf⟩ := (A.arc i.1.1 i.property i.1.2).2
  exact ⟨a, ha, fun hai =>
    (mem_interior_iff_notMem_frontier (A.subset_source i.1.1 i.1.2 ha)).mp hai haf⟩

theorem circle_arc_decomposition (A : Data P f Γ closed) :
    doublePointPreimage f P = (⋃₀ A.circles) ∪ ⋃ i, A.arcs i := by
  rw [A.source_cover]
  ext x
  constructor
  · intro hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    by_cases hc : closed i.1
    · exact Or.inl (mem_sUnion.mpr ⟨A.source i, ⟨⟨i, hc⟩, rfl⟩, hxi⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨i, hc⟩, hxi⟩)
  · rintro (hx | hx)
    · obtain ⟨J, ⟨i, rfl⟩, hxi⟩ := mem_sUnion.mp hx
      exact mem_iUnion.mpr ⟨i, hxi⟩
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i, hxi⟩

/-- The innermost choice is made among the actual source circles.
Every returning arc is excluded by its actual frontier anchor, so
the chosen disk is clean with respect to the entire old double locus. -/
theorem exists_actual_innermost_embedded_disk (A : Data P f Γ closed)
    (hf : IsPiecewiseAffineOn f P)
    (hne : ∃ c, closed c ∧ ∃ b Q, IsPLBall 2 Q ∧ Q ⊆ P ∧ frontier Q = A.sheet c b) :
    ∃ c, closed c ∧ ∃ b Q, IsPLBall 2 Q ∧ Q ⊆ interior P ∧ frontier Q = A.sheet c b ∧
      doublePointPreimage f P ∩ Q = A.sheet c b ∧
      IsPLHomeomorphOn f Q (f '' Q) ∧ IsPLBall 2 (f '' Q) ∧
      f '' Q ∩ doublePointSet f P = f '' A.sheet c b ∧
      f '' interior Q ∩ doublePointSet f P = ∅ := by
  have hchoice : ∃ J ∈ A.circles, ∃ Q : Set Plane,
      IsPLBall 2 Q ∧ Q ⊆ P ∧ frontier Q = J := by
    obtain ⟨c, hc, b, Q, hQ, hQP, hfr⟩ := hne
    exact ⟨A.sheet c b, ⟨⟨(c, b), hc⟩, rfl⟩, Q, hQ, hQP, hfr⟩
  obtain ⟨J, hJC, Q, hQ, hQP, hfr, hclean, hpl, hball, hfull, hinter⟩ :=
    AnnularInnermostDisk.exists_innermost_embedded_disk hf A.circles_finite
      A.circles_sphere A.circles_interior A.circles_pairwise_disjoint A.circles_injective
      A.arcs A.arcs_preconnected A.arcs_disjoint_circles A.arcs_anchor
      A.circle_arc_decomposition hchoice
  obtain ⟨i, rfl⟩ := hJC
  exact ⟨i.1.1, i.property, i.1.2, Q, hQ, hQP, hfr, hclean, hpl, hball, hfull, hinter⟩

end Data
end RauzyN4.AnnularSourceSheets

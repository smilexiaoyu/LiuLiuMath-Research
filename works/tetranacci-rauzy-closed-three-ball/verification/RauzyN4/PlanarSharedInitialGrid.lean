import RauzyN4.PlanarSharedEdgeSectors
import RauzyN4.PlanarOriginalGridPorts

/-! Choose all marked square charts and mutually compatible target grids on
one finite patch, including a patch with branching along an old edge. -/
noncomputable section
open Set DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PlanarSharedInitialGrid
open PlanarMesh PlanarSharedEdgeSubdivision PlanarSharedEdgeSectors
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
set_option autoImplicit false

def marks (T : MeshPatch E) (w : T.C → Fin 4 → E) : Finset E := by
  classical
  letI := T.fC
  exact (Set.finite_iUnion (fun c => finite_range (w c))).toFinset

theorem mark_iff (T : MeshPatch E) (w : T.C → Fin 4 → E) (p : E) :
    p ∈ marks T w ↔ ∃ c i, w c i = p := by
  classical
  simp [marks]

def initialPatch (T : MeshPatch E) (w : T.C → Fin 4 → E) := refineSharedEdges T (marks T w)

theorem all_ports (T : MeshPatch E) (w : T.C → Fin 4 → E) (hw : ∀ c i, w c i ∈ T.rim c) :
    (initialPatch T w).ports = T.ports ∪ ⋃ c, range (w c) := by
  rw [initialPatch,refine_ports]
  congr 1
  ext x
  constructor
  · rintro ⟨h,_⟩
    obtain ⟨c,i,e⟩ := (mark_iff T w x).mp h
    exact mem_iUnion.mpr ⟨c,i,e⟩
  · intro h
    obtain ⟨c,i,rfl⟩ := mem_iUnion.mp h
    exact ⟨(mark_iff T w _).mpr ⟨c,i,rfl⟩,T.rim_graph c (hw c i)⟩

theorem preserves_original_ports (T : MeshPatch E) (w : T.C → Fin 4 → E)
    (hw : ∀ c i, w c i ∈ T.rim c) (V : Set E) (old : T.ports ⊆ V)
    (marked : ∀ c i, w c i ∈ V) : (initialPatch T w).ports ⊆ V := by
  rw [all_ports T w hw]
  exact union_subset old (iUnion_subset fun c _ ⟨i,e⟩ => e ▸ marked c i)

/-- A target grid node on each of two distinct square sides yields the two
actual distinct open subedges required for a target cut. Both endpoint
parameters, all chart choices, and all fresh grids are produced here. -/
theorem initial_shared_grids (T : MeshPatch E) (w : T.C → Fin 4 → E)
    (hw : ∀ c i, w c i ∈ T.rim c) (inj : ∀ c, Function.Injective (w c))
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ (q : T.C → (ℝ × ℝ) → E) (π : T.C → Equiv.Perm (Fin 4)) (G : T.C → SquareGrid m),
      (∀ c, IsPLHomeomorphOn (q c) BingMarkedSquareCharts.square (T.X.disk c)) ∧
      (∀ c i, q c (BingMarkedSquareCharts.corner i) = w c (π c i)) ∧
      (∀ c, PlanarGridPorts.staggered (G c) ∧
        Disjoint (PlanarGridPorts.ports (q c) (G c)) (initialPatch T w).ports) ∧
      (∀ c d, c ≠ d → Disjoint (PlanarGridPorts.ports (q c) (G c))
        (PlanarGridPorts.ports (q d) (G d))) ∧
      ∀ c, ∀ s t : SquareSide, s ≠ t → ∀ x ∈ side s, ∀ y ∈ side t,
        x ∈ PlanarGridPorts.nodes (G c) \ fourCorners → y ∈ PlanarGridPorts.nodes (G c) \ fourCorners →
        ∃ i j : (initialPatch T w).I, i ≠ j ∧
          (initialPatch T w).rims c i ∧ (initialPatch T w).rims c j ∧
          (∃ r ∈ Ioo (0:ℝ) 1, (initialPatch T w).X.arc i r = q c x) ∧
          ∃ r ∈ Ioo (0:ℝ) 1, (initialPatch T w).X.arc j r = q c y := by
  classical
  letI := T.fC
  let R := initialPatch T w
  letI := R.fI
  choose π q hq hmark himage using fun c : T.C =>
    BingMarkedSquareCharts.exists_square_chart_with_marked_corners (T.X.chart_pl c) (w c) (hw c) (inj c)
  have finite : R.ports.Finite := (finite_range (fun p : R.I × Bool => R.X.arc p.1 (portParam p.2))).subset
    (fun _ ⟨i,b,h⟩ => ⟨(i,b),h.symm⟩)
  obtain ⟨G,hg,hgj⟩ := PlanarGridPorts.choose_patch_grids q (fun c => (hq c).bijOn.injOn) R.ports finite m hm
  refine ⟨q,π,G,hq,hmark,hg,hgj,?_⟩
  intro c s t st x hx y hy mx my
  have corners (c : T.C) : q c '' fourCorners ⊆ (↑(marks T w) : Set E) := by
    rw [show q c '' fourCorners = range (w c) from himage c]
    rintro _ ⟨k,rfl⟩
    exact (mark_iff T w _).mpr ⟨c,k,rfl⟩
  exact square_cut_ports T (marks T w) c (q c) (hq c) (corners c) st hx hy
    (disjoint_left.mp (hg c).2 (mem_image_of_mem (q c) mx))
    (disjoint_left.mp (hg c).2 (mem_image_of_mem (q c) my))

end RauzyN4.PlanarSharedInitialGrid

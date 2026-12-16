import RauzyN4.AnnularSingularTriangulation

/-!
The actual normal double locus supplies its own finite connected
branches.  Their carriers, isolation, circle/arc classification, and
marked boundary are obtained from the actual finite one-manifold
triangulation.  No branch family or branch count is an input.
-/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularFiniteBranches

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem boundary_component_space
    (n : ℕ) (K : Geometry.SimplicialComplex ℝ E) (c : ConnectedComponents K.space) :
    (boundaryComplex n (connectedComponentComplex K c)).space =
      (boundaryComplex n K).space ∩ (connectedComponentComplex K c).space := by
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [connectedComponentComplex_mk, boundaryComplex_space_restrict_connectedComponentIn,
    restrict_connectedComponentIn_space]

/-- The finite triangulation of the literal double locus, with its
literal marked boundary. -/
structure Data (S Bd : Set E) where
  complex : Geometry.SimplicialComplex ℝ E
  finite_faces : complex.faces.Finite
  space_eq : complex.space = S
  manifold : IsCombinatorialManifoldWithBoundary 1 complex
  boundary_eq : (boundaryComplex 1 complex).space = S ∩ Bd

namespace Data

variable {S Bd : Set E}

abbrev Branch (T : Data S Bd) := ConnectedComponents T.complex.space

instance (T : Data S Bd) : Finite T.Branch := by
  letI : Finite T.complex.faces := T.finite_faces.to_subtype
  exact finite_connectedComponents_space T.complex

noncomputable instance (T : Data S Bd) : Fintype T.Branch := Fintype.ofFinite _

def branchComplex (T : Data S Bd) (c : T.Branch) : Geometry.SimplicialComplex ℝ E :=
  connectedComponentComplex T.complex c

def carrier (T : Data S Bd) (c : T.Branch) : Set E := (T.branchComplex c).space

theorem branch_finite (T : Data S Bd) (c : T.Branch) : (T.branchComplex c).faces.Finite := by
  letI : Finite T.complex.faces := T.finite_faces.to_subtype
  exact connectedComponentComplex_faces_finite T.complex c

theorem branch_connected (T : Data S Bd) (c : T.Branch) : IsConnected (T.carrier c) :=
  isConnected_connectedComponentComplex_space T.complex c

theorem branch_manifold (T : Data S Bd) (c : T.Branch) :
    IsCombinatorialManifoldWithBoundary 1 (T.branchComplex c) :=
  T.manifold.connectedComponentComplex c

theorem branch_polyhedron (T : Data S Bd) (c : T.Branch) : IsPolyhedron (T.carrier c) := by
  letI : Finite (T.branchComplex c).faces := (T.branch_finite c).to_subtype
  exact isPolyhedron_space (T.branchComplex c)

theorem branch_closed (T : Data S Bd) (c : T.Branch) : IsClosed (T.carrier c) :=
  (T.branch_polyhedron c).isClosed

theorem branch_compact (T : Data S Bd) (c : T.Branch) : IsCompact (T.carrier c) :=
  (T.branch_polyhedron c).isCompact

theorem iUnion_carrier (T : Data S Bd) : (⋃ c : T.Branch, T.carrier c) = S :=
  (iUnion_connectedComponentComplex_space T.complex).trans T.space_eq

theorem carrier_subset (T : Data S Bd) (c : T.Branch) : T.carrier c ⊆ S := by
  intro x hx
  rw [← T.iUnion_carrier]
  exact mem_iUnion.mpr ⟨c, hx⟩

theorem pairwise_disjoint (T : Data S Bd) :
    Pairwise fun c d : T.Branch => Disjoint (T.carrier c) (T.carrier d) :=
  pairwise_disjoint_connectedComponentComplex_space T.complex

theorem rest_polyhedron (T : Data S Bd) (c : T.Branch) :
    IsPolyhedron (S \ T.carrier c) := by
  have heq : S \ T.carrier c =
      ⋃ d : {d : T.Branch // d ≠ c}, T.carrier d := by
    ext x
    constructor
    · rintro ⟨hxS, hxc⟩
      obtain ⟨d, hxd⟩ := mem_iUnion.mp (T.iUnion_carrier.symm.subset hxS)
      exact mem_iUnion.mpr ⟨⟨d, fun h => hxc (h ▸ hxd)⟩, hxd⟩
    · intro hx
      obtain ⟨d, hxd⟩ := mem_iUnion.mp hx
      exact ⟨T.carrier_subset d hxd,
        Set.disjoint_left.mp (T.pairwise_disjoint d.property) hxd⟩
  rw [heq]
  exact IsPolyhedron.iUnion fun d => T.branch_polyhedron d

theorem rest_closed (T : Data S Bd) (c : T.Branch) : IsClosed (S \ T.carrier c) :=
  (T.rest_polyhedron c).isClosed

/-- The marked wall on each actual branch is exactly its intrinsic
one-manifold boundary. -/
theorem branch_boundary (T : Data S Bd) (c : T.Branch) :
    (boundaryComplex 1 (T.branchComplex c)).space = T.carrier c ∩ Bd := by
  change (boundaryComplex 1 (connectedComponentComplex T.complex c)).space = _
  rw [boundary_component_space, T.boundary_eq]
  ext x
  exact ⟨fun h => ⟨h.2, h.1.2⟩,
    fun h => ⟨⟨T.carrier_subset c h.1, h.2⟩, h.1⟩⟩

theorem branch_isPLBall_of_meets_boundary (T : Data S Bd) {c : T.Branch}
    (hc : (T.carrier c ∩ Bd).Nonempty) : IsPLBall 1 (T.carrier c) := by
  letI : Finite (T.branchComplex c).faces := (T.branch_finite c).to_subtype
  have hconn := edgeGraph_connected_of_isConnected_space (T.branchComplex c)
    (T.branch_connected c)
  apply isPLBall_one_of_edgeGraph_connected_of_exists_degree_one (T.branchComplex c)
    (T.branch_manifold c) hconn
  obtain ⟨x, hx⟩ := hc
  have hxb : x ∈ (boundaryComplex 1 (T.branchComplex c)).space := by
    rw [T.branch_boundary]
    exact hx
  obtain ⟨hxv, hdeg⟩ :=
    (NormalSingularSetTriangulation.mem_boundaryComplex_space_iff_degree
      (T.branchComplex c) (T.branch_manifold c)).mp hxb
  exact ⟨⟨x, hxv⟩, hdeg⟩

theorem branch_isPLSphere_of_disjoint_boundary (T : Data S Bd) {c : T.Branch}
    (hc : Disjoint (T.carrier c) Bd) : IsPLSphere 1 (T.carrier c) := by
  letI : Finite (T.branchComplex c).faces := (T.branch_finite c).to_subtype
  have hman : IsCombinatorialManifold 1 (T.branchComplex c) := by
    apply (isCombinatorialManifold_one_iff (T.branchComplex c)).mpr
    obtain ⟨hcard, hneighbors⟩ :=
      (isCombinatorialManifoldWithBoundary_one_iff (T.branchComplex c)).mp
        (T.branch_manifold c)
    refine ⟨hcard, ?_⟩
    intro x hx
    rcases hneighbors x hx with ⟨a, ha⟩ | ⟨a, b, hab, habset⟩
    · have hdeg : ((SimplicialComplex.edgeGraph (T.branchComplex c)).neighborSet
          (⟨x, hx⟩ : (T.branchComplex c).vertices)).ncard = 1 := by
        rw [SimplicialComplex.ncard_neighborSet_edgeGraph, ha, Set.ncard_singleton]
      have hxb : x ∈ (boundaryComplex 1 (T.branchComplex c)).space :=
        (NormalSingularSetTriangulation.mem_boundaryComplex_space_iff_degree
          (T.branchComplex c) (T.branch_manifold c)).mpr ⟨hx, hdeg⟩
      rw [T.branch_boundary] at hxb
      exact (Set.disjoint_left.mp hc hxb.1 hxb.2).elim
    · exact ⟨a, b, hab, habset⟩
  exact isPLSphere_one_of_edgeGraph_connected (T.branchComplex c) hman
    (edgeGraph_connected_of_isConnected_space (T.branchComplex c) (T.branch_connected c))

/-- Every actual component is a circle missing the marked wall or an
arc whose two endpoints are on that wall. -/
theorem branch_circle_or_arc (T : Data S Bd) (c : T.Branch) :
    (IsPLSphere 1 (T.carrier c) ∧ Disjoint (T.carrier c) Bd) ∨
      (IsPLBall 1 (T.carrier c) ∧ (T.carrier c ∩ Bd).Nonempty) := by
  by_cases hc : (T.carrier c ∩ Bd).Nonempty
  · exact Or.inr ⟨T.branch_isPLBall_of_meets_boundary hc, hc⟩
  · have hdis : Disjoint (T.carrier c) Bd := Set.disjoint_left.mpr
      (fun x hx hxb => hc ⟨x, hx, hxb⟩)
    exact Or.inl ⟨T.branch_isPLSphere_of_disjoint_boundary hdis, hdis⟩

/-- Transfer to the actual target subtype, without replacing the
target map or choosing new branch carriers. -/
def inCarrier (T : Data S Bd) (K : Set E) (c : T.Branch) : Set K :=
  ((↑) : K → E) ⁻¹' T.carrier c

theorem image_inCarrier (T : Data S Bd) {K : Set E} (hSK : S ⊆ K) (c : T.Branch) :
    ((↑) : K → E) '' T.inCarrier K c = T.carrier c := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hx
  · intro x hx
    exact ⟨⟨x, hSK (T.carrier_subset c hx)⟩, hx, rfl⟩

theorem inCarrier_connected (T : Data S Bd) {K : Set E} (hSK : S ⊆ K) (c : T.Branch) :
    IsConnected (T.inCarrier K c) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := (T.branch_connected c).nonempty
    exact ⟨⟨x, hSK (T.carrier_subset c hx)⟩, hx⟩
  · apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [T.image_inCarrier hSK]
    exact (T.branch_connected c).isPreconnected

theorem inCarrier_closed (T : Data S Bd) (K : Set E) (c : T.Branch) :
    IsClosed (T.inCarrier K c) := (T.branch_closed c).preimage continuous_subtype_val

theorem iUnion_inCarrier (T : Data S Bd) (K : Set E) :
    (⋃ c : T.Branch, T.inCarrier K c) = ((↑) : K → E) ⁻¹' S := by
  ext x
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := mem_iUnion.mp hx
    exact T.carrier_subset c hc
  · intro hx
    obtain ⟨c, hc⟩ := mem_iUnion.mp (T.iUnion_carrier.symm.subset hx)
    exact mem_iUnion.mpr ⟨c, hc⟩

theorem inCarrier_pairwise_disjoint (T : Data S Bd) (K : Set E) :
    Pairwise fun c d : T.Branch => Disjoint (T.inCarrier K c) (T.inCarrier K d) := by
  intro c d hcd
  exact Set.disjoint_left.mpr fun x hx hy =>
    Set.disjoint_left.mp (T.pairwise_disjoint hcd) hx hy

theorem inCarrier_rest_closed (T : Data S Bd) (K : Set E) (c : T.Branch) :
    IsClosed (((↑) : K → E) ⁻¹' S \ T.inCarrier K c) :=
  (T.rest_closed c).preimage continuous_subtype_val

end Data

open AnnularNormalization

/-- Raw normal crossings on the actual surface map produce the finite
branch package internally.  The target is the actual closed double. -/
theorem exists_actual_finite_branches
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsCombinatorialManifold 3 K) :
    letI := combinatorialChartedSpace K hK
    ∀ (D : FiniteSurfaceMap K.space) (BdM : Set K.space),
      (∀ x ∈ D.domain, ∃ V ∈ 𝓝[D.domain] x, Set.InjOn D V) →
      D '' D.domain ∩ BdM = Set.range D.boundary →
      (∀ y ∈ doublePointSet D D.domain,
        ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) K.space, y ∈ e.source ∧
          HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ D ⁻¹' e.source)
            (e '' (e.source ∩ BdM)) (e y)) →
      Nonempty (Data (Subtype.val '' doublePointSet D D.domain) (Subtype.val '' BdM)) := by
  letI := combinatorialChartedSpace K hK
  intro D BdM hloc himage hcross
  obtain ⟨G, hGfin, hGspace, hGman, hGbd⟩ :=
    FiniteSurfaceMap.exists_triangulation_image_doublePointSet K hK D BdM hloc himage hcross
  exact ⟨⟨G, hGfin, hGspace, hGman, hGbd⟩⟩

/-- The family lives in the actual manifold and covers precisely the
actual double points.  This is the finite family used by strict
branch-deletion induction. -/
theorem actual_branch_family_properties
    {K : Geometry.SimplicialComplex ℝ E} {Dpp BdM : Set K.space}
    (T : Data (Subtype.val '' Dpp) (Subtype.val '' BdM)) :
    (⋃ c : T.Branch, T.inCarrier K.space c) = Dpp ∧
      (∀ c, IsConnected (T.inCarrier K.space c)) ∧
      (∀ c, IsClosed (T.inCarrier K.space c)) ∧
      (Pairwise fun c d : T.Branch =>
        Disjoint (T.inCarrier K.space c) (T.inCarrier K.space d)) ∧
      ∀ c, IsClosed (Dpp \ T.inCarrier K.space c) := by
  have heq : ((↑) : K.space → E) ⁻¹' (Subtype.val '' Dpp) = Dpp := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact Subtype.val_injective hyx ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hsub : Subtype.val '' Dpp ⊆ K.space := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  refine ⟨(T.iUnion_inCarrier K.space).trans heq,
    T.inCarrier_connected hsub, T.inCarrier_closed K.space,
    T.inCarrier_pairwise_disjoint K.space, ?_⟩
  intro c
  have hset := congrArg (fun U : Set K.space => U \ T.inCarrier K.space c) heq
  exact hset ▸ T.inCarrier_rest_closed K.space c

end RauzyN4.AnnularFiniteBranches

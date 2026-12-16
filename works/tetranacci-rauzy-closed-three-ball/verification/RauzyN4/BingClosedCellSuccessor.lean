import RauzyN4.BingClosedCellSuccessorProper
import DifferentialGeometry.Topology.PiecewiseLinear.FiniteGluing

/-! Relative matching in finitely many closed three-cells. The interiors may
be separated while their boundary faces coincide. The data allowed on the
common faces are two-dimensional. On each active cell the three-dimensional
map is built by filling the boundary and matching the two proper disks. -/

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.BingClosedCellSuccessor

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Triangle := Fin 3 → ℝ

/-- Actual intersections with one cell are either both empty or two complete
proper disks whose entire boundary circles correspond under the boundary map. -/
def CellTrace (B S T : Set E) (b : E → E) : Prop :=
  (S ∩ B = ∅ ∧ T ∩ B = ∅) ∨
    ∃ r s : Triangle → E,
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) (S ∩ B) ∧
      IsPLHomeomorphOn s (stdSimplex ℝ (Fin 3)) (T ∩ B) ∧
      (S ∩ B) ∩ frontier B = r '' stdSimplexBoundary 2 ∧
      (T ∩ B) ∩ frontier B = s '' stdSimplexBoundary 2 ∧
      b '' (r '' stdSimplexBoundary 2) = s '' stdSimplexBoundary 2

theorem extend_matching_one_cell {B S T : Set E} (hB : IsPLBall 3 B)
    {b : E → E} (hb : IsPLHomeomorphOn b (frontier B) (frontier B))
    (ht : CellTrace B S T b) :
    ∃ f : E → E, IsPLHomeomorphOn f B B ∧ EqOn f b (frontier B) ∧
      f '' (S ∩ B) = T ∩ B := by
  classical
  obtain ⟨q,hq⟩ := hB
  have hB' : IsPLBall 3 B := ⟨q,hq⟩
  have hfront := hq.image_stdSimplexBoundary (n := 2)
  have hb' : IsPLHomeomorphOn b (q '' stdSimplexBoundary 3) (q '' stdSimplexBoundary 3) := by
    rw [hfront]
    exact hb
  obtain ⟨g,hg,hgb⟩ := exists_isPLHomeomorphOn_extension_of_stdSimplexBoundary hq hq hb'
  rw [hfront] at hgb
  rcases ht with ⟨hS,hT⟩ | ⟨r,s,hr,hs,hro,hso,hrim⟩
  · refine ⟨g,hg,hgb,?_⟩
    rw [hS,hT,Set.image_empty]
  let D := g '' (S ∩ B)
  have hgD : IsPLHomeomorphOn g (S ∩ B) D :=
    hg.restrict (show IsPLBall 2 (S ∩ B) from ⟨r,hr⟩).isPolyhedron inter_subset_right
  have hD : D ⊆ B := (image_mono (show S ∩ B ⊆ B from inter_subset_right)).trans hg.image_eq.subset
  have hgb_image : g '' frontier B = frontier B := hgb.image_eq.trans hb.image_eq
  have hro_sub : r '' stdSimplexBoundary 2 ⊆ frontier B := hro.symm.subset.trans inter_subset_right
  have hrim' : (g ∘ r) '' stdSimplexBoundary 2 = s '' stdSimplexBoundary 2 := by
    rw [Set.image_comp]
    exact (hgb.mono hro_sub).image_eq.trans hrim
  have htrace : D ∩ frontier B = (g ∘ r) '' stdSimplexBoundary 2 := by
    calc
      D ∩ frontier B = D ∩ (g '' frontier B) := congrArg (D ∩ ·) hgb_image.symm
      _ = g '' ((S ∩ B) ∩ frontier B) := (Set.image_inter_on
        (fun x hx y hy h => hg.bijOn.injOn (hB'.isPolyhedron.isClosed.frontier_subset hx) hy.2 h)).symm
      _ = (g ∘ r) '' stdSimplexBoundary 2 := by rw [hro,Set.image_comp]
  obtain ⟨v,hv,_,_,hvfix,_,hvd⟩ :=
    BingClosedCellSuccessorProper.exists_supported_ambient_homeomorph_matching_proper_disks
      hB' (hr.trans hgD) hs hD inter_subset_right htrace hso hrim'
  refine ⟨v ∘ g,hg.trans hv,?_,?_⟩
  · intro x hx
    have hgx : g x ∈ frontier B := hgb_image.subset (Set.mem_image_of_mem _ hx)
    exact (hvfix hgx).trans (hgb hx)
  · rw [Set.image_comp]
    exact hvd

/-- Only maps of cell boundaries are input. Restrictions on different
cells agree on their full shared face and carry it onto itself. -/
structure BoundaryMatching {ι : Type*} (C : ι → Set E) (S T : Set E) where
  ball : ∀ i, IsPLBall 3 (C i)
  separated : Pairwise fun i j => Disjoint (interior (C i)) (interior (C j))
  boundary : ι → E → E
  boundary_pl : ∀ i, IsPLHomeomorphOn (boundary i) (frontier (C i)) (frontier (C i))
  trace : ∀ i, CellTrace (C i) S T (boundary i)
  agree : ∀ i j, i ≠ j → EqOn (boundary i) (boundary j) (C i ∩ C j)
  face_image : ∀ i j, i ≠ j → boundary i '' (C i ∩ C j) = C i ∩ C j
  exterior_fixed : ∀ i, EqOn (boundary i) id (C i ∩ frontier (⋃ j, C j))
  outside : S \ (⋃ j, C j) = T \ (⋃ j, C j)

theorem shared_subset_frontier {ι : Type*} {C : ι → Set E} {S T : Set E}
    (m : BoundaryMatching C S T) {i j : ι} (hij : i ≠ j) :
    C i ∩ C j ⊆ frontier (C i) := by
  have avoid : closure (interior (C j)) ⊆ (interior (C i))ᶜ :=
    closure_minimal (fun _ hj hi => Set.disjoint_left.mp (m.separated hij) hi hj)
      isOpen_interior.isClosed_compl
  rw [(m.ball j).closure_interior (n := 2)] at avoid
  exact fun _ h => ⟨subset_closure h.1,avoid h.2⟩

private theorem split_by_cells {ι : Type*} (C : ι → Set E) (S : Set E) :
    S = (S \ (⋃ i, C i)) ∪ (⋃ i, S ∩ C i) := by
  classical
  ext x
  constructor
  · intro hx
    by_cases h : x ∈ ⋃ i, C i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨i,hx,hi⟩)
    · exact Or.inl ⟨hx,h⟩
  · rintro (hs | hs)
    · exact hs.1
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hs
      exact hi.1

/-- The entire old set is carried to the entire new set. In particular one
may supply the actual images of the reference sphere. Supports in touching
closed cells are glued along the specified face maps. -/
theorem exists_ambient_matching {ι : Type*} [Finite ι] {C : ι → Set E} {S T : Set E}
    (m : BoundaryMatching C S T) :
    ∃ G : E ≃ₜ E, G '' S = T ∧ (∀ i, G '' C i = C i) ∧
      (∀ i, IsPLHomeomorphOn G (C i) (C i)) ∧
      (∀ i, EqOn G (m.boundary i) (frontier (C i))) ∧
      (∀ i, G '' (S ∩ C i) = T ∩ C i) ∧
      EqOn G id (interior (⋃ i, C i))ᶜ ∧ EqOn G.symm id (interior (⋃ i, C i))ᶜ := by
  classical
  choose f hf hfront htrace using fun i => extend_matching_one_cell (m.ball i) (m.boundary_pl i) (m.trace i)
  have hc (i j) : EqOn (f i) (f j) (C i ∩ C j) := by
    by_cases he : i = j
    · subst j
      exact Set.eqOn_refl _ _
    · intro x hx
      exact ((hfront i) (shared_subset_frontier m he hx)).trans
        ((m.agree i j he hx).trans ((hfront j) (shared_subset_frontier m (Ne.symm he) ⟨hx.2,hx.1⟩)).symm)
  have hm (i j) : f i '' (C i ∩ C j) = C i ∩ C j := by
    by_cases he : i = j
    · subst j
      simpa using (hf i).image_eq
    · exact ((hfront i).mono (shared_subset_frontier m he)).image_eq.trans (m.face_image i j he)
  obtain ⟨g,hg,hgf⟩ := exists_isPLHomeomorphOn_iUnion
    (fun i => (m.ball i).isPolyhedron) hf hc hm
  have hU : IsPolyhedron (⋃ i, C i) := IsPolyhedron.iUnion fun i => (m.ball i).isPolyhedron
  have hfix : EqOn g id (frontier (⋃ i, C i)) := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hU.isClosed.frontier_subset hx)
    have hxi : x ∈ frontier (C i) := ⟨subset_closure hi,
      fun h => hx.2 (interior_mono (subset_iUnion C i) h)⟩
    exact (hgf i hi).trans ((hfront i hxi).trans (m.exterior_fixed i ⟨hi,hx⟩))
  obtain ⟨G,_,hGg,hoff,hback⟩ :=
    BingClosedCellSuccessorProper.extend_ball_matching_to_ambient hU hg hfix
  have hGf (i) : EqOn G (f i) (C i) := (hGg.mono (subset_iUnion C i)).trans (hgf i)
  have hGt (i) : G '' (S ∩ C i) = T ∩ C i :=
    ((hGf i).mono inter_subset_right).image_eq.trans (htrace i)
  have hGo : G '' (S \ ⋃ i, C i) = S \ ⋃ i, C i := by
    exact (hoff.mono (fun x hx h => hx.2 (interior_subset h))).image_eq.trans (Set.image_id _)
  refine ⟨G,?_,fun i => (hGf i).image_eq.trans (hf i).image_eq,
    fun i => (hf i).congr (hGf i),?_,hGt,hoff,hback⟩
  · calc
      G '' S = G '' ((S \ (⋃ i, C i)) ∪ (⋃ i, S ∩ C i)) := congrArg (Set.image G) (split_by_cells C S)
      _ = (T \ (⋃ i, C i)) ∪ (⋃ i, T ∩ C i) := by
        rw [Set.image_union,Set.image_iUnion,hGo,m.outside]
        simp only [hGt]
      _ = T := (split_by_cells C T).symm
  · intro i
    exact ((hGf i).mono (m.ball i).isPolyhedron.isClosed.frontier_subset).trans (hfront i)

/-- A fixed-boundary specification needs just the two actual proper disk
charts and their common rim in each active closed cell. -/
def fixedBoundaryMatching {ι : Type*} {C : ι → Set E} {S T : Set E}
    (hB : ∀ i, IsPLBall 3 (C i))
    (hdis : Pairwise fun i j => Disjoint (interior (C i)) (interior (C j)))
    (htrace : ∀ i, CellTrace (C i) S T id)
    (hout : S \ (⋃ i, C i) = T \ (⋃ i, C i)) : BoundaryMatching C S T where
  ball := hB
  separated := hdis
  boundary := fun _ => id
  boundary_pl := fun i => ((hB i).isPLSphere_frontier (n := 2)).isPolyhedron.isPLHomeomorphOn_id
  trace := htrace
  agree := fun _ _ _ => Set.eqOn_refl _ _
  face_image := fun _ _ _ => Set.image_id _
  exterior_fixed := fun _ => Set.eqOn_refl _ _
  outside := hout

/-- In a fixed-boundary active cell, the two surfaces really meet. Thus a
pair of distinct members of a disjoint terminal sequence needs moving face
data, even when both cell meshes are arbitrarily fine. -/
theorem fixed_rim_forces_intersection {B S T : Set E}
    (h : CellTrace B S T id) (hn : (S ∩ B).Nonempty) :
    ((S ∩ T) ∩ frontier B).Nonempty := by
  rcases h with ⟨he,_⟩ | ⟨r,s,hr,_,h₀,h₁,hrim⟩
  · exact (hn.ne_empty he).elim
  · rw [Set.image_id] at hrim
    obtain ⟨x,hx⟩ := (hr.isPLSphere_image_stdSimplexBoundary (n := 1)).nonempty
    have ho := h₀.symm.subset hx
    have ht := h₁.symm.subset (hrim.subset hx)
    exact ⟨x,⟨ho.1.1,ht.1.1⟩,ho.2⟩

/-- Mesh estimates on actual cells and their preimages under the specific
previous chart apply to the same ambient update. The number of cells does
not enter the bound, including when the moving point is on a shared face. -/
theorem exists_controlled_successor {ι : Type*} [Finite ι] {C : ι → Set E}
    (h : E ≃ₜ E) {A T : Set E} (m : BoundaryMatching C (h '' A) T)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hmesh : ∀ i, diam (C i) < ε) (hpull : ∀ i, diam (h.symm '' C i) < δ) :
    ∃ k : E ≃ₜ E, k '' A = T ∧
      (∀ x, dist (k x) (h x) < ε) ∧
      (∀ y, dist (k.symm y) (h.symm y) < δ) ∧
      EqOn k h (h ⁻¹' (interior (⋃ i, C i))ᶜ) ∧
      EqOn k.symm h.symm (interior (⋃ i, C i))ᶜ ∧
      (∀ i, k '' (h.symm '' C i) = C i) ∧
      (∀ i, k '' (h.symm '' ((h '' A) ∩ C i)) = T ∩ C i) := by
  classical
  obtain ⟨g,ht,hcell,_,_,htrace,hf,hb⟩ := exists_ambient_matching m
  let k := h.trans g
  have comp (D : Set E) : k '' (h.symm '' D) = g '' D := by
    change (g ∘ h) '' (h.symm '' D) = g '' D
    rw [Set.image_comp]
    exact congrArg (Set.image g) (h.toEquiv.image_symm_image D)
  have hback (i) : MapsTo g.symm (C i) (C i) := by
    intro y hy
    obtain ⟨z,hz,he⟩ := (hcell i).symm.subset hy
    rw [← he,g.symm_apply_apply]
    exact hz
  refine ⟨k,?_,?_,?_,fun x hx => hf hx,fun y hy => congrArg h.symm (hb hy),
    fun i => (comp _).trans (hcell i),fun i => (comp _).trans (htrace i)⟩
  · change (g ∘ h) '' A = T
    rw [Set.image_comp]
    exact ht
  · intro x
    change dist (g (h x)) (h x) < ε
    by_cases hx : h x ∈ ⋃ i, C i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact (dist_le_diam_of_mem (m.ball i).isPolyhedron.isCompact.isBounded
        ((hcell i).subset (Set.mem_image_of_mem g hi)) hi).trans_lt (hmesh i)
    · rw [hf (show h x ∈ (interior (⋃ i, C i))ᶜ from fun p => hx (interior_subset p)),id_eq,dist_self]
      exact hε
  · intro y
    change dist (h.symm (g.symm y)) (h.symm y) < δ
    by_cases hy : y ∈ ⋃ i, C i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      exact (dist_le_diam_of_mem ((m.ball i).isPolyhedron.isCompact.image h.symm.continuous).isBounded
        (Set.mem_image_of_mem h.symm (hback i hi)) (Set.mem_image_of_mem h.symm hi)).trans_lt (hpull i)
    · rw [hb (show y ∈ (interior (⋃ i, C i))ᶜ from fun p => hy (interior_subset p)),id_eq,dist_self]
      exact hδ

/-- A finite common face family, with all cell boundaries expressed as
unions of its members. The maps need only be PL on the indicated faces.
Faces of dimension zero or one can also occur. -/
structure FaceAtlas {ι κ : Type*} (C : ι → Set E) (F : κ → Set E) where
  poly : ∀ k, IsPolyhedron (F k)
  map : κ → E → E
  face_pl : ∀ k, IsPLHomeomorphOn (map k) (F k) (F k)
  edge_agree : ∀ k l, EqOn (map k) (map l) (F k ∩ F l)
  edge_image : ∀ k l, map k '' (F k ∩ F l) = F k ∩ F l
  cover : ∀ i, ∃ J : Set κ, frontier (C i) = ⋃ k ∈ J, F k
  outer_fixed : ∀ k, EqOn (map k) id (F k ∩ frontier (⋃ i, C i))

def FacewiseTrace {ι κ : Type*} {C : ι → Set E} {F : κ → Set E}
    (a : FaceAtlas C F) (S T : Set E) (i : ι) : Prop :=
  (S ∩ C i = ∅ ∧ T ∩ C i = ∅) ∨
    ∃ r s : Triangle → E,
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) (S ∩ C i) ∧
      IsPLHomeomorphOn s (stdSimplex ℝ (Fin 3)) (T ∩ C i) ∧
      (S ∩ C i) ∩ frontier (C i) = r '' stdSimplexBoundary 2 ∧
      (T ∩ C i) ∩ frontier (C i) = s '' stdSimplexBoundary 2 ∧
      ∀ k, a.map k '' ((r '' stdSimplexBoundary 2) ∩ F k) =
        (s '' stdSimplexBoundary 2) ∩ F k

/-- The raw face maps automatically give matching maps on each complete
cell boundary, surjectivity on every cell coincidence, and the required
transport of the entire disk rim. -/
theorem boundary_matching_of_facewise_traces {ι κ : Type*} [Finite κ]
    {C : ι → Set E} {F : κ → Set E} {S T : Set E} (a : FaceAtlas C F)
    (hB : ∀ i, IsPLBall 3 (C i))
    (hdis : Pairwise fun i j => Disjoint (interior (C i)) (interior (C j)))
    (htrace : ∀ i, FacewiseTrace a S T i)
    (hout : S \ (⋃ i, C i) = T \ (⋃ i, C i)) :
    Nonempty (BoundaryMatching C S T) := by
  classical
  obtain ⟨g,hg,hgf⟩ := exists_isPLHomeomorphOn_iUnion a.poly a.face_pl a.edge_agree a.edge_image
  have hGF (k) : g '' F k = F k := (hgf k).image_eq.trans (a.face_pl k).image_eq
  have hskin (i) : frontier (C i) ⊆ ⋃ k, F k := by
    obtain ⟨J,hJ⟩ := a.cover i
    rw [hJ]
    exact Set.iUnion₂_subset fun k _ => subset_iUnion F k
  have hGi (i) : g '' frontier (C i) = frontier (C i) := by
    obtain ⟨J,hJ⟩ := a.cover i
    rw [hJ]
    simp only [Set.image_iUnion,hGF]
  have hgp (i) : IsPLHomeomorphOn g (frontier (C i)) (frontier (C i)) := by
    have H := hg.restrict ((hB i).isPLSphere_frontier (n := 2)).isPolyhedron (hskin i)
    rwa [hGi i] at H
  have htouch {i j : ι} (hij : i ≠ j) : C i ∩ C j ⊆ frontier (C i) := by
    have hz : closure (interior (C j)) ⊆ (interior (C i))ᶜ :=
      closure_minimal (fun _ hj hi => Set.disjoint_left.mp (hdis hij) hi hj) isOpen_interior.isClosed_compl
    rw [(hB j).closure_interior (n := 2)] at hz
    exact fun _ h => ⟨subset_closure h.1,hz h.2⟩
  refine ⟨⟨hB,hdis,fun _ => g,hgp,?_,fun _ _ _ => Set.eqOn_refl _ _,?_,?_,hout⟩⟩
  · intro i
    rcases htrace i with h | ⟨r,s,hr,hs,h₀,h₁,hmatch⟩
    · exact Or.inl h
    refine Or.inr ⟨r,s,hr,hs,h₀,h₁,?_⟩
    have h₀S : r '' stdSimplexBoundary 2 ⊆ ⋃ k, F k :=
      h₀.symm.subset.trans (inter_subset_right.trans (hskin i))
    have h₁S : s '' stdSimplexBoundary 2 ⊆ ⋃ k, F k :=
      h₁.symm.subset.trans (inter_subset_right.trans (hskin i))
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨k,hk⟩ := mem_iUnion.mp (h₀S hx)
      rw [hgf k hk]
      exact ((hmatch k).subset (Set.mem_image_of_mem _ ⟨hx,hk⟩)).1
    · intro y hy
      obtain ⟨k,hk⟩ := mem_iUnion.mp (h₁S hy)
      obtain ⟨x,hx,he⟩ := (hmatch k).symm.subset ⟨hy,hk⟩
      exact ⟨x,hx.1,(hgf k hx.2).trans he⟩
  · intro i j hij
    have hmeet : C i ∩ C j = frontier (C i) ∩ frontier (C j) := by
      exact Subset.antisymm (fun _ h => ⟨htouch hij h,htouch (Ne.symm hij) ⟨h.2,h.1⟩⟩)
        (fun _ h => ⟨(hB i).isPolyhedron.isClosed.frontier_subset h.1,
          (hB j).isPolyhedron.isClosed.frontier_subset h.2⟩)
    rw [hmeet,Set.image_inter_on (fun x hx y hy he => hg.bijOn.injOn (hskin j hx) (hskin i hy) he),
      hGi,hGi]
  · intro i x hx
    have hxfr : x ∈ frontier (C i) := ⟨subset_closure hx.1,
      fun h => hx.2.2 (interior_mono (subset_iUnion C i) h)⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hskin i hxfr)
    exact (hgf k hk).trans (a.outer_fixed k ⟨hk,hx.2⟩)

theorem exists_controlled_successor_of_facewise_traces {ι κ : Type*} [Finite ι] [Finite κ]
    {C : ι → Set E} {F : κ → Set E} (a : FaceAtlas C F) (h : E ≃ₜ E)
    {A T : Set E} (hB : ∀ i, IsPLBall 3 (C i))
    (hdis : Pairwise fun i j => Disjoint (interior (C i)) (interior (C j)))
    (htrace : ∀ i, FacewiseTrace a (h '' A) T i)
    (hout : (h '' A) \ (⋃ i, C i) = T \ (⋃ i, C i))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hmesh : ∀ i, diam (C i) < ε) (hpull : ∀ i, diam (h.symm '' C i) < δ) :
    ∃ k : E ≃ₜ E, k '' A = T ∧ (∀ x, dist (k x) (h x) < ε) ∧
      (∀ y, dist (k.symm y) (h.symm y) < δ) ∧
      EqOn k h (h ⁻¹' (interior (⋃ i, C i))ᶜ) ∧
      EqOn k.symm h.symm (interior (⋃ i, C i))ᶜ ∧
      (∀ i, k '' (h.symm '' C i) = C i) ∧
      (∀ i, k '' (h.symm '' ((h '' A) ∩ C i)) = T ∩ C i) := by
  obtain ⟨m⟩ := boundary_matching_of_facewise_traces a hB hdis htrace hout
  exact exists_controlled_successor h m hε hδ hmesh hpull

/-- For disjoint nonempty successive surfaces, no collection of cells with
pointwise fixed rims can possibly supply matching complete traces. -/
theorem disjoint_surfaces_exclude_fixed_rims {ι : Type*} {C : ι → Set E} {S T : Set E}
    (hn : S.Nonempty) (hd : Disjoint S T) :
    ¬ ((S \ (⋃ i, C i) = T \ (⋃ i, C i)) ∧ ∀ i, CellTrace (C i) S T id) := by
  rintro ⟨hout,ht⟩
  obtain ⟨x,hx⟩ := hn
  by_cases h : x ∈ ⋃ i, C i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    obtain ⟨z,hz⟩ := fixed_rim_forces_intersection (ht i) ⟨x,hx,hi⟩
    exact Set.disjoint_left.mp hd hz.1.1 hz.1.2
  · exact Set.disjoint_left.mp hd hx (hout.subset ⟨hx,h⟩).1

/-- The inverse budget can be paid before selecting the cells. One Euclidean
mesh threshold controls every subset of a previously fixed compact window. -/
theorem exists_mesh_threshold (h : E ≃ₜ E) {K : Set E} (hK : IsCompact K)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ η > 0, ∀ D ⊆ K, diam D < η → diam D < ε ∧ diam (h.symm '' D) < δ := by
  have hhalf : 0 < δ / 2 := by linarith
  obtain ⟨ρ,hρ,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous h.symm.continuous.continuousOn) (δ / 2) hhalf
  refine ⟨min ε ρ, lt_min hε hρ, ?_⟩
  intro D hD hmesh
  refine ⟨hmesh.trans_le (min_le_left _ _), ?_⟩
  apply lt_of_le_of_lt (b := δ / 2) _ (by linarith)
  apply Metric.diam_le_of_forall_dist_le hhalf.le
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact (hmod x (hD hx) y (hD hy) ((dist_le_diam_of_mem (hK.isBounded.subset hD) hx hy).trans_lt
    (hmesh.trans_le (min_le_right _ _)))).le

end RauzyN4.BingClosedCellSuccessor

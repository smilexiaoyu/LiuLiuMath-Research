import RauzyN4.PinnedLoopCompatible

/-!
Finite simultaneous carrier refinement near a specified vertex and
literal link algebra.  This is used to read both copies, the seam,
the filling disk, and its two marked rim arcs in one actual vertex link.
-/
noncomputable section

open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.FiniteMarkedBoundaryLinks

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance : DecidableEq E := Classical.decEq _

private theorem restrict_space_preserved
    {K R : Geometry.SimplicialComplex ℝ E} (hR : IsSubdivision R K)
    {P : Set E} (hP : (restrict K P).space = P) : (restrict R P).space = P := by
  have h := (hR.restrict (restrict K P) (restrict_faces_subset K P)).space_eq
  rwa [hP] at h

private theorem exists_for_finset {ι : Type} [DecidableEq ι]
    (S : Finset ι) (P : ι → Set E) :
    ∀ (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces],
      (∀ i ∈ S, IsPolyhedron (P i)) → (∀ i ∈ S, P i ⊆ K.space) →
      ∃ R : Geometry.SimplicialComplex ℝ E, IsSubdivision R K ∧ R.faces.Finite ∧
        ∀ i ∈ S, (restrict R (P i)).space = P i := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      intro K _ _ _
      refine ⟨K, IsSubdivision.refl K, Set.toFinite K.faces, ?_⟩
      intro i hi
      exact (Finset.notMem_empty i hi).elim
  | @insert i S hi ih =>
      intro K _ hpoly hsub
      obtain ⟨R, hR, hRfin, hRP⟩ := ih K
        (fun j hj => hpoly j (Finset.mem_insert_of_mem hj))
        (fun j hj => hsub j (Finset.mem_insert_of_mem hj))
      letI : Finite R.faces := hRfin.to_subtype
      obtain ⟨T, hT, hTfin, hTP⟩ := exists_isSubdivision_restrict_space R
        (hpoly i (Finset.mem_insert_self i S))
        (hR.space_eq.symm ▸ hsub i (Finset.mem_insert_self i S))
      refine ⟨T, hT.trans hR, hTfin, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hTP
      · exact restrict_space_preserved hT (hRP j hj)

/-- Every supplied set is an actual finite polyhedral carrier.  The
new vertex star is chosen inside the requested open neighbourhood,
and all marked spaces remain literally equal to the originals. -/
theorem exists_actual_marked_star
    {ι : Type} [Fintype ι] (P : ι → Set E)
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hpoly : ∀ i, IsPolyhedron (P i)) (hsub : ∀ i, P i ⊆ K.space)
    {x : E} (hx : x ∈ K.space) {U : Set E} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ R : Geometry.SimplicialComplex ℝ E, IsSubdivision R K ∧ R.faces.Finite ∧
      {x} ∈ R.faces ∧ closedStar R x ⊆ U ∧
      ∀ i, (restrict R (P i)).space = P i := by
  obtain ⟨K₀, hK₀, hK₀fin, hxK₀⟩ := exists_isSubdivision_singleton_mem K hx
  letI : Finite K₀.faces := hK₀fin.to_subtype
  obtain ⟨T, hT, hTfin, hTP⟩ := exists_for_finset Finset.univ P K₀
    (fun i _ => hpoly i) (fun i _ => hK₀.space_eq.symm ▸ hsub i)
  letI : Finite T.faces := hTfin.to_subtype
  let V : Bool → Set E := fun b => if b then ({x} : Set E)ᶜ else U
  have hV : ∀ b, IsOpen (V b) := by
    intro b
    cases b
    · exact hU
    · exact isClosed_singleton.isOpen_compl
  have hcover : T.space ⊆ ⋃ b, V b := by
    intro z _
    by_cases hzx : z = x
    · exact mem_iUnion.mpr ⟨false, hzx.symm ▸ hxU⟩
    · exact mem_iUnion.mpr ⟨true, hzx⟩
  obtain ⟨R, hR, hRfin, hsmall⟩ := exists_isSubdivision_closedStars_subset_cover T V
    (fun b => (hV b).preimage continuous_subtype_val) hcover
  letI : Finite R.faces := hRfin.to_subtype
  have hxR : {x} ∈ R.faces := hR.singleton_mem (hT.singleton_mem hxK₀)
  have hxRspace : x ∈ R.space := R.convexHull_subset_space hxR (by simp)
  have hxstar : x ∈ closedStar R x :=
    mem_of_mem_nhdsWithin hxRspace (closedStar_mem_nhdsWithin R x)
  obtain ⟨b, hb⟩ := hsmall {x} hxR
  have hstarU : closedStar R x ⊆ U := by
    cases b
    · intro z hz
      exact hb (mem_iUnion₂.mpr ⟨x, Finset.mem_singleton_self x, hz⟩)
    · have hxx : x ∈ V true := hb (mem_iUnion₂.mpr ⟨x, Finset.mem_singleton_self x, hxstar⟩)
      exact ((show x ≠ x from hxx) rfl).elim
  exact ⟨R, hR.trans (hT.trans hK₀), hRfin, hxR, hstarU,
    fun i => restrict_space_preserved hR (hTP i (Finset.mem_univ i))⟩

/-- Local equality of actual compatible carriers gives literal equality
of their vertex links in the same triangulation. -/
theorem link_eq_of_eventually_space_eq
    (T K L : Geometry.SimplicialComplex ℝ E)
    (hKT : K.faces ⊆ T.faces) (hLT : L.faces ⊆ T.faces) {x : E}
    (hgerm : ∀ᶠ y in 𝓝 x, y ∈ K.space ↔ y ∈ L.space) :
    SimplicialComplex.geometricLink K {x} = SimplicialComplex.geometricLink L {x} := by
  let I := intersectionComplex K L
  have hIspace : I.space = K.space ∩ L.space :=
    intersectionComplex_space K L (fun _ hs _ ht =>
      T.inter_subset_convexHull (hKT hs) (hLT ht))
  have hIK : I.faces ⊆ K.faces := fun _ hs => hs.1
  have hIL : I.faces ⊆ L.faces := fun _ hs => hs.2
  have hInK : I.space ∈ 𝓝[K.space] x := by
    rw [hIspace]
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hgerm] with y hy hyeq
    exact ⟨hy, hyeq.mp hy⟩
  have hInL : I.space ∈ 𝓝[L.space] x := by
    rw [hIspace]
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hgerm] with y hy hyeq
    exact ⟨hyeq.mpr hy, hy⟩
  exact (geometricLink_eq_of_space_mem_nhdsWithin hIK hInK).symm.trans
    (geometricLink_eq_of_space_mem_nhdsWithin hIL hInL)

theorem link_space_inter_of_eventually
    (T K L R : Geometry.SimplicialComplex ℝ E)
    (hKT : K.faces ⊆ T.faces) (hLT : L.faces ⊆ T.faces) (hRT : R.faces ⊆ T.faces)
    {x : E} (hgerm : ∀ᶠ y in 𝓝 x, y ∈ R.space ↔ y ∈ K.space ∧ y ∈ L.space) :
    (SimplicialComplex.geometricLink R {x}).space =
      (SimplicialComplex.geometricLink K {x}).space ∩
        (SimplicialComplex.geometricLink L {x}).space := by
  let I := intersectionComplex K L
  have hIspace : I.space = K.space ∩ L.space :=
    intersectionComplex_space K L (fun _ hs _ ht =>
      T.inter_subset_convexHull (hKT hs) (hLT ht))
  have hI : I.faces ⊆ T.faces := fun _ hs => hKT hs.1
  have heq : SimplicialComplex.geometricLink R {x} = SimplicialComplex.geometricLink I {x} := by
    apply link_eq_of_eventually_space_eq T R I hRT hI
    rw [hIspace]
    exact hgerm
  rw [heq, geometricLink_intersectionComplex]
  apply intersectionComplex_space
  intro s hs t ht
  exact (SimplicialComplex.geometricLink T {x}).inter_subset_convexHull
    ⟨hs.1, hs.2.1, hKT hs.2.2⟩ ⟨ht.1, ht.2.1, hLT ht.2.2⟩

theorem link_space_union_of_eventually
    (T K L R : Geometry.SimplicialComplex ℝ E)
    (hKT : K.faces ⊆ T.faces) (hLT : L.faces ⊆ T.faces) (hRT : R.faces ⊆ T.faces)
    {x : E} (hgerm : ∀ᶠ y in 𝓝 x, y ∈ R.space ↔ y ∈ K.space ∨ y ∈ L.space) :
    (SimplicialComplex.geometricLink R {x}).space =
      (SimplicialComplex.geometricLink K {x}).space ∪
        (SimplicialComplex.geometricLink L {x}).space := by
  have compat : ∀ s ∈ K.faces, ∀ t ∈ L.faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ (t : Set E)) :=
    fun s hs t ht => T.inter_subset_convexHull (hKT hs) (hLT ht)
  let W := unionComplex K L compat
  have hWT : W.faces ⊆ T.faces := fun _ hs => hs.elim (fun h => hKT h) (fun h => hLT h)
  have hWspace : W.space = K.space ∪ L.space := unionComplex_space K L compat
  have heq : SimplicialComplex.geometricLink R {x} = SimplicialComplex.geometricLink W {x} := by
    apply link_eq_of_eventually_space_eq T R W hRT hWT
    rw [hWspace]
    exact hgerm
  rw [heq]
  exact geometricLink_space_unionComplex K L compat {x}

theorem cone_link_germ (K : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] {x : E} (hx : {x} ∈ K.faces) :
    ∀ᶠ y in 𝓝 x,
      y ∈ coneSet x (SimplicialComplex.geometricLink K {x}).space ↔ y ∈ K.space := by
  obtain ⟨O, hO, hOs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (closedStar_mem_nhdsWithin K x)
  have hcone : coneSet x (SimplicialComplex.geometricLink K {x}).space = closedStar K x := by
    rw [closedStar_eq_coneComplex_space K hx, coneComplex_space_eq_coneSet]
  filter_upwards [hO] with y hy
  rw [hcone]
  exact ⟨fun hyK => closedStar_subset_space K x hyK, fun hyK => hOs ⟨hy, hyK⟩⟩

end RauzyN4.FiniteMarkedBoundaryLinks

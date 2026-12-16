import RauzyN4.InteriorSurfaceCrossing

/-! Finite intersection recognition from the actual endpoint segment
germs and actual crossings elsewhere.  Both the finite one-manifold
and its exact two-point intrinsic boundary are conclusions. -/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.TwoEndpointIntersectionRecognition

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance : DecidableEq E := Classical.decEq _

private structure LocalModel (S Ends : Set E) (x : E) where
  complex : Geometry.SimplicialComplex ℝ E
  finite : complex.faces.Finite
  ball : IsPLBall 1 complex.space
  vertex : ({x} : Finset E) ∈ complex.faces
  neighborhood : Set E
  isOpen : IsOpen neighborhood
  mem : x ∈ neighborhood
  germ : ∀ z ∈ neighborhood, z ∈ S ↔ z ∈ complex.space
  boundary : x ∈ (boundaryComplex 1 complex).space ↔ x ∈ Ends

private theorem segment_parameter {p c : E} (hpc : p ≠ c) :
    IsPLHomeomorphOn (AffineMap.lineMap (k := ℝ) p c)
      (Icc (0 : ℝ) 1) (segment ℝ p c) := by
  have hb : BijOn (AffineMap.lineMap (k := ℝ) p c)
      (Icc (0 : ℝ) 1) (segment ℝ p c) := by
    rw [segment_eq_image_lineMap]
    exact (AffineMap.lineMap_injective ℝ hpc).injOn.bijOn_image
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
    ((isPiecewiseAffineOn_of_affine (AffineMap.lineMap p c) isOpen_univ).mono_of_isPolyhedron
      isHPolytope_Icc.isPolyhedron (subset_univ _)) hb

private theorem endpoint_model {S Ends : Set E} {p c : E}
    (hpc : p ≠ c) (hp : p ∈ Ends)
    (hgerm : ∀ᶠ z in 𝓝 p, z ∈ S ↔ z ∈ segment ℝ p c) :
    Nonempty (LocalModel S Ends p) := by
  have hγ := segment_parameter hpc
  have hball := (isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hγ
  obtain ⟨H₀, hH₀fin, hH₀space⟩ := hball.isPolyhedron.exists_simplicialComplex
  letI : Finite H₀.faces := hH₀fin.to_subtype
  have hpH₀ : p ∈ H₀.space := hH₀space.symm.subset (left_mem_segment ℝ p c)
  obtain ⟨H, hsub, hHfin, hpH⟩ := exists_isSubdivision_singleton_mem H₀ hpH₀
  letI : Finite H.faces := hHfin.to_subtype
  have hHs : H.space = segment ℝ p c := hsub.space_eq.trans hH₀space
  have hγH : IsPLHomeomorphOn (AffineMap.lineMap (k := ℝ) p c) (Icc (0 : ℝ) 1) H.space := by
    rw [hHs]
    exact hγ
  have hbd : (boundaryComplex 1 H).space = {p, c} := by
    simpa only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using
      boundaryComplex_space_of_parametrized_Icc H zero_lt_one hγH
  obtain ⟨N, hNsub, hNopen, hpN⟩ := mem_nhds_iff.mp hgerm
  exact ⟨{
    complex := H
    finite := hHfin
    ball := hHs.symm ▸ hball
    vertex := hpH
    neighborhood := N
    isOpen := hNopen
    mem := hpN
    germ := fun z hz => (hNsub hz).trans (by rw [hHs])
    boundary := ⟨fun _ => hp, fun _ => hbd.symm.subset (Or.inl rfl)⟩ }⟩

private theorem interior_model {A B Ends : Set E} {x : E}
    (hx : x ∈ A ∩ B) (hxEnds : x ∉ Ends)
    (hcross : HasPLTwoSidedCrossingAt A B x) : Nonempty (LocalModel (A ∩ B) Ends x) := by
  obtain ⟨U, V, h, L, hU, hV, hxU, hh, hhx, hnear⟩ :=
    hcross.exists_linearEquiv_normalForm
  let g : E → ℝ × ℝ × ℝ := L ∘ h
  have hg : IsPLHomeomorphOn g U (L '' V) :=
    hh.trans (isPLHomeomorphOn_linearEquiv L hV)
  have hLV : IsOpen (L '' V) := L.toContinuousLinearEquiv.toHomeomorph.isOpenMap V hV
  have hnb : {z | z ∈ U ∧ (z ∈ A ↔ (g z).2.2 = 0) ∧
      (z ∈ B ↔ (g z).2.1 = 0)} ∈ 𝓝 x := by
    filter_upwards [hU.mem_nhds hxU, hnear] with z hzU hz
    exact ⟨hzU, hz⟩
  obtain ⟨N, hNsub, hNopen, hxN⟩ := mem_nhds_iff.mp hnb
  have hNU : N ⊆ U := fun _ hz => (hNsub hz).1
  have hgNopen : IsOpen (g '' N) := hg.isOpen_image_of_isOpen hLV hNopen hNU
  have hgN : IsPLHomeomorphOn g N (g '' N) := hg.restrict_isOpen hNopen hNU hgNopen
  have hgx : g x = 0 := by change L (h x) = 0; rw [hhx, map_zero]
  let u : ℝ × ℝ × ℝ := (1, 0, 0)
  have hu : u ≠ 0 := by intro he; have := congrArg Prod.fst he; norm_num [u] at this
  have hray : ∀ z ∈ N, z ∈ A ∩ B ↔ z ∈ (univ : Set E) ∧
      ∃ t : ℝ, (False → 0 ≤ t) ∧ g z = t • u := by
    intro z hz
    have ha := (hNsub hz).2.1
    have hb := (hNsub hz).2.2
    constructor
    · intro hzAB
      refine ⟨mem_univ _, (g z).1, False.elim, ?_⟩
      simp only [u, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero]
      exact Prod.ext rfl (Prod.ext (hb.mp hzAB.2) (ha.mp hzAB.1))
    · rintro ⟨-, t, -, hzt⟩
      have ha0 : (g z).2.2 = 0 := by
        simpa only [u, Prod.smul_mk, smul_eq_mul, mul_zero] using
          congrArg (fun w : ℝ × ℝ × ℝ => w.2.2) hzt
      have hb0 : (g z).2.1 = 0 := by
        simpa only [u, Prod.smul_mk, smul_eq_mul, mul_zero] using
          congrArg (fun w : ℝ × ℝ × ℝ => w.2.1) hzt
      exact ⟨ha.mpr ha0, hb.mpr hb0⟩
  obtain ⟨H, N', hHfin, hHball, hxH, hN'open, hxN', -, hlocal, -, hboundary⟩ :=
    exists_isPLBall_one_local_model_of_ray_germ False hu hNopen hxN hgx
      (by simpa only [inter_univ] using hgN)
      (by simpa only [inter_univ] using hgNopen) hx hray
  exact ⟨{
    complex := H
    finite := hHfin
    ball := hHball
    vertex := hxH
    neighborhood := N'
    isOpen := hN'open
    mem := hxN'
    germ := hlocal
    boundary := ⟨fun hbd => (hboundary.mp hbd).elim, fun he => (hxEnds he).elim⟩ }⟩

/-- The only exceptional points are the two actual endpoint segment
germs.  Every other intersection point has an ordinary crossing and
lies in the intrinsic interiors of both actual surface complexes. -/
theorem exists_actual_intersection
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (hL : IsCombinatorialManifoldWithBoundary 2 L)
    {p q c d : E} (hpq : p ≠ q)
    (hp : p ∈ K.space ∩ L.space) (hq : q ∈ K.space ∩ L.space)
    (hpc : p ≠ c) (hqd : q ≠ d)
    (hpg : ∀ᶠ z in 𝓝 p, z ∈ K.space ∩ L.space ↔ z ∈ segment ℝ p c)
    (hqg : ∀ᶠ z in 𝓝 q, z ∈ K.space ∩ L.space ↔ z ∈ segment ℝ q d)
    (hboundary : (K.space ∩ L.space) ∩
      ((boundaryComplex 2 K).space ∪ (boundaryComplex 2 L).space) ⊆ {p, q})
    (hcross : ∀ x ∈ K.space ∩ L.space, x ≠ p → x ≠ q →
      HasPLCrossingAt K.space L.space x) :
    ∃ G : Geometry.SimplicialComplex ℝ E, G.faces.Finite ∧
      G.space = K.space ∩ L.space ∧ IsCombinatorialManifoldWithBoundary 1 G ∧
      (boundaryComplex 1 G).space = {p, q} := by
  have hmodel : ∀ x ∈ K.space ∩ L.space, Nonempty (LocalModel
      (K.space ∩ L.space) ({p, q} : Set E) x) := by
    intro x hx
    by_cases hxp : x = p
    · subst x
      exact endpoint_model hpc (Or.inl rfl) hpg
    by_cases hxq : x = q
    · subst x
      exact endpoint_model hqd (Or.inr rfl) hqg
    have hxEnds : x ∉ ({p, q} : Set E) := by rintro (he | he); exact hxp he; exact hxq he
    have hxKB : x ∉ (boundaryComplex 2 K).space :=
      fun hb => hxEnds (hboundary ⟨hx, Or.inl hb⟩)
    have hxLB : x ∉ (boundaryComplex 2 L).space :=
      fun hb => hxEnds (hboundary ⟨hx, Or.inr hb⟩)
    exact interior_model hx hxEnds
      (InteriorSurfaceCrossing.has_two_sided_crossing K L hK hL hx.1 hx.2 hxKB hxLB
        (hcross x hx hxp hxq))
  obtain ⟨G₀, hG₀fin, hG₀space⟩ :=
    ((isPolyhedron_space K).inter (isPolyhedron_space L)).exists_simplicialComplex
  letI : Finite G₀.faces := hG₀fin.to_subtype
  obtain ⟨G, hGsub, hGfin, hGvertices⟩ := exists_isSubdivision_singleton_mem_of_finset
    G₀ ({p, q} : Finset E) (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hG₀space.symm.subset hp
      · have he : x = q := Finset.mem_singleton.mp hx
        exact he.symm ▸ hG₀space.symm.subset hq)
  letI : Finite G.faces := hGfin.to_subtype
  have hGs : G.space = K.space ∩ L.space := hGsub.space_eq.trans hG₀space
  have hcard : ∀ s ∈ G.faces, s.card ≤ 2 := by
    intro s hs
    apply card_le_two_of_locally_injOn_into_line (F := ℝ) G (fun x hx => ?_) hs
    obtain ⟨M⟩ := hmodel x (hGs.subset hx)
    letI : Finite M.complex.faces := M.finite.to_subtype
    obtain ⟨f, hf⟩ := exists_isPLHomeomorphOn_Icc_of_isPLBall_one M.ball
    let T := G.space ∩ M.complex.space
    have hT : IsPolyhedron T := (isPolyhedron_space G).inter (isPolyhedron_space M.complex)
    have hTnhds : T ∈ 𝓝[G.space] x := by
      refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨M.neighborhood, M.isOpen.mem_nhds M.mem, ?_⟩
      intro z hz
      exact ⟨hz.2, (M.germ z hz.1).mp (hGs.subset hz.2)⟩
    refine ⟨Function.invFunOn f (Icc (0 : ℝ) 1), ⊤, T, by simp, hTnhds,
      hf.symm.isPiecewiseAffineOn.mono_of_isPolyhedron hT inter_subset_right,
      hf.symm.bijOn.injOn.mono inter_subset_right, ?_⟩
    exact fun _ _ _ => Submodule.mem_top
  have hevent (x : E) (M : LocalModel (K.space ∩ L.space) ({p, q} : Set E) x) :
      ∀ᶠ z in 𝓝 x, z ∈ G.space ↔ z ∈ M.complex.space := by
    filter_upwards [M.isOpen.mem_nhds M.mem] with z hz
    rw [hGs]
    exact M.germ z hz
  have hGman : IsCombinatorialManifoldWithBoundary 1 G := by
    apply isCombinatorialManifoldWithBoundary_one_of_locally_eq G hcard
    intro x hx
    obtain ⟨M⟩ := hmodel x (hGs.subset hx)
    letI : Finite M.complex.faces := M.finite.to_subtype
    exact ⟨M.complex, M.finite, M.ball.isCombinatorialManifoldWithBoundary,
      (M.germ x M.mem).mp (hGs.subset hx), hevent x M⟩
  refine ⟨G, hGfin, hGs, hGman, ?_⟩
  ext x
  constructor
  · intro hxB
    have hx : x ∈ G.space := boundaryComplex_space_subset 1 G hxB
    obtain ⟨M⟩ := hmodel x (hGs.subset hx)
    letI : Finite M.complex.faces := M.finite.to_subtype
    have hxG : ({x} : Finset E) ∈ G.faces :=
      ((mem_boundaryComplex_one_space_iff G hcard).mp hxB).1
    exact M.boundary.mp ((mem_boundaryComplex_one_space_iff_of_eventually_eq G M.complex
      hcard M.ball.isCombinatorialManifoldWithBoundary hxG M.vertex (hevent x M)).mp hxB)
  · intro hxEnds
    have hxS : x ∈ K.space ∩ L.space := by
      rcases hxEnds with he | he
      · exact he.symm ▸ hp
      · exact he.symm ▸ hq
    obtain ⟨M⟩ := hmodel x hxS
    letI : Finite M.complex.faces := M.finite.to_subtype
    have hxG : ({x} : Finset E) ∈ G.faces := hGvertices x (by simpa using hxEnds)
    exact (mem_boundaryComplex_one_space_iff_of_eventually_eq G M.complex
      hcard M.ball.isCombinatorialManifoldWithBoundary hxG M.vertex (hevent x M)).mpr
        (M.boundary.mpr hxEnds)

end RauzyN4.TwoEndpointIntersectionRecognition

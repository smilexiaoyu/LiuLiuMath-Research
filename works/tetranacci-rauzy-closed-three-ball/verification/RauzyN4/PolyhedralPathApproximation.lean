import RauzyN4.PinnedLoopCompatible

/-!
Relative simplicial approximation for one actual path.  The target is
triangulated with the two specified endpoints as vertices inside the
proof, so the resulting PL path fixes both endpoints pointwise and is
homotopic to the given path relative to them.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.PolyhedralPathApproximation

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem carrierFace_singleton
    {L : Geometry.SimplicialComplex ℝ E} {v : E} (hv : v ∈ L.vertices) :
    carrierFace L v = {v} := by
  have hvL := L.vertices_subset_space hv
  have hsub : carrierFace L v ⊆ {v} :=
    carrierFace_subset hvL hv (by simp only [Finset.coe_singleton, convexHull_singleton]; rfl)
  apply Finset.Subset.antisymm hsub
  intro z hz
  have hzv := Finset.mem_singleton.mp hz
  subst z
  obtain ⟨w, hw⟩ := L.nonempty_of_mem_faces (carrierFace_mem hvL)
  have hwv := Finset.mem_singleton.mp (hsub hw)
  exact (congrArg (fun z : E => z ∈ carrierFace L v) hwv).mp hw

private theorem exists_triangulation_with_two_vertices
    {S : Set E} (hS : IsPolyhedron S) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ L : Geometry.SimplicialComplex ℝ E,
      L.faces.Finite ∧ L.space = S ∧ x ∈ L.vertices ∧ y ∈ L.vertices := by
  obtain ⟨L₀, hL₀fin, hL₀space⟩ := hS.exists_simplicialComplex
  letI : Finite L₀.faces := hL₀fin.to_subtype
  let v : Bool → E := fun b => if b then y else x
  let Q : Bool → Set E := fun b => {v b}
  have hQ : ∀ b, IsPolyhedron (Q b) := fun b => (isHPolytope_singleton (v b)).isPolyhedron
  have hQL : ∀ b, Q b ⊆ L₀.space := by
    intro b z hz
    have hzv : z = v b := mem_singleton_iff.mp hz
    rw [hzv, hL₀space]
    cases b
    · exact hx
    · exact hy
  obtain ⟨L, hLsub, hLfin, hQfaces⟩ :=
    exists_isSubdivision_subcomplexes L₀ Q hQ hQL
  have hv (b : Bool) : v b ∈ L.vertices := by
    have hm : v b ∈ Q b := mem_singleton _
    rw [hQfaces b] at hm
    obtain ⟨s, ⟨hs, hsQ⟩, -⟩ := mem_iUnion₂.mp hm
    have hsle : s ⊆ {v b} := by
      intro z hz
      exact Finset.mem_singleton.mpr
        (mem_singleton_iff.mp (hsQ (subset_convexHull ℝ (s : Set E) hz)))
    have hseq : s = {v b} := by
      apply Finset.Subset.antisymm hsle
      intro z hz
      have hzv := Finset.mem_singleton.mp hz
      subst z
      obtain ⟨w, hw⟩ := L.nonempty_of_mem_faces hs
      have hwv := Finset.mem_singleton.mp (hsle hw)
      rw [← hwv]
      exact hw
    change {v b} ∈ L.faces
    rw [← hseq]
    exact hs
  exact ⟨L, hLfin, hLsub.space_eq.trans hL₀space, hv false, hv true⟩

/-- Every continuous path in a compact polyhedron has a PL
representative in the same relative endpoint homotopy class. -/
theorem exists_piecewiseAffine_path_homotopic
    {S : Set E} (hS : IsPolyhedron S) {x y : S} (p : Path x y) :
    ∃ q : Path x y,
      IsPiecewiseAffineOn (fun t : ℝ => (q.extend t : E)) (Icc (0 : ℝ) 1) ∧
      p.Homotopic q := by
  obtain ⟨L, hLfin, hLspace, hxL, hyL⟩ :=
    exists_triangulation_with_two_vertices hS x.property y.property
  letI : Finite L.faces := hLfin.to_subtype
  obtain ⟨K, hKfin, hKspace⟩ :=
    (isHPolytope_Icc : IsHPolytope (Icc (0 : ℝ) 1)).isPolyhedron.exists_simplicialComplex
  letI : Finite K.faces := hKfin.to_subtype
  let f : ℝ → E := fun t => (p.extend t : E)
  have hf : Continuous f := continuous_subtype_val.comp p.continuous_extend
  have hmap : MapsTo f K.space L.space := by
    intro t _
    rw [hLspace]
    exact (p.extend t).property
  obtain ⟨K', φ, hKsub, hK'fin, hφ, hclose⟩ :=
    exists_isSubdivision_simplicialApproximation K L hf.continuousOn hmap
  letI : Finite K'.faces := hK'fin.to_subtype
  let g : ℝ → E := simplicialMap K' φ
  have hK'space : K'.space = Icc (0 : ℝ) 1 := hKsub.space_eq.trans hKspace
  have hg : IsPiecewiseAffineOn g (Icc (0 : ℝ) 1) := by
    rw [← hK'space]
    exact isPiecewiseAffineOn_simplicialMap K' φ
  have hgmap : MapsTo g (Icc (0 : ℝ) 1) S := by
    rw [← hK'space, ← hLspace]
    exact simplicialMap_mapsTo K' L φ hφ
  have hcloseI : ∀ t ∈ Icc (0 : ℝ) 1,
      g t ∈ convexHull ℝ ((carrierFace L (f t) : Finset E) : Set E) := by
    intro t ht
    exact hclose t (hKspace.symm.subset ht)
  have hf0 : f 0 = x := congrArg Subtype.val p.extend_zero
  have hf1 : f 1 = y := congrArg Subtype.val p.extend_one
  have hg0 : g 0 = x := by
    have h := hcloseI 0 ⟨le_rfl, zero_le_one⟩
    rw [hf0, carrierFace_singleton hxL, Finset.coe_singleton,
      convexHull_singleton] at h
    exact mem_singleton_iff.mp h
  have hg1 : g 1 = y := by
    have h := hcloseI 1 ⟨zero_le_one, le_rfl⟩
    rw [hf1, carrierFace_singleton hyL, Finset.coe_singleton,
      convexHull_singleton] at h
    exact mem_singleton_iff.mp h
  let q : Path x y :=
    { toFun := fun t => ⟨g t, hgmap t.property⟩
      continuous_toFun := hg.continuousOn.domRestrict.subtype_mk _
      source' := Subtype.ext hg0
      target' := Subtype.ext hg1 }
  have hqval (t : unitInterval) : (q t : E) = g t := rfl
  have hqpl : IsPiecewiseAffineOn (fun t : ℝ => (q.extend t : E))
      (Icc (0 : ℝ) 1) := by
    apply hg.congr
    intro t ht
    exact (congrArg Subtype.val (q.extend_extends' ⟨t, ht⟩)).trans (hqval ⟨t, ht⟩)
  refine ⟨q, hqpl, ⟨{
    toFun := fun z => ⟨(1 - (z.1 : ℝ)) • f z.2 + (z.1 : ℝ) • g z.2, ?_⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩⟩
  · rw [← hLspace]
    exact mapsTo_lineMap_of_mem_convexHull_carrierFace L
      (fun t ht => hmap (hKspace.symm.subset ht)) hcloseI
      z.1.property.1 z.1.property.2 z.2.property
  · apply Continuous.subtype_mk
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hf.comp (continuous_subtype_val.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (hg.continuousOn.domRestrict.comp continuous_snd))
  · intro t
    apply Subtype.ext
    change (1 - (0 : ℝ)) • f t + (0 : ℝ) • g t = (p t : E)
    rw [sub_zero, one_smul, zero_smul, add_zero]
    exact congrArg Subtype.val (p.extend_extends' t)
  · intro t
    apply Subtype.ext
    change (1 - (1 : ℝ)) • f t + (1 : ℝ) • g t = g t
    rw [sub_self, zero_smul, one_smul, zero_add]
  · intro u t ht
    apply Subtype.ext
    rcases ht with h0 | h1
    · have ht0 : t = 0 := h0
      subst t
      change (1 - (u : ℝ)) • f 0 + (u : ℝ) • g 0 = (p 0 : E)
      rw [hf0, hg0, ← add_smul, sub_add_cancel, one_smul]
      exact (congrArg Subtype.val p.source).symm
    · have ht1 : t = 1 := h1
      subst t
      change (1 - (u : ℝ)) • f 1 + (u : ℝ) • g 1 = (p 1 : E)
      rw [hf1, hg1, ← add_smul, sub_add_cancel, one_smul]
      exact (congrArg Subtype.val p.target).symm

end RauzyN4.PolyhedralPathApproximation

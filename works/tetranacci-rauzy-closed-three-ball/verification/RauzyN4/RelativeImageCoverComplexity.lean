import RauzyN4.PinnedLoopCompatible

/-!
Strict simplicial complexity descent for an actual connected double
cover of a finite derived neighborhood.  The finite source complex is
arbitrary: the argument does not assume that its carrier is a disk.

The section argument is adapted from the paid LiftedImage and
CoverComplexity proofs (copyright DifferentialGeometry contributors,
Apache 2.0).  All intermediate sections and deformation homotopies
are constructed here; no section or strict-descent premise is assumed.
-/

noncomputable section
open Set Topology Classical unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.PiecewiseLinear.NormalSystem

namespace RauzyN4.RelativeImageCoverComplexity

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- Equal vertex-collision complexity would supply a genuine PL
section over the entire actual image complex. -/
theorem exists_image_section_of_complexity_eq
    (D : Geometry.SimplicialComplex ℝ G) [Finite D.faces]
    (A : Geometry.SimplicialComplex ℝ E) [Finite A.faces]
    (f : G → E) (g : G → F) (p : F → E)
    (hfaces : ∀ t ∈ D.faces, t.image f ∈ A.faces)
    (himage : A.space = simplicialMap D f '' D.space)
    (hlift : ∀ x ∈ D.space, p (simplicialMap D g x) = simplicialMap D f x)
    (heq : simplicialComplexity D g = simplicialComplexity D f) :
    ∃ s : E → F, IsPiecewiseAffineOn s A.space ∧
      (∀ x ∈ A.space, p (s x) = x) ∧
      EqOn (s ∘ simplicialMap D f) (simplicialMap D g) D.space := by
  have hfactor : ∀ v ∈ D.vertices, p (g v) = f v := by
    intro v hv
    have h := hlift v (D.vertices_subset_space hv)
    rwa [simplicialMap_vertex D g hv, simplicialMap_vertex D f hv] at h
  let fV : D.vertices → E := fun v => f v
  let gV : D.vertices → F := fun v => g v
  have hthrough : gV.FactorsThrough fV := fun {v w} hvw =>
    eq_vertexMap_of_eq_simplicialComplexity_of_factorization D
      f g p hfactor heq v.2 w.2 hvw
  let ψ : E → F := Function.extend fV gV (fun _ => 0)
  have hψ : ∀ v ∈ D.vertices, ψ (f v) = g v :=
    fun v hv => hthrough.extend_apply (fun _ => 0) ⟨v, hv⟩
  let s := simplicialMap A ψ
  have hpl : IsPiecewiseAffineOn s A.space := isPiecewiseAffineOn_simplicialMap A ψ
  have hs : EqOn (s ∘ simplicialMap D f) (simplicialMap D g) D.space := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := D.mem_space_iff.mp hx
    have htimage := hfaces t ht
    obtain ⟨a, ha⟩ := exists_affineMap_eqOn_simplicialMap A ψ htimage
    have hsum : a (simplicialMap D f x) = ∑ v ∈ t, weights t x v • g v := by
      rw [simplicialMap_eq_of_mem D f ht hxt,
        affineMap_apply_sum_smul_comp a f (sum_weights hxt)]
      apply Finset.sum_congr rfl
      intro v hv
      have hvD : v ∈ D.vertices := D.down_closed ht
        (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
      have hvimage : f v ∈ t.image f := Finset.mem_image.mpr ⟨v, hv, rfl⟩
      have hvA : f v ∈ A.vertices := A.down_closed htimage
        (Finset.singleton_subset_iff.mpr hvimage) (Finset.singleton_nonempty _)
      have hav : a (f v) = g v := by
        rw [← ha (subset_convexHull ℝ _ hvimage), simplicialMap_vertex _ _ hvA, hψ v hvD]
      rw [hav]
    calc
      s (simplicialMap D f x) = a (simplicialMap D f x) :=
        ha (simplicialMap_mem_convexHull_image D f ht hxt)
      _ = ∑ v ∈ t, weights t x v • g v := hsum
      _ = simplicialMap D g x := (simplicialMap_eq_of_mem D g ht hxt).symm
  have hsection : ∀ x ∈ A.space, p (s x) = x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := himage.subset hx
    change p (s (simplicialMap D f y)) = simplicialMap D f y
    rw [show s (simplicialMap D f y) = simplicialMap D g y from hs hy]
    exact hlift y hy
  exact ⟨s, hpl, hsection, hs⟩

/-- Every connected actual two-sheet lift strictly lowers the finite
source's vertex-collision complexity.  The only use of source topology
is nonemptiness, which an annulus provides. -/
theorem complexity_lt_of_connected_double_cover
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hAK : A.faces ⊆ K.faces) (T : DerivedNeighborhoodTriangulation K A)
    (U : Geometry.SimplicialComplex ℝ F)
    (D : Geometry.SimplicialComplex ℝ G) [Finite D.faces] (hne : D.space.Nonempty)
    (f : G → E) (g : G → F) (p : F → E)
    (hfaces : ∀ t ∈ D.faces, t.image f ∈ A.faces)
    (himage : A.space = simplicialMap D f '' D.space)
    (hgmap : MapsTo (simplicialMap D g) D.space U.space)
    (hlift : ∀ x ∈ D.space, p (simplicialMap D g x) = simplicialMap D f x)
    (hpmap : MapsTo p U.space T.complex.space)
    (hp : IsCoveringMap (hpmap.restrict p U.space T.complex.space))
    (hcard : ∀ x : T.complex.space,
      ((hpmap.restrict p U.space T.complex.space) ⁻¹' {x}).encard = 2)
    (hconn : IsPreconnected U.space) :
    simplicialComplexity D g < simplicialComplexity D f := by
  let _ : Finite A.faces := ((Set.toFinite K.faces).subset hAK).to_subtype
  have hfactor : ∀ v ∈ D.vertices, p (g v) = f v := by
    intro v hv
    have h := hlift v (D.vertices_subset_space hv)
    rwa [simplicialMap_vertex D g hv, simplicialMap_vertex D f hv] at h
  apply lt_of_le_of_ne (simplicialComplexity_le_of_factorization D f g p hfactor)
  intro heq
  obtain ⟨s, hs, hsection, hslift⟩ :=
    exists_image_section_of_complexity_eq D A f g p hfaces himage hlift heq
  let _ : PreconnectedSpace U.space := isPreconnected_iff_preconnectedSpace.mp hconn
  have hAnonempty : A.space.Nonempty := himage.symm ▸ hne.image (simplicialMap D f)
  have hTnonempty : T.complex.space.Nonempty := by
    rw [T.space_eq]
    exact hAnonempty.mono (subcomplex_space_subset_derivedNeighborhood hAK)
  let _ : Nonempty T.complex.space := hTnonempty.to_subtype
  let q := hpmap.restrict p U.space T.complex.space
  let e : T.complex.space ≃ₜ derivedNeighborhoodSpace K A := Homeomorph.setCongr T.space_eq
  let r := derivedNeighborhoodStrongDeformationRetract hAK
  let j : C(T.complex.space, A.space) :=
    ⟨fun x => ⟨((r.retraction (e x) : derivedNeighborhoodSpace K A) : E),
      (r.retraction (e x)).2⟩,
      (((continuous_subtype_val.comp continuous_subtype_val).comp r.retraction.continuous).comp
        e.continuous).subtype_mk _⟩
  have hsmap : MapsTo s A.space U.space := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := himage.subset hx
    rw [show s (simplicialMap D f y) = simplicialMap D g y from hslift hy]
    exact hgmap hy
  let sj : C(A.space, U.space) :=
    ⟨hsmap.restrict s A.space U.space, hs.continuousOn.mapsToRestrict hsmap⟩
  let s₀ := sj.comp j
  let H := (ContinuousMap.Homotopy.refl (⟨e.symm, e.symm.continuous⟩ : C(_, _))).comp
    (r.homotopy.toHomotopy.symm.compContinuousMap (⟨e, e.continuous⟩ : C(_, _)))
  have hend : (⟨e.symm, e.symm.continuous⟩ : C(_, _)).comp
      ((ContinuousMap.id _).comp (⟨e, e.continuous⟩ : C(_, _))) =
      ContinuousMap.id T.complex.space := by
    ext x
    exact congrArg Subtype.val (e.symm_apply_apply x)
  have hs₀ : ∀ x, q (s₀ x) =
      ((⟨e.symm, e.symm.continuous⟩ : C(_, _)).comp
        ((((ContinuousMap.id _).restrict _).comp r.retraction).comp
          (⟨e, e.continuous⟩ : C(_, _)))) x := by
    intro x
    apply Subtype.ext
    exact hsection (j x) (j x).2
  obtain ⟨u, hu⟩ := Covering.exists_continuous_section_of_homotopic_lift hp
    (H.cast rfl hend) s₀ hs₀
  exact Covering.not_exists_continuous_section_of_fiber_card_two hp hcard ⟨u, hu⟩

end RauzyN4.RelativeImageCoverComplexity

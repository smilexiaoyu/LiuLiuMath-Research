import RauzyN4.AnnularCoverLift

/-!
Actual relative annular geometry survives a single covering lift.
The intrinsic boundary is boundaryComplex, independent of the ambient
dimension of the geometric cover.  Properness, disjoint end images,
late embedding and whole-source clean fibers of the lifted map are
proved from the projection identity, not supplied as lift hypotheses.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularLiftRelativeGeometry

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance coverEuclideanDecidableEq (n : ℕ) :
    DecidableEq (EuclideanSpace ℝ (Fin n)) := Classical.decEq _

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local instance finiteCocycleCoveringVertex
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (ε : SimplicialBoolCocycle K) :
    Finite (coveringVertex K ε.toBoolCocycle.toFiberBundleCore.proj) :=
  SimplicialBoolCocycle.finite_coveringVertex ε

private theorem finset_image_mem_change_decidableEq
    {α β : Type*} {δ₁ δ₂ : DecidableEq β} (f : α → β) (s : Finset α)
    (T : Set (Finset β)) (h : @Finset.image α β δ₁ f s ∈ T) :
    @Finset.image α β δ₂ f s ∈ T := by
  have hδ : δ₁ = δ₂ := Subsingleton.elim _ _
  exact hδ ▸ h

/-- Data of the existing actual simplicial annulus.  The lift theorem
below produces a new record of the same type over the canonical cover. -/
structure SimplicialAnnulusData
    (K : Geometry.SimplicialComplex ℝ E) (J : Geometry.SimplicialComplex ℝ F)
    (A : Geometry.SimplicialComplex ℝ (F × ℝ)) (φ : F × ℝ → E) where
  sourceCircle : loopCircle ≃ₜ J.space
  space_eq : A.space = J.space ×ˢ Icc (0 : ℝ) 1
  faces : ∀ s ∈ A.faces, s.image φ ∈ K.faces
  proper : A.space ∩ simplicialMap A φ ⁻¹' (boundaryComplex 3 K).space =
    J.space ×ˢ ({0, 1} : Set ℝ)
  late_injective : InjOn (fun x : F => simplicialMap A φ (x, 1)) J.space
  ends_disjoint : Disjoint
    ((fun x : F => simplicialMap A φ (x, 0)) '' J.space)
    ((fun x : F => simplicialMap A φ (x, 1)) '' J.space)
  cleanLevel : ℝ
  clean_low : (2 / 3 : ℝ) < cleanLevel
  clean_high : cleanLevel < 1
  clean_fiber : ∀ q ∈ J.space ×ˢ Icc cleanLevel 1,
    A.space ∩ simplicialMap A φ ⁻¹' {simplicialMap A φ q} = {q}
  clean_pl : IsPLHomeomorphOn (simplicialMap A φ) (J.space ×ˢ Icc cleanLevel 1)
    (simplicialMap A φ '' (J.space ×ˢ Icc cleanLevel 1))

theorem SimplicialAnnulusData.mapsTo_intrinsic_interior
    {K : Geometry.SimplicialComplex ℝ E} {J : Geometry.SimplicialComplex ℝ F}
    {A : Geometry.SimplicialComplex ℝ (F × ℝ)} {φ : F × ℝ → E}
    (D : SimplicialAnnulusData K J A φ) :
    MapsTo (simplicialMap A φ) (J.space ×ˢ Ioo (0 : ℝ) 1)
      (K.space \ (boundaryComplex 3 K).space) := by
  intro q hq
  have hqA : q ∈ A.space := D.space_eq.symm.subset
    ⟨hq.1, le_of_lt hq.2.1, le_of_lt hq.2.2⟩
  refine ⟨simplicialMap_mapsTo A K φ D.faces hqA, ?_⟩
  intro hqb
  have hend := D.proper.subset ⟨hqA, hqb⟩
  have ht : q.2 = 0 ∨ q.2 = 1 := by
    simpa only [mem_insert_iff, mem_singleton_iff] using hend.2
  rcases ht with ht | ht <;> linarith [hq.2.1, hq.2.2]

section Lifting

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {X : Type*} [TopologicalSpace X]

/-- The whole-cylinder simplicial lift has the same intrinsic
properness and clean late geometry.  Every asserted property of the
lift is derived internally. -/
theorem exists_lift_with_relative_geometry
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (p : X → K.space) [Finite (coveringVertex K p)] (hp : IsCoveringMap p)
    (J : Geometry.SimplicialComplex ℝ F) [Finite J.faces]
    (A : Geometry.SimplicialComplex ℝ (F × ℝ)) [Finite A.faces]
    (φ : F × ℝ → E) (D : SimplicialAnnulusData K J A φ)
    (ell : C(J.space, X))
    (hell : ∀ x : J.space, (p (ell x) : E) =
      simplicialMap A φ (AnnularCoverLift.cylinderParam A D.space_eq (1, x))) :
    ∃ (ψ : F × ℝ → EuclideanSpace ℝ (Fin (Nat.card (coveringVertex K p))))
      (D' : SimplicialAnnulusData (coveringComplex K p) J A ψ),
      EqOn (coveringBaseMap K p ∘ simplicialMap A ψ) (simplicialMap A φ) A.space ∧
      D'.cleanLevel = D.cleanLevel ∧
      ∀ x : J.space, coveringSpaceHomeomorph K p hp
        ⟨simplicialMap A ψ (AnnularCoverLift.cylinderParam A D.space_eq (1, x)),
          simplicialMap_mapsTo A (coveringComplex K p) ψ D'.faces
            (AnnularCoverLift.cylinderParam A D.space_eq (1, x)).property⟩ = ell x := by
  obtain ⟨ψ, hψold, _, hproj, hlate⟩ :=
    AnnularCoverLift.exists_simplicial_cylinder_lift_fixed_late K p hp A D.space_eq φ D.faces ell hell
  have hψ : ∀ s ∈ A.faces, s.image ψ ∈ (coveringComplex K p).faces := by
    intro s hs
    exact finset_image_mem_change_decidableEq ψ s (coveringComplex K p).faces (hψold s hs)
  let L := coveringComplex K p
  letI : Finite L.faces := (coveringComplex_faces_finite K p).to_subtype
  have hL : IsCombinatorialManifoldWithBoundary 3 L :=
    isCombinatorialManifoldWithBoundary_coveringComplex K p hp hK
  have hbd (x : F × ℝ) (hx : x ∈ A.space) :
      simplicialMap A ψ x ∈ (boundaryComplex 3 L).space ↔
        simplicialMap A φ x ∈ (boundaryComplex 3 K).space := by
    have h := (isPiecewiseAffineOn_coveringBaseMap K p).mem_boundaryComplex_iff_of_isCoveringMap
      L K hL hK (coveringBaseMap_mapsTo K p) (isCoveringMap_coveringBaseMap_restrict K p hp)
      (simplicialMap_mapsTo A L ψ hψ hx)
    change coveringBaseMap K p (simplicialMap A ψ x) ∈ _ ↔ _ at h
    rw [show coveringBaseMap K p (simplicialMap A ψ x) = simplicialMap A φ x from hproj hx] at h
    exact h.symm
  have hproper : A.space ∩ simplicialMap A ψ ⁻¹' (boundaryComplex 3 L).space =
      J.space ×ˢ ({0, 1} : Set ℝ) := by
    ext x
    constructor
    · rintro ⟨hx, hxb⟩
      exact D.proper.subset ⟨hx, (hbd x hx).mp hxb⟩
    · intro hx
      have hbase := D.proper.superset hx
      exact ⟨hbase.1, (hbd x hbase.1).mpr hbase.2⟩
  have hpoint (x : F) (hx : x ∈ J.space) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (x, t) ∈ A.space := D.space_eq.symm.subset ⟨hx, ht⟩
  have hproject_eq {x y : F × ℝ} (hx : x ∈ A.space) (hy : y ∈ A.space)
      (hxy : simplicialMap A ψ x = simplicialMap A ψ y) :
      simplicialMap A φ x = simplicialMap A φ y :=
    (hproj hx).symm.trans ((congrArg (coveringBaseMap K p) hxy).trans (hproj hy))
  have hlateinj : InjOn (fun x : F => simplicialMap A ψ (x, 1)) J.space := by
    intro x hx y hy hxy
    exact D.late_injective hx hy
      (hproject_eq (hpoint x hx 1 (by norm_num)) (hpoint y hy 1 (by norm_num)) hxy)
  have hends : Disjoint
      ((fun x : F => simplicialMap A ψ (x, 0)) '' J.space)
      ((fun x : F => simplicialMap A ψ (x, 1)) '' J.space) := by
    apply disjoint_left.mpr
    rintro z ⟨x, hx, hxz⟩ ⟨y, hy, hyz⟩
    have hxy := hproject_eq (hpoint x hx 0 (by norm_num))
      (hpoint y hy 1 (by norm_num)) (hxz.trans hyz.symm)
    exact disjoint_left.mp D.ends_disjoint ⟨x, hx, rfl⟩ ⟨y, hy, hxy.symm⟩
  let R : Set (F × ℝ) := J.space ×ˢ Icc D.cleanLevel 1
  have hR : IsPolyhedron R := (isPolyhedron_space J).prod isHPolytope_Icc.isPolyhedron
  have hRA : R ⊆ A.space := by
    intro q hq
    exact hpoint q.1 hq.1 q.2 ⟨by linarith [D.clean_low, hq.2.1], hq.2.2⟩
  have hcleanpoint (q : F × ℝ) (hq : q ∈ R) (z : F × ℝ) (hz : z ∈ A.space)
      (hzeq : simplicialMap A ψ z = simplicialMap A ψ q) : z = q := by
    have hzbase : z ∈ A.space ∩ simplicialMap A φ ⁻¹' {simplicialMap A φ q} :=
      ⟨hz, hproject_eq hz (hRA hq) hzeq⟩
    rw [D.clean_fiber q hq] at hzbase
    exact mem_singleton_iff.mp hzbase
  have hclean : ∀ q ∈ R,
      A.space ∩ simplicialMap A ψ ⁻¹' {simplicialMap A ψ q} = {q} := by
    intro q hq
    ext z
    constructor
    · rintro ⟨hz, hzeq⟩
      exact mem_singleton_iff.mpr (hcleanpoint q hq z hz (mem_singleton_iff.mp hzeq))
    · intro hz
      have heq : z = q := mem_singleton_iff.mp hz
      subst z
      exact ⟨hRA hq, rfl⟩
  have hRinj : InjOn (simplicialMap A ψ) R := by
    intro q hq z hz heq
    exact (hcleanpoint q hq z (hRA hz) heq.symm).symm
  have hRpl : IsPiecewiseAffineOn (simplicialMap A ψ) R :=
    (isPiecewiseAffineOn_simplicialMap A ψ).mono_of_isPolyhedron hR hRA
  have hRbij : BijOn (simplicialMap A ψ) R (simplicialMap A ψ '' R) :=
    ⟨fun q hq => ⟨q, hq, rfl⟩, hRinj, fun _ hy => hy⟩
  let D' : SimplicialAnnulusData L J A ψ := {
    sourceCircle := D.sourceCircle
    space_eq := D.space_eq
    faces := hψ
    proper := hproper
    late_injective := hlateinj
    ends_disjoint := hends
    cleanLevel := D.cleanLevel
    clean_low := D.clean_low
    clean_high := D.clean_high
    clean_fiber := hclean
    clean_pl := isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hR hRpl hRbij
  }
  exact ⟨ψ, D', hproj, rfl, hlate⟩

/-- The literal geometric projection has exactly two points in every
fiber.  The canonical covering-space homeomorphism transfers the paid
topological double-cover cardinality to this actual geometric map. -/
theorem encard_cocycle_geometric_fiber
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (ε : SimplicialBoolCocycle K) (y : K.space) :
    (((coveringBaseMap_mapsTo K ε.toBoolCocycle.toFiberBundleCore.proj).restrict
      (coveringBaseMap K ε.toBoolCocycle.toFiberBundleCore.proj)
      (coveringComplex K ε.toBoolCocycle.toFiberBundleCore.proj).space K.space) ⁻¹' {y}).encard = 2 := by
  let p := ε.toBoolCocycle.toFiberBundleCore.proj
  calc
    (((coveringBaseMap_mapsTo K p).restrict (coveringBaseMap K p)
        (coveringComplex K p).space K.space) ⁻¹' {y}).encard = (p ⁻¹' {y}).encard :=
      encard_preimage_coveringBaseMap_restrict K p ε.isCoveringMap y
    _ = (Nat.card (p ⁻¹' {y}) : ℕ∞) := (ε.finite_fiber y).cast_ncard_eq.symm
    _ = 2 := congrArg (fun n : ℕ => (n : ℕ∞)) (ε.card_fiber y)

/-- For a selected actual non-coboundary Bool cocycle, this produces
the canonical finite connected double-cover complex together with the
proper, late-fixed, clean simplicial annulus in that same complex. -/
theorem exists_connected_double_cover_relative_annulus
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hconn : IsConnected K.space)
    (ε : SimplicialBoolCocycle K) (hε : ¬ ε.IsCoboundary)
    (J : Geometry.SimplicialComplex ℝ F) [Finite J.faces]
    (A : Geometry.SimplicialComplex ℝ (F × ℝ)) [Finite A.faces]
    (φ : F × ℝ → E) (D : SimplicialAnnulusData K J A φ)
    (ell : C(J.space, ε.toBoolCocycle.toFiberBundleCore.TotalSpace))
    (hell : ∀ x : J.space, (ε.toBoolCocycle.toFiberBundleCore.proj (ell x) : E) =
      simplicialMap A φ (AnnularCoverLift.cylinderParam A D.space_eq (1, x))) :
    let p := ε.toBoolCocycle.toFiberBundleCore.proj
    let L := coveringComplex K p
    L.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 L ∧ IsConnected L.space ∧
      IsCoveringMap ((coveringBaseMap_mapsTo K p).restrict (coveringBaseMap K p) L.space K.space) ∧
      (∀ y : K.space, Nat.card (p ⁻¹' {y}) = 2) ∧
      (∀ y : K.space,
        (((coveringBaseMap_mapsTo K p).restrict (coveringBaseMap K p) L.space K.space) ⁻¹' {y}).encard = 2) ∧
      ∃ (ψ : F × ℝ → EuclideanSpace ℝ (Fin (Nat.card (coveringVertex K p))))
        (D' : SimplicialAnnulusData L J A ψ),
        EqOn (coveringBaseMap K p ∘ simplicialMap A ψ) (simplicialMap A φ) A.space ∧
        D'.cleanLevel = D.cleanLevel ∧
        ∀ x : J.space, coveringSpaceHomeomorph K p ε.isCoveringMap
          ⟨simplicialMap A ψ (AnnularCoverLift.cylinderParam A D.space_eq (1, x)),
            simplicialMap_mapsTo A L ψ D'.faces
              (AnnularCoverLift.cylinderParam A D.space_eq (1, x)).property⟩ = ell x := by
  let p := ε.toBoolCocycle.toFiberBundleCore.proj
  let L := coveringComplex K p
  letI : ConnectedSpace K.space := isConnected_iff_connectedSpace.mp hconn
  letI : ConnectedSpace ε.toBoolCocycle.toFiberBundleCore.TotalSpace :=
    ε.connectedSpace_iff.mpr hε
  let e := coveringSpaceHomeomorph K p ε.isCoveringMap
  have hnonempty : L.space.Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty ε.toBoolCocycle.toFiberBundleCore.TotalSpace)
    exact ⟨(e.symm x).val, (e.symm x).property⟩
  have hLconn : IsConnected L.space :=
    ⟨hnonempty, isPreconnected_coveringComplex_space K p ε.isCoveringMap⟩
  refine ⟨coveringComplex_faces_finite K p,
    isCombinatorialManifoldWithBoundary_coveringComplex K p ε.isCoveringMap hK,
    hLconn, isCoveringMap_coveringBaseMap_restrict K p ε.isCoveringMap,
    ε.card_fiber, encard_cocycle_geometric_fiber K ε, ?_⟩
  exact exists_lift_with_relative_geometry K hK p ε.isCoveringMap J A φ D ell hell

end Lifting

end RauzyN4.AnnularLiftRelativeGeometry

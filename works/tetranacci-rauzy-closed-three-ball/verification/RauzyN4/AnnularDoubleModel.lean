import RauzyN4.FiniteSurfaceMap

/-!
Put an actual relative finite-surface map into the actual closed double.
The second copy is explicitly identified with the original manifold;
its distinguished boundary is not the boundary of the closed double.
All equality-of-fiber, properness, and local-injectivity statements are
transported through this actual inclusion.  Orientability of the double
is produced from orientability of the original finite three-manifold.
-/

noncomputable section
open Set Topology Classical
open scoped Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularDoubleModel

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def inclusion (N : Geometry.SimplicialComplex ℝ E) : E → E × E × ℝ :=
  simplicialMap N (glueEmbed₂ (boundaryComplex 3 N) id)

def copyCarrier (N : Geometry.SimplicialComplex ℝ E) : Set (double 3 N).space :=
  Subtype.val ⁻¹' (inclusion N '' N.space)

def boundaryWall (N : Geometry.SimplicialComplex ℝ E) : Set (double 3 N).space :=
  Subtype.val ⁻¹' (inclusion N '' (boundaryComplex 3 N).space)

theorem inclusion_isPLHomeomorphOn (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces] :
    IsPLHomeomorphOn (inclusion N) N.space (glued₂ N (boundaryComplex 3 N) id).space :=
  isPLHomeomorphOn_embedComplex N (glueEmbed₂ (boundaryComplex 3 N) id)
    (glueSnd E E) (fun _ _ _ _ => rfl)

theorem inclusion_mapsTo_double (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces] :
    MapsTo (inclusion N) N.space (double 3 N).space := by
  have hsub : (glued₂ N (boundaryComplex 3 N) id).faces ⊆ (double 3 N).faces :=
    fun _ hs => Or.inr hs
  exact fun x hx => (space_mono_of_faces_subset hsub)
    ((inclusion_isPLHomeomorphOn N).bijOn.mapsTo hx)

/-- The actual second copy is homeomorphic to the original carrier,
with its ambient inclusion and distinguished boundary recorded exactly. -/
theorem exists_copy_homeomorph
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces] :
    ∃ e : N.space ≃ₜ copyCarrier N,
      (∀ x, ((e x).val : E × E × ℝ) = inclusion N x) ∧
      (∀ x, (e x).val ∈ boundaryWall N ↔ (x : E) ∈ (boundaryComplex 3 N).space) := by
  classical
  let A := glued₂ N (boundaryComplex 3 N) id
  have hι : IsPLHomeomorphOn (inclusion N) N.space A.space := inclusion_isPLHomeomorphOn N
  let u : N.space ≃ₜ A.space := hι.homeomorph
  let j : A.space ≃ₜ copyCarrier N :=
    { toFun := fun x =>
        ⟨⟨x.val, space_mono_of_faces_subset
          (show A.faces ⊆ (double 3 N).faces from fun _ hs => Or.inr hs) x.property⟩,
          hι.image_eq.symm.subset x.property⟩
      invFun := fun x => ⟨x.val.val, hι.image_eq.subset x.property⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext (Subtype.ext rfl)
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let e := u.trans j
  have heval (x : N.space) : ((e x).val : E × E × ℝ) = inclusion N x := rfl
  refine ⟨e, heval, ?_⟩
  intro x
  change ((e x).val : E × E × ℝ) ∈ inclusion N '' (boundaryComplex 3 N).space ↔ _
  rw [heval]
  constructor
  · rintro ⟨y, hy, heq⟩
    have hyN : y ∈ N.space := boundaryComplex_space_subset 3 N hy
    have hsame := hι.bijOn.injOn hyN x.property heq
    rwa [← hsame]
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- The closed orientable target needed for the interior-circle
orientation argument is the actual double, produced internally. -/
theorem closed_orientable_double
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (horN : IsOrientable 3 N) :
    IsCombinatorialManifold 3 (double 3 N) ∧ IsOrientable 3 (double 3 N) :=
  ⟨isCombinatorialManifold_double_succ_succ N hN, IsOrientable.double N hN horN⟩

/-- Build the actual charted finite-surface map in the double.  The
source is the given whole finite surface and may have two boundary
components.  Properness refers to the original boundary wall. -/
theorem exists_actual_finite_surface_map
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) :
    letI := combinatorialChartedSpace (double 3 N)
      (isCombinatorialManifold_double_succ_succ N hN)
    ∀ (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))) [Finite K.faces],
      IsCombinatorialManifoldWithBoundary 2 K → K.space.Nonempty →
      ∀ (f : EuclideanSpace ℝ (Fin 2) → E), IsPiecewiseAffineOn f K.space →
        MapsTo f K.space N.space →
        (∀ x ∈ K.space, ∃ U ∈ 𝓝[K.space] x, InjOn f U) →
        (∀ y, (K.space ∩ f ⁻¹' {y}).encard ≤ 2) →
        K.space ∩ f ⁻¹' (boundaryComplex 3 N).space = (boundaryComplex 2 K).space →
        ∃ D : RauzyN4.AnnularNormalization.FiniteSurfaceMap (double 3 N).space,
          D.domain = K.space ∧
          EqOn (Subtype.val ∘ ⇑D) (inclusion N ∘ f) K.space ∧
          IsPiecewiseAffineOn (Subtype.val ∘ ⇑D) K.space ∧
          MapsTo (⇑D) D.domain (copyCarrier N) ∧
          D.domain ∩ (⇑D) ⁻¹' boundaryWall N = frontier D.domain ∧
          (∀ x ∈ D.domain, ∃ U ∈ 𝓝[D.domain] x, InjOn (⇑D) U) ∧
          (∀ y, (D.domain ∩ (⇑D) ⁻¹' {y}).encard ≤ 2) ∧
          (∀ x ∈ K.space, ∀ z ∈ K.space, D x = D z ↔ f x = f z) ∧
          (∀ x ∈ K.space, D x ∈ boundaryWall N ↔ f x ∈ (boundaryComplex 3 N).space) ∧
          doublePointSet (Subtype.val ∘ ⇑D) K.space =
            inclusion N '' doublePointSet f K.space := by
  classical
  let _ := combinatorialChartedSpace (double 3 N)
    (isCombinatorialManifold_double_succ_succ N hN)
  intro K _ hK hKne f hf hfN hloc hcard hproper
  obtain ⟨x₀, hx₀⟩ := hKne
  let L := double 3 N
  have hL : IsCombinatorialManifold 3 L := isCombinatorialManifold_double_succ_succ N hN
  let F : EuclideanSpace ℝ (Fin 2) → E × E × ℝ := inclusion N ∘ f
  have hι := inclusion_isPLHomeomorphOn N
  have hF : IsPiecewiseAffineOn F K.space :=
    (hι.isPiecewiseAffineOn.comp hf).mono_of_isPolyhedron (isPolyhedron_space K)
      (fun x hx => ⟨hx, hfN hx⟩)
  have hFL : MapsTo F K.space L.space := (inclusion_mapsTo_double N).comp hfN
  let T := combinatorialPLPieceIn L hL ⟨F x₀, hFL hx₀⟩
  let D := RauzyN4.AnnularNormalization.FiniteSurfaceMap.ofComplex K hK
    (T.map ∘ F) (T.isPLOn_comp hF hFL)
  have hval : EqOn (Subtype.val ∘ ⇑D) F K.space := by
    intro x hx
    change (if hz : F x ∈ L.space then (⟨F x, hz⟩ : L.space)
      else ⟨F x₀, hFL hx₀⟩).val = F x
    rw [dif_pos (hFL hx)]
  have hval' (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ K.space) :
      (D x : E × E × ℝ) = inclusion N (f x) := hval hx
  have hsame : ∀ x ∈ K.space, ∀ z ∈ K.space, D x = D z ↔ f x = f z := by
    intro x hx z hz
    constructor
    · intro heq
      apply hι.bijOn.injOn (hfN hx) (hfN hz)
      exact (hval hx).symm.trans ((congrArg Subtype.val heq).trans (hval hz))
    · intro heq
      apply Subtype.ext
      exact (hval hx).trans ((congrArg (inclusion N) heq).trans (hval hz).symm)
  have hwall : ∀ x ∈ K.space,
      D x ∈ boundaryWall N ↔ f x ∈ (boundaryComplex 3 N).space := by
    intro x hx
    change ((D x : L.space) : E × E × ℝ) ∈
      inclusion N '' (boundaryComplex 3 N).space ↔ _
    rw [hval' x hx]
    constructor
    · rintro ⟨y, hy, heq⟩
      have hsame' : y = f x := hι.bijOn.injOn
        (boundaryComplex_space_subset 3 N hy) (hfN hx) heq
      rwa [← hsame']
    · intro hfx
      exact ⟨f x, hfx, rfl⟩
  have hfront : frontier K.space = (boundaryComplex 2 K).space :=
    frontier_space_eq_boundaryComplex_space_of_finrank (by simp) K hK
  refine ⟨D, rfl, hval, hF.congr hval, ?_, ?_, ?_, ?_,
    hsame, hwall, ?_⟩
  · intro x hx
    change ((D x : L.space) : E × E × ℝ) ∈ inclusion N '' N.space
    rw [hval' x hx]
    exact ⟨f x, hfN hx, rfl⟩
  · change K.space ∩ (⇑D) ⁻¹' boundaryWall N = frontier K.space
    rw [hfront, ← hproper]
    ext x
    exact and_congr_right fun hx => hwall x hx
  · intro x hx
    obtain ⟨U, hU, hinj⟩ := hloc x hx
    refine ⟨U ∩ K.space, Filter.inter_mem hU self_mem_nhdsWithin, ?_⟩
    intro a ha b hb heq
    exact hinj ha.1 hb.1 ((hsame a ha.2 b hb.2).mp heq)
  · intro y
    by_cases hne : (K.space ∩ (⇑D) ⁻¹' {y}).Nonempty
    · obtain ⟨x, hx, hxy⟩ := hne
      apply (encard_mono (show K.space ∩ (⇑D) ⁻¹' {y} ⊆ K.space ∩ f ⁻¹' {f x} from ?_)).trans
        (hcard (f x))
      rintro z ⟨hz, hzy⟩
      exact ⟨hz, (hsame z hz x hx).mp (hzy.trans hxy.symm)⟩
    · have hemp : K.space ∩ (⇑D) ⁻¹' {y} = ∅ := eq_empty_iff_forall_notMem.mpr
        (fun x hx => hne ⟨x, hx⟩)
      change (K.space ∩ (⇑D) ⁻¹' {y}).encard ≤ 2
      rw [hemp, encard_empty]
      exact bot_le
  · calc
      doublePointSet (Subtype.val ∘ ⇑D) K.space = doublePointSet F K.space :=
        doublePointSet_congr hval
      _ = inclusion N '' doublePointSet f K.space :=
        doublePointSet_comp_of_injOn f (inclusion N) K.space
          (hι.bijOn.injOn.mono (by
            rintro y ⟨x, hx, rfl⟩
            exact hfN hx))

end RauzyN4.AnnularDoubleModel

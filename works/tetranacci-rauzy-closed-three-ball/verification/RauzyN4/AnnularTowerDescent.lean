import RauzyN4.AnnularCocycleCoverDescent
import RauzyN4.AnnularBoundaryBuffer
import RauzyN4.AnnularMarkedBoundaryRegion
import RauzyN4.AnnularTowerTopEmbedding

/-!
Marked annular descent through the actual finite tower.  Each literal
derived-neighborhood step uses its common-boundary buffer, and each
literal cocycle step uses its actual two-sheeted covering.  The whole
composite is never treated as a double cover.  At every stage the
boundary buffer is shrunk to an open neighborhood of the original end
trace, so later displaced endpoints still have the required relative
neighborhoods.  The early region is pulled back through the actual
projection and retained during every normalizing homotopy and surgery.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularTowerDescent

open AnnularLiftRelativeGeometry AnnularTowerTermination AnnularBoundaryBuffer
open AnnularEndNontriviality AnnularTowerTopEmbedding
open AnnularAdjacentCoverDescent AnnularCocycleCoverDescent AnnularMarkedBoundaryRegion

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1
private abbrev Ends : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ ({0, 1} : Set ℝ)
private abbrev Early : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ ({0} : Set ℝ)

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

local instance ambientDecidableEq (E : Type) (n : ℕ) :
    DecidableEq (TowerAmbient E n) := Classical.decEq _

local instance euclideanDecidableEq (n : ℕ) :
    DecidableEq (EuclideanSpace ℝ (Fin n)) := Classical.decEq _

local instance finiteNeighborhoodFaces
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (K B : Geometry.SimplicialComplex ℝ G) (T : DerivedNeighborhoodTriangulation K B) :
    Finite T.complex.faces := T.finite_faces.to_subtype

local instance finiteCocycleCoveringVertex
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (K : Geometry.SimplicialComplex ℝ G) [Finite K.faces]
    (ε : SimplicialBoolCocycle K) :
    Finite (coveringVertex K ε.toBoolCocycle.toFiberBundleCore.proj) :=
  SimplicialBoolCocycle.finite_coveringVertex ε

variable {J : Geometry.SimplicialComplex ℝ F} [Finite J.faces]
  {A : Geometry.SimplicialComplex ℝ (F × ℝ)} [Finite A.faces]

def earlyTrace (s : Stage E J A) : Set (TowerAmbient E s.dimension) :=
  (fun x : F => simplicialMap A s.vertexMap (x, 0)) '' J.space

def lateTrace (s : Stage E J A) : Set (TowerAmbient E s.dimension) :=
  (fun x : F => simplicialMap A s.vertexMap (x, 1)) '' J.space

def lateLoop (s : Stage E J A) (e : (Fin 3 → ℝ) → F)
    (he : IsPLHomeomorphOn e Circle J.space) : C(Circle, s.complex.space) :=
  (actualEnd s.annulus 1).comp (circleMap J e he)

theorem lateLoop_val (s : Stage E J A) (e : (Fin 3 → ℝ) → F)
    (he : IsPLHomeomorphOn e Circle J.space) (z : Circle) :
    (lateLoop s e he z : TowerAmbient E s.dimension) =
      simplicialMap A s.vertexMap (e z, 1) := rfl

theorem earlyTrace_subset_endTrace (s : Stage E J A) : earlyTrace s ⊆ endTrace s := by
  rintro y ⟨x, hx, rfl⟩
  exact ⟨(x, 0), ⟨hx, Or.inl rfl⟩, rfl⟩

theorem endTrace_subset_boundary (s : Stage E J A) :
    endTrace s ⊆ (boundaryComplex 3 s.complex).space := by
  rintro y ⟨x, hx, rfl⟩
  exact (s.annulus.proper.superset hx).2

theorem source_end_mem (s : Stage E J A) {x : F} (hx : x ∈ J.space)
    {t : ℝ} (ht : t = 0 ∨ t = 1) : (x, t) ∈ A.space := by
  apply s.annulus.space_eq.symm.subset
  refine ⟨hx, ?_⟩
  rcases ht with rfl | rfl
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- The geometric maps and orientation at one actual step are read
from its literal certificate, including an identity neighborhood
inclusion or the canonical geometric cocycle covering projection. -/
theorem actual_step_geometry {s u : Stage E J A} [Finite s.complex.faces]
    {ρ : TowerAmbient E u.dimension → TowerAmbient E s.dimension}
    (hstep : IsActualStep J A s u ρ) (hors : IsOrientable 3 s.complex) :
    ∃ hufin : u.complex.faces.Finite,
      letI : Finite u.complex.faces := hufin.to_subtype
      IsCombinatorialManifoldWithBoundary 3 u.complex ∧
      IsOrientable 3 u.complex ∧ IsPiecewiseAffineOn ρ u.complex.space ∧
      MapsTo ρ u.complex.space s.complex.space ∧
      MapsTo ρ (u.complex.space \ (boundaryComplex 3 u.complex).space)
        (s.complex.space \ (boundaryComplex 3 s.complex).space) ∧
      EqOn (ρ ∘ simplicialMap A u.vertexMap) (simplicialMap A s.vertexMap) A.space := by
  rcases hstep with hnb | hcov
  · obtain ⟨n, K, hfin, hK, φ, D, B, hBK, T, D₀, hfaces, himage,
        hlevel, hse, hue, hρ⟩ := hnb
    subst s
    subst u
    have hρeq := eq_of_heq hρ
    subst ρ
    letI : Finite K.faces := hfin.to_subtype
    have hT := T.isCombinatorialManifoldWithBoundary hK
    have hTK : T.complex.space ⊆ K.space :=
      T.space_eq.subset.trans (derivedNeighborhood_space_subset K B)
    exact ⟨T.finite_faces, hT,
      RelativePLImageNeighborhood.orientable_relative_neighborhood K B hK hors T,
      (isPolyhedron_space T.complex).isPLHomeomorphOn_id.isPiecewiseAffineOn, hTK,
      AnnularNeighborhoodState.intrinsic_interior_mono K T.complex hK hT hTK,
      fun _ _ => rfl⟩
  · obtain ⟨n, K, hfin, hK, hconn, φ, D, ε, hε, ψ, D₁, hproj,
        hlevel, hstrict, hse, hue, hρ⟩ := hcov
    subst s
    subst u
    have hρeq := eq_of_heq hρ
    subst ρ
    letI : Finite K.faces := hfin.to_subtype
    let p := ε.toBoolCocycle.toFiberBundleCore.proj
    let L := coveringComplex K p
    letI : Finite L.faces := (coveringComplex_faces_finite K p).to_subtype
    have hL := isCombinatorialManifoldWithBoundary_coveringComplex K p ε.isCoveringMap hK
    have hπ := isPiecewiseAffineOn_coveringBaseMap K p
    have hq := isCoveringMap_coveringBaseMap_restrict K p ε.isCoveringMap
    refine ⟨coveringComplex_faces_finite K p, hL,
      IsOrientable.coveringComplex ε.isCoveringMap hK hors,
      hπ, coveringBaseMap_mapsTo K p, ?_, hproj⟩
    rintro x ⟨hx, hxb⟩
    refine ⟨coveringBaseMap_mapsTo K p hx, ?_⟩
    intro hb
    exact hxb ((hπ.mem_boundaryComplex_iff_of_isCoveringMap L K hL hK
      (coveringBaseMap_mapsTo K p) hq hx).mp hb)

/-- The already constructed actual top annulus.  Its early image lies
in the original early trace at that same stage, and its late marking
is the literal original parameterization. -/
def TerminalEmbedding (s : Stage E J A) (e : (Fin 3 → ℝ) → F) : Prop :=
  ∃ k : (Fin 3 → ℝ) × ℝ → TowerAmbient E s.dimension,
    IsPLHomeomorphOn k Cylinder (k '' Cylinder) ∧ MapsTo k Cylinder s.complex.space ∧
    MapsTo k Early (earlyTrace s) ∧
    (∀ z ∈ Circle, k (z, 1) = simplicialMap A s.vertexMap (e z, 1)) ∧
    (∀ x ∈ Cylinder, k x ∈ (boundaryComplex 3 s.complex).space ↔ x.2 = 0 ∨ x.2 = 1)

/-- The desired actual embedded annulus at a marked stage. -/
def MarkedEmbedding (s : Stage E J A) (e : (Fin 3 → ℝ) → F)
    (V R : Set (TowerAmbient E s.dimension)) : Prop :=
  ∃ k : (Fin 3 → ℝ) × ℝ → TowerAmbient E s.dimension,
    IsPLHomeomorphOn k Cylinder (k '' Cylinder) ∧ MapsTo k Cylinder s.complex.space ∧
    (∀ z ∈ Circle, k (z, 1) = simplicialMap A s.vertexMap (e z, 1)) ∧
    (∀ x ∈ Cylinder, k x ∈ (boundaryComplex 3 s.complex).space ↔ x.2 = 0 ∨ x.2 = 1) ∧
    MapsTo k Ends ((boundaryComplex 3 s.complex).space ∩ V) ∧
    MapsTo k Early ((boundaryComplex 3 s.complex).space ∩ R)

private theorem terminal_ends_in_trace
    (s : Stage E J A) (e : (Fin 3 → ℝ) → F)
    (he : IsPLHomeomorphOn e Circle J.space)
    (k : (Fin 3 → ℝ) × ℝ → TowerAmbient E s.dimension)
    (hearly : MapsTo k Early (earlyTrace s))
    (hlate : ∀ z ∈ Circle, k (z, 1) = simplicialMap A s.vertexMap (e z, 1)) :
    MapsTo k Ends (endTrace s) := by
  rintro ⟨z, t⟩ ⟨hz, ht⟩
  rcases ht with rfl | rfl
  · exact earlyTrace_subset_endTrace s (hearly ⟨hz, rfl⟩)
  · rw [hlate z hz]
    exact ⟨(e z, 1), ⟨he.bijOn.mapsTo hz, Or.inr rfl⟩, rfl⟩

/-- Backward induction over the actual finite tower.  Open buffers
are chosen at every stage, and the relative early label is pulled
back through the actual projection before the recursive call. -/
theorem ActualTower.exists_marked_embedding_of_open_buffer
    {s t : Stage E J A}
    {π : TowerAmbient E t.dimension → TowerAmbient E s.dimension}
    (ht : ActualTower J A s t π) :
    ∀ [Finite s.complex.faces],
      IsCombinatorialManifoldWithBoundary 3 s.complex → IsOrientable 3 s.complex →
      ∀ (e : (Fin 3 → ℝ) → F) (he : IsPLHomeomorphOn e Circle J.space),
      TerminalEmbedding t e → ¬ (lateLoop s e he).Nullhomotopic →
      ∀ (V R : Set (TowerAmbient E s.dimension)), IsOpen V → endTrace s ⊆ V →
      IsClopen (((↑) : ↥((boundaryComplex 3 s.complex).space ∩ V) →
        TowerAmbient E s.dimension) ⁻¹' R) →
      earlyTrace s ⊆ R → Disjoint R (lateTrace s) → MarkedEmbedding s e V R := by
  induction ht with
  | refl s =>
      intro _ hs hors e he htop hnon V R hV htrace hR hearly hlate
      obtain ⟨k, hk, hkS, hkearly, hklate, hkproper⟩ := htop
      have hkends := terminal_ends_in_trace s e he k hkearly hklate
      refine ⟨k, hk, hkS, hklate, hkproper, ?_, ?_⟩
      · intro x hx
        exact ⟨endTrace_subset_boundary s (hkends hx), htrace (hkends hx)⟩
      · intro x hx
        exact ⟨endTrace_subset_boundary s (earlyTrace_subset_endTrace s (hkearly hx)),
          hearly (hkearly hx)⟩
  | @step s u ρ hstep t π next ih =>
      intro _ hs hors e he htop hnon V R hV htrace hR hearly hlate
      obtain ⟨hufin, hu, horu, hρPL, hρmap, hρint, hproj⟩ := actual_step_geometry hstep hors
      letI : Finite u.complex.faces := hufin.to_subtype
      let P : C(u.complex.space, s.complex.space) := projectionMap ρ hρPL hρmap
      have hloops : P.comp (lateLoop u e he) = lateLoop s e he := by
        apply ContinuousMap.ext
        intro z
        apply Subtype.ext
        exact hproj (source_end_mem s (he.bijOn.mapsTo z.property) (Or.inr rfl))
      have hnonu : ¬ (lateLoop u e he).Nullhomotopic := by
        intro hnull
        exact hnon (hloops ▸ hnull.comp_right P)
      have hVbd : (boundaryComplex 3 s.complex).space ∩ V ∈
          𝓝ˢ[(boundaryComplex 3 s.complex).space] (endTrace s) :=
        mem_nhdsSetWithin.mpr ⟨V, hV, htrace, fun _ hx => ⟨hx.2, hx.1⟩⟩
      obtain ⟨W, hW, hρW⟩ := step_boundary_buffer hstep hVbd
      obtain ⟨U, hU, htraceU, hUW⟩ := mem_nhdsSetWithin.mp hW
      have hρU : MapsTo ρ ((boundaryComplex 3 u.complex).space ∩ U)
          ((boundaryComplex 3 s.complex).space ∩ V) :=
        fun x hx => hρW (hUW ⟨hx.2, hx.1⟩)
      have hRu : IsClopen (((↑) : ↥((boundaryComplex 3 u.complex).space ∩ U) →
          TowerAmbient E u.dimension) ⁻¹' (ρ ⁻¹' R)) :=
        relatively_clopen_projection_preimage ρ
          (hρPL.continuousOn.mono (fun _ hx => boundaryComplex_space_subset 3 u.complex hx.1))
          hρU hR
      have hearlyu : earlyTrace u ⊆ ρ ⁻¹' R := by
        rintro y ⟨x, hx, rfl⟩
        change ρ (simplicialMap A u.vertexMap (x, 0)) ∈ R
        rw [show ρ (simplicialMap A u.vertexMap (x, 0)) =
          simplicialMap A s.vertexMap (x, 0) from hproj (source_end_mem s hx (Or.inl rfl))]
        exact hearly ⟨x, hx, rfl⟩
      have hlateu : Disjoint (ρ ⁻¹' R) (lateTrace u) := by
        apply disjoint_left.mpr
        rintro y hyR ⟨x, hx, rfl⟩
        change ρ (simplicialMap A u.vertexMap (x, 1)) ∈ R at hyR
        rw [show ρ (simplicialMap A u.vertexMap (x, 1)) =
          simplicialMap A s.vertexMap (x, 1) from hproj (source_end_mem s hx (Or.inr rfl))] at hyR
        exact disjoint_left.mp hlate hyR ⟨x, hx, rfl⟩
      obtain ⟨a, ha, haU, halate, haproper, haends, haearly⟩ :=
        ih hu horu e he htop hnonu U (ρ ⁻¹' R) hU htraceU hRu hearlyu hlateu
      have hprojectLate (z : Fin 3 → ℝ) (hz : z ∈ Circle) :
          ρ (a (z, 1)) = simplicialMap A s.vertexMap (e z, 1) := by
        rw [halate z hz]
        exact hproj (source_end_mem s (he.bijOn.mapsTo hz) (Or.inr rfl))
      have hprojectEarly : MapsTo (ρ ∘ a) Early R := fun _ hx => (haearly hx).2
      have hprojectEnds : MapsTo (ρ ∘ a) Ends ((boundaryComplex 3 s.complex).space ∩ V) :=
        hρU.comp haends
      have hprojectLateInj : InjOn (fun z : Fin 3 → ℝ => ρ (a (z, 1))) Circle := by
        intro x hx y hy hxy
        apply he.bijOn.injOn hx hy
        apply s.annulus.late_injective (he.bijOn.mapsTo hx) (he.bijOn.mapsTo hy)
        exact (hprojectLate x hx).symm.trans (hxy.trans (hprojectLate y hy))
      have hprojectDisjoint : Disjoint ((fun z : Fin 3 → ℝ => ρ (a (z, 0))) '' Circle)
          ((fun z : Fin 3 → ℝ => ρ (a (z, 1))) '' Circle) := by
        apply hlate.mono
        · rintro y ⟨z, hz, rfl⟩
          exact hprojectEarly ⟨hz, rfl⟩
        · rintro y ⟨z, hz, rfl⟩
          exact ⟨e z, he.bijOn.mapsTo hz, (hprojectLate z hz).symm⟩
      rcases hstep with hnb | hcov
      · obtain ⟨n, K, hfin, hK, φ, D, B, hBK, T, D₀, hfaces, himage,
          hlevel, hse, hue, hρ⟩ := hnb
        subst s
        subst u
        have hρeq := eq_of_heq hρ
        subst ρ
        letI : Finite K.faces := hfin.to_subtype
        have hT := T.isCombinatorialManifoldWithBoundary hK
        have hTK : T.complex.space ⊆ K.space :=
          T.space_eq.subset.trans (derivedNeighborhood_space_subset K B)
        have hproperK : ∀ x ∈ Cylinder,
            a x ∈ (boundaryComplex 3 K).space ↔ x.2 = 0 ∨ x.2 = 1 := by
          intro x hx
          constructor
          · intro hb
            exact (haproper x hx).mp
              (inter_boundaryComplex_space_subset_of_subset K T.complex hK hT hTK ⟨haU hx, hb⟩)
          · intro hend
            exact (hprojectEnds ⟨hx.1, hend⟩).1
        refine ⟨a, ha, fun x hx => hTK (haU hx), halate, hproperK, hprojectEnds, ?_⟩
        intro x hx
        exact ⟨(hprojectEnds ⟨hx.1, Or.inl hx.2⟩).1, hprojectEarly hx⟩
      · obtain ⟨n, K, hfin, hK, hconn, φ, D, ε, hε, ψ, D₁, hproj₁,
          hlevel, hstrict, hse, hue, hρ⟩ := hcov
        subst s
        subst u
        have hρeq := eq_of_heq hρ
        subst ρ
        letI : Finite K.faces := hfin.to_subtype
        let p := ε.toBoolCocycle.toFiberBundleCore.proj
        let L := coveringComplex K p
        letI : Finite L.faces := (coveringComplex_faces_finite K p).to_subtype
        have hL := isCombinatorialManifoldWithBoundary_coveringComplex K p ε.isCoveringMap hK
        let q : L.space → K.space :=
          (coveringBaseMap_mapsTo K p).restrict (coveringBaseMap K p) L.space K.space
        have hq : IsCoveringMap q := isCoveringMap_coveringBaseMap_restrict K p ε.isCoveringMap
        have hqval : ∀ x : L.space, (q x : TowerAmbient E n) = coveringBaseMap K p x := fun _ => rfl
        have hqcard : ∀ y : K.space, (q ⁻¹' {y}).encard = 2 := encard_cocycle_geometric_fiber K ε
        have hπ := isPiecewiseAffineOn_coveringBaseMap K p
        have hproperK : ∀ x ∈ Cylinder,
            coveringBaseMap K p (a x) ∈ (boundaryComplex 3 K).space ↔ x.2 = 0 ∨ x.2 = 1 := by
          intro x hx
          exact (hπ.mem_boundaryComplex_iff_of_isCoveringMap L K hL hK
            (coveringBaseMap_mapsTo K p) hq (haU hx)).trans (haproper x hx)
        have hclean := late_fiber_unique_of_proper_disjoint_ends Circle
          (coveringBaseMap K p ∘ a) (boundaryComplex 3 K).space
          hproperK hprojectLateInj hprojectDisjoint
        have hloop : projectedLateLoop K L q hq a ha.isPiecewiseAffineOn haU =
            lateLoop (⟨n, K, φ, D⟩ : Stage E J A) e he := by
          apply ContinuousMap.ext
          intro z
          apply Subtype.ext
          exact hprojectLate z z.property
        have hnon' : ¬ (projectedLateLoop K L q hq a ha.isPiecewiseAffineOn haU).Nullhomotopic := by
          rw [hloop]
          exact hnon
        have hV' : ∀ x ∈ Ends,
            V ∈ 𝓝[(boundaryComplex 3 K).space] (coveringBaseMap K p (a x)) := by
          intro x hx
          exact mem_nhdsWithin_of_mem_nhds (hV.mem_nhds (hprojectEnds hx).2)
        obtain ⟨k, hk, hkK, hklate, hkproper, hkV, hkR⟩ :=
          exists_embedded_annulus_descending_two_cover_in_region K hK hors L
            (coveringBaseMap K p) hπ q hq hqval hqcard
            a ha.isPiecewiseAffineOn haU ha.bijOn.injOn hproperK hclean hnon' V hV'
            R (marked_clopen_of_original_clopen K V R hR) hprojectEarly
        exact ⟨k, hk, hkK, fun z hz => (hklate z hz).trans (hprojectLate z hz),
          hkproper, hkV, hkR⟩

/-- Arbitrary prescribed relative boundary buffers are handled by an
internally chosen open shrink.  This is the actual finite-tower
consumer used for the two marked original slab faces. -/
theorem ActualTower.exists_marked_embedding
    {s t : Stage E J A}
    {π : TowerAmbient E t.dimension → TowerAmbient E s.dimension}
    (ht : ActualTower J A s t π) [Finite s.complex.faces]
    (hs : IsCombinatorialManifoldWithBoundary 3 s.complex) (hors : IsOrientable 3 s.complex)
    (e : (Fin 3 → ℝ) → F) (he : IsPLHomeomorphOn e Circle J.space)
    (htop : TerminalEmbedding t e) (hnon : ¬ (lateLoop s e he).Nullhomotopic)
    (V R : Set (TowerAmbient E s.dimension))
    (hV : V ∈ 𝓝ˢ[(boundaryComplex 3 s.complex).space] (endTrace s))
    (hR : IsClopen (((↑) : ↥((boundaryComplex 3 s.complex).space ∩ V) →
      TowerAmbient E s.dimension) ⁻¹' R))
    (hearly : earlyTrace s ⊆ R) (hlate : Disjoint R (lateTrace s)) :
    MarkedEmbedding s e V R := by
  obtain ⟨O, hO, htrace, hOV⟩ := mem_nhdsSetWithin.mp hV
  have hsub : MapsTo (id : TowerAmbient E s.dimension → TowerAmbient E s.dimension)
      ((boundaryComplex 3 s.complex).space ∩ O) ((boundaryComplex 3 s.complex).space ∩ V) :=
    fun _ hx => ⟨hx.1, hOV ⟨hx.2, hx.1⟩⟩
  have hRO : IsClopen (((↑) : ↥((boundaryComplex 3 s.complex).space ∩ O) →
      TowerAmbient E s.dimension) ⁻¹' R) :=
    relatively_clopen_projection_preimage id continuous_id.continuousOn hsub hR
  obtain ⟨k, hk, hkS, hklate, hkproper, hkO, hkR⟩ :=
    RauzyN4.AnnularTowerDescent.ActualTower.exists_marked_embedding_of_open_buffer
      ht hs hors e he htop hnon O R hO htrace hRO hearly hlate
  exact ⟨k, hk, hkS, hklate, hkproper, fun _ hx => hsub (hkO hx), hkR⟩

end RauzyN4.AnnularTowerDescent

import RauzyN4.ActualPLCollaredAnnulus

/-!
The actual homotopy-to-embedding interface for a finite Euclidean
three-manifold with old boundary walls.  It constructs the inward
collars, raw proper PL map, clean late strip, finite image neighborhood,
covering tower, and all branch eliminations internally.  The prescribed
late loop is fixed pointwise and the entire embedded annulus misses
the old walls.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualHomotopyAnnulus

open AnnularTowerTopEmbedding

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1
private abbrev Early : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ ({0} : Set ℝ)
local instance : DecidableEq E3 := Classical.decEq _

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The specified actual boundary loop, with its codomain the same carrier. -/
def boundaryMap (K : Geometry.SimplicialComplex ℝ E3)
    (J : Geometry.SimplicialComplex ℝ F) (b : F → E3)
    (hb : IsPiecewiseAffineOn b J.space)
    (hbBd : MapsTo b J.space (boundaryComplex 3 K).space) : C(J.space, K.space) :=
  ⟨fun x => ⟨b x, boundaryComplex_space_subset 3 K (hbBd x.property)⟩,
    hb.continuousOn.domRestrict.subtype_mk _⟩

/-- Actual horizontal regions and closed walls supply all relative
markings.  No collar, PL annular map, tower, surgery, or embedded-annulus
outcome is an input. -/
theorem exists_embedding_avoiding_walls
    (K : Geometry.SimplicialComplex ℝ E3) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hor : IsOrientable 3 K)
    (J : Geometry.SimplicialComplex ℝ F) [Finite J.faces]
    (e₀ : loopCircle ≃ₜ J.space)
    (e : (Fin 3 → ℝ) → F) (he : IsPLHomeomorphOn e Circle J.space)
    (a b : F → E3)
    (ha : IsPiecewiseAffineOn a J.space) (hb : IsPiecewiseAffineOn b J.space)
    (haBd : MapsTo a J.space (boundaryComplex 3 K).space)
    (hbBd : MapsTo b J.space (boundaryComplex 3 K).space)
    (hbinj : InjOn b J.space)
    (H : C(I × J.space, K.space))
    (hH₀ : ∀ x : J.space, (H (0, x)).val = a x)
    (hH₁ : ∀ x : J.space, (H (1, x)).val = b x)
    {z₀ : Circle} (q : Path z₀ z₀)
    (hnon : ¬ (q.map ((boundaryMap K J b hb hbBd).comp (circleMap J e he)).continuous).Homotopic
      (Path.refl (boundaryMap K J b hb hbBd (circleMap J e he z₀))))
    (H₀ H₁ Walls : Set E3)
    (hH₀closed : IsClosed H₀) (hH₁closed : IsClosed H₁) (hWalls : IsClosed Walls)
    (hdis : Disjoint H₀ H₁)
    (hcover : (boundaryComplex 3 K).space ⊆ H₀ ∪ H₁ ∪ Walls)
    (hWallsBd : Walls ⊆ (boundaryComplex 3 K).space)
    (hearly : MapsTo a J.space (H₀ \ Walls))
    (hlate : MapsTo b J.space (H₁ \ Walls)) :
    ∃ k : (Fin 3 → ℝ) × ℝ → E3,
      IsPLHomeomorphOn k Cylinder (k '' Cylinder) ∧ MapsTo k Cylinder K.space ∧
      (∀ z ∈ Circle, k (z, 1) = b (e z)) ∧
      MapsTo k Early (H₀ \ Walls) ∧ Disjoint (k '' Cylinder) Walls ∧
      (∀ z ∈ Cylinder, k z ∈ (boundaryComplex 3 K).space ↔ z.2 = 0 ∨ z.2 = 1) := by
  have hloopdis : Disjoint (a '' J.space) (b '' J.space) := by
    apply disjoint_left.mpr
    rintro y ⟨x, hx, rfl⟩ ⟨x', hx', heq⟩
    exact disjoint_left.mp hdis (hearly hx).1 (heq ▸ (hlate hx').1)
  obtain ⟨f, D, hf₀, hf₁⟩ := ActualPLCollaredAnnulus.exists_proper_clean_map
    K hK J e₀ a b ha hb haBd hbBd hbinj hloopdis H hH₀ hH₁
  have hlateMap : (D.endMap 1).comp (circleMap J e he) =
      (boundaryMap K J b hb hbBd).comp (circleMap J e he) := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    exact hf₁ (e z) (he.bijOn.mapsTo z.property)
  have hnon' : ¬ (q.map ((D.endMap 1).comp (circleMap J e he)).continuous).Homotopic
      (Path.refl (D.endMap 1 (circleMap J e he z₀))) := by
    change ¬ (q.map ((D.endMap 1).comp (circleMap J e he)).continuous).Homotopic
      (Path.refl (((D.endMap 1).comp (circleMap J e he)) z₀))
    rw [hlateMap]
    exact hnon
  have htrace : f '' (J.space ×ˢ ({0, 1} : Set ℝ)) ⊆ Wallsᶜ := by
    rintro y ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    rcases ht with rfl | rfl
    · rw [hf₀ x hx]
      exact (hearly hx).2
    · rw [hf₁ x hx]
      exact (hlate hx).2
  have hbuffer : Wallsᶜ ∈ 𝓝ˢ[(boundaryComplex 3 K).space]
      (f '' (J.space ×ˢ ({0, 1} : Set ℝ))) := by
    apply mem_nhdsSetWithin.mpr
    exact ⟨Wallsᶜ, hWalls.isOpen_compl, htrace, inter_subset_left⟩
  have hrawEarly : (fun x : F => f (x, 0)) '' J.space ⊆ H₀ := by
    rintro y ⟨x, hx, rfl⟩
    change f (x, 0) ∈ H₀
    rw [hf₀ x hx]
    exact (hearly hx).1
  have hrawAvoid : Disjoint H₀ ((fun x : F => f (x, 1)) '' J.space) := by
    apply disjoint_left.mpr
    rintro y hy ⟨x, hx, rfl⟩
    change f (x, 1) ∈ H₀ at hy
    rw [hf₁ x hx] at hy
    exact disjoint_left.mp hdis hy (hlate hx).1
  obtain ⟨k, hk, hkK, hk₁, hkpr, hkends, hk₀⟩ :=
    ActualMarkedPLAnnulus.exists_marked_embedding K hK hor J f D e he q hnon'
      Wallsᶜ H₀ hbuffer
      (ActualMarkedSimplicialAnnulus.early_mark_clopen_away_from_walls
        hH₀closed hH₁closed hdis hcover) hrawEarly hrawAvoid
  refine ⟨k, hk, hkK, ?_, ?_, ?_, hkpr⟩
  · intro z hz
    exact (hk₁ z hz).trans (hf₁ (e z) (he.bijOn.mapsTo hz))
  · intro z hz
    exact ⟨(hk₀ hz).2, (hkends ⟨hz.1, Or.inl hz.2⟩).2⟩
  · apply disjoint_left.mpr
    rintro y ⟨z, hz, rfl⟩ hy
    have ht := (hkpr z hz).mp (hWallsBd hy)
    exact (hkends ⟨hz.1, ht⟩).2 hy

end RauzyN4.ActualHomotopyAnnulus

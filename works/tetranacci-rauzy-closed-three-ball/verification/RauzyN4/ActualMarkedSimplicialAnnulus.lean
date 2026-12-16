import RauzyN4.AnnularTowerTopEmbedding
import RauzyN4.AnnularTowerDescent

/-!
The actual marked annulus theorem is independent of the original
two-component slab boundary.  Its early marking need only be clopen
inside a chosen boundary buffer.  Thus the same construction applies
after previous cuts have created additional boundary walls.

The finite tower, its terminal embedding, every normalization and
every branch deletion are internal constructions.  The input is an
actual proper simplicial annular map with a clean specified late end.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualMarkedSimplicialAnnulus

open AnnularLiftRelativeGeometry AnnularTowerTermination AnnularEndNontriviality
open AnnularBoundaryBuffer AnnularTowerDescent AnnularTowerTopEmbedding
open AnnularMarkedBoundaryRegion

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1
private abbrev Early : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ ({0} : Set ℝ)
private abbrev Ends : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ ({0, 1} : Set ℝ)

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

local instance ambientDecidableEq (E : Type) (n : ℕ) :
    DecidableEq (TowerAmbient E n) := Classical.decEq _

/-- The early region is clopen only within the chosen buffer.  It is
not required to be a component of the whole manifold boundary. -/
theorem exists_marked_embedding
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hor : IsOrientable 3 K)
    (J : Geometry.SimplicialComplex ℝ F) [Finite J.faces]
    (A : Geometry.SimplicialComplex ℝ (F × ℝ)) [Finite A.faces]
    (hQ : (restrict A (J.space ×ˢ ({0, 1} : Set ℝ))).space =
      J.space ×ˢ ({0, 1} : Set ℝ))
    (φ : F × ℝ → E) (D : SimplicialAnnulusData K J A φ)
    (e : (Fin 3 → ℝ) → F) (he : IsPLHomeomorphOn e Circle J.space)
    {X : Type*} [TopologicalSpace X] (P : C(K.space, X))
    {b : Circle} (q : Path b b)
    (hnon : ¬ (q.map (((P.comp (actualEnd D 1)).comp (circleMap J e he)).continuous)).Homotopic
      (Path.refl (P (actualEnd D 1 (circleMap J e he b)))))
    (V R : Set E)
    (hV : V ∈ 𝓝ˢ[(boundaryComplex 3 K).space]
      (simplicialMap A φ '' (J.space ×ˢ ({0, 1} : Set ℝ))))
    (hR : IsClopen (((↑) : ↥((boundaryComplex 3 K).space ∩ V) → E) ⁻¹' R))
    (hearly : (fun x : F => simplicialMap A φ (x, 0)) '' J.space ⊆ R)
    (havoid : Disjoint R ((fun x : F => simplicialMap A φ (x, 1)) '' J.space)) :
    ∃ k : (Fin 3 → ℝ) × ℝ → E,
      IsPLHomeomorphOn k Cylinder (k '' Cylinder) ∧ MapsTo k Cylinder K.space ∧
      (∀ z ∈ Circle, k (z, 1) = simplicialMap A φ (e z, 1)) ∧
      (∀ z ∈ Cylinder, k z ∈ (boundaryComplex 3 K).space ↔ z.2 = 0 ∨ z.2 = 1) ∧
      MapsTo k Ends ((boundaryComplex 3 K).space ∩ V) ∧
      MapsTo k Early ((boundaryComplex 3 K).space ∩ R) := by
  have hJ : IsPLSphere 1 J.space := ⟨e, he⟩
  have hAconn : IsConnected A.space := by
    rw [D.space_eq]
    exact hJ.isConnected.prod (isConnected_Icc zero_le_one)
  let s : Stage E J A := ⟨0, K, φ, D⟩
  obtain ⟨m, N, hNfin, ψ, D', π, W, k, hN, _, _, _, _, _, _, _, _,
      htower, hk, hWN, hk0, hk1, hkproper, _, _⟩ :=
    exists_actual_tower_with_embedded_top (E := E) J A hAconn hQ 0 K hK hor
      φ D e he P q hnon
  letI : Finite N.faces := hNfin.to_subtype
  let t : Stage E J A := ⟨m, N, ψ, D'⟩
  have htop : TerminalEmbedding t e :=
    ⟨k, hk.image_eq.symm ▸ hk, fun _ hx => hWN (hk.bijOn.mapsTo hx),
      fun _ hx => hk0 (mem_image_of_mem k hx), hk1, hkproper⟩
  have hnon' : ¬ (lateLoop s e he).Nullhomotopic := by
    intro hnull
    exact AnnularEssentialLoop.not_nullhomotopic_of_nonnull_mapped_loop
      (P.comp (lateLoop s e he)) q hnon (hnull.comp_right P)
  exact RauzyN4.AnnularTowerDescent.ActualTower.exists_marked_embedding
    htower hK hor e he htop hnon' V R hV hR hearly havoid

/-- Removing closed boundary walls makes the two remaining horizontal
regions relatively clopen.  Their closures may meet the walls; no
global clopen hypothesis on either horizontal face is needed. -/
theorem early_mark_clopen_away_from_walls
    {X : Type*} [TopologicalSpace X] {Bd H₀ H₁ Walls : Set X}
    (hH₀ : IsClosed H₀) (hH₁ : IsClosed H₁)
    (hdis : Disjoint H₀ H₁) (hcover : Bd ⊆ H₀ ∪ H₁ ∪ Walls) :
    IsClopen (((↑) : ↥(Bd ∩ Wallsᶜ) → X) ⁻¹' H₀) := by
  have hmark : IsClopen (((↑) : ↥(H₀ ∪ H₁) → X) ⁻¹' H₀) :=
    relatively_clopen_of_two_closed_pieces hH₀ hH₁ rfl hdis
  apply relatively_clopen_projection_preimage id continuous_id.continuousOn ?_ hmark
  intro x hx
  exact (hcover hx.1).resolve_right hx.2

/-- A literal closed-wall decomposition supplies the marking and
the boundary buffer internally.  The new annulus misses every prior
wall, including at its two boundary circles. -/
theorem exists_marked_embedding_avoiding_walls
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hor : IsOrientable 3 K)
    (J : Geometry.SimplicialComplex ℝ F) [Finite J.faces]
    (A : Geometry.SimplicialComplex ℝ (F × ℝ)) [Finite A.faces]
    (hQ : (restrict A (J.space ×ˢ ({0, 1} : Set ℝ))).space =
      J.space ×ˢ ({0, 1} : Set ℝ))
    (φ : F × ℝ → E) (D : SimplicialAnnulusData K J A φ)
    (e : (Fin 3 → ℝ) → F) (he : IsPLHomeomorphOn e Circle J.space)
    {X : Type*} [TopologicalSpace X] (P : C(K.space, X))
    {b : Circle} (q : Path b b)
    (hnon : ¬ (q.map (((P.comp (actualEnd D 1)).comp (circleMap J e he)).continuous)).Homotopic
      (Path.refl (P (actualEnd D 1 (circleMap J e he b)))))
    (H₀ H₁ Walls : Set E) (hH₀ : IsClosed H₀) (hH₁ : IsClosed H₁)
    (hWalls : IsClosed Walls) (hdis : Disjoint H₀ H₁)
    (hcover : (boundaryComplex 3 K).space ⊆ H₀ ∪ H₁ ∪ Walls)
    (hWallsBd : Walls ⊆ (boundaryComplex 3 K).space)
    (hearly : MapsTo (fun x : F => simplicialMap A φ (x, 0)) J.space (H₀ \ Walls))
    (hlate : MapsTo (fun x : F => simplicialMap A φ (x, 1)) J.space (H₁ \ Walls)) :
    ∃ k : (Fin 3 → ℝ) × ℝ → E,
      IsPLHomeomorphOn k Cylinder (k '' Cylinder) ∧ MapsTo k Cylinder K.space ∧
      (∀ z ∈ Circle, k (z, 1) = simplicialMap A φ (e z, 1)) ∧
      MapsTo k Early (H₀ \ Walls) ∧ Disjoint (k '' Cylinder) Walls ∧
      (∀ z ∈ Cylinder, k z ∈ (boundaryComplex 3 K).space ↔ z.2 = 0 ∨ z.2 = 1) := by
  have htrace : simplicialMap A φ '' (J.space ×ˢ ({0, 1} : Set ℝ)) ⊆ Wallsᶜ := by
    rintro y ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    rcases ht with rfl | rfl
    · exact (hearly hx).2
    · exact (hlate hx).2
  have hbuffer : Wallsᶜ ∈ 𝓝ˢ[(boundaryComplex 3 K).space]
      (simplicialMap A φ '' (J.space ×ˢ ({0, 1} : Set ℝ))) := by
    apply mem_nhdsSetWithin.mpr
    exact ⟨Wallsᶜ, hWalls.isOpen_compl, htrace, inter_subset_left⟩
  have havoid : Disjoint H₀ ((fun x : F => simplicialMap A φ (x, 1)) '' J.space) := by
    apply disjoint_left.mpr
    rintro y hy ⟨x, hx, rfl⟩
    exact disjoint_left.mp hdis hy (hlate hx).1
  obtain ⟨k, hk, hkK, hk1, hkpr, hkends, hk0⟩ := exists_marked_embedding K hK hor
    J A hQ φ D e he P q hnon Wallsᶜ H₀ hbuffer
    (early_mark_clopen_away_from_walls hH₀ hH₁ hdis hcover)
    (by rintro y ⟨x, hx, rfl⟩; exact (hearly hx).1) havoid
  refine ⟨k, hk, hkK, hk1, ?_, ?_, hkpr⟩
  · intro z hz
    exact ⟨(hk0 hz).2, (hkends ⟨hz.1, Or.inl hz.2⟩).2⟩
  · apply disjoint_left.mpr
    rintro y ⟨z, hz, rfl⟩ hy
    have ht := (hkpr z hz).mp (hWallsBd hy)
    exact (hkends ⟨hz.1, ht⟩).2 hy

end RauzyN4.ActualMarkedSimplicialAnnulus

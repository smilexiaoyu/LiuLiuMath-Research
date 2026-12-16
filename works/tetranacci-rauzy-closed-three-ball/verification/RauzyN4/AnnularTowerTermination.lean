import RauzyN4.AnnularCoverStep
import RauzyN4.AnnularNeighborhoodState

/-!
Termination of the actual annular covering construction.  At each
high-rank image neighborhood a connected geometric double cover is
constructed and the same-source collision complexity strictly drops.
Strong induction therefore produces an actual low-rank finite target,
with the whole original map recovered by an actual PL projection.
There is no assumed tower, complexity bound, monodromy choice, lift,
low-rank target or terminal-step oracle in the theorem's inputs.
-/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.PiecewiseLinear.NormalSystem

namespace RauzyN4.AnnularTowerTermination

open AnnularLiftRelativeGeometry

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

/-- Index zero is the original ambient vector space; positive indices
are the actual finite-dimensional Euclidean covering realizations. -/
abbrev TowerAmbient (E : Type) : ℕ → Type
  | 0 => E
  | n + 1 => EuclideanSpace ℝ (Fin n)

instance ambientNormedGroup (E : Type) [NormedAddCommGroup E] (n : ℕ) :
    NormedAddCommGroup (TowerAmbient E n) := by
  cases n with
  | zero => exact inferInstanceAs (NormedAddCommGroup E)
  | succ n => exact inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin n)))

instance ambientNormedSpace (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    NormedSpace ℝ (TowerAmbient E n) := by
  cases n with
  | zero => exact inferInstanceAs (NormedSpace ℝ E)
  | succ n => exact inferInstanceAs (NormedSpace ℝ (EuclideanSpace ℝ (Fin n)))

instance ambientFiniteDimensional (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) : FiniteDimensional ℝ (TowerAmbient E n) := by
  cases n with
  | zero => exact inferInstanceAs (FiniteDimensional ℝ E)
  | succ n => exact inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))

local instance euclideanDecidableEq (n : ℕ) :
    DecidableEq (EuclideanSpace ℝ (Fin n)) := Classical.decEq _

local instance ambientDecidableEq (E : Type) (n : ℕ) :
    DecidableEq (TowerAmbient E n) := Classical.decEq _

local instance finiteNeighborhoodFaces
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K B : Geometry.SimplicialComplex ℝ E) (T : DerivedNeighborhoodTriangulation K B) :
    Finite T.complex.faces := T.finite_faces.to_subtype

local instance finiteCocycleCoveringVertex
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (ε : SimplicialBoolCocycle K) :
    Finite (coveringVertex K ε.toBoolCocycle.toFiberBundleCore.proj) :=
  SimplicialBoolCocycle.finite_coveringVertex ε

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A literal annular stage, retaining its actual finite-dimensional
ambient model and its whole source map. -/
structure Stage (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : Geometry.SimplicialComplex ℝ F)
    (A : Geometry.SimplicialComplex ℝ (F × ℝ)) where
  dimension : ℕ
  complex : Geometry.SimplicialComplex ℝ (TowerAmbient E dimension)
  vertexMap : F × ℝ → TowerAmbient E dimension
  annulus : SimplicialAnnulusData complex J A vertexMap

/-- One literal geometric step.  The witnesses are propositions about
actual complexes and maps: an exact-image derived neighborhood, or the
canonical geometric double cover of a nontrivial Bool cocycle. -/
def IsActualStep
    (J : Geometry.SimplicialComplex ℝ F) [Finite J.faces]
    (A : Geometry.SimplicialComplex ℝ (F × ℝ)) [Finite A.faces]
    (s u : Stage E J A)
    (ρ : TowerAmbient E u.dimension → TowerAmbient E s.dimension) : Prop :=
  (∃ (n : ℕ) (K : Geometry.SimplicialComplex ℝ (TowerAmbient E n))
      (hfin : K.faces.Finite),
    letI : Finite K.faces := hfin.to_subtype
    ∃ (hK : IsCombinatorialManifoldWithBoundary 3 K)
      (φ : F × ℝ → TowerAmbient E n) (R : SimplicialAnnulusData K J A φ)
      (B : Geometry.SimplicialComplex ℝ (TowerAmbient E n)) (hBK : B.faces ⊆ K.faces)
      (T : DerivedNeighborhoodTriangulation K B)
      (R₀ : SimplicialAnnulusData T.complex J A φ),
      (∀ z ∈ A.faces, z.image φ ∈ B.faces) ∧
      B.space = simplicialMap A φ '' A.space ∧
      R₀.cleanLevel = R.cleanLevel ∧
      s = ⟨n, K, φ, R⟩ ∧ u = ⟨n, T.complex, φ, R₀⟩ ∧
      HEq ρ (id : TowerAmbient E n → TowerAmbient E n)) ∨
  (∃ (n : ℕ) (K : Geometry.SimplicialComplex ℝ (TowerAmbient E n))
      (hfin : K.faces.Finite),
    letI : Finite K.faces := hfin.to_subtype
    ∃ (hK : IsCombinatorialManifoldWithBoundary 3 K) (hconn : IsConnected K.space)
      (φ : F × ℝ → TowerAmbient E n) (R : SimplicialAnnulusData K J A φ)
      (ε : SimplicialBoolCocycle K),
      ¬ ε.IsCoboundary ∧
      ∃ (ψ : F × ℝ → EuclideanSpace ℝ (Fin
          (Nat.card (coveringVertex K ε.toBoolCocycle.toFiberBundleCore.proj))))
        (R₁ : SimplicialAnnulusData
          (coveringComplex K ε.toBoolCocycle.toFiberBundleCore.proj) J A ψ),
        EqOn (coveringBaseMap K ε.toBoolCocycle.toFiberBundleCore.proj ∘
          simplicialMap A ψ) (simplicialMap A φ) A.space ∧
        R₁.cleanLevel = R.cleanLevel ∧
        simplicialComplexity A ψ < simplicialComplexity A φ ∧
        s = ⟨n, K, φ, R⟩ ∧
        u = ⟨Nat.card (coveringVertex K ε.toBoolCocycle.toFiberBundleCore.proj) + 1,
          coveringComplex K ε.toBoolCocycle.toFiberBundleCore.proj, ψ, R₁⟩ ∧
        HEq ρ (coveringBaseMap K ε.toBoolCocycle.toFiberBundleCore.proj))

/-- A finite actual covering chain.  Every step has the literal
geometric certificate above, and the projection is its ordered
composite.  The annular source stays unchanged at every step. -/
inductive ActualTower
    (J : Geometry.SimplicialComplex ℝ F) [Finite J.faces]
    (A : Geometry.SimplicialComplex ℝ (F × ℝ)) [Finite A.faces] :
    (s t : Stage E J A) → (TowerAmbient E t.dimension → TowerAmbient E s.dimension) → Prop
  | refl (s : Stage E J A) : ActualTower J A s s id
  | step (s u : Stage E J A)
      (ρ : TowerAmbient E u.dimension → TowerAmbient E s.dimension)
      (hstep : IsActualStep J A s u ρ)
      {t : Stage E J A} {π : TowerAmbient E t.dimension → TowerAmbient E u.dimension}
      (next : ActualTower J A u t π) : ActualTower J A s t (ρ ∘ π)

variable {J : Geometry.SimplicialComplex ℝ F} [Finite J.faces]
  {A : Geometry.SimplicialComplex ℝ (F × ℝ)} [Finite A.faces]

theorem ActualTower.neighborhood
      (n : ℕ) (K : Geometry.SimplicialComplex ℝ (TowerAmbient E n)) [Finite K.faces]
      (hK : IsCombinatorialManifoldWithBoundary 3 K)
      (φ : F × ℝ → TowerAmbient E n) (R : SimplicialAnnulusData K J A φ)
      (B : Geometry.SimplicialComplex ℝ (TowerAmbient E n)) (hBK : B.faces ⊆ K.faces)
      (T : DerivedNeighborhoodTriangulation K B)
      (hfaces : ∀ s ∈ A.faces, s.image φ ∈ B.faces)
      (himage : B.space = simplicialMap A φ '' A.space)
      (R₀ : SimplicialAnnulusData T.complex J A φ)
      (hlevel : R₀.cleanLevel = R.cleanLevel)
      {t : Stage E J A} {π : TowerAmbient E t.dimension → TowerAmbient E n}
      (next : ActualTower J A ⟨n, T.complex, φ, R₀⟩ t π) :
      ActualTower J A ⟨n, K, φ, R⟩ t π := by
  refine ActualTower.step ⟨n, K, φ, R⟩ ⟨n, T.complex, φ, R₀⟩ id ?_ next
  exact Or.inl ⟨n, K, Set.toFinite K.faces, hK, φ, R, B, hBK, T, R₀,
    hfaces, himage, hlevel, rfl, rfl, HEq.rfl⟩

theorem ActualTower.covering
      (n : ℕ) (K : Geometry.SimplicialComplex ℝ (TowerAmbient E n)) [Finite K.faces]
      (hK : IsCombinatorialManifoldWithBoundary 3 K) (hconn : IsConnected K.space)
      (φ : F × ℝ → TowerAmbient E n) (R : SimplicialAnnulusData K J A φ)
      (ε : SimplicialBoolCocycle K) (hε : ¬ ε.IsCoboundary)
      (ψ : F × ℝ → EuclideanSpace ℝ (Fin
        (Nat.card (coveringVertex K ε.toBoolCocycle.toFiberBundleCore.proj))))
      (R₁ : SimplicialAnnulusData
        (coveringComplex K ε.toBoolCocycle.toFiberBundleCore.proj) J A ψ)
      (hproj : EqOn (coveringBaseMap K ε.toBoolCocycle.toFiberBundleCore.proj ∘
        simplicialMap A ψ) (simplicialMap A φ) A.space)
      (hlevel : R₁.cleanLevel = R.cleanLevel)
      (hstrict : simplicialComplexity A ψ < simplicialComplexity A φ)
      {t : Stage E J A}
      {π : TowerAmbient E t.dimension → EuclideanSpace ℝ (Fin
        (Nat.card (coveringVertex K ε.toBoolCocycle.toFiberBundleCore.proj)))}
      (next : ActualTower J A
        ⟨Nat.card (coveringVertex K ε.toBoolCocycle.toFiberBundleCore.proj) + 1,
          coveringComplex K ε.toBoolCocycle.toFiberBundleCore.proj, ψ, R₁⟩ t π) :
      ActualTower J A ⟨n, K, φ, R⟩ t
        (coveringBaseMap K ε.toBoolCocycle.toFiberBundleCore.proj ∘ π) := by
  refine ActualTower.step ⟨n, K, φ, R⟩
    ⟨Nat.card (coveringVertex K ε.toBoolCocycle.toFiberBundleCore.proj) + 1,
      coveringComplex K ε.toBoolCocycle.toFiberBundleCore.proj, ψ, R₁⟩
    (coveringBaseMap K ε.toBoolCocycle.toFiberBundleCore.proj) ?_ next
  exact Or.inr ⟨n, K, Set.toFinite K.faces, hK, hconn, φ, R, ε, hε, ψ, R₁,
    hproj, hlevel, hstrict, rfl, rfl, HEq.rfl⟩

/-- All stages retain the literal source complex and its specified
late parameter.  The returned PL projection recovers the initial map
on the whole source, including both end circles.  The actual finite
chain is returned as well, so a later two-sheet descent is performed
one covering at a time. -/
theorem exists_low_betti_target
    (J : Geometry.SimplicialComplex ℝ F) [Finite J.faces]
    (A : Geometry.SimplicialComplex ℝ (F × ℝ)) [Finite A.faces]
    (hAconn : IsConnected A.space)
    (hQ : (restrict A (J.space ×ˢ ({0, 1} : Set ℝ))).space =
      J.space ×ˢ ({0, 1} : Set ℝ))
    (n : ℕ) (K : Geometry.SimplicialComplex ℝ (TowerAmbient E n))
    [Finite K.faces] (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hor : IsOrientable 3 K)
    (φ : F × ℝ → TowerAmbient E n) (R : SimplicialAnnulusData K J A φ) :
    ∃ (m : ℕ) (N : Geometry.SimplicialComplex ℝ (TowerAmbient E m))
      (hNfin : N.faces.Finite),
      letI : Finite N.faces := hNfin.to_subtype
      ∃ (ψ : F × ℝ → TowerAmbient E m) (R' : SimplicialAnnulusData N J A ψ)
        (π : TowerAmbient E m → TowerAmbient E n),
        IsCombinatorialManifoldWithBoundary 3 N ∧ IsConnected N.space ∧ IsOrientable 3 N ∧
        DifferentialGeometry.Homology.bettiNumber (ZMod 2) (TopCat.of N.space) 1 ≤ 1 ∧
        IsPiecewiseAffineOn π N.space ∧ MapsTo π N.space K.space ∧
        MapsTo π (N.space \ (boundaryComplex 3 N).space)
          (K.space \ (boundaryComplex 3 K).space) ∧
        EqOn (π ∘ simplicialMap A ψ) (simplicialMap A φ) A.space ∧
        R'.cleanLevel = R.cleanLevel ∧ simplicialComplexity A ψ ≤ simplicialComplexity A φ ∧
        ActualTower J A ⟨n, K, φ, R⟩ ⟨m, N, ψ, R'⟩ π := by
  let goal := fun (c : ℕ) =>
    ∀ (n : ℕ) (K : Geometry.SimplicialComplex ℝ (TowerAmbient E n))
      [Finite K.faces] (hK : IsCombinatorialManifoldWithBoundary 3 K)
      (hor : IsOrientable 3 K) (φ : F × ℝ → TowerAmbient E n)
      (R : SimplicialAnnulusData K J A φ), simplicialComplexity A φ = c →
      ∃ (m : ℕ) (N : Geometry.SimplicialComplex ℝ (TowerAmbient E m))
        (hNfin : N.faces.Finite),
        letI : Finite N.faces := hNfin.to_subtype
        ∃ (ψ : F × ℝ → TowerAmbient E m) (R' : SimplicialAnnulusData N J A ψ)
          (π : TowerAmbient E m → TowerAmbient E n),
          IsCombinatorialManifoldWithBoundary 3 N ∧ IsConnected N.space ∧ IsOrientable 3 N ∧
          DifferentialGeometry.Homology.bettiNumber (ZMod 2) (TopCat.of N.space) 1 ≤ 1 ∧
          IsPiecewiseAffineOn π N.space ∧ MapsTo π N.space K.space ∧
          MapsTo π (N.space \ (boundaryComplex 3 N).space)
            (K.space \ (boundaryComplex 3 K).space) ∧
          EqOn (π ∘ simplicialMap A ψ) (simplicialMap A φ) A.space ∧
          R'.cleanLevel = R.cleanLevel ∧ simplicialComplexity A ψ ≤ simplicialComplexity A φ ∧
          ActualTower J A ⟨n, K, φ, R⟩ ⟨m, N, ψ, R'⟩ π
  have aux : ∀ c, goal c := by
    intro c
    induction c using Nat.strong_induction_on with
    | h c ih =>
      intro n K hKfin hK hor φ R hcomplex
      obtain ⟨B, C, T, hBfin, _, hBK, _, hfaces, himage, _,
          hT, hTconn, horT, hTK, R₀, _, hlevel₀⟩ :=
        AnnularNeighborhoodState.exists_relative_neighborhood K hK hor J A hAconn hQ φ R
      by_cases hhigh : 2 ≤ DifferentialGeometry.Homology.bettiNumber (ZMod 2)
          (TopCat.of T.complex.space) 1
      · obtain ⟨ε, hε, hLfin, hL, hLconn, hcover, _, ψ, R₁, hproj₁, hlevel₁, hstrict⟩ :=
          AnnularCoverStep.exists_strict_relative_cover_step K B hK hBK T J A hAconn φ
            R₀ hfaces himage hhigh
        let p := ε.toBoolCocycle.toFiberBundleCore.proj
        let L := coveringComplex T.complex p
        letI : Finite L.faces := hLfin.to_subtype
        have horL : IsOrientable 3 L :=
          IsOrientable.coveringComplex ε.isCoveringMap hT horT
        have hsmaller : simplicialComplexity A ψ < c := hstrict.trans_eq hcomplex
        obtain ⟨m, N, hNfin, θ, R₂, π, hN, hNconn, horN, hlow, hπ, hπmap, hπint,
            hproj₂, hlevel₂, hcomplex₂, htower₂⟩ :=
          ih (simplicialComplexity A ψ) hsmaller
            (Nat.card (coveringVertex T.complex p) + 1) L hL horL ψ R₁ rfl
        letI : Finite N.faces := hNfin.to_subtype
        have hdom : N.space ∩ π ⁻¹' L.space = N.space := inter_eq_left.mpr hπmap
        have hcomp : IsPiecewiseAffineOn (coveringBaseMap T.complex p ∘ π) N.space := by
          have hc := (isPiecewiseAffineOn_coveringBaseMap T.complex p).comp hπ
          rw [hdom] at hc
          exact hc
        have hmap : MapsTo (coveringBaseMap T.complex p ∘ π) N.space K.space := by
          intro x hx
          exact hTK (coveringBaseMap_mapsTo T.complex p (hπmap hx))
        have hcoverInt : MapsTo (coveringBaseMap T.complex p)
            (L.space \ (boundaryComplex 3 L).space)
            (T.complex.space \ (boundaryComplex 3 T.complex).space) := by
          rintro x ⟨hx, hxb⟩
          refine ⟨coveringBaseMap_mapsTo T.complex p hx, ?_⟩
          intro hb
          have hbd := (isPiecewiseAffineOn_coveringBaseMap T.complex p).mem_boundaryComplex_iff_of_isCoveringMap
            L T.complex hL hT (coveringBaseMap_mapsTo T.complex p) hcover hx
          exact hxb (hbd.mp hb)
        have hcompInt : MapsTo (coveringBaseMap T.complex p ∘ π)
            (N.space \ (boundaryComplex 3 N).space)
            (K.space \ (boundaryComplex 3 K).space) := by
          intro x hx
          exact AnnularNeighborhoodState.intrinsic_interior_mono K T.complex hK hT hTK
            (hcoverInt (hπint hx))
        have hproj : EqOn ((coveringBaseMap T.complex p ∘ π) ∘ simplicialMap A θ)
            (simplicialMap A φ) A.space := by
          intro x hx
          change coveringBaseMap T.complex p (π (simplicialMap A θ x)) = simplicialMap A φ x
          rw [show π (simplicialMap A θ x) = simplicialMap A ψ x from hproj₂ hx]
          exact hproj₁ hx
        have htower : ActualTower J A ⟨n, K, φ, R⟩ ⟨m, N, θ, R₂⟩
            (coveringBaseMap T.complex p ∘ π) :=
          ActualTower.neighborhood n K hK φ R B hBK T hfaces himage R₀ hlevel₀
            (ActualTower.covering n T.complex hT hTconn φ R₀ ε hε ψ R₁
              hproj₁ hlevel₁ hstrict htower₂)
        exact ⟨m, N, hNfin, θ, R₂, coveringBaseMap T.complex p ∘ π,
          hN, hNconn, horN, hlow, hcomp, hmap, hcompInt, hproj,
          hlevel₂.trans (hlevel₁.trans hlevel₀), hcomplex₂.trans hstrict.le, htower⟩
      · have hlow : DifferentialGeometry.Homology.bettiNumber (ZMod 2)
            (TopCat.of T.complex.space) 1 ≤ 1 := by omega
        exact ⟨n, T.complex, T.finite_faces, φ, R₀, id,
          hT, hTconn, horT, hlow,
          (isPolyhedron_space T.complex).isPLHomeomorphOn_id.isPiecewiseAffineOn,
          hTK, AnnularNeighborhoodState.intrinsic_interior_mono K T.complex hK hT hTK,
          fun _ _ => rfl, hlevel₀, le_rfl,
          ActualTower.neighborhood n K hK φ R B hBK T hfaces himage R₀ hlevel₀
            (ActualTower.refl ⟨n, T.complex, φ, R₀⟩)⟩
  exact aux (simplicialComplexity A φ) n K hK hor φ R rfl

end RauzyN4.AnnularTowerTermination

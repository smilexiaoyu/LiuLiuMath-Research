import DifferentialGeometry.Topology.FundamentalGroup.Retraction
import Mathlib.Topology.Homeomorph.Lemmas
import RauzyN4.FinitePresentationLift
import DifferentialGeometry.Topology.PiecewiseLinear.SeparatingSurface
import DifferentialGeometry.Topology.PiecewiseLinear.ConnectedNeighborhood

/-! Certified assembly of the accompanying proof units.
Each unit is enclosed in its own section to retain its local scope.
The component declarations are elaborated here from source. -/

section RelativeUnit1

/-! Actual inclusion maps and ambient homeomorphism transport.
The maps below are the literal Set.inclusion maps, not arbitrary group isomorphisms.
Only the already-present Retraction module and mathlib are imported. -/

noncomputable section
open Set Topology
open scoped ContinuousMap

namespace RauzyN4.Pi1InclusionHomeomorph

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Pull an actual inclusion's pi1 injectivity back through an ambient homeomorphism.
The commutative square is checked on representatives of the ORIGINAL based loops. -/
theorem inclusion_pi1_injective_of_image
    (e : X ≃ₜ Y) {S U : Set X} (hSU : S ⊆ U) (x : ↥S)
    (hi : Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion (Set.image_mono hSU), continuous_inclusion _⟩ :
        C(↥(e '' S), ↥(e '' U))) ((e.image S) x))) :
    Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion hSU, continuous_inclusion hSU⟩ : C(↥S, ↥U)) x) := by
  let f : C(↥S, ↥U) := ⟨Set.inclusion hSU, continuous_inclusion hSU⟩
  let f' : C(↥(e '' S), ↥(e '' U)) :=
    ⟨Set.inclusion (Set.image_mono hSU), continuous_inclusion _⟩
  let es : C(↥S, ↥(e '' S)) := ⟨e.image S, (e.image S).continuous⟩
  let eu : C(↥U, ↥(e '' U)) := ⟨e.image U, (e.image U).continuous⟩
  let rs : C(↥(e '' S), ↥S) :=
    ⟨(e.image S).symm, (e.image S).symm.continuous⟩
  have hs : Function.Injective (FundamentalGroup.map es x) :=
    DifferentialGeometry.Topology.injective_fundamentalGroup_map_of_leftInverse
      es rs (fun z => (e.image S).symm_apply_apply z) x
  have naturality (a : FundamentalGroup ↥S x) :
      FundamentalGroup.map f' (es x) (FundamentalGroup.map es x a) =
        FundamentalGroup.map eu (f x) (FundamentalGroup.map f x a) := by
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
    change Path.Homotopic.Quotient.mk ((p.map es.continuous).map f'.continuous) =
      Path.Homotopic.Quotient.mk ((p.map f.continuous).map eu.continuous)
    apply congrArg Path.Homotopic.Quotient.mk
    apply Path.ext
    rfl
  intro a b hab
  apply hs
  apply hi
  calc
    FundamentalGroup.map f' (es x) (FundamentalGroup.map es x a) =
        FundamentalGroup.map eu (f x) (FundamentalGroup.map f x a) := naturality a
    _ = FundamentalGroup.map eu (f x) (FundamentalGroup.map f x b) :=
      congrArg (FundamentalGroup.map eu (f x)) hab
    _ = FundamentalGroup.map f' (es x) (FundamentalGroup.map es x b) :=
      (naturality b).symm

/-- All-basepoint form, convenient when a minimal PL separator is proved injective
at every coordinate-space basepoint and must be returned to stablePlane. -/
theorem all_inclusion_pi1_injective_of_image
    (e : X ≃ₜ Y) {S U : Set X} (hSU : S ⊆ U)
    (hi : ∀ y : ↥(e '' S), Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion (Set.image_mono hSU), continuous_inclusion _⟩ :
        C(↥(e '' S), ↥(e '' U))) y)) :
    ∀ x : ↥S, Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion hSU, continuous_inclusion hSU⟩ : C(↥S, ↥U)) x) :=
  fun x => inclusion_pi1_injective_of_image e hSU x (hi ((e.image S) x))

/-- Injectivity into a fixed larger domain persists in EVERY intermediate
actual subspace containing the same source. -/
theorem inclusion_pi1_injective_of_larger
    {S W V : Set X} (hSW : S ⊆ W) (hWV : W ⊆ V) (x : ↥S)
    (hi : Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion (hSW.trans hWV), continuous_inclusion _⟩ : C(↥S, ↥V)) x)) :
    Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion hSW, continuous_inclusion _⟩ : C(↥S, ↥W)) x) := by
  let f : C(↥S, ↥W) := ⟨Set.inclusion hSW, continuous_inclusion _⟩
  let g : C(↥W, ↥V) := ⟨Set.inclusion hWV, continuous_inclusion _⟩
  let h : C(↥S, ↥V) := ⟨Set.inclusion (hSW.trans hWV), continuous_inclusion _⟩
  have hn (a : FundamentalGroup ↥S x) :
      FundamentalGroup.map h x a =
        FundamentalGroup.map g (f x) (FundamentalGroup.map f x a) := by
    obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
    change Path.Homotopic.Quotient.mk (p.map h.continuous) =
      Path.Homotopic.Quotient.mk ((p.map f.continuous).map g.continuous)
    apply congrArg Path.Homotopic.Quotient.mk
    apply Path.ext
    rfl
  intro a b hab
  apply hi
  exact (hn a).trans ((congrArg (FundamentalGroup.map g (f x)) hab).trans (hn b).symm)

/-- Full pi1 image from a smaller actual source persists in every larger
intermediate subspace. -/
theorem inclusion_pi1_surjective_of_smaller
    {S W V : Set X} (hSW : S ⊆ W) (hWV : W ⊆ V) (x : ↥S)
    (hi : Function.Surjective (FundamentalGroup.map
      (⟨Set.inclusion (hSW.trans hWV), continuous_inclusion _⟩ : C(↥S, ↥V)) x)) :
    Function.Surjective (FundamentalGroup.map
      (⟨Set.inclusion hWV, continuous_inclusion _⟩ : C(↥W, ↥V))
        (Set.inclusion hSW x)) := by
  let f : C(↥S, ↥W) := ⟨Set.inclusion hSW, continuous_inclusion _⟩
  let g : C(↥W, ↥V) := ⟨Set.inclusion hWV, continuous_inclusion _⟩
  let h : C(↥S, ↥V) := ⟨Set.inclusion (hSW.trans hWV), continuous_inclusion _⟩
  intro a
  obtain ⟨b,hb⟩ := hi a
  refine ⟨FundamentalGroup.map f x b,?_⟩
  have hn : FundamentalGroup.map g (f x) (FundamentalGroup.map f x b) =
      FundamentalGroup.map h x b := by
    obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective b
    change Path.Homotopic.Quotient.mk ((p.map f.continuous).map g.continuous) =
      Path.Homotopic.Quotient.mk (p.map h.continuous)
    apply congrArg Path.Homotopic.Quotient.mk
    apply Path.ext
    rfl
  exact hn.trans hb

end RauzyN4.Pi1InclusionHomeomorph

#print axioms RauzyN4.Pi1InclusionHomeomorph.all_inclusion_pi1_injective_of_image
#print axioms RauzyN4.Pi1InclusionHomeomorph.inclusion_pi1_injective_of_larger
#print axioms RauzyN4.Pi1InclusionHomeomorph.inclusion_pi1_surjective_of_smaller

end
end RelativeUnit1

section RelativeUnit2

noncomputable section
open Set Topology
open scoped Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RelativeSurfaceGeometry
open OrdinaryPLCore Pi1InclusionHomeomorph FiniteLoopCore
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

section CoordinateGeometry
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
/-- A connected ordinary PL neighborhood is produced from the actual compact
connected carrier; connectedness is not requested for a previously chosen shell. -/
theorem connected_compact_PL_neighborhood
    (hdim : Module.finrank ℝ E = 3) (H U : Set E)
    (hH : IsCompact H) (hHc : IsConnected H) (hU : IsOpen U) (hHU : H ⊆ U) :
    ∃ N : Geometry.SimplicialComplex ℝ E, N.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 3 N ∧ IsConnected N.space ∧
      H ⊆ interior N.space ∧ N.space ⊆ U := by
  obtain ⟨K,hKfin,hK,hHK,hKU⟩ :=
    exists_isCombinatorialManifoldWithBoundary_neighborhood hdim hH hU hHU
  letI : Finite K.faces := hKfin.to_subtype
  have hnear : U ∈ 𝓝ˢ[K.space] H :=
    mem_nhdsSetWithin.mpr ⟨U,hU,hHU,inter_subset_left⟩
  obtain ⟨N,hNfin,hN,hNc,_,hNU,hNH⟩ :=
    hK.exists_connected_neighborhood hH hHc (hHK.trans interior_subset) hnear
  refine ⟨N,hNfin,hN,hNc,?_,hNU⟩
  intro x hx
  apply mem_interior_iff_mem_nhds.mpr
  have h := hNH x hx
  rwa [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp (hHK hx))] at h


end CoordinateGeometry

theorem original_connected_PL_neighborhood (H U : Set stablePlane)
    (hH : IsCompact H) (hHc : IsConnected H) (hU : IsOpen U) (hHU : H ⊆ U) :
    ∃ N : Geometry.SimplicialComplex ℝ R3Coordinates, N.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 3 N ∧ IsCompact (plCarrier N) ∧
      IsConnected (plCarrier N) ∧ H ⊆ interior (plCarrier N) ∧ plCarrier N ⊆ U := by
  obtain ⟨N,hNfin,hN,hNc,hHN,hNU⟩ := connected_compact_PL_neighborhood
    (by simp [R3Coordinates]) (stableChart '' H) (stableChart '' U)
    (hH.image stableChart.continuous) (hHc.image _ stableChart.continuous.continuousOn)
    (stableChart.isOpenMap U hU) (Set.image_mono hHU)
  letI : Finite N.faces := hNfin.to_subtype
  refine ⟨N,hNfin,hN,(isPolyhedron_space N).isCompact.image stableChart.symm.continuous,
    hNc.image _ stableChart.symm.continuous.continuousOn,?_,?_⟩
  · intro x hx
    rw [plCarrier,← stableChart.symm.image_interior]
    exact ⟨stableChart x,hHN ⟨x,hx,rfl⟩,stableChart.symm_apply_apply x⟩
  · rintro x ⟨y,hy,rfl⟩
    obtain ⟨z,hz,he⟩ := hNU hy
    simpa only [← he,stableChart.symm_apply_apply] using hz

structure GeneratorCore (U : Set stablePlane) (b : ↥U) where
  complex : Geometry.SimplicialComplex ℝ R3Coordinates
  finite_faces : complex.faces.Finite
  manifold : IsCombinatorialManifoldWithBoundary 3 complex
  compact : IsCompact (plCarrier complex)
  connected : IsConnected (plCarrier complex)
  inside : plCarrier complex ⊆ U
  base_mem : b.val ∈ plCarrier complex
  generates : Function.Surjective (FundamentalGroup.map
    (⟨Set.inclusion inside, continuous_inclusion inside⟩ : C(↥(plCarrier complex), ↥U))
      ⟨b.val,base_mem⟩)

/-- One actual connected ordinary PL core carries the WHOLE original pi1.
This is surjectivity only: it is not a Scott core. -/
theorem exists_generator_core (U : Set stablePlane) (hU : IsOpen U) (b : ↥U)
    [Group.FG (FundamentalGroup ↥U b)] : Nonempty (GeneratorCore U b) := by
  obtain ⟨K,hK,hKc,hbK,hKV⟩ := exists_compact_generator_carrier b
  let H : Set stablePlane := Subtype.val '' K
  have hHU : H ⊆ U := by
    rintro x ⟨y,hy,rfl⟩
    exact y.property
  obtain ⟨N,hNfin,hN,hNc,hNconn,hHN,hNU⟩ := original_connected_PL_neighborhood H U
    (hK.image continuous_subtype_val) (hKc.image _ continuous_subtype_val.continuousOn) hU hHU
  have hbN : b.val ∈ plCarrier N := interior_subset (hHN ⟨b,hbK,rfl⟩)
  have hKpre : K ⊆ Subtype.val ⁻¹' plCarrier N := by
    intro x hx
    change x.val ∈ plCarrier N
    exact interior_subset (hHN ⟨x,hx,rfl⟩)
  have hs := hKV (Subtype.val ⁻¹' plCarrier N) hKpre hbN
  refine ⟨{
    complex := N
    finite_faces := hNfin
    manifold := hN
    compact := hNc
    connected := hNconn
    inside := hNU
    base_mem := hbN
    generates := ?_ }⟩
  intro g
  obtain ⟨z,hz⟩ := hs g
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective z
  let q : Path (⟨b.val,hbN⟩ : ↥(plCarrier N)) ⟨b.val,hbN⟩ := {
    toFun := fun t => ⟨(p t).val.val,(p t).property⟩
    continuous_toFun := (continuous_subtype_val.comp
      (continuous_subtype_val.comp p.continuous)).subtype_mk _
    source' := Subtype.ext (congrArg (fun w => w.val.val) p.source)
    target' := Subtype.ext (congrArg (fun w => w.val.val) p.target) }
  refine ⟨Path.Homotopic.Quotient.mk q,?_⟩
  rw [inclusionPi1,FundamentalGroup.mapOfEq_apply,
    Path.Homotopic.Quotient.cast_rfl_rfl,← Path.Homotopic.Quotient.mk_map] at hz
  have he : q.map (continuous_inclusion hNU) = p.map continuous_subtype_val := by
    apply Path.ext
    rfl
  change Path.Homotopic.Quotient.mk (q.map (continuous_inclusion hNU)) = g
  exact (congrArg Path.Homotopic.Quotient.mk he).trans hz


end RauzyN4.RelativeSurfaceGeometry

#print axioms RauzyN4.RelativeSurfaceGeometry.exists_generator_core

end
end RelativeUnit2

section RelativeUnit3

/-! Original-object consumers for the connected ordinary generator core.
The core carries the whole nonabelian fundamental group by the literal
inclusion map. No injectivity or Scott-core conclusion is asserted. -/

noncomputable section
open Set Topology
open scoped Classical
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.RelativeSurfaceGeometry

open OrdinaryPLCore GlobalPairEmbedding GlobalSafeRemainder GlobalLocalCapture

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- The empty ordinary polyhedron test gives finite generation at every
basepoint of the actual open component. -/
theorem actual_component_fg
    (q : ℕ) (A : Finset GCell) (hA : ∀ c ∈ A, GlobalStops q c)
    (a : stablePlane) :
    ∀ b : ↥(pathComponentIn (interior (carrier A)) a),
      Group.FG (FundamentalGroup ↥(pathComponentIn (interior (carrier A)) a) b) := by
  have hP : IsPolyhedron (stableChart '' (∅ : Set stablePlane)) := by
    simpa only [Set.image_empty] using
      (IsPolyhedron.empty : IsPolyhedron (∅ : Set R3Coordinates))
  have h := ActualPLCoreTransfer.actual_component_ordinary_polyhedron_complement_fg
    q A hA a ∅ hP (Set.empty_subset _)
  rw [Set.sdiff_empty] at h
  exact h

/-- Every original boundary point, either original side, and every requested
radius admit one captured open component and one connected finite PL core
carrying its entire fundamental group at the original captured anchor. -/
theorem original_both_sides_generator_core
    (central : Z4) (hc : IsA3 central) (inside : Bool)
    (p : stablePlane) (hp : p ∈ frontier (planeTranslate central))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (q : ℕ) (A : Finset GCell) (a : stablePlane) (δ : ℝ),
      0 < δ ∧ (∀ c ∈ A, GlobalStops q c) ∧
      ∃ ha : a ∈ interior (carrier A),
        side central inside ∩ Metric.ball p δ ⊆
          pathComponentIn (interior (carrier A)) a ∧
        pathComponentIn (interior (carrier A)) a ⊆
          side central inside ∩ Metric.ball p ε ∧
        Nonempty (GeneratorCore (pathComponentIn (interior (carrier A)) a)
          ⟨a, mem_pathComponentIn_self ha⟩) := by
  obtain ⟨q, A, a, δ, hδ, hA, ha, hcap, hsmall, _⟩ :=
    TerminalShellExhaustion.original_both_sides_shell_exhaustion
      central hc inside p hp ε hε
  let U : Set stablePlane := pathComponentIn (interior (carrier A)) a
  let b : ↥U := ⟨a, mem_pathComponentIn_self ha⟩
  letI : Group.FG (FundamentalGroup ↥U b) := actual_component_fg q A hA a b
  refine ⟨q, A, a, δ, hδ, hA, ha, hcap, hsmall, ?_⟩
  exact exists_generator_core U
    (GlobalFiniteComponents.global_open_component_isOpen A a) b

end RauzyN4.RelativeSurfaceGeometry

#print axioms RauzyN4.RelativeSurfaceGeometry.actual_component_fg
#print axioms RauzyN4.RelativeSurfaceGeometry.original_both_sides_generator_core

end
end RelativeUnit3

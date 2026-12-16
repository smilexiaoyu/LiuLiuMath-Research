import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.Finiteness
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic
import RauzyN4.CompletionRegluingCertified
import Mathlib.Topology.Compactness.SigmaCompact

section TerminalUnit0

/-! A genuine finite geometric carrier for ALL based pi1 classes. There is no
compactification, Scott-core, injectivity or terminal-completion assumption. -/
noncomputable section
open Set Topology
namespace RauzyN4.FiniteLoopCore
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

variable {X : Type*} [TopologicalSpace X]

def inclusionPi1 (S : Set X) (b : X) (hb : b ∈ S) :
    FundamentalGroup ↥S ⟨b,hb⟩ →* FundamentalGroup X b :=
  FundamentalGroup.mapOfEq (⟨Subtype.val,continuous_subtype_val⟩ : C(↥S,X)) rfl

/-- Every representative loop carried by S is literally in the image of the
inclusion homomorphism, with the original basepoint fixed. -/
theorem loop_mem_inclusion_range (S : Set X) (b : X) (hb : b ∈ S)
    (p : Path b b) (hp : Set.range p ⊆ S) :
    (Path.Homotopic.Quotient.mk p : FundamentalGroup X b) ∈ (inclusionPi1 S b hb).range := by
  let q : Path (⟨b,hb⟩ : ↥S) ⟨b,hb⟩ := {
    toFun := fun t => ⟨p t,hp ⟨t,rfl⟩⟩
    continuous_toFun := p.continuous.subtype_mk _
    source' := Subtype.ext p.source
    target' := Subtype.ext p.target }
  refine ⟨Path.Homotopic.Quotient.mk q,?_⟩
  rw [inclusionPi1,FundamentalGroup.mapOfEq_apply,
    Path.Homotopic.Quotient.cast_rfl_rfl,← Path.Homotopic.Quotient.mk_map]
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  rfl

/-- The core is chosen once BEFORE all neighborhoods and all loops. Every
larger subset induces a surjection of the actual nonabelian based pi1. -/
theorem exists_compact_generator_carrier (b : X) [Group.FG (FundamentalGroup X b)] :
    ∃ K : Set X, IsCompact K ∧ IsConnected K ∧ b ∈ K ∧
      ∀ (V : Set X), K ⊆ V → ∀ (hbV : b ∈ V),
        Function.Surjective (inclusionPi1 V b hbV) := by
  classical
  obtain ⟨S,hgen,hfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG (FundamentalGroup X b))
  letI : Finite ↥S := hfin.to_subtype
  have hrep (g : ↥S) : ∃ p : Path b b, Path.Homotopic.Quotient.mk p = g.val :=
    Path.Homotopic.Quotient.mk_surjective g.val
  choose loops hloops using hrep
  let part : Option ↥S → Set X := fun i => i.elim {b} (fun g => Set.range (loops g))
  let K : Set X := ⋃ i, part i
  have hbpart (i : Option ↥S) : b ∈ part i := by
    cases i with
    | none => exact Set.mem_singleton b
    | some g => exact ⟨0,(loops g).source⟩
  have hkc : IsCompact K := isCompact_iUnion (fun i => by
    cases i with
    | none => exact isCompact_singleton
    | some g => exact isCompact_range (loops g).continuous)
  have hkconn : IsConnected K := by
    refine ⟨⟨b,Set.mem_iUnion.mpr ⟨none,hbpart none⟩⟩,?_⟩
    apply isPreconnected_iUnion ⟨b,Set.mem_iInter.mpr hbpart⟩
    intro i
    cases i with
    | none => exact isPreconnected_singleton
    | some g => exact (isConnected_range (loops g).continuous).isPreconnected
  have hbK : b ∈ K := Set.mem_iUnion.mpr ⟨none,hbpart none⟩
  refine ⟨K,hkc,hkconn,hbK,?_⟩
  intro V hKV hbV
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [← hgen]
  apply (Subgroup.closure_le _).mpr
  intro g hg
  have he : (Path.Homotopic.Quotient.mk (loops ⟨g,hg⟩) : FundamentalGroup X b) = g := hloops ⟨g,hg⟩
  rw [← he]
  apply loop_mem_inclusion_range V b hbV (loops ⟨g,hg⟩)
  intro z hz
  exact hKV (Set.mem_iUnion.mpr ⟨some ⟨g,hg⟩,hz⟩)

/-- Finite component control yields ONE compact set for ALL components.
The anchors are chosen in the actual quotient classes, never proxy graph nodes. -/
theorem exists_simultaneous_compact_carrier
    [Finite (ZerothHomotopy X)] (hfg : ∀ b : X, Group.FG (FundamentalGroup X b)) :
    ∃ K : Set X, IsCompact K ∧
      ∀ b : X, ∃ a ∈ K, Joined b a ∧
        ∀ (V : Set X), K ⊆ V → ∀ (haV : a ∈ V),
          Function.Surjective (inclusionPi1 V a haV) := by
  classical
  have hrep (q : ZerothHomotopy X) : ∃ a : X, ZerothHomotopy.mk a = q :=
    ZerothHomotopy.mk_surjective q
  choose anchor hanchor using hrep
  have hc (q : ZerothHomotopy X) :=
    @exists_compact_generator_carrier X _ (anchor q) (hfg (anchor q))
  choose C hC hCc hCa hCV using hc
  let K := ⋃ q, C q
  refine ⟨K,isCompact_iUnion hC,?_⟩
  intro b
  let q := ZerothHomotopy.mk b
  have haK : anchor q ∈ K := Set.mem_iUnion.mpr ⟨q,hCa q⟩
  refine ⟨anchor q,haK,?_,?_⟩
  · exact Quotient.exact (hanchor q).symm
  · intro V hKV haV
    exact hCV q V ((Set.subset_iUnion C q).trans hKV) haV

/-- Exact based homotopy conclusion, not merely equality of abelianizations. -/
theorem representative_in_core_of_surjective (S : Set X) (b : X) (hb : b ∈ S)
    (hs : Function.Surjective (inclusionPi1 S b hb)) (p : Path b b) :
    ∃ q : Path (⟨b,hb⟩ : ↥S) ⟨b,hb⟩,
      (q.map continuous_subtype_val).Homotopic p := by
  obtain ⟨g,hg⟩ := hs (Path.Homotopic.Quotient.mk p)
  obtain ⟨q,rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  refine ⟨q,Path.Homotopic.Quotient.eq.mp ?_⟩
  simpa only [inclusionPi1,FundamentalGroup.mapOfEq_apply,
    Path.Homotopic.Quotient.cast_rfl_rfl,← Path.Homotopic.Quotient.mk_map] using hg

end RauzyN4.FiniteLoopCore
end
end TerminalUnit0

section TerminalUnit1

/-! Genuine ordinary PL shells carrying all fundamental-group generators in
every actual complementary component. The outer shell is selected BEFORE
all components/loops. No completion, collar, injectivity or finite-presentation
hypothesis is used. -/
noncomputable section
open Set Topology
open scoped Classical
namespace RauzyN4.TerminalGeneratorShell
open OrdinaryPLCore ActualPLCoreTransfer ExteriorCapping TuckerCompactSurgery
open FiniteLoopCore
open DifferentialGeometry.Topology.PiecewiseLinear
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- A literal subspace of the original tail, not a replacement finite model. -/
def window (U K L : Set stablePlane) : Set ↥(U \ K) :=
  Subtype.val ⁻¹' interior L

/-- Actual paths and the nonabelian inclusion homomorphism. The chosen
anchor lies in the same actual tail component as the input point. -/
def Captures (U K L : Set stablePlane) : Prop :=
  ∀ b : ↥(U \ K), ∃ a : ↥(U \ K),
    a ∈ window U K L ∧ Joined b a ∧
      ∀ ha : a ∈ window U K L,
        Function.Surjective (inclusionPi1 (window U K L) a ha)

/-- An arbitrary prescribed compact D may be retained simultaneously. -/
theorem exists_ordinary_generator_shell (U K D : Set stablePlane)
    (hU : IsOpen U) (hConn : IsPathConnected U) (hT : PolyhedralTucker U)
    (hK : IsPolyhedron (stableChart '' K)) (hKU : K ⊆ U)
    (hD : IsCompact D) (hDU : D ⊆ U) :
    ∃ N : Geometry.SimplicialComplex ℝ R3Coordinates,
      N.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 N ∧
      IsCompact (plCarrier N) ∧ K ∪ D ⊆ interior (plCarrier N) ∧
      plCarrier N ⊆ U ∧ Captures U K (plCarrier N) := by
  let M := ↥(U \ K)
  letI : Finite (ZerothHomotopy M) := ordinary_test_components_finite U K hU hConn hK hKU
  obtain ⟨C,hC,hgen⟩ := exists_simultaneous_compact_carrier
    (X := M) (hT K hK hKU)
  let G : Set stablePlane := Subtype.val '' C
  have hGc : IsCompact G := hC.image continuous_subtype_val
  have hGU : G ⊆ U := by
    rintro x ⟨z,hz,rfl⟩
    exact z.property.1
  obtain ⟨N,hNfin,hN,hNc,hWN,hNU⟩ := actual_compact_PL_neighborhood
    (K ∪ D ∪ G) U (((polyhedral_compact K hK).union hD).union hGc) hU
    (Set.union_subset (Set.union_subset hKU hDU) hGU)
  have hGW : C ⊆ window U K (plCarrier N) := by
    intro z hz
    exact hWN (Or.inr ⟨z,hz,rfl⟩)
  refine ⟨N,hNfin,hN,hNc,Set.subset_union_left.trans hWN,hNU,?_⟩
  intro b
  obtain ⟨a,ha,hba,hall⟩ := hgen b
  exact ⟨a,hGW ha,hba,fun h => hall (window U K (plCarrier N)) hGW h⟩

/-- Every loop, not just the selected finite generators, is based-homotopic
inside the ORIGINAL tail to a loop inside the ordinary bounded shell. -/
theorem captures_based_loops (U K L : Set stablePlane) (h : Captures U K L)
    (b : ↥(U \ K)) :
    ∃ a : ↥(U \ K), ∃ ha : a ∈ window U K L, Joined b a ∧
      ∀ p : Path a a, ∃ q : Path (⟨a,ha⟩ : ↥(window U K L)) ⟨a,ha⟩,
        (q.map continuous_subtype_val).Homotopic p := by
  obtain ⟨a,ha,hba,hs⟩ := h b
  exact ⟨a,ha,hba,fun p => representative_in_core_of_surjective _ a ha (hs ha) p⟩

/-- Larger windows keep the exact same surjectivity property. No claim about
the kernel of the smaller inclusion is made. -/
theorem captures_mono (U K L Q : Set stablePlane) (hLQ : L ⊆ Q)
    (h : Captures U K L) : Captures U K Q := by
  intro b
  obtain ⟨a,ha,hba,hs⟩ := h b
  have haw : a ∈ window U K Q := interior_mono hLQ ha
  refine ⟨a,haw,hba,?_⟩
  intro haQ g
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  obtain ⟨q,hq⟩ := representative_in_core_of_surjective _ a ha (hs ha) p
  have hm : Set.range (q.map continuous_subtype_val) ⊆ window U K Q := by
    rintro z ⟨t,rfl⟩
    exact interior_mono hLQ (q t).property
  have hh := loop_mem_inclusion_range (window U K Q) a haQ (q.map continuous_subtype_val) hm
  rw [Path.Homotopic.Quotient.eq.mpr hq] at hh
  exact hh

open GlobalPairEmbedding GlobalSafeRemainder

/-- Fully discharged original-object instance. No hTerminal argument. -/
theorem actual_component_generator_shell
    (q : ℕ) (A : Finset GCell) (hA : ∀ c ∈ A, GlobalStops q c)
    (x : stablePlane) (hx : x ∈ interior (carrier A))
    (K D : Set stablePlane) (hK : IsPolyhedron (stableChart '' K))
    (hKU : K ⊆ pathComponentIn (interior (carrier A)) x)
    (hD : IsCompact D) (hDU : D ⊆ pathComponentIn (interior (carrier A)) x) :
    ∃ N : Geometry.SimplicialComplex ℝ R3Coordinates,
      N.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 N ∧
      IsCompact (plCarrier N) ∧ K ∪ D ⊆ interior (plCarrier N) ∧
      plCarrier N ⊆ pathComponentIn (interior (carrier A)) x ∧
      Captures (pathComponentIn (interior (carrier A)) x) K (plCarrier N) :=
  exists_ordinary_generator_shell _ K D
    (GlobalFiniteComponents.global_open_component_isOpen A x)
    (isPathConnected_pathComponentIn hx)
    (actual_component_ordinary_polyhedron_complement_fg q A hA x) hK hKU hD hDU

end RauzyN4.TerminalGeneratorShell
end
end TerminalUnit1

section TerminalUnit2

/-! One actual ordinary exhaustion with generator capture at EVERY stage.
All data are constructed from the already verified ordinary tests. This is
an unconditional geometric step toward Tucker, NOT an end collar or Scott core. -/
noncomputable section
open Set Topology
open scoped Classical
namespace RauzyN4.TerminalShellExhaustion
open OrdinaryPLCore ActualPLCoreTransfer TuckerCompactSurgery
open TerminalGeneratorShell FiniteLoopCore
open DifferentialGeometry.Topology.PiecewiseLinear
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

structure Exhaustion (U : Set stablePlane) where
  complex : ℕ → Geometry.SimplicialComplex ℝ R3Coordinates
  finite_faces : ∀ i, (complex i).faces.Finite
  manifold : ∀ i, IsCombinatorialManifoldWithBoundary 3 (complex i)
  compact : ∀ i, IsCompact (plCarrier (complex i))
  inside : ∀ i, plCarrier (complex i) ⊆ U
  nested : ∀ i, plCarrier (complex i) ⊆ interior (plCarrier (complex (i+1)))
  covers : (⋃ i, plCarrier (complex i)) = U
  captures : ∀ i, Captures U (plCarrier (complex i)) (plCarrier (complex (i+1)))

/-- A single infinite sequence of finite PL stages; no assumed collars,
no assumed π1-injectivity, and no unproved compactification predicate. -/
theorem exists_exhaustion (U : Set stablePlane) (hU : IsOpen U)
    (hConn : IsPathConnected U) (hT : PolyhedralTucker U) : Nonempty (Exhaustion U) := by
  classical
  letI : LocallyCompactSpace stablePlane := stableChart.isOpenEmbedding.locallyCompactSpace
  letI : LocallyCompactSpace ↥U := hU.locallyCompactSpace
  letI : SecondCountableTopology stablePlane := stableChart.isEmbedding.secondCountableTopology
  let D : ℕ → Set stablePlane := fun i => Subtype.val '' compactCovering ↥U i
  have hD (i : ℕ) : IsCompact (D i) :=
    (isCompact_compactCovering ↥U i).image continuous_subtype_val
  have hDU (i : ℕ) : D i ⊆ U := by
    rintro x ⟨z,hz,rfl⟩
    exact z.property
  let Stage := {N : Geometry.SimplicialComplex ℝ R3Coordinates //
    N.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 N ∧
    IsCompact (plCarrier N) ∧ plCarrier N ⊆ U}
  obtain ⟨N0,hN0fin,hN0,hN0c,_,hN0U⟩ := actual_compact_PL_neighborhood ∅ U
    isCompact_empty hU (Set.empty_subset U)
  let start : Stage := ⟨N0,hN0fin,hN0,hN0c,hN0U⟩
  have hstep (i : ℕ) (S : Stage) : ∃ T : Stage,
      plCarrier S.val ∪ D i ⊆ interior (plCarrier T.val) ∧
        Captures U (plCarrier S.val) (plCarrier T.val) := by
    letI : Finite S.val.faces := S.property.1.to_subtype
    obtain ⟨N,hNfin,hN,hNc,hlarge,hNU,hcap⟩ := exists_ordinary_generator_shell
      U (plCarrier S.val) (D i) hU hConn hT (plCarrier_polyhedral S.val)
      S.property.2.2.2 (hD i) (hDU i)
    exact ⟨⟨N,hNfin,hN,hNc,hNU⟩,hlarge,hcap⟩
  choose next hnext using hstep
  let seq : ℕ → Stage := Nat.rec start (fun i S => next i S)
  have hn (i : ℕ) : plCarrier (seq i).val ⊆ interior (plCarrier (seq (i+1)).val) :=
    Set.subset_union_left.trans (hnext i (seq i)).1
  have hcover : (⋃ i, plCarrier (seq i).val) = U := by
    apply Set.Subset.antisymm (Set.iUnion_subset fun i => (seq i).property.2.2.2)
    intro x hx
    obtain ⟨i,hi⟩ := exists_mem_compactCovering (⟨x,hx⟩ : ↥U)
    exact Set.mem_iUnion.mpr ⟨i+1,interior_subset ((hnext i (seq i)).1 (Or.inr ⟨⟨x,hx⟩,hi,rfl⟩))⟩
  exact ⟨{ complex := fun i => (seq i).val
           finite_faces := fun i => (seq i).property.1
           manifold := fun i => (seq i).property.2.1
           compact := fun i => (seq i).property.2.2.1
           inside := fun i => (seq i).property.2.2.2
           nested := hn
           covers := hcover
           captures := fun i => (hnext i (seq i)).2 }⟩

namespace Exhaustion
variable {U : Set stablePlane} (E : Exhaustion U)

def carrier (i : ℕ) : Set stablePlane := plCarrier (E.complex i)

theorem monotone_carrier : Monotone E.carrier :=
  monotone_nat_of_le_succ (fun i => (E.nested i).trans interior_subset)

theorem interior_covers : (⋃ i, interior (E.carrier i)) = U := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun i => interior_subset.trans (E.inside i)
  · intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (E.covers.symm.subset hx)
    exact Set.mem_iUnion.mpr ⟨i+1,E.nested i hi⟩

/-- Cofinality for EVERY compact set, not just the chosen countable cover. -/
theorem compact_cofinal (D : Set stablePlane) (hD : IsCompact D) (hDU : D ⊆ U) :
    ∃ i : ℕ, D ⊆ interior (E.carrier i) := by
  have hcover : D ⊆ ⋃ i, interior (E.carrier i) := hDU.trans E.interior_covers.symm.subset
  obtain ⟨s,hs⟩ := hD.elim_finite_subcover (fun i => interior (E.carrier i))
    (fun _ => isOpen_interior) hcover
  refine ⟨s.sup id,?_⟩
  intro x hx
  obtain ⟨i,hi,hxi⟩ := Set.mem_iUnion₂.mp (hs hx)
  exact interior_mono (E.monotone_carrier (Finset.le_sup (f := id) hi)) hxi

/-- At every fixed tail, all later windows retain full image. This is NOT
stabilization or injectivity of the inverse-system bonding maps. -/
theorem all_later_capture (i j : ℕ) (hij : i+1 ≤ j) :
    Captures U (E.carrier i) (E.carrier j) :=
  captures_mono U (E.carrier i) (E.carrier (i+1)) (E.carrier j)
    (E.monotone_carrier hij) (E.captures i)

theorem all_based_loops (i : ℕ) (b : ↥(U \ E.carrier i)) :
    ∃ a : ↥(U \ E.carrier i), ∃ ha : a ∈ window U (E.carrier i) (E.carrier (i+1)),
      Joined b a ∧ ∀ p : Path a a,
        ∃ q : Path (⟨a,ha⟩ : ↥(window U (E.carrier i) (E.carrier (i+1)))) ⟨a,ha⟩,
          (q.map continuous_subtype_val).Homotopic p :=
  captures_based_loops U (E.carrier i) (E.carrier (i+1)) (E.captures i) b

end Exhaustion

open GlobalPairEmbedding GlobalSafeRemainder

/-- Original n4 output; all mathematical input hypotheses already paid. -/
theorem actual_component_exhaustion (q : ℕ) (A : Finset GCell)
    (hA : ∀ c ∈ A, GlobalStops q c) (x : stablePlane) (hx : x ∈ interior (carrier A)) :
    Nonempty (Exhaustion (pathComponentIn (interior (carrier A)) x)) :=
  exists_exhaustion _ (GlobalFiniteComponents.global_open_component_isOpen A x)
    (isPathConnected_pathComponentIn hx)
    (actual_component_ordinary_polyhedron_complement_fg q A hA x)

open SphericalCoreDomains FiniteCapDecomposition
open DifferentialGeometry.Topology

/-- Applies at every actual terminal leaf in every new omitted-point chart.
Still NO terminal completion is assumed or concluded. -/
theorem controlled_chart_exhaustion (O : Set SphereThree) (hO : ControlledDomain O)
    (p : SphereThree) (hp : p ∉ O) : Nonempty (Exhaustion (chartDomain O p)) :=
  exists_exhaustion _ (hO.open_domain.preimage (chartMap p).continuous)
    (chartDomain_pathConnected O p hp hO.path_connected) (controlled_all_charts O hO p hp)

theorem every_leaf_chart_exhaustion {O : Set SphereThree} (t : CapTree O)
    (U : Set SphereThree) (hU : U ∈ t.leaves) (p : SphereThree) (hp : p ∉ U) :
    Nonempty (Exhaustion (chartDomain U p)) :=
  controlled_chart_exhaustion U (t.leaf_domains U hU).1 p hp

open GlobalLocalCapture ActualConnectedCapture

/-- Every boundary point, either original side, every target scale: one
uniform root capture AND its ordinary generator-shell exhaustion. -/
theorem original_both_sides_shell_exhaustion
    (central : Z4) (hc : IsA3 central) (inside : Bool)
    (p : stablePlane) (hp : p ∈ frontier (planeTranslate central))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (q : ℕ) (A : Finset GCell) (a : stablePlane) (δ : ℝ),
      0 < δ ∧ (∀ c ∈ A, GlobalStops q c) ∧ a ∈ interior (carrier A) ∧
      side central inside ∩ Metric.ball p δ ⊆ pathComponentIn (interior (carrier A)) a ∧
      pathComponentIn (interior (carrier A)) a ⊆ side central inside ∩ Metric.ball p ε ∧
      Nonempty (Exhaustion (pathComponentIn (interior (carrier A)) a)) := by
  obtain ⟨q,A,a,δ,hδ,hA,ha,_,_,hcap,hsmall,_,_⟩ :=
    both_sides_connected_polyhedral_test_domains central hc inside p hp ε hε
  exact ⟨q,A,a,δ,hδ,hA,ha,hcap,hsmall,actual_component_exhaustion q A hA a ha⟩

end RauzyN4.TerminalShellExhaustion
end
end TerminalUnit2

section TerminalUnit3

/-! Every FINITE family of actual based relations is witnessed in ONE later
ordinary shell. This keeps ∀finite-data ∃stage separate from ∃stage ∀relations;
no kernel stabilization or compactification is silently asserted. -/
noncomputable section
open Set Topology
open scoped Classical unitInterval
namespace RauzyN4.TerminalFiniteRelations
open TerminalShellExhaustion TerminalGeneratorShell
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

variable {U : Set stablePlane} (E : Exhaustion U)

def windowMap (i k j : ℕ) (hkj : k ≤ j) :
    C(↥(window U (E.carrier i) (E.carrier k)),↥(window U (E.carrier i) (E.carrier j))) :=
  ⟨Set.inclusion (fun _ hz => interior_mono (E.monotone_carrier hkj) hz),
    continuous_inclusion _⟩

/-- The original based homotopies are restricted pointwise; no PL
approximation, replacement filling, or new kernel assumption is introduced. -/
theorem finite_relations_in_one_later_shell
    (i k : ℕ) {ι : Type*} [Finite ι]
    (b : ↥(window U (E.carrier i) (E.carrier k)))
    (p q : ι → Path b b)
    (h : ∀ r, ((p r).map continuous_subtype_val).Homotopic
      ((q r).map continuous_subtype_val)) :
    ∃ j : ℕ, ∃ hkj : k ≤ j, ∀ r,
      ((p r).map (windowMap E i k j hkj).continuous).Homotopic
        ((q r).map (windowMap E i k j hkj).continuous) := by
  classical
  let F (r : ι) := Classical.choice (h r)
  let S : ι → Set stablePlane := fun r => Set.range (fun z : I × I => (F r z).val)
  have hc (r : ι) : IsCompact (S r) :=
    isCompact_range (continuous_subtype_val.comp (F r).continuous)
  have hSU : (⋃ r, S r) ⊆ U := by
    intro x hx
    obtain ⟨r,z,rfl⟩ := Set.mem_iUnion.mp hx
    exact (F r z).property.1
  obtain ⟨m,hm⟩ := E.compact_cofinal (⋃ r, S r) (isCompact_iUnion hc) hSU
  let j := max k m
  have hkj : k ≤ j := le_max_left _ _
  have hf (r : ι) (z : I × I) : F r z ∈ window U (E.carrier i) (E.carrier j) := by
    apply interior_mono (E.monotone_carrier (le_max_right k m))
    exact hm (Set.mem_iUnion.mpr ⟨r,⟨z,rfl⟩⟩)
  refine ⟨j,hkj,?_⟩
  intro r
  exact ⟨{
    toFun := fun z => ⟨F r z,hf r z⟩
    continuous_toFun := (F r).continuous.subtype_mk _
    map_zero_left := fun t => Subtype.ext ((F r).map_zero_left t)
    map_one_left := fun t => Subtype.ext ((F r).map_one_left t)
    prop' := fun t s hs => Subtype.ext ((F r).eq_fst t hs) }⟩

/-- A single relation holds in the tail IFF it holds at a later finite stage.
This is the exact relational direct-limit assertion, not group injectivity. -/
theorem relation_iff_eventually (i k : ℕ)
    (b : ↥(window U (E.carrier i) (E.carrier k))) (p q : Path b b) :
    (p.map continuous_subtype_val).Homotopic (q.map continuous_subtype_val) ↔
      ∃ j : ℕ, ∃ hkj : k ≤ j,
        (p.map (windowMap E i k j hkj).continuous).Homotopic
          (q.map (windowMap E i k j hkj).continuous) := by
  constructor
  · intro h
    obtain ⟨j,hkj,hh⟩ := finite_relations_in_one_later_shell E i k b
      (fun _ : Unit => p) (fun _ : Unit => q) (fun _ => h)
    exact ⟨j,hkj,hh ()⟩
  · rintro ⟨j,hkj,h⟩
    have h' := h.map (⟨Subtype.val,continuous_subtype_val⟩ :
      C(↥(window U (E.carrier i) (E.carrier j)),↥(U \ E.carrier i)))
    exact h'

end RauzyN4.TerminalFiniteRelations
end
end TerminalUnit3

section TerminalUnit4

/-! Reverse implication: the constructed shell normal form is EQUIVALENT to
all ordinary Tucker tests. The finite tail component count and pi1 FG are
recovered from actual finite shells and actual quotient maps. -/
noncomputable section
open Set Topology
open scoped Classical
namespace RauzyN4.TerminalShellCriterion
open FiniteLoopCore TerminalGeneratorShell TerminalShellExhaustion
open IntrinsicCoreControl OrdinaryPLCore ActualPLCoreTransfer TuckerCompactSurgery PolyhedralDomains
open DifferentialGeometry.Topology.PiecewiseLinear
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- Control of a finite carrier implies control of the WHOLE space provided
every actual component has a carried anchor and an actual pi1 epimorphism. -/
theorem control_of_carried_anchors {X : Type*} [TopologicalSpace X]
    (S : Set X) (hS : ComplementControl ↥S)
    (h : ∀ b : X, ∃ a ∈ S, Joined b a ∧
      ∀ ha : a ∈ S, Function.Surjective (inclusionPi1 S a ha)) :
    ComplementControl X := by
  letI := hS.1
  let f : ZerothHomotopy ↥S → ZerothHomotopy X :=
    ZerothHomotopy.lift (fun x => ZerothHomotopy.mk x.val)
      (fun {x y} p => Quotient.sound ⟨p.map continuous_subtype_val⟩)
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨b,rfl⟩ := ZerothHomotopy.mk_surjective z
    obtain ⟨a,ha,hba,_⟩ := h b
    exact ⟨ZerothHomotopy.mk (⟨a,ha⟩ : ↥S),Quotient.sound hba.symm⟩
  refine ⟨Finite.of_surjective f hsurj,?_⟩
  intro b
  obtain ⟨a,ha,⟨p⟩,hs⟩ := h b
  letI := hS.2 ⟨a,ha⟩
  letI : Group.FG (FundamentalGroup X a) :=
    Group.fg_of_surjective (f := inclusionPi1 S a ha) (hs ha)
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath p
  exact Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective

private def shellWindow (U K L : Set stablePlane) (hLU : L ⊆ U) :
    ↥(interior L \ K) ≃ₜ ↥(window U K L) where
  toFun x := ⟨⟨x.val,hLU (interior_subset x.property.1),x.property.2⟩,x.property.1⟩
  invFun x := ⟨x.val.val,x.property,x.val.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by continuity
  continuous_invFun := by continuity

theorem exhaustion_tail_control {U : Set stablePlane} (E : Exhaustion U) (i : ℕ) :
    ComplementControl ↥(U \ E.carrier i) := by
  letI : Finite (E.complex i).faces := (E.finite_faces i).to_subtype
  letI : Finite (E.complex (i+1)).faces := (E.finite_faces (i+1)).to_subtype
  obtain ⟨hf,hg⟩ := actual_PL_open_shell_finite (E.complex (i+1)) (E.manifold (i+1))
    (E.carrier i) (plCarrier_polyhedral (E.complex i)) ((E.nested i).trans interior_subset)
  have hc : ComplementControl ↥(interior (E.carrier (i+1)) \ E.carrier i) := ⟨hf,hg⟩
  have hW := complementControl_homeomorph
    (shellWindow U (E.carrier i) (E.carrier (i+1)) (E.inside (i+1))) hc
  exact control_of_carried_anchors (window U (E.carrier i) (E.carrier (i+1))) hW (E.captures i)

theorem exhaustion_ambient_core {U : Set stablePlane} (E : Exhaustion U) :
    AmbientCoreControl U := by
  intro K hK hKU
  obtain ⟨i,hi⟩ := E.compact_cofinal K hK hKU
  exact ⟨E.carrier i,E.compact i,hi.trans interior_subset,E.inside i,exhaustion_tail_control E i⟩

/-- An exact geometric normal form of the full ordinary compact-polyhedron
test. Neither side is a compactification conclusion. -/
theorem ordinary_tests_iff_generator_shell_exhaustion
    (U : Set stablePlane) (hU : IsOpen U) (hConn : IsPathConnected U) :
    PolyhedralTucker U ↔ Nonempty (Exhaustion U) := by
  constructor
  · exact exists_exhaustion U hU hConn
  · rintro ⟨E⟩
    exact core_to_polyhedralTucker U hU (exhaustion_ambient_core E)

theorem intrinsic_core_iff_generator_shell_exhaustion
    (U : Set stablePlane) (hU : IsOpen U) (hConn : IsPathConnected U) :
    CoreControl ↥U ↔ Nonempty (Exhaustion U) := by
  rw [← polyhedralTucker_iff_coreControl U hU hConn]
  exact ordinary_tests_iff_generator_shell_exhaustion U hU hConn

end RauzyN4.TerminalShellCriterion
end
end TerminalUnit4

section ActualUnconditionalConsumers
open Set Topology
open RauzyN4 TerminalShellExhaustion TerminalShellCriterion TerminalFiniteRelations
open GlobalPairEmbedding GlobalSafeRemainder TuckerCompactSurgery
open DifferentialGeometry.Topology
set_option autoImplicit false
example (q : ℕ) (A : Finset GCell) (hA : ∀ c ∈ A, GlobalStops q c)
    (x : stablePlane) (hx : x ∈ interior (carrier A)) :
    Nonempty (Exhaustion (pathComponentIn (interior (carrier A)) x)) :=
  actual_component_exhaustion q A hA x hx

example (U : Set stablePlane) (hU : IsOpen U) (hConn : IsPathConnected U) :
    PolyhedralTucker U ↔ Nonempty (Exhaustion U) :=
  ordinary_tests_iff_generator_shell_exhaustion U hU hConn

example {U : Set stablePlane} (E : Exhaustion U) (i k : ℕ)
    (b : ↥(TerminalGeneratorShell.window U (E.carrier i) (E.carrier k))) (p q : Path b b) :
    (p.map continuous_subtype_val).Homotopic (q.map continuous_subtype_val) ↔
      ∃ j : ℕ, ∃ hkj : k ≤ j,
        (p.map (windowMap E i k j hkj).continuous).Homotopic
          (q.map (windowMap E i k j hkj).continuous) :=
  relation_iff_eventually E i k b p q
end ActualUnconditionalConsumers

set_option maxHeartbeats 0
open Lean Elab Command in
run_cmd do
  let targets : List Name := [`RauzyN4.TerminalShellExhaustion.original_both_sides_shell_exhaustion,
    `RauzyN4.FiniteLoopCore.loop_mem_inclusion_range,
    `RauzyN4.FiniteLoopCore.exists_compact_generator_carrier,
    `RauzyN4.FiniteLoopCore.exists_simultaneous_compact_carrier,
    `RauzyN4.FiniteLoopCore.representative_in_core_of_surjective,
    `RauzyN4.TerminalGeneratorShell.exists_ordinary_generator_shell,
    `RauzyN4.TerminalGeneratorShell.captures_based_loops,
    `RauzyN4.TerminalGeneratorShell.captures_mono,
    `RauzyN4.TerminalGeneratorShell.actual_component_generator_shell,
    `RauzyN4.TerminalShellExhaustion.exists_exhaustion,
    `RauzyN4.TerminalShellExhaustion.Exhaustion.monotone_carrier,
    `RauzyN4.TerminalShellExhaustion.Exhaustion.interior_covers,
    `RauzyN4.TerminalShellExhaustion.Exhaustion.compact_cofinal,
    `RauzyN4.TerminalShellExhaustion.Exhaustion.all_later_capture,
    `RauzyN4.TerminalShellExhaustion.Exhaustion.all_based_loops,
    `RauzyN4.TerminalShellExhaustion.actual_component_exhaustion,
    `RauzyN4.TerminalShellExhaustion.controlled_chart_exhaustion,
    `RauzyN4.TerminalShellExhaustion.every_leaf_chart_exhaustion,
    `RauzyN4.TerminalFiniteRelations.finite_relations_in_one_later_shell,
    `RauzyN4.TerminalFiniteRelations.relation_iff_eventually,
    `RauzyN4.TerminalShellCriterion.control_of_carried_anchors,
    `RauzyN4.TerminalShellCriterion.exhaustion_tail_control,
    `RauzyN4.TerminalShellCriterion.exhaustion_ambient_core,
    `RauzyN4.TerminalShellCriterion.ordinary_tests_iff_generator_shell_exhaustion,
    `RauzyN4.TerminalShellCriterion.intrinsic_core_iff_generator_shell_exhaustion]
  let env ← getEnv
  for target in targets do
    let some ci := env.find? target | throwError "MISSING_SHELL_TARGET {target}"
    unless ci.isTheorem do throwError "SHELL_TARGET_NOT_THEOREM {target}"
    if ci.isUnsafe || ci.isPartial then throwError "UNSAFE_SHELL_TARGET {target}"
    let axs ← Lean.collectAxioms target
    for ax in axs do
      unless ax == `propext || ax == `Classical.choice || ax == `Quot.sound do
        throwError "UNPAID_SHELL_AXIOM {target}: {ax}"
    logInfo m!"SHELL_TARGET_ACCEPTED {target} :: {axs.toList}"
  logInfo m!"SHELL_TARGET_TOTAL {targets.length}"

open Lean Elab Command in
run_cmd do
  let prefixes : List String := ["RauzyN4.FiniteLoopCore.","RauzyN4.TerminalGeneratorShell.",
    "RauzyN4.TerminalShellExhaustion.","RauzyN4.TerminalFiniteRelations.","RauzyN4.TerminalShellCriterion."]
  let env ← getEnv
  let mut count : Nat := 0
  for (name,info) in Lean.SMap.foldStage2 (fun acc n i => (n,i)::acc)
      ([] : List (Name × ConstantInfo)) env.constants do
    if prefixes.any (fun p => p.isPrefixOf name.toString) then
      if info.isUnsafe || info.isPartial then throwError "UNSAFE_PARTIAL_SHELL_MATH {name}"
      count := count + 1
  logInfo m!"SHELL_CURRENT_DECLARATIONS {count}"
  logInfo "SHELL_UNSAFE_PARTIAL_MATH 0"

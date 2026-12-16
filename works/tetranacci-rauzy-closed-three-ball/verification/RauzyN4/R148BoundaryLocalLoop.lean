import RauzyN4.R148RelativeLoopSurgery
import RauzyN4.R148BoundaryFiniteCycleSupport
import RauzyN4.R148BoundaryOpenPunctureH0
import RauzyN4.OriginalRootPunctureHitSingularChains

/-! A single actual closed path as boundary of the specified local orientation
class. The two-chain surgery is entirely inside the deleted open domain.
No simple-curve, chart, or unknown filling assumption is introduced. -/
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.R148BoundaryLocalLoop
open R148RelativeTwoChainCarriers R148RelativeLoopSurgery
open R148BoundaryFiniteCycleSupport R148BoundaryOpenPunctureH0
open R148ActualOpenLocalHomology R148ActualBoundaryLocalH2
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
set_option maxHeartbeats 2000000

/-- A path chain is carried by its actual image, without a simplex-coordinate shortcut. -/
theorem pathChain_in_range {X : Type} [TopologicalSpace X]
    {a b : X} (γ : Path a b) :
    integralPathChain γ ∈ integralSingularChainsIn 1 (range γ) := by
  let q : Path (⟨a,⟨0,γ.source⟩⟩ : range γ) (⟨b,⟨1,γ.target⟩⟩ : range γ) := {
    toFun t := ⟨γ t,⟨t,rfl⟩⟩
    continuous_toFun := γ.continuous.subtype_mk _
    source' := Subtype.ext γ.source
    target' := Subtype.ext γ.target }
  have he : q.map continuous_subtype_val = γ := by ext t; rfl
  rw [integralSingularChainsIn_eq_range]
  refine ⟨integralPathChain q, ?_⟩
  rw [PunctureGeometry.integralPathChain_map_actual, he]

structure LocalLoopData (p : BoundarySpace) (U : Set BoundarySpace)
    extends LocalCycleData p U where
  basepoint : BoundarySpace
  loop : Path basepoint basepoint
  loop_in : ∀ t : unitInterval, loop t ∈ U
  loop_avoids : ∀ t : unitInterval, loop t ≠ p
  boundary_eq : boundary filling = integralPathChain loop

/-- Actual local existence at every original point of every connected open set. -/
theorem localLoopData_nonempty (p : BoundarySpace) (U : Set BoundarySpace)
    (hU : IsOpen U) (hUc : _root_.IsConnected U) (hp : p ∈ U) :
    Nonempty (LocalLoopData p U) := by
  let pu : U := ⟨p,hp⟩
  let A : Set U := {pu}ᶜ
  letI : PathConnectedSpace A := openPuncture_pathConnectedSpace U hU hUc pu
  let x : A := Classical.arbitrary A
  obtain ⟨c,hc,hclass⟩ := exists_twoChain_representative A
    (actualOpenLocalGenerator U hU pu)
  obtain ⟨γ,d,hd,hdval,_,hdclass⟩ := exists_loop_boundary_representative A x c hc
  let e : C(U,BoundarySpace) := singularSubspaceInclusion U
  let j : C(A,U) := singularSubspaceInclusion A
  let f : C(A,BoundarySpace) := e.comp j
  let dB := (integralSingularChainMap e).f 2 d
  let L : Path (f x) (f x) := γ.map f.continuous
  have hdB : boundary dB = (integralSingularChainMap e).f 1 (boundary d) :=
    ConcreteCategory.congr_hom ((integralSingularChainMap e).comm 2 1) d
  have hdBA : boundary dB ∈ integralSingularChainsIn 1 ({p}ᶜ : Set BoundarySpace) := by
    rw [hdB]
    exact integralSingularChainsIn_map 1 e (neighborhoodPointComplement_mapsTo p U hp) hd
  have hdBU : dB ∈ integralSingularChainsIn 2 U := by
    apply integralSingularChainsIn_map 2 e
      (show MapsTo e (univ : Set U) U from fun y _ => y.property)
    rw [integralSingularChainsIn_univ]
    exact Submodule.mem_top
  have hlocal : twoClass ({p}ᶜ : Set BoundarySpace) dB hdBA = boundaryLocalH2Class p := by
    have hn := twoClass_natural e (neighborhoodPointComplement_mapsTo p U hp) d hd hdBA
    rw [hdclass,hclass] at hn
    exact hn.symm.trans (actualOpenLocalGenerator_inclusion U hU pu)
  have hbL : boundary dB = integralPathChain L := by
    have hmap : (integralSingularChainMap e).f 1
        ((integralSingularChainMap j).f 1 (integralPathChain γ)) =
        (integralSingularChainMap f).f 1 (integralPathChain γ) := by
      exact (congrArg (fun m => m.f 1 (integralPathChain γ))
        (integralSingularChainMap_comp j e)).symm
    calc
      boundary dB = (integralSingularChainMap e).f 1 (boundary d) := hdB
      _ = (integralSingularChainMap e).f 1
          ((integralSingularChainMap j).f 1 (integralPathChain γ)) :=
        congrArg (fun z => (integralSingularChainMap e).f 1 z) hdval
      _ = (integralSingularChainMap f).f 1 (integralPathChain γ) := hmap
      _ = integralPathChain L := PunctureGeometry.integralPathChain_map_actual f γ
  refine ⟨{ toLocalCycleData := ⟨dB,hdBU,hdBA,hlocal⟩
            basepoint := f x
            loop := L
            loop_in := fun t => (γ t).val.property
            loop_avoids := ?_
            boundary_eq := hbL }⟩
  intro t he
  apply (γ t).property
  exact Subtype.ext he

namespace LocalLoopData
variable {p : BoundarySpace} {U : Set BoundarySpace} (D : LocalLoopData p U)

theorem edgeCarrier_subset_loop : D.toLocalCycleData.edgeCarrier ⊆ range D.loop := by
  change carrier 1 (boundary D.filling) ⊆ range D.loop
  rw [D.boundary_eq]
  exact carrier_subset 1 _ _ (pathChain_in_range D.loop)

theorem loop_range_isCompact : IsCompact (range D.loop) := isCompact_range D.loop.continuous

theorem loop_range_subset : range D.loop ⊆ U := by
  rintro _ ⟨t,rfl⟩
  exact D.loop_in t

theorem center_not_in_loop : p ∉ range D.loop := by
  rintro ⟨t,ht⟩
  exact D.loop_avoids t ht

end LocalLoopData
end RauzyN4.R148BoundaryLocalLoop

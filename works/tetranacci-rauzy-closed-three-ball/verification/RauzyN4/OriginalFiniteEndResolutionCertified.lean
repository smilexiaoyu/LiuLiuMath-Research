import RauzyN4.OriginalEndThreads
import RauzyN4.ActualClosedSurfaceGroupCertified

/-! ACTUAL finite end-component resolution for the original controlled
spherical domains. No supplied completion, collar, end labels, stable pi1
or polyhedral end product is an input. The stronger manifold compactification
TerminalCompletion remains a separate unproved obligation. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology
namespace RauzyN4.OriginalFiniteEnds
open SphericalCoreDomains R148ActualSphereCompactification
open OriginalComplementComponents OriginalEndResolution OriginalEndLabels OriginalEndThreads
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local instance : LocallyPathConnectedSpace SphereThree :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree

def actualComplementFinite (O : Set SphereThree) (hO : ControlledDomain O) : Finite (Index O) := by
  letI := hO.finite_complement
  exact finite_index_of_finite_path_components O

def originalBase (O : Set SphereThree) (hO : ControlledDomain O) : O :=
  ⟨Classical.choose hO.path_connected.nonempty,Classical.choose_spec hO.path_connected.nonempty⟩

/-- Produced directly on the literal O. The label set is the actual connected
component quotient of O's original complement. -/
def endData (O : Set SphereThree) (hO : ControlledDomain O) : Resolution O (Index O) := by
  letI := actualComplementFinite O hO
  exact resolution O hO.open_domain hO.path_connected.isConnected (originalBase O hO)

theorem cofinal_filled_core (O : Set SphereThree) (hO : ControlledDomain O)
    (Q : Set SphereThree) (hQ : IsCompact Q) (hQO : Q⊆O) :
    IsCompact ((endData O hO).core Q) ∧ Q⊆(endData O hO).core Q ∧ (endData O hO).core Q⊆O :=
  ⟨(endData O hO).compact_core Q hQ hQO,(endData O hO).prescribed_core_kept Q,
    (endData O hO).core_inside Q hQ hQO⟩

theorem genuine_outward_tail (O : Set SphereThree) (hO : ControlledDomain O)
    (Q : Set SphereThree) (hQ : IsCompact Q) (hQO : Q⊆O) (i : Index O) :
    IsOpen ((endData O hO).pieces Q i) ∧ IsPathConnected ((endData O hO).pieces Q i) ∧
      ∀L,IsCompact L → L⊆O → ((endData O hO).pieces Q i\L).Nonempty :=
  ⟨(endData O hO).open_pieces Q hQ hQO i,(endData O hO).connected_pieces Q hQ hQO i,
    (endData O hO).escaping_pieces Q hQ hQO i⟩

theorem original_component_identity (O : Set SphereThree) (hO : ControlledDomain O)
    (Q : Set SphereThree) (hQ : IsCompact Q) (hQO : Q⊆O) (i : Index O)
    (x : SphereThree) (hx : x∈(endData O hO).pieces Q i) :
    pathComponentIn (O\(endData O hO).core Q) x=(endData O hO).pieces Q i :=
  (endData O hO).exact_component Q hQ hQO i x hx

def originalComponentEquiv (O : Set SphereThree) (hO : ControlledDomain O)
    (Q : Set SphereThree) (hQ : IsCompact Q) (hQO : Q⊆O) :
    ZerothHomotopy ↥(O\(endData O hO).core Q) ≃ ConnectedComponents ↥Oᶜ :=
  componentEquiv (endData O hO) Q hQ hQO

theorem exact_original_component_count (O : Set SphereThree) (hO : ControlledDomain O)
    (Q : Set SphereThree) (hQ : IsCompact Q) (hQO : Q⊆O) :
    Nat.card (ZerothHomotopy ↥(O\(endData O hO).core Q))=Nat.card (ConnectedComponents ↥Oᶜ) :=
  Nat.card_congr (originalComponentEquiv O hO Q hQ hQO)

/-- This is the map INDUCED BY THE ORIGINAL SUBSET INCLUSION, not a chosen
permutation of finite labels. Every compact enlargement is covered. -/
theorem original_transition_is_identity_on_labels (O : Set SphereThree) (hO : ControlledDomain O)
    (Q T : Set SphereThree) (hQ : IsCompact Q) (hQO : Q⊆O)
    (hT : IsCompact T) (hTO : T⊆O) (hQT : Q⊆T)
    (z : ZerothHomotopy ↥(O\(endData O hO).core T)) :
    originalComponentEquiv O hO Q hQ hQO (transition (endData O hO) hQT z)=
      originalComponentEquiv O hO T hT hTO z :=
  original_transition_preserves_label (endData O hO) Q T hQ hQO hT hTO hQT z

theorem original_transition_bijective (O : Set SphereThree) (hO : ControlledDomain O)
    (Q T : Set SphereThree) (hQ : IsCompact Q) (hQO : Q⊆O)
    (hT : IsCompact T) (hTO : T⊆O) (hQT : Q⊆T) :
    Function.Bijective (transition (endData O hO) hQT) :=
  OriginalEndLabels.original_transition_bijective (endData O hO) Q T hQ hQO hT hTO hQT

abbrev OriginalEndThread (O : Set SphereThree) (hO : ControlledDomain O) :=
  Thread (endData O hO) (compactSequence O hO.open_domain) (compactSequence_mono O hO.open_domain)

def originalEndThreadEquiv (O : Set SphereThree) (hO : ControlledDomain O) :
    OriginalEndThread O hO ≃ ConnectedComponents ↥Oᶜ :=
  threadEquiv (endData O hO) (compactSequence O hO.open_domain)
    (compactSequence_mono O hO.open_domain) (compactSequence_compact O hO.open_domain)
    (compactSequence_inside O hO.open_domain)

theorem original_thread_labels_finite (O : Set SphereThree) (hO : ControlledDomain O) :
    Finite (OriginalEndThread O hO) := by
  letI := actualComplementFinite O hO
  exact Finite.of_equiv (Index O) (originalEndThreadEquiv O hO).symm

theorem original_thread_count (O : Set SphereThree) (hO : ControlledDomain O) :
    Nat.card (OriginalEndThread O hO)=Nat.card (ConnectedComponents ↥Oᶜ) :=
  Nat.card_congr (originalEndThreadEquiv O hO)

/-- The chosen sequence really is cofinal among ALL original compact subsets. -/
theorem original_filled_sequence_cofinal (O : Set SphereThree) (hO : ControlledDomain O)
    (K : Set SphereThree) (hK : IsCompact K) (hKO : K⊆O) :
    ∃n,K⊆(endData O hO).core (compactSequence O hO.open_domain n) :=
  filled_sequence_cofinal O hO.open_domain (endData O hO) K hK hKO

/-- The literal spherical image of each original n4 component consumes the
producer, without an arbitrary replacement open domain. -/
def actual_n4_component_endData (q : ℕ) (A : Finset GlobalPairEmbedding.GCell)
    (hA : ∀c∈A,GlobalPairEmbedding.GlobalStops q c) (x : stablePlane)
    (hx : x∈interior (GlobalSafeRemainder.carrier A)) :
    Resolution (planeToSphere '' pathComponentIn (interior (GlobalSafeRemainder.carrier A)) x)
      (ConnectedComponents ↥((planeToSphere '' pathComponentIn (interior (GlobalSafeRemainder.carrier A)) x)ᶜ)) :=
  endData _ (actual_component_controlled q A hA x hx)

end RauzyN4.OriginalFiniteEnds

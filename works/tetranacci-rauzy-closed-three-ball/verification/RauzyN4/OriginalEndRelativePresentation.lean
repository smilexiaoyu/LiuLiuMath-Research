import RauzyN4.OriginalClosedEndCarrierCertified
import RauzyN4.CyclicNormalizedPresentation

/-! Literal original-end presentation data. Every compact terminal factor
is its actual fundamental group and its map is the accepted original
transported inclusion. Each supplementary loop uses its actual cyclic
image (including trivial or finite order cases), never an assumed Z embedding. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalEndRelativePresentation
open SphericalCoreDomains OriginalPLSurfaceCore OriginalComplementComponents
open OriginalLayerPolyhedron OriginalIncompressibleEndSurfaces OriginalClosedSideGeometry
open OriginalTwoSidedReduction FaithfulOriginalEndGenerators
open MixedTraceCarriedLoops MixedTraceComponentSources RelativeInnerPresentation
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
local instance : DecidableEq R3Coordinates:=Classical.decEq _
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}
variable (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)(d:Reduction C D i b)

abbrev coordinateAnchor:endCoordinates C i:=
  Set.inclusion d.source.inside ⟨b.val,d.source_eq.symm.subset b.property⟩
abbrev EndGroup:=FundamentalGroup (closedEndBranch C i)
  (toOriginalEnd C i (coordinateAnchor C D i b d))
abbrev PieceIndex:=ConnectedComponents d.data.terminal.carrier
abbrev PieceGroup(a:PieceIndex C D i b d):=
  FundamentalGroup (connectedComponentComplex d.data.terminal.complex a).space (d.data.anchors a)

def pieceMap(a:PieceIndex C D i b d):PieceGroup C D i b d a→*EndGroup C D i b d:=
  originalFactorMap C D i b d a

def toEnd:FundamentalGroup (endCoordinates C i) (coordinateAnchor C D i b d)→*EndGroup C D i b d:=
  FundamentalGroup.map (toOriginalEnd C i) (coordinateAnchor C D i b d)

def supplement(j:Fin d.data.loops.length):EndGroup C D i b d:=
  toEnd C D i b d (d.data.loops.get j)

abbrev Source:=CyclicNormalizedPresentation.Source (PieceGroup C D i b d) (supplement C D i b d)
abbrev RawSource:=OrdinarySourcePresentation.Source (PieceGroup C D i b d) d.data.loops.length

def evaluation:Source C D i b d→*EndGroup C D i b d:=
  CyclicNormalizedPresentation.evaluation (PieceGroup C D i b d) (pieceMap C D i b d) (supplement C D i b d)
def rawEvaluation:RawSource C D i b d→*EndGroup C D i b d:=
  OrdinarySourcePresentation.evaluation (PieceGroup C D i b d) (pieceMap C D i b d) (supplement C D i b d)
def normalization:RawSource C D i b d→*Source C D i b d:=
  CyclicNormalizedPresentation.normalize (PieceGroup C D i b d) (supplement C D i b d)

def pieceOf(a:PieceIndex C D i b d):PieceGroup C D i b d a→*Source C D i b d:=
  Monoid.CoprodI.of (M:=CyclicNormalizedPresentation.Factor (PieceGroup C D i b d)
    (supplement C D i b d)) (i:=Sum.inl a)

theorem evaluation_piece(a:PieceIndex C D i b d)(g:PieceGroup C D i b d a):
    evaluation C D i b d (pieceOf C D i b d a g)=originalFactorMap C D i b d a g:=rfl

theorem normalization_preserves_original_evaluation(x:RawSource C D i b d):
    evaluation C D i b d (normalization C D i b d x)=rawEvaluation C D i b d x:=
  CyclicNormalizedPresentation.evaluation_normalize _ _ _ x

theorem finite_factor_index:Finite (PieceIndex C D i b d⊕Fin d.data.loops.length):=by
  letI:Finite (PieceIndex C D i b d):=finite_connectedComponents_space d.data.terminal.complex
  infer_instance

end RauzyN4.OriginalEndRelativePresentation

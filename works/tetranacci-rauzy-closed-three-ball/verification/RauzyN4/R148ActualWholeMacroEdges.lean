import RauzyN4.BingMacroFourFaceCarriers
import RauzyN4.R148EdgeCellGeometry

/-! The 204 distinct whole triple intersections that occur as the 950 edges
of all 32 frames. Both stages use the same face pair. Each actual raw edge,
and therefore its physical projection, is a PL one-ball. -/
noncomputable section
open Set DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.R148ActualWholeMacroEdges
open R148CubicalCellSemantics R148SteppedSurfaceProjection R148LiteralMacroVertexOracle
open R148WholeMacroFaces R148MonotoneEdgeChart R148EdgeCellGeometry BingActualCubicalCells
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 7000000

abbrev EdgeId := Fin 204
abbrev Slot := Fin 37 × Fin 4

def faces : EdgeId → FaceId × FaceId := ![(0,2),(0,5),(0,6),(0,11),(0,14),(1,2),(1,9),(1,14),(2,6),(2,9),(3,4),(3,5),(3,12),(3,15),(4,6),(4,8),(4,15),(5,6),(5,12),(5,19),(5,22),(6,9),(6,19),(6,22),(7,8),(7,9),(7,13),(7,14),(8,9),(8,15),(8,22),(8,26),(9,19),(9,24),(9,26),(9,29),(10,11),(10,12),(10,13),(10,15),(11,12),(11,14),(11,16),(11,19),(12,16),(12,20),(12,22),(12,24),(13,14),(13,15),(13,16),(13,26),(14,17),(14,19),(14,20),(14,26),(14,27),(15,16),(15,17),(15,22),(15,27),(15,29),(16,17),(16,18),(16,20),(16,23),(16,25),(17,18),(17,21),(17,27),(17,30),(18,23),(18,30),(19,20),(19,21),(19,24),(19,28),(19,31),(20,21),(20,25),(21,28),(22,23),(22,24),(22,25),(22,29),(22,30),(24,25),(24,31),(26,27),(26,28),(26,29),(26,31),(27,28),(27,30),(29,30),(29,31),(32,33),(32,34),(32,36),(32,40),(32,43),(33,34),(33,40),(33,50),(34,37),(34,50),(35,36),(35,37),(35,41),(35,42),(36,37),(36,43),(36,46),(36,47),(37,47),(37,50),(37,51),(38,39),(38,40),(38,41),(38,43),(39,40),(39,42),(39,50),(40,44),(40,46),(40,51),(40,53),(41,42),(41,43),(41,44),(41,47),(42,47),(42,50),(42,53),(43,44),(43,45),(43,46),(43,48),(43,49),(44,45),(44,53),(44,54),(45,48),(45,55),(46,49),(46,51),(46,54),(47,48),(47,49),(47,52),(47,55),(48,55),(49,52),(50,51),(50,52),(50,53),(50,55),(51,52),(51,54),(53,54),(53,55),(56,57),(56,58),(56,61),(57,58),(57,62),(57,67),(58,65),(58,67),(59,60),(59,61),(59,62),(59,65),(60,67),(61,62),(61,63),(61,64),(61,65),(61,66),(62,63),(62,67),(62,68),(63,66),(63,69),(64,68),(65,66),(65,67),(65,68),(66,69),(67,68),(67,69),(70,71),(70,72),(70,73),(70,74),(71,72),(71,73),(71,75),(72,74),(72,75),(73,74),(73,75),(74,75)]
def first (e : EdgeId) : FaceId := (faces e).1
def second (e : EdgeId) : FaceId := (faces e).2
def colour (e : EdgeId) : Fin 4 := (faceState (first e)).1
def side (f : FaceId) : Slot := (faceState f).2
def labels (e : EdgeId) : List Slot := [(18,colour e),side (first e),side (second e)]

def stage (later : Bool) : ℕ := if later then 4 else 3

def body (later : Bool) (p : Slot) : Set R4 :=
  macroCarrier (Coloured.Kernel.carryVector p.1,p.2) (stage later)

def pair (later : Bool) (f : FaceId) : Set R4 :=
  if later then BingMacroFourFaceCarriers.pairBody f else R148WholeMacroFaces.pairBody f

def squares (later : Bool) (f : FaceId) : List Z4 :=
  if later then BingMacroFourFaceCarriers.faceSquares f else R148WholeMacroFaces.faceSquares f

def edgeBody (later : Bool) (e : EdgeId) : Set R4 := pair later (first e) ∩ pair later (second e)

structure PathData where
  length : Fin 4
  sign : Z4
  points : Fin 4 → Z4

def prototypes : Fin 167 → PathData := ![⟨1,![0,0,0,1],![![1,0,1,0],![1,0,1,1],![1,0,1,1],![1,0,1,1]]⟩,⟨2,![0,0,1,-1],![![0,1,0,2],![0,1,1,2],![0,1,1,1],![0,1,1,1]]⟩,⟨1,![0,0,1,0],![![1,0,0,2],![1,0,1,2],![1,0,1,2],![1,0,1,2]]⟩,⟨1,![0,1,0,0],![![0,0,2,1],![0,1,2,1],![0,1,2,1],![0,1,2,1]]⟩,⟨1,![0,0,0,1],![![1,0,1,1],![1,0,1,2],![1,0,1,2],![1,0,1,2]]⟩,⟨1,![0,0,1,0],![![0,1,1,1],![0,1,2,1],![0,1,2,1],![0,1,2,1]]⟩,⟨2,![0,0,0,1],![![1,0,0,0],![1,0,0,1],![1,0,0,2],![1,0,0,2]]⟩,⟨3,![0,0,1,-1],![![0,0,0,2],![0,0,1,2],![0,0,1,1],![0,0,2,1]]⟩,⟨1,![0,0,1,0],![![1,0,0,0],![1,0,1,0],![1,0,1,0],![1,0,1,0]]⟩,⟨1,![0,1,0,0],![![0,0,0,2],![0,1,0,2],![0,1,0,2],![0,1,0,2]]⟩,⟨1,![0,0,1,0],![![1,0,1,0],![1,0,2,0],![1,0,2,0],![1,0,2,0]]⟩,⟨1,![0,1,0,0],![![0,1,0,2],![0,2,0,2],![0,2,0,2],![0,2,0,2]]⟩,⟨1,![0,0,0,1],![![1,0,2,-1],![1,0,2,0],![1,0,2,0],![1,0,2,0]]⟩,⟨1,![0,0,1,0],![![0,2,-1,2],![0,2,0,2],![0,2,0,2],![0,2,0,2]]⟩,⟨2,![0,0,1,-1],![![1,0,1,0],![1,0,1,-1],![1,0,2,-1],![1,0,2,-1]]⟩,⟨2,![0,1,-1,0],![![0,1,0,2],![0,1,-1,2],![0,2,-1,2],![0,2,-1,2]]⟩,⟨1,![0,0,1,0],![![1,0,1,1],![1,0,2,1],![1,0,2,1],![1,0,2,1]]⟩,⟨1,![0,1,0,0],![![0,1,1,1],![0,2,1,1],![0,2,1,1],![0,2,1,1]]⟩,⟨1,![0,0,0,1],![![1,0,2,0],![1,0,2,1],![1,0,2,1],![1,0,2,1]]⟩,⟨2,![0,0,1,-1],![![0,2,0,2],![0,2,0,1],![0,2,1,1],![0,2,1,1]]⟩,⟨1,![0,1,0,0],![![0,0,1,2],![0,1,1,2],![0,1,1,2],![0,1,1,2]]⟩,⟨1,![1,0,0,0],![![0,1,2,-1],![1,1,2,-1],![1,1,2,-1],![1,1,2,-1]]⟩,⟨1,![0,0,1,0],![![0,0,0,2],![0,0,1,2],![0,0,1,2],![0,0,1,2]]⟩,⟨1,![0,1,0,0],![![0,0,2,-1],![0,1,2,-1],![0,1,2,-1],![0,1,2,-1]]⟩,⟨1,![1,0,0,0],![![0,0,2,-1],![1,0,2,-1],![1,0,2,-1],![1,0,2,-1]]⟩,⟨1,![0,0,1,0],![![0,1,0,2],![0,1,1,2],![0,1,1,2],![0,1,1,2]]⟩,⟨1,![0,1,0,0],![![1,0,2,-1],![1,1,2,-1],![1,1,2,-1],![1,1,2,-1]]⟩,⟨2,![0,0,1,-1],![![0,0,1,2],![0,0,1,1],![0,0,2,1],![0,0,2,1]]⟩,⟨2,![0,1,-1,0],![![0,1,2,-1],![0,1,1,-1],![0,2,1,-1],![0,2,1,-1]]⟩,⟨1,![1,0,0,0],![![0,2,1,-1],![1,2,1,-1],![1,2,1,-1],![1,2,1,-1]]⟩,⟨2,![0,0,1,-1],![![0,1,1,2],![0,1,1,1],![0,1,2,1],![0,1,2,1]]⟩,⟨2,![0,1,-1,0],![![1,1,2,-1],![1,1,1,-1],![1,2,1,-1],![1,2,1,-1]]⟩,⟨1,![1,0,0,0],![![0,0,1,2],![1,0,1,2],![1,0,1,2],![1,0,1,2]]⟩,⟨2,![0,0,0,1],![![0,1,2,-1],![0,1,2,0],![0,1,2,1],![0,1,2,1]]⟩,⟨1,![1,0,0,0],![![0,0,0,2],![1,0,0,2],![1,0,0,2],![1,0,0,2]]⟩,⟨2,![0,0,0,1],![![0,0,2,-1],![0,0,2,0],![0,0,2,1],![0,0,2,1]]⟩,⟨1,![1,0,0,0],![![0,0,2,1],![1,0,2,1],![1,0,2,1],![1,0,2,1]]⟩,⟨2,![0,0,0,1],![![0,2,1,-1],![0,2,1,0],![0,2,1,1],![0,2,1,1]]⟩,⟨2,![0,0,1,-1],![![1,0,1,2],![1,0,1,1],![1,0,2,1],![1,0,2,1]]⟩,⟨2,![0,1,-1,0],![![0,1,2,1],![0,1,1,1],![0,2,1,1],![0,2,1,1]]⟩,⟨1,![1,0,0,0],![![0,2,-1,0],![1,2,-1,0],![1,2,-1,0],![1,2,-1,0]]⟩,⟨2,![0,0,0,1],![![0,2,-1,0],![0,2,-1,1],![0,2,-1,2],![0,2,-1,2]]⟩,⟨2,![0,0,0,1],![![1,2,-1,0],![1,2,-1,1],![1,2,-1,2],![1,2,-1,2]]⟩,⟨1,![1,0,0,0],![![0,2,-1,2],![1,2,-1,2],![1,2,-1,2],![1,2,-1,2]]⟩,⟨3,![0,0,1,-1],![![0,2,-1,0],![0,2,0,0],![0,2,0,-1],![0,2,1,-1]]⟩,⟨3,![0,0,1,-1],![![1,2,-1,0],![1,2,0,0],![1,2,0,-1],![1,2,1,-1]]⟩,⟨2,![0,0,0,1],![![1,0,2,-1],![1,0,2,0],![1,0,2,1],![1,0,2,1]]⟩,⟨3,![0,0,1,-1],![![0,2,-1,2],![0,2,0,2],![0,2,0,1],![0,2,1,1]]⟩,⟨2,![0,0,0,1],![![1,1,0,0],![1,1,0,1],![1,1,0,2],![1,1,0,2]]⟩,⟨3,![0,0,1,-1],![![1,0,0,2],![1,0,1,2],![1,0,1,1],![1,0,2,1]]⟩,⟨1,![1,0,0,0],![![0,1,0,2],![1,1,0,2],![1,1,0,2],![1,1,0,2]]⟩,⟨1,![1,0,0,0],![![0,1,0,0],![1,1,0,0],![1,1,0,0],![1,1,0,0]]⟩,⟨2,![0,0,0,1],![![0,1,0,0],![0,1,0,1],![0,1,0,2],![0,1,0,2]]⟩,⟨3,![0,0,1,-1],![![1,0,0,0],![1,0,1,0],![1,0,1,-1],![1,0,2,-1]]⟩,⟨1,![0,1,0,0],![![1,0,0,2],![1,1,0,2],![1,1,0,2],![1,1,0,2]]⟩,⟨1,![0,1,0,0],![![1,0,0,0],![1,1,0,0],![1,1,0,0],![1,1,0,0]]⟩,⟨3,![0,0,1,-1],![![1,1,0,0],![1,1,1,0],![1,1,1,-1],![1,1,2,-1]]⟩,⟨3,![0,1,-1,0],![![1,0,0,2],![1,1,0,2],![1,1,-1,2],![1,2,-1,2]]⟩,⟨3,![0,0,1,-1],![![0,1,0,0],![0,1,1,0],![0,1,1,-1],![0,1,2,-1]]⟩,⟨3,![0,1,-1,0],![![1,0,0,0],![1,1,0,0],![1,1,-1,0],![1,2,-1,0]]⟩,⟨2,![0,0,1,-1],![![1,1,0,0],![1,1,1,0],![1,1,1,-1],![1,1,1,-1]]⟩,⟨2,![0,1,-1,0],![![1,0,0,2],![1,1,0,2],![1,1,-1,2],![1,1,-1,2]]⟩,⟨3,![0,1,-1,0],![![0,0,0,2],![0,1,0,2],![0,1,-1,2],![0,2,-1,2]]⟩,⟨1,![0,0,1,0],![![1,1,1,-1],![1,1,2,-1],![1,1,2,-1],![1,1,2,-1]]⟩,⟨1,![0,1,0,0],![![1,1,-1,2],![1,2,-1,2],![1,2,-1,2],![1,2,-1,2]]⟩,⟨2,![0,0,1,-1],![![0,1,0,0],![0,1,1,0],![0,1,1,-1],![0,1,1,-1]]⟩,⟨2,![0,1,-1,0],![![1,0,0,0],![1,1,0,0],![1,1,-1,0],![1,1,-1,0]]⟩,⟨3,![0,0,1,-1],![![0,1,0,2],![0,1,1,2],![0,1,1,1],![0,1,2,1]]⟩,⟨3,![0,1,-1,0],![![1,0,2,-1],![1,1,2,-1],![1,1,1,-1],![1,2,1,-1]]⟩,⟨1,![0,0,1,0],![![0,1,1,-1],![0,1,2,-1],![0,1,2,-1],![0,1,2,-1]]⟩,⟨1,![0,1,0,0],![![1,1,-1,0],![1,2,-1,0],![1,2,-1,0],![1,2,-1,0]]⟩,⟨1,![0,0,0,1],![![0,1,0,0],![0,1,0,1],![0,1,0,1],![0,1,0,1]]⟩,⟨2,![0,0,1,-1],![![1,0,0,0],![1,0,1,0],![1,0,1,-1],![1,0,1,-1]]⟩,⟨1,![0,0,0,1],![![0,1,0,1],![0,1,0,2],![0,1,0,2],![0,1,0,2]]⟩,⟨1,![0,0,1,0],![![1,0,1,-1],![1,0,2,-1],![1,0,2,-1],![1,0,2,-1]]⟩,⟨1,![0,0,1,0],![![0,1,0,0],![0,1,1,0],![0,1,1,0],![0,1,1,0]]⟩,⟨1,![1,0,0,0],![![0,1,1,-1],![1,1,1,-1],![1,1,1,-1],![1,1,1,-1]]⟩,⟨2,![0,0,0,1],![![1,1,-1,0],![1,1,-1,1],![1,1,-1,2],![1,1,-1,2]]⟩,⟨1,![0,0,0,1],![![0,1,1,-1],![0,1,1,0],![0,1,1,0],![0,1,1,0]]⟩,⟨1,![0,0,1,0],![![1,1,-1,0],![1,1,0,0],![1,1,0,0],![1,1,0,0]]⟩,⟨1,![0,0,1,0],![![0,1,0,1],![0,1,1,1],![0,1,1,1],![0,1,1,1]]⟩,⟨1,![0,1,0,0],![![1,0,1,-1],![1,1,1,-1],![1,1,1,-1],![1,1,1,-1]]⟩,⟨1,![0,0,0,1],![![0,1,1,0],![0,1,1,1],![0,1,1,1],![0,1,1,1]]⟩,⟨2,![0,0,1,-1],![![1,1,0,0],![1,1,0,-1],![1,1,1,-1],![1,1,1,-1]]⟩,⟨2,![0,1,-1,0],![![0,0,0,2],![0,1,0,2],![0,1,-1,2],![0,1,-1,2]]⟩,⟨3,![0,1,-1,0],![![0,0,2,1],![0,1,2,1],![0,1,1,1],![0,2,1,1]]⟩,⟨1,![0,1,0,0],![![0,1,-1,2],![0,2,-1,2],![0,2,-1,2],![0,2,-1,2]]⟩,⟨1,![1,0,0,0],![![0,1,-1,2],![1,1,-1,2],![1,1,-1,2],![1,1,-1,2]]⟩,⟨2,![0,1,-1,0],![![1,0,2,-1],![1,1,2,-1],![1,1,1,-1],![1,1,1,-1]]⟩,⟨3,![0,1,-1,0],![![0,0,2,-1],![0,1,2,-1],![0,1,1,-1],![0,2,1,-1]]⟩,⟨1,![0,1,0,0],![![1,1,1,-1],![1,2,1,-1],![1,2,1,-1],![1,2,1,-1]]⟩,⟨1,![0,0,0,1],![![1,1,-1,0],![1,1,-1,1],![1,1,-1,1],![1,1,-1,1]]⟩,⟨1,![0,0,1,0],![![1,-1,0,2],![1,-1,1,2],![1,-1,1,2],![1,-1,1,2]]⟩,⟨1,![0,0,0,1],![![1,1,-1,1],![1,1,-1,2],![1,1,-1,2],![1,1,-1,2]]⟩,⟨2,![0,0,1,-1],![![1,-1,1,2],![1,-1,1,1],![1,-1,2,1],![1,-1,2,1]]⟩,⟨1,![0,0,1,0],![![1,1,-1,2],![1,1,0,2],![1,1,0,2],![1,1,0,2]]⟩,⟨1,![0,1,0,0],![![1,-1,2,1],![1,0,2,1],![1,0,2,1],![1,0,2,1]]⟩,⟨1,![0,1,0,0],![![1,-1,0,2],![1,0,0,2],![1,0,0,2],![1,0,0,2]]⟩,⟨1,![0,1,0,0],![![1,1,-1,1],![1,2,-1,1],![1,2,-1,1],![1,2,-1,1]]⟩,⟨1,![1,0,0,0],![![1,-1,1,2],![2,-1,1,2],![2,-1,1,2],![2,-1,1,2]]⟩,⟨1,![1,0,0,0],![![1,-1,0,2],![2,-1,0,2],![2,-1,0,2],![2,-1,0,2]]⟩,⟨1,![0,0,0,1],![![1,2,-1,0],![1,2,-1,1],![1,2,-1,1],![1,2,-1,1]]⟩,⟨1,![0,0,1,0],![![2,-1,0,2],![2,-1,1,2],![2,-1,1,2],![2,-1,1,2]]⟩,⟨1,![1,0,0,0],![![1,-1,2,1],![2,-1,2,1],![2,-1,2,1],![2,-1,2,1]]⟩,⟨1,![0,0,0,1],![![1,2,-1,1],![1,2,-1,2],![1,2,-1,2],![1,2,-1,2]]⟩,⟨2,![0,0,1,-1],![![2,-1,1,2],![2,-1,1,1],![2,-1,2,1],![2,-1,2,1]]⟩,⟨1,![0,0,1,0],![![0,1,-1,2],![0,1,0,2],![0,1,0,2],![0,1,0,2]]⟩,⟨1,![0,1,0,0],![![1,-1,2,-1],![1,0,2,-1],![1,0,2,-1],![1,0,2,-1]]⟩,⟨1,![1,0,0,0],![![1,-1,2,-1],![2,-1,2,-1],![2,-1,2,-1],![2,-1,2,-1]]⟩,⟨1,![1,0,0,0],![![1,0,2,-1],![2,0,2,-1],![2,0,2,-1],![2,0,2,-1]]⟩,⟨1,![0,1,0,0],![![2,-1,2,-1],![2,0,2,-1],![2,0,2,-1],![2,0,2,-1]]⟩,⟨2,![0,0,0,1],![![1,-1,2,-1],![1,-1,2,0],![1,-1,2,1],![1,-1,2,1]]⟩,⟨2,![0,0,0,1],![![2,-1,2,-1],![2,-1,2,0],![2,-1,2,1],![2,-1,2,1]]⟩,⟨1,![1,0,0,0],![![0,2,0,0],![1,2,0,0],![1,2,0,0],![1,2,0,0]]⟩,⟨2,![0,0,0,1],![![2,0,0,0],![2,0,0,1],![2,0,0,2],![2,0,0,2]]⟩,⟨1,![0,1,0,0],![![1,1,0,0],![1,2,0,0],![1,2,0,0],![1,2,0,0]]⟩,⟨1,![1,0,0,0],![![1,0,0,2],![2,0,0,2],![2,0,0,2],![2,0,0,2]]⟩,⟨1,![0,1,0,0],![![0,1,0,0],![0,2,0,0],![0,2,0,0],![0,2,0,0]]⟩,⟨1,![1,0,0,0],![![1,0,0,0],![2,0,0,0],![2,0,0,0],![2,0,0,0]]⟩,⟨1,![0,0,1,0],![![1,2,-1,0],![1,2,0,0],![1,2,0,0],![1,2,0,0]]⟩,⟨1,![0,1,0,0],![![2,-1,0,2],![2,0,0,2],![2,0,0,2],![2,0,0,2]]⟩,⟨1,![0,0,1,0],![![0,2,-1,0],![0,2,0,0],![0,2,0,0],![0,2,0,0]]⟩,⟨1,![0,1,0,0],![![2,-1,0,0],![2,0,0,0],![2,0,0,0],![2,0,0,0]]⟩,⟨2,![0,0,0,1],![![2,-1,0,0],![2,-1,0,1],![2,-1,0,2],![2,-1,0,2]]⟩,⟨2,![0,0,0,1],![![0,2,0,0],![0,2,0,1],![0,2,0,2],![0,2,0,2]]⟩,⟨3,![0,0,1,-1],![![2,0,0,0],![2,0,1,0],![2,0,1,-1],![2,0,2,-1]]⟩,⟨3,![0,0,1,-1],![![2,-1,0,0],![2,-1,1,0],![2,-1,1,-1],![2,-1,2,-1]]⟩,⟨1,![0,1,0,0],![![0,1,0,1],![0,2,0,1],![0,2,0,1],![0,2,0,1]]⟩,⟨1,![1,0,0,0],![![1,0,1,-1],![2,0,1,-1],![2,0,1,-1],![2,0,1,-1]]⟩,⟨1,![0,0,0,1],![![0,2,0,0],![0,2,0,1],![0,2,0,1],![0,2,0,1]]⟩,⟨2,![0,0,1,-1],![![2,0,0,0],![2,0,1,0],![2,0,1,-1],![2,0,1,-1]]⟩,⟨3,![0,0,1,-1],![![1,-1,0,2],![1,-1,1,2],![1,-1,1,1],![1,-1,2,1]]⟩,⟨1,![0,0,0,1],![![0,2,0,1],![0,2,0,2],![0,2,0,2],![0,2,0,2]]⟩,⟨1,![0,0,1,0],![![2,0,1,-1],![2,0,2,-1],![2,0,2,-1],![2,0,2,-1]]⟩,⟨3,![0,0,1,-1],![![2,-1,0,2],![2,-1,1,2],![2,-1,1,1],![2,-1,2,1]]⟩,⟨1,![0,0,0,1],![![1,1,0,-1],![1,1,0,0],![1,1,0,0],![1,1,0,0]]⟩,⟨1,![0,0,1,0],![![1,0,-1,2],![1,0,0,2],![1,0,0,2],![1,0,0,2]]⟩,⟨1,![0,0,1,0],![![1,1,0,-1],![1,1,1,-1],![1,1,1,-1],![1,1,1,-1]]⟩,⟨1,![0,1,0,0],![![1,0,-1,2],![1,1,-1,2],![1,1,-1,2],![1,1,-1,2]]⟩,⟨1,![0,1,0,0],![![1,1,0,-1],![1,2,0,-1],![1,2,0,-1],![1,2,0,-1]]⟩,⟨1,![1,0,0,0],![![1,0,-1,2],![2,0,-1,2],![2,0,-1,2],![2,0,-1,2]]⟩,⟨1,![0,0,0,1],![![1,2,0,-1],![1,2,0,0],![1,2,0,0],![1,2,0,0]]⟩,⟨1,![0,0,1,0],![![2,0,-1,2],![2,0,0,2],![2,0,0,2],![2,0,0,2]]⟩,⟨1,![1,0,0,0],![![1,1,-1,2],![2,1,-1,2],![2,1,-1,2],![2,1,-1,2]]⟩,⟨1,![0,0,1,0],![![1,2,0,-1],![1,2,1,-1],![1,2,1,-1],![1,2,1,-1]]⟩,⟨1,![0,1,0,0],![![2,0,-1,2],![2,1,-1,2],![2,1,-1,2],![2,1,-1,2]]⟩,⟨2,![0,0,1,-1],![![0,2,0,0],![0,2,1,0],![0,2,1,-1],![0,2,1,-1]]⟩,⟨2,![0,1,-1,0],![![2,0,0,0],![2,1,0,0],![2,1,-1,0],![2,1,-1,0]]⟩,⟨1,![0,1,0,0],![![0,1,1,-1],![0,2,1,-1],![0,2,1,-1],![0,2,1,-1]]⟩,⟨1,![1,0,0,0],![![1,1,-1,0],![2,1,-1,0],![2,1,-1,0],![2,1,-1,0]]⟩,⟨2,![0,0,1,-1],![![0,2,0,0],![0,2,0,-1],![0,2,1,-1],![0,2,1,-1]]⟩,⟨2,![0,1,-1,0],![![2,0,0,0],![2,0,-1,0],![2,1,-1,0],![2,1,-1,0]]⟩,⟨1,![0,1,0,0],![![0,1,1,0],![0,2,1,0],![0,2,1,0],![0,2,1,0]]⟩,⟨1,![1,0,0,0],![![1,1,0,0],![2,1,0,0],![2,1,0,0],![2,1,0,0]]⟩,⟨1,![0,0,1,0],![![0,2,0,0],![0,2,1,0],![0,2,1,0],![0,2,1,0]]⟩,⟨1,![0,1,0,0],![![2,0,0,0],![2,1,0,0],![2,1,0,0],![2,1,0,0]]⟩,⟨2,![0,1,-1,0],![![1,0,0,2],![1,0,-1,2],![1,1,-1,2],![1,1,-1,2]]⟩,⟨2,![0,0,0,1],![![2,1,-1,0],![2,1,-1,1],![2,1,-1,2],![2,1,-1,2]]⟩,⟨1,![0,0,0,1],![![0,2,1,-1],![0,2,1,0],![0,2,1,0],![0,2,1,0]]⟩,⟨1,![0,0,1,0],![![2,1,-1,0],![2,1,0,0],![2,1,0,0],![2,1,0,0]]⟩,⟨2,![0,0,1,-1],![![1,2,0,0],![1,2,0,-1],![1,2,1,-1],![1,2,1,-1]]⟩,⟨2,![0,1,-1,0],![![2,0,0,2],![2,0,-1,2],![2,1,-1,2],![2,1,-1,2]]⟩,⟨1,![1,0,0,0],![![1,1,1,-1],![2,1,1,-1],![2,1,1,-1],![2,1,1,-1]]⟩,⟨1,![0,0,1,0],![![0,2,0,1],![0,2,1,1],![0,2,1,1],![0,2,1,1]]⟩,⟨1,![0,1,0,0],![![2,0,1,-1],![2,1,1,-1],![2,1,1,-1],![2,1,1,-1]]⟩,⟨1,![0,0,0,1],![![0,2,1,0],![0,2,1,1],![0,2,1,1],![0,2,1,1]]⟩,⟨2,![0,0,1,-1],![![2,1,0,0],![2,1,0,-1],![2,1,1,-1],![2,1,1,-1]]⟩]
def pathIndex (later : Bool) : EdgeId → Fin 167 := if later then ![1,3,5,7,9,11,13,15,17,19,21,23,24,26,28,29,31,33,35,3,23,37,39,28,40,41,42,43,44,45,29,40,47,37,41,44,49,46,6,53,36,34,49,7,46,36,24,35,57,59,6,42,61,62,34,43,64,53,66,68,70,45,6,72,49,74,46,55,61,77,79,81,83,7,84,85,86,47,34,36,87,88,89,24,29,90,35,37,42,43,40,41,64,70,45,44,92,94,96,97,49,99,100,102,103,105,107,108,109,110,111,46,96,107,108,112,103,114,116,118,6,120,122,123,116,97,100,120,125,53,118,109,110,126,122,6,72,49,74,46,118,114,116,128,130,96,131,97,109,107,108,110,133,111,134,112,123,126,103,100,120,122,136,138,61,140,116,142,143,145,147,66,118,149,151,6,55,61,77,79,118,114,116,153,155,156,149,157,143,159,161,151,72,55,81,83,118,128,130,153,155,162,164,166] else ![0,2,4,6,8,10,12,14,16,18,20,22,9,25,27,3,30,32,34,2,22,36,38,27,23,24,21,26,35,33,3,23,46,36,24,35,48,50,51,52,54,55,48,6,50,54,9,34,56,58,51,21,60,53,55,26,63,52,65,67,69,33,51,71,48,73,50,75,60,76,78,80,82,6,72,49,74,46,55,54,81,1,7,9,3,5,34,36,21,26,23,24,63,69,33,35,91,93,95,79,48,98,70,101,64,104,106,86,11,13,87,50,95,106,86,43,64,113,115,117,51,119,121,40,115,79,70,119,124,52,117,11,13,41,121,51,71,48,73,50,117,113,115,127,129,95,77,79,11,106,86,13,132,87,42,43,40,41,64,70,119,121,135,137,60,139,115,141,90,144,146,65,117,148,150,51,75,60,76,78,117,113,115,152,154,83,148,29,90,158,160,150,71,75,80,82,117,127,129,152,154,17,163,165]
def path (later : Bool) (e : EdgeId) : PathData := prototypes (pathIndex later e)
def point (p : PathData) (i : ℕ) : Z4 := p.points ⟨i%4,Nat.mod_lt _ (by decide)⟩
def edges (p : PathData) := cellList (point p) p.length.val

def GOk (p : PathData) : Prop := 0<p.length.val ∧
  (∀k:Fin 4, k.val<p.length.val → axisStep (point p k) (point p (k.val+1))) ∧
  (∀k:Fin 4, k.val≤p.length.val → signedDot p.sign (point p k)=signedDot p.sign (point p 0)+(k.val:ℤ))
instance (p : PathData) : Decidable (GOk p) := by unfold GOk; infer_instance

def IOk (later : Bool) (e : EdgeId) : Prop :=
  let a := squares later (first e)
  let b := squares later (second e)
  let l := edges (path later e)
  R148EdgeCellGeometry.coverCheck a b l=true ∧ R148EdgeCellGeometry.insideCheck a l=true ∧
    R148EdgeCellGeometry.insideCheck b l=true
instance (later : Bool) (e : EdgeId) : Decidable (IOk later e) := by unfold IOk; infer_instance

def sameData (e : EdgeId) : Prop := (faceState (second e)).1=colour e ∧ (labels e).Nodup
instance (e : EdgeId) : Decidable (sameData e) := by unfold sameData; infer_instance

private def geometryBlock (b : ℕ) : Bool := ((List.finRange 167).drop (8*b) |>.take 8).all fun t => decide (GOk (prototypes t))
private theorem geometry_0 : geometryBlock 0=true := by decide
private theorem geometry_1 : geometryBlock 1=true := by decide
private theorem geometry_2 : geometryBlock 2=true := by decide
private theorem geometry_3 : geometryBlock 3=true := by decide
private theorem geometry_4 : geometryBlock 4=true := by decide
private theorem geometry_5 : geometryBlock 5=true := by decide
private theorem geometry_6 : geometryBlock 6=true := by decide
private theorem geometry_7 : geometryBlock 7=true := by decide
private theorem geometry_8 : geometryBlock 8=true := by decide
private theorem geometry_9 : geometryBlock 9=true := by decide
private theorem geometry_10 : geometryBlock 10=true := by decide
private theorem geometry_11 : geometryBlock 11=true := by decide
private theorem geometry_12 : geometryBlock 12=true := by decide
private theorem geometry_13 : geometryBlock 13=true := by decide
private theorem geometry_14 : geometryBlock 14=true := by decide
private theorem geometry_15 : geometryBlock 15=true := by decide
private theorem geometry_16 : geometryBlock 16=true := by decide
private theorem geometry_17 : geometryBlock 17=true := by decide
private theorem geometry_18 : geometryBlock 18=true := by decide
private theorem geometry_19 : geometryBlock 19=true := by decide
private theorem geometry_20 : geometryBlock 20=true := by decide
private theorem geometryBlocks (b : Fin 21) : geometryBlock b.val=true := by
  fin_cases b
  · exact geometry_0
  · exact geometry_1
  · exact geometry_2
  · exact geometry_3
  · exact geometry_4
  · exact geometry_5
  · exact geometry_6
  · exact geometry_7
  · exact geometry_8
  · exact geometry_9
  · exact geometry_10
  · exact geometry_11
  · exact geometry_12
  · exact geometry_13
  · exact geometry_14
  · exact geometry_15
  · exact geometry_16
  · exact geometry_17
  · exact geometry_18
  · exact geometry_19
  · exact geometry_20
private theorem geometryCover (t : Fin 167) : t∈(((List.finRange 167).drop (8*(t.val/8))).take 8) := by
  revert t; decide
theorem geometry_ok (t : Fin 167) : GOk (prototypes t) :=
  of_decide_eq_true (List.all_eq_true.mp (geometryBlocks ⟨t.val/8,by have h:=t.isLt; omega⟩) t (geometryCover t))

private def labelBlock (b : ℕ) : Bool := ((List.finRange 204).drop (8*b) |>.take 8).all fun t => decide (sameData t)
private theorem label_0 : labelBlock 0=true := by decide
private theorem label_1 : labelBlock 1=true := by decide
private theorem label_2 : labelBlock 2=true := by decide
private theorem label_3 : labelBlock 3=true := by decide
private theorem label_4 : labelBlock 4=true := by decide
private theorem label_5 : labelBlock 5=true := by decide
private theorem label_6 : labelBlock 6=true := by decide
private theorem label_7 : labelBlock 7=true := by decide
private theorem label_8 : labelBlock 8=true := by decide
private theorem label_9 : labelBlock 9=true := by decide
private theorem label_10 : labelBlock 10=true := by decide
private theorem label_11 : labelBlock 11=true := by decide
private theorem label_12 : labelBlock 12=true := by decide
private theorem label_13 : labelBlock 13=true := by decide
private theorem label_14 : labelBlock 14=true := by decide
private theorem label_15 : labelBlock 15=true := by decide
private theorem label_16 : labelBlock 16=true := by decide
private theorem label_17 : labelBlock 17=true := by decide
private theorem label_18 : labelBlock 18=true := by decide
private theorem label_19 : labelBlock 19=true := by decide
private theorem label_20 : labelBlock 20=true := by decide
private theorem label_21 : labelBlock 21=true := by decide
private theorem label_22 : labelBlock 22=true := by decide
private theorem label_23 : labelBlock 23=true := by decide
private theorem label_24 : labelBlock 24=true := by decide
private theorem label_25 : labelBlock 25=true := by decide
private theorem labelBlocks (b : Fin 26) : labelBlock b.val=true := by
  fin_cases b
  · exact label_0
  · exact label_1
  · exact label_2
  · exact label_3
  · exact label_4
  · exact label_5
  · exact label_6
  · exact label_7
  · exact label_8
  · exact label_9
  · exact label_10
  · exact label_11
  · exact label_12
  · exact label_13
  · exact label_14
  · exact label_15
  · exact label_16
  · exact label_17
  · exact label_18
  · exact label_19
  · exact label_20
  · exact label_21
  · exact label_22
  · exact label_23
  · exact label_24
  · exact label_25
private theorem labelCover (t : Fin 204) : t∈(((List.finRange 204).drop (8*(t.val/8))).take 8) := by
  revert t; decide
theorem label_ok (t : Fin 204) : sameData t :=
  of_decide_eq_true (List.all_eq_true.mp (labelBlocks ⟨t.val/8,by have h:=t.isLt; omega⟩) t (labelCover t))

private def earlyBlock (b : ℕ) : Bool := ((List.finRange 204).drop (8*b) |>.take 8).all fun t => decide (IOk false t)
private theorem early_0 : earlyBlock 0=true := by decide
private theorem early_1 : earlyBlock 1=true := by decide
private theorem early_2 : earlyBlock 2=true := by decide
private theorem early_3 : earlyBlock 3=true := by decide
private theorem early_4 : earlyBlock 4=true := by decide
private theorem early_5 : earlyBlock 5=true := by decide
private theorem early_6 : earlyBlock 6=true := by decide
private theorem early_7 : earlyBlock 7=true := by decide
private theorem early_8 : earlyBlock 8=true := by decide
private theorem early_9 : earlyBlock 9=true := by decide
private theorem early_10 : earlyBlock 10=true := by decide
private theorem early_11 : earlyBlock 11=true := by decide
private theorem early_12 : earlyBlock 12=true := by decide
private theorem early_13 : earlyBlock 13=true := by decide
private theorem early_14 : earlyBlock 14=true := by decide
private theorem early_15 : earlyBlock 15=true := by decide
private theorem early_16 : earlyBlock 16=true := by decide
private theorem early_17 : earlyBlock 17=true := by decide
private theorem early_18 : earlyBlock 18=true := by decide
private theorem early_19 : earlyBlock 19=true := by decide
private theorem early_20 : earlyBlock 20=true := by decide
private theorem early_21 : earlyBlock 21=true := by decide
private theorem early_22 : earlyBlock 22=true := by decide
private theorem early_23 : earlyBlock 23=true := by decide
private theorem early_24 : earlyBlock 24=true := by decide
private theorem early_25 : earlyBlock 25=true := by decide
private theorem earlyBlocks (b : Fin 26) : earlyBlock b.val=true := by
  fin_cases b
  · exact early_0
  · exact early_1
  · exact early_2
  · exact early_3
  · exact early_4
  · exact early_5
  · exact early_6
  · exact early_7
  · exact early_8
  · exact early_9
  · exact early_10
  · exact early_11
  · exact early_12
  · exact early_13
  · exact early_14
  · exact early_15
  · exact early_16
  · exact early_17
  · exact early_18
  · exact early_19
  · exact early_20
  · exact early_21
  · exact early_22
  · exact early_23
  · exact early_24
  · exact early_25
private theorem earlyCover (t : Fin 204) : t∈(((List.finRange 204).drop (8*(t.val/8))).take 8) := by
  revert t; decide
theorem early_ok (t : Fin 204) : IOk false t :=
  of_decide_eq_true (List.all_eq_true.mp (earlyBlocks ⟨t.val/8,by have h:=t.isLt; omega⟩) t (earlyCover t))

private def lateBlock (b : ℕ) : Bool := ((List.finRange 204).drop (8*b) |>.take 8).all fun t => decide (IOk true t)
private theorem late_0 : lateBlock 0=true := by decide
private theorem late_1 : lateBlock 1=true := by decide
private theorem late_2 : lateBlock 2=true := by decide
private theorem late_3 : lateBlock 3=true := by decide
private theorem late_4 : lateBlock 4=true := by decide
private theorem late_5 : lateBlock 5=true := by decide
private theorem late_6 : lateBlock 6=true := by decide
private theorem late_7 : lateBlock 7=true := by decide
private theorem late_8 : lateBlock 8=true := by decide
private theorem late_9 : lateBlock 9=true := by decide
private theorem late_10 : lateBlock 10=true := by decide
private theorem late_11 : lateBlock 11=true := by decide
private theorem late_12 : lateBlock 12=true := by decide
private theorem late_13 : lateBlock 13=true := by decide
private theorem late_14 : lateBlock 14=true := by decide
private theorem late_15 : lateBlock 15=true := by decide
private theorem late_16 : lateBlock 16=true := by decide
private theorem late_17 : lateBlock 17=true := by decide
private theorem late_18 : lateBlock 18=true := by decide
private theorem late_19 : lateBlock 19=true := by decide
private theorem late_20 : lateBlock 20=true := by decide
private theorem late_21 : lateBlock 21=true := by decide
private theorem late_22 : lateBlock 22=true := by decide
private theorem late_23 : lateBlock 23=true := by decide
private theorem late_24 : lateBlock 24=true := by decide
private theorem late_25 : lateBlock 25=true := by decide
private theorem lateBlocks (b : Fin 26) : lateBlock b.val=true := by
  fin_cases b
  · exact late_0
  · exact late_1
  · exact late_2
  · exact late_3
  · exact late_4
  · exact late_5
  · exact late_6
  · exact late_7
  · exact late_8
  · exact late_9
  · exact late_10
  · exact late_11
  · exact late_12
  · exact late_13
  · exact late_14
  · exact late_15
  · exact late_16
  · exact late_17
  · exact late_18
  · exact late_19
  · exact late_20
  · exact late_21
  · exact late_22
  · exact late_23
  · exact late_24
  · exact late_25
private theorem lateCover (t : Fin 204) : t∈(((List.finRange 204).drop (8*(t.val/8))).take 8) := by
  revert t; decide
theorem late_ok (t : Fin 204) : IOk true t :=
  of_decide_eq_true (List.all_eq_true.mp (lateBlocks ⟨t.val/8,by have h:=t.isLt; omega⟩) t (lateCover t))

private theorem intersections_ok (l : Bool) (e : EdgeId) : IOk l e := by
  cases l
  · exact early_ok e
  · exact late_ok e

private theorem path_pos (p : PathData) (hp : GOk p) : 0<p.length.val := hp.1

theorem axis_step (later : Bool) (e : EdgeId) {i : ℕ} (hi : i<(path later e).length.val) :
    axisStep (point (path later e) i) (point (path later e) (i+1)) := by
  let p:=path later e
  have g : GOk p := geometry_ok (pathIndex later e)
  exact g.2.1 ⟨i,lt_trans hi p.length.isLt⟩ hi

theorem dot_height (later : Bool) (e : EdgeId) {i : ℕ} (hi : i≤(path later e).length.val) :
    signedDot (path later e).sign (point (path later e) i)=
      signedDot (path later e).sign (point (path later e) 0)+(i:ℤ) := by
  let p:=path later e
  have g : GOk p := geometry_ok (pathIndex later e)
  exact g.2.2 ⟨i,lt_of_le_of_lt hi p.length.isLt⟩ hi

theorem pair_eq_squares (later : Bool) (f : FaceId) : pair later f = unionCells (squares later f) := by
  cases later
  · exact R148WholeMacroFaces.whole_face_eq_squares f
  · exact BingMacroFourFaceCarriers.whole_face_eq_squares f

theorem whole_edge_eq_segments (later : Bool) (e : EdgeId) :
    edgeBody later e=cellSet (point (path later e)) (path later e).length.val := by
  let hs := intersections_ok later e
  rw [edgeBody,pair_eq_squares,pair_eq_squares]
  exact union_inter _ _ _ hs.1 hs.2.1 hs.2.2

private theorem pair_eq (l : Bool) (f : FaceId) : pair l f=
    macroCarrier (0,(faceState f).1) (stage l) ∩ body l (side f) := by cases l <;> rfl

private theorem zeroCarry : Coloured.Kernel.carryVector 18=(0:Z4) := by decide

theorem root_mem {l : Bool} {e : EdgeId} {x : R4} (h : x∈edgeBody l e) :
    x∈macroCarrier (0,colour e) (stage l) := by
  have hh : x∈pair l (first e) := h.1
  rw [pair_eq] at hh
  exact hh.1

theorem edge_eq_three (l : Bool) (e : EdgeId) : edgeBody l e={x | ∀p∈labels e,x∈body l p} := by
  ext x
  rw [edgeBody,pair_eq,pair_eq,(label_ok e).1]
  simp [labels,colour,body,side,zeroCarry,and_assoc,and_left_comm,and_comm]

def initial (l : Bool) (e : EdgeId) : Z4 := point (path l e) 0
def terminal (l : Bool) (e : EdgeId) : Z4 := point (path l e) (path l e).length.val
def lower (l : Bool) (e : EdgeId) : ℝ := (signedDot (path l e).sign (initial l e):ℝ)
def upper (l : Bool) (e : EdgeId) : ℝ := lower l e + ((path l e).length.val:ℝ)

theorem lower_lt_upper (l : Bool) (e : EdgeId) : lower l e<upper l e := by
  have hn : 0<(path l e).length.val := (geometry_ok (pathIndex l e)).1
  have h : (0:ℝ)<((path l e).length.val:ℝ) := by exact_mod_cast hn
  unfold upper
  linarith

theorem actual_edge_chart (l : Bool) (e : EdgeId) :
    IsPLHomeomorphOn (sweep (path l e).sign) (edgeBody l e) (Icc (lower l e) (upper l e)) := by
  rw [whole_edge_eq_segments]
  exact signed_chain_chart _ _ (geometry_ok (pathIndex l e)).1 _
    (fun _ hi => axis_step l e hi) (fun _ hi => dot_height l e hi)

theorem sweep_endpoints (l : Bool) (e : EdgeId) :
    sweep (path l e).sign (latticeVec (initial l e))=lower l e ∧
    sweep (path l e).sign (latticeVec (terminal l e))=upper l e := by
  refine ⟨sweep_lattice _ _,?_⟩
  rw [sweep_lattice]
  change (signedDot (path l e).sign (point (path l e) (path l e).length.val) : ℝ) =
    (signedDot (path l e).sign (point (path l e) 0) : ℝ) + ((path l e).length.val : ℝ)
  rw [dot_height l e (i := (path l e).length.val) le_rfl]
  push_cast <;> rfl

theorem actual_edge_isPLBall (l : Bool) (e : EdgeId) : IsPLBall 1 (edgeBody l e) :=
  (isPLBall_Icc (lower_lt_upper l e)).of_isPLHomeomorphOn (actual_edge_chart l e).symm

theorem physical_edge_isPLBall (l : Bool) (e : EdgeId) : IsPLBall 1 (physicalProjection '' edgeBody l e) := by
  have h := actual_edge_isPLBall l e
  have hi : InjOn physicalProjection (edgeBody l e) := physicalProjection_injOn_surface.mono
    (fun _ hx => macroCarrier_subset_surface (valid_zero (colour e)) (stage l) (root_mem hx))
  have hg : IsPiecewiseAffineOn physicalProjection (univ : Set R4) :=
    isPiecewiseAffineOn_of_affine physicalProjection.toAffineMap isOpen_univ
  exact h.of_isPLHomeomorphOn (isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn h.isPolyhedron
    (hg.mono_of_isPolyhedron h.isPolyhedron (subset_univ _)) hi.bijOn_image)

end RauzyN4.R148ActualWholeMacroEdges

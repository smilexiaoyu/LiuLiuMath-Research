import RauzyN4.OriginalMarkedCarrierSeamOrder

noncomputable section
namespace RauzyN4.PunctureGeometry.CompleteHitTower.SeamOrder
open Coloured.Common.Cofaces.Faces.Finite
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def plans00 : List Plan := [
  { row := known_0280, ordered := [(22,![0,1,0,-1]),(32,![0,0,1,-1]),(37,![0,0,0,0])], cyclic := true, pairs := [{ row := known_0175, shift := ![0,0,1,-1], arc := 60, endpoint := 0 },{ row := known_0278, shift := ![0,0,0,0], arc := 67, endpoint := 1 },{ row := known_0130, shift := ![0,0,0,0], arc := 66, endpoint := 0 }] },
  { row := known_0282, ordered := [(22,![0,1,-1,0]),(32,![0,0,0,0]),(34,![0,0,0,0])], cyclic := false, pairs := [{ row := known_0175, shift := ![0,0,0,0], arc := 60, endpoint := 1 },{ row := known_0281, shift := ![0,0,0,0], arc := 0, endpoint := 0 },{ row := known_0137, shift := ![0,0,0,0], arc := 64, endpoint := 1 }] },
  { row := known_0287, ordered := [(25,![0,1,0,-1]),(22,![0,1,0,-1]),(34,![0,0,0,0])], cyclic := false, pairs := [{ row := known_0191, shift := ![0,1,0,-1], arc := 50, endpoint := 0 },{ row := known_0286, shift := ![0,0,0,0], arc := 0, endpoint := 0 },{ row := known_0277, shift := ![0,0,0,0], arc := 62, endpoint := 1 }] },
  { row := known_0289, ordered := [(22,![0,0,1,-1]),(25,![0,0,1,-1]),(27,![0,0,0,0])], cyclic := false, pairs := [{ row := known_0191, shift := ![0,0,1,-1], arc := 50, endpoint := 0 },{ row := known_0284, shift := ![0,0,0,0], arc := 0, endpoint := 0 },{ row := known_0127, shift := ![0,0,0,0], arc := 45, endpoint := 1 }] },
  { row := known_0290, ordered := [(27,![0,1,-1,0]),(25,![0,1,0,-1]),(22,![0,1,0,-1]),(34,![0,0,0,0])], cyclic := false, pairs := [{ row := known_0127, shift := ![0,1,-1,0], arc := 45, endpoint := 1 },{ row := known_0284, shift := ![0,1,-1,0], arc := 0, endpoint := 0 },{ row := known_0283, shift := ![0,0,0,0], arc := 0, endpoint := 0 },{ row := known_0191, shift := ![0,1,0,-1], arc := 50, endpoint := 0 },{ row := known_0286, shift := ![0,0,0,0], arc := 0, endpoint := 0 },{ row := known_0277, shift := ![0,0,0,0], arc := 62, endpoint := 1 }] },
  { row := known_0294, ordered := [(27,![0,1,-1,0]),(22,![0,1,-1,0]),(32,![0,0,0,0])], cyclic := false, pairs := [{ row := known_0293, shift := ![0,1,-1,0], arc := 51, endpoint := 0 },{ row := known_0291, shift := ![0,0,0,0], arc := 0, endpoint := 0 },{ row := known_0175, shift := ![0,0,0,0], arc := 60, endpoint := 1 }] },
  { row := known_0296, ordered := [(27,![0,1,-1,0]),(22,![0,1,-1,0]),(32,![0,0,0,0]),(34,![0,0,0,0])], cyclic := false, pairs := [{ row := known_0293, shift := ![0,1,-1,0], arc := 51, endpoint := 0 },{ row := known_0291, shift := ![0,0,0,0], arc := 0, endpoint := 0 },{ row := known_0283, shift := ![0,0,0,0], arc := 0, endpoint := 0 },{ row := known_0175, shift := ![0,0,0,0], arc := 60, endpoint := 1 },{ row := known_0281, shift := ![0,0,0,0], arc := 0, endpoint := 0 },{ row := known_0137, shift := ![0,0,0,0], arc := 64, endpoint := 1 }] },
  { row := known_0297, ordered := [(22,![0,0,0,0]),(25,![0,0,0,0]),(27,![0,0,0,0])], cyclic := true, pairs := [{ row := known_0191, shift := ![0,0,0,0], arc := 50, endpoint := 1 },{ row := known_0293, shift := ![0,0,0,0], arc := 51, endpoint := 1 },{ row := known_0132, shift := ![0,0,0,0], arc := 55, endpoint := 1 }] },
  { row := known_0308, ordered := [(30,![0,0,1,-1]),(36,![0,0,0,0]),(37,![0,0,0,0])], cyclic := false, pairs := [{ row := known_0103, shift := ![0,0,0,0], arc := 65, endpoint := 0 },{ row := known_0307, shift := ![0,0,0,0], arc := 0, endpoint := 0 },{ row := known_0303, shift := ![0,0,0,0], arc := 67, endpoint := 1 }] },
  { row := known_0310, ordered := [(32,![0,0,1,-1]),(37,![0,0,0,0]),(36,![0,0,0,0])], cyclic := false, pairs := [{ row := known_0130, shift := ![0,0,0,0], arc := 66, endpoint := 0 },{ row := known_0309, shift := ![0,0,0,0], arc := 0, endpoint := 0 },{ row := known_0303, shift := ![0,0,0,0], arc := 67, endpoint := 1 }] }
]
theorem plans00_checked : ∀ D ∈ plans00, D.Checks := by decide +kernel
end RauzyN4.PunctureGeometry.CompleteHitTower.SeamOrder

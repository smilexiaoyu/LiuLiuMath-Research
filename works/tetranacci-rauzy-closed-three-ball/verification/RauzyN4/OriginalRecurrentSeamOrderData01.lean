import RauzyN4.OriginalMarkedCarrierSeamOrder

noncomputable section
namespace RauzyN4.PunctureGeometry.CompleteHitTower.SeamOrder
open Coloured.Common.Cofaces.Faces.Finite
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def plans01 : List Plan := [
  { row := known_0313, ordered := [(30,![0,0,0,0]),(32,![0,0,0,0]),(34,![0,0,0,0])], cyclic := false, pairs := [{ row := known_0311, shift := ![0,0,0,0], arc := 60, endpoint := 1 },{ row := known_0312, shift := ![0,0,0,0], arc := 0, endpoint := 0 },{ row := known_0137, shift := ![0,0,0,0], arc := 64, endpoint := 1 }] },
  { row := known_0315, ordered := [(31,![0,0,0,0]),(30,![0,0,0,0]),(32,![0,0,0,0])], cyclic := false, pairs := [{ row := known_0119, shift := ![0,0,0,0], arc := 59, endpoint := 0 },{ row := known_0314, shift := ![0,0,0,0], arc := 0, endpoint := 0 },{ row := known_0311, shift := ![0,0,0,0], arc := 60, endpoint := 1 }] },
  { row := known_0316, ordered := [(31,![0,0,0,0]),(34,![0,0,0,0]),(32,![0,0,0,0])], cyclic := false, pairs := [{ row := known_0298, shift := ![0,0,0,0], arc := 62, endpoint := 1 },{ row := known_0314, shift := ![0,0,0,0], arc := 0, endpoint := 0 },{ row := known_0137, shift := ![0,0,0,0], arc := 64, endpoint := 1 }] },
  { row := known_0317, ordered := [(30,![0,0,0,0]),(31,![0,0,0,0]),(34,![0,0,0,0])], cyclic := false, pairs := [{ row := known_0119, shift := ![0,0,0,0], arc := 59, endpoint := 0 },{ row := known_0312, shift := ![0,0,0,0], arc := 0, endpoint := 0 },{ row := known_0298, shift := ![0,0,0,0], arc := 62, endpoint := 1 }] },
  { row := known_0318, ordered := [(30,![0,0,0,0]),(31,![0,0,0,0]),(34,![0,0,0,0]),(32,![0,0,0,0])], cyclic := true, pairs := [{ row := known_0119, shift := ![0,0,0,0], arc := 59, endpoint := 0 },{ row := known_0312, shift := ![0,0,0,0], arc := 0, endpoint := 0 },{ row := known_0311, shift := ![0,0,0,0], arc := 60, endpoint := 1 },{ row := known_0298, shift := ![0,0,0,0], arc := 62, endpoint := 1 },{ row := known_0314, shift := ![0,0,0,0], arc := 0, endpoint := 0 },{ row := known_0137, shift := ![0,0,0,0], arc := 64, endpoint := 1 }] },
  { row := known_0320, ordered := [(30,![0,0,1,-1]),(32,![0,0,1,-1]),(37,![0,0,0,0])], cyclic := false, pairs := [{ row := known_0311, shift := ![0,0,1,-1], arc := 60, endpoint := 0 },{ row := known_0307, shift := ![0,0,0,0], arc := 0, endpoint := 0 },{ row := known_0130, shift := ![0,0,0,0], arc := 66, endpoint := 0 }] },
  { row := known_0321, ordered := [(30,![0,0,1,-1]),(32,![0,0,1,-1]),(37,![0,0,0,0]),(36,![0,0,0,0])], cyclic := true, pairs := [{ row := known_0311, shift := ![0,0,1,-1], arc := 60, endpoint := 0 },{ row := known_0307, shift := ![0,0,0,0], arc := 0, endpoint := 0 },{ row := known_0103, shift := ![0,0,0,0], arc := 65, endpoint := 0 },{ row := known_0130, shift := ![0,0,0,0], arc := 66, endpoint := 0 },{ row := known_0309, shift := ![0,0,0,0], arc := 0, endpoint := 0 },{ row := known_0303, shift := ![0,0,0,0], arc := 67, endpoint := 1 }] },
  { row := known_0328, ordered := [(10,![1,-1,0,0]),(25,![0,0,0,0]),(27,![0,0,0,0])], cyclic := false, pairs := [{ row := known_0326, shift := ![0,0,0,0], arc := 50, endpoint := 1 },{ row := known_0327, shift := ![0,0,0,0], arc := 0, endpoint := 0 },{ row := known_0132, shift := ![0,0,0,0], arc := 55, endpoint := 1 }] },
  { row := known_0330, ordered := [(13,![1,-1,0,0]),(10,![1,-1,0,0]),(25,![0,0,0,0])], cyclic := false, pairs := [{ row := known_0110, shift := ![1,-1,0,0], arc := 28, endpoint := 1 },{ row := known_0329, shift := ![0,0,0,0], arc := 0, endpoint := 0 },{ row := known_0326, shift := ![0,0,0,0], arc := 50, endpoint := 1 }] },
  { row := known_0332, ordered := [(10,![1,-1,0,0]),(13,![1,-1,0,0]),(27,![0,0,0,0])], cyclic := false, pairs := [{ row := known_0110, shift := ![1,-1,0,0], arc := 28, endpoint := 1 },{ row := known_0327, shift := ![0,0,0,0], arc := 0, endpoint := 0 },{ row := known_0322, shift := ![0,0,0,0], arc := 51, endpoint := 1 }] }
]
theorem plans01_checked : ∀ D ∈ plans01, D.Checks := by decide +kernel
end RauzyN4.PunctureGeometry.CompleteHitTower.SeamOrder

import RauzyN4.OriginalRootExclusiveCylinderCertificates

noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.ExactStrata.Seed
open Faces Faces.Finite
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def r00c0_inside_1 : Cells := [(6,![0,0,0,0])]
def r00c0_outside_1 : Cells := [(7,![0,0,0,0]),(19,![0,0,0,0]),(20,![0,0,0,0]),(35,![0,0,0,0])]
theorem r00c0_inside_1_exp : FullExpansion [(27,![-1,0,0,1])] 1 r00c0_inside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion [(27,![-1,0,0,1])] 0 [(27,![-1,0,0,1])]) (by decide +kernel)
theorem r00c0_outside_1_exp : FullExpansion ((rootCover 0).members.filter (fun e => decide (e ≠ (27,![-1,0,0,1])))) 1 r00c0_outside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion ((rootCover 0).members.filter (fun e => decide (e ≠ (27,![-1,0,0,1])))) 0 ((rootCover 0).members.filter (fun e => decide (e ≠ (27,![-1,0,0,1]))))) (by decide +kernel)

def r00c0_inside_2 : Cells := [(10,![0,0,0,0]),(11,![0,0,0,0]),(30,![0,0,0,0])]
def r00c0_outside_2 : Cells := [(10,![0,0,0,1]),(11,![0,0,0,1]),(12,![0,0,0,0]),(30,![0,0,0,1])]
theorem r00c0_inside_2_exp : FullExpansion [(27,![-1,0,0,1])] 2 r00c0_inside_2 :=
  FullExpansion.step r00c0_inside_1_exp (by decide +kernel)
theorem r00c0_outside_2_exp : FullExpansion ((rootCover 0).members.filter (fun e => decide (e ≠ (27,![-1,0,0,1])))) 2 r00c0_outside_2 :=
  FullExpansion.step r00c0_outside_1_exp (by decide +kernel)

def r00c0_inside_3 : Cells := [(22,![0,0,0,0]),(22,![0,0,0,1]),(23,![0,0,0,0])]
def r00c0_outside_3 : Cells := [(22,![0,0,1,-1]),(22,![0,0,1,0]),(23,![0,0,1,-1]),(24,![0,0,0,0])]
theorem r00c0_inside_3_exp : FullExpansion [(27,![-1,0,0,1])] 3 r00c0_inside_3 :=
  FullExpansion.step r00c0_inside_2_exp (by decide +kernel)
theorem r00c0_outside_3_exp : FullExpansion ((rootCover 0).members.filter (fun e => decide (e ≠ (27,![-1,0,0,1])))) 3 r00c0_outside_3 :=
  FullExpansion.step r00c0_outside_2_exp (by decide +kernel)

def r00c0_inside_4 : Cells := [(25,![-1,0,1,1]),(27,![-1,0,0,2]),(27,![-1,0,1,1]),(32,![-1,0,1,1]),(34,![-1,0,0,2]),(34,![-1,0,1,1]),(37,![-1,0,0,2]),(37,![-1,0,1,1])]
def r00c0_outside_4 : Cells := [(22,![-1,1,0,1]),(25,![-1,1,0,1]),(27,![-1,1,-1,2]),(27,![-1,1,0,1]),(32,![-1,1,0,1]),(34,![-1,1,-1,2]),(34,![-1,1,0,1]),(37,![-1,1,-1,2]),(37,![-1,1,0,1])]
theorem r00c0_inside_4_exp : FullExpansion [(27,![-1,0,0,1])] 4 r00c0_inside_4 :=
  FullExpansion.step r00c0_inside_3_exp (by decide +kernel)
theorem r00c0_outside_4_exp : FullExpansion ((rootCover 0).members.filter (fun e => decide (e ≠ (27,![-1,0,0,1])))) 4 r00c0_outside_4 :=
  FullExpansion.step r00c0_outside_3_exp (by decide +kernel)

theorem r00c0_exact : (exactStratum (rootCover 0).members [(27,![-1,0,0,1])]).Nonempty :=
  singleton_cylinder_exact 0 (27,![-1,0,0,1]) (by decide +kernel) 4 r00c0_inside_4 r00c0_outside_4 (27,![-1,0,0,2])
    r00c0_inside_4_exp r00c0_outside_4_exp (by decide +kernel) (by decide +kernel)

def r00c1_inside_1 : Cells := [(19,![0,0,0,0])]
def r00c1_outside_1 : Cells := [(6,![0,0,0,0]),(7,![0,0,0,0]),(20,![0,0,0,0]),(35,![0,0,0,0])]
theorem r00c1_inside_1_exp : FullExpansion [(34,![-1,0,0,1])] 1 r00c1_inside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion [(34,![-1,0,0,1])] 0 [(34,![-1,0,0,1])]) (by decide +kernel)
theorem r00c1_outside_1_exp : FullExpansion ((rootCover 0).members.filter (fun e => decide (e ≠ (34,![-1,0,0,1])))) 1 r00c1_outside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion ((rootCover 0).members.filter (fun e => decide (e ≠ (34,![-1,0,0,1])))) 0 ((rootCover 0).members.filter (fun e => decide (e ≠ (34,![-1,0,0,1]))))) (by decide +kernel)

def r00c1_inside_2 : Cells := [(10,![0,0,0,1])]
def r00c1_outside_2 : Cells := [(10,![0,0,0,0]),(11,![0,0,0,0]),(11,![0,0,0,1]),(12,![0,0,0,0]),(30,![0,0,0,0]),(30,![0,0,0,1])]
theorem r00c1_inside_2_exp : FullExpansion [(34,![-1,0,0,1])] 2 r00c1_inside_2 :=
  FullExpansion.step r00c1_inside_1_exp (by decide +kernel)
theorem r00c1_outside_2_exp : FullExpansion ((rootCover 0).members.filter (fun e => decide (e ≠ (34,![-1,0,0,1])))) 2 r00c1_outside_2 :=
  FullExpansion.step r00c1_outside_1_exp (by decide +kernel)

def r00c1_inside_3 : Cells := [(22,![0,0,1,-1])]
def r00c1_outside_3 : Cells := [(22,![0,0,0,0]),(22,![0,0,0,1]),(22,![0,0,1,0]),(23,![0,0,0,0]),(23,![0,0,1,-1]),(24,![0,0,0,0])]
theorem r00c1_inside_3_exp : FullExpansion [(34,![-1,0,0,1])] 3 r00c1_inside_3 :=
  FullExpansion.step r00c1_inside_2_exp (by decide +kernel)
theorem r00c1_outside_3_exp : FullExpansion ((rootCover 0).members.filter (fun e => decide (e ≠ (34,![-1,0,0,1])))) 3 r00c1_outside_3 :=
  FullExpansion.step r00c1_outside_2_exp (by decide +kernel)

def r00c1_inside_4 : Cells := [(27,![-1,1,-1,2]),(34,![-1,1,-1,2]),(37,![-1,1,-1,2])]
def r00c1_outside_4 : Cells := [(22,![-1,1,0,1]),(25,![-1,0,1,1]),(25,![-1,1,0,1]),(27,![-1,0,0,2]),(27,![-1,0,1,1]),(27,![-1,1,0,1]),(32,![-1,0,1,1]),(32,![-1,1,0,1]),(34,![-1,0,0,2]),(34,![-1,0,1,1]),(34,![-1,1,0,1]),(37,![-1,0,0,2]),(37,![-1,0,1,1]),(37,![-1,1,0,1])]
theorem r00c1_inside_4_exp : FullExpansion [(34,![-1,0,0,1])] 4 r00c1_inside_4 :=
  FullExpansion.step r00c1_inside_3_exp (by decide +kernel)
theorem r00c1_outside_4_exp : FullExpansion ((rootCover 0).members.filter (fun e => decide (e ≠ (34,![-1,0,0,1])))) 4 r00c1_outside_4 :=
  FullExpansion.step r00c1_outside_3_exp (by decide +kernel)

theorem r00c1_exact : (exactStratum (rootCover 0).members [(34,![-1,0,0,1])]).Nonempty :=
  singleton_cylinder_exact 0 (34,![-1,0,0,1]) (by decide +kernel) 4 r00c1_inside_4 r00c1_outside_4 (34,![-1,1,-1,2])
    r00c1_inside_4_exp r00c1_outside_4_exp (by decide +kernel) (by decide +kernel)

def r00c2_inside_1 : Cells := [(7,![0,0,0,0]),(20,![0,0,0,0]),(35,![0,0,0,0])]
def r00c2_outside_1 : Cells := [(6,![0,0,0,0]),(19,![0,0,0,0])]
theorem r00c2_inside_1_exp : FullExpansion [(37,![-1,0,0,1])] 1 r00c2_inside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion [(37,![-1,0,0,1])] 0 [(37,![-1,0,0,1])]) (by decide +kernel)
theorem r00c2_outside_1_exp : FullExpansion ((rootCover 0).members.filter (fun e => decide (e ≠ (37,![-1,0,0,1])))) 1 r00c2_outside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion ((rootCover 0).members.filter (fun e => decide (e ≠ (37,![-1,0,0,1])))) 0 ((rootCover 0).members.filter (fun e => decide (e ≠ (37,![-1,0,0,1]))))) (by decide +kernel)

def r00c2_inside_2 : Cells := [(11,![0,0,0,1]),(12,![0,0,0,0]),(30,![0,0,0,1])]
def r00c2_outside_2 : Cells := [(10,![0,0,0,0]),(10,![0,0,0,1]),(11,![0,0,0,0]),(30,![0,0,0,0])]
theorem r00c2_inside_2_exp : FullExpansion [(37,![-1,0,0,1])] 2 r00c2_inside_2 :=
  FullExpansion.step r00c2_inside_1_exp (by decide +kernel)
theorem r00c2_outside_2_exp : FullExpansion ((rootCover 0).members.filter (fun e => decide (e ≠ (37,![-1,0,0,1])))) 2 r00c2_outside_2 :=
  FullExpansion.step r00c2_outside_1_exp (by decide +kernel)

def r00c2_inside_3 : Cells := [(22,![0,0,1,0]),(23,![0,0,1,-1]),(24,![0,0,0,0])]
def r00c2_outside_3 : Cells := [(22,![0,0,0,0]),(22,![0,0,0,1]),(22,![0,0,1,-1]),(23,![0,0,0,0])]
theorem r00c2_inside_3_exp : FullExpansion [(37,![-1,0,0,1])] 3 r00c2_inside_3 :=
  FullExpansion.step r00c2_inside_2_exp (by decide +kernel)
theorem r00c2_outside_3_exp : FullExpansion ((rootCover 0).members.filter (fun e => decide (e ≠ (37,![-1,0,0,1])))) 3 r00c2_outside_3 :=
  FullExpansion.step r00c2_outside_2_exp (by decide +kernel)

def r00c2_inside_4 : Cells := [(22,![-1,1,0,1]),(25,![-1,1,0,1]),(27,![-1,1,0,1]),(32,![-1,1,0,1]),(34,![-1,1,0,1]),(37,![-1,1,0,1])]
def r00c2_outside_4 : Cells := [(25,![-1,0,1,1]),(27,![-1,0,0,2]),(27,![-1,0,1,1]),(27,![-1,1,-1,2]),(32,![-1,0,1,1]),(34,![-1,0,0,2]),(34,![-1,0,1,1]),(34,![-1,1,-1,2]),(37,![-1,0,0,2]),(37,![-1,0,1,1]),(37,![-1,1,-1,2])]
theorem r00c2_inside_4_exp : FullExpansion [(37,![-1,0,0,1])] 4 r00c2_inside_4 :=
  FullExpansion.step r00c2_inside_3_exp (by decide +kernel)
theorem r00c2_outside_4_exp : FullExpansion ((rootCover 0).members.filter (fun e => decide (e ≠ (37,![-1,0,0,1])))) 4 r00c2_outside_4 :=
  FullExpansion.step r00c2_outside_3_exp (by decide +kernel)

theorem r00c2_exact : (exactStratum (rootCover 0).members [(37,![-1,0,0,1])]).Nonempty :=
  singleton_cylinder_exact 0 (37,![-1,0,0,1]) (by decide +kernel) 4 r00c2_inside_4 r00c2_outside_4 (34,![-1,1,0,1])
    r00c2_inside_4_exp r00c2_outside_4_exp (by decide +kernel) (by decide +kernel)

def r11c0_inside_1 : Cells := [(6,![0,0,-1,2])]
def r11c0_outside_1 : Cells := [(7,![0,0,-1,2]),(19,![0,0,-1,2]),(20,![0,0,-1,2]),(35,![0,0,-1,2])]
theorem r11c0_inside_1_exp : FullExpansion [(27,![0,0,0,0])] 1 r11c0_inside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion [(27,![0,0,0,0])] 0 [(27,![0,0,0,0])]) (by decide +kernel)
theorem r11c0_outside_1_exp : FullExpansion ((rootCover 11).members.filter (fun e => decide (e ≠ (27,![0,0,0,0])))) 1 r11c0_outside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion ((rootCover 11).members.filter (fun e => decide (e ≠ (27,![0,0,0,0])))) 0 ((rootCover 11).members.filter (fun e => decide (e ≠ (27,![0,0,0,0]))))) (by decide +kernel)

def r11c0_inside_2 : Cells := [(10,![0,-1,2,-1]),(11,![0,-1,2,-1]),(30,![0,-1,2,-1])]
def r11c0_outside_2 : Cells := [(10,![0,-1,2,0]),(11,![0,-1,2,0]),(12,![0,-1,2,-1]),(30,![0,-1,2,0])]
theorem r11c0_inside_2_exp : FullExpansion [(27,![0,0,0,0])] 2 r11c0_inside_2 :=
  FullExpansion.step r11c0_inside_1_exp (by decide +kernel)
theorem r11c0_outside_2_exp : FullExpansion ((rootCover 11).members.filter (fun e => decide (e ≠ (27,![0,0,0,0])))) 2 r11c0_outside_2 :=
  FullExpansion.step r11c0_outside_1_exp (by decide +kernel)

def r11c0_inside_3 : Cells := [(22,![-1,2,-1,0]),(22,![-1,2,-1,1]),(23,![-1,2,-1,0])]
def r11c0_outside_3 : Cells := [(22,![-1,2,0,-1]),(22,![-1,2,0,0]),(23,![-1,2,0,-1]),(24,![-1,2,-1,0])]
theorem r11c0_inside_3_exp : FullExpansion [(27,![0,0,0,0])] 3 r11c0_inside_3 :=
  FullExpansion.step r11c0_inside_2_exp (by decide +kernel)
theorem r11c0_outside_3_exp : FullExpansion ((rootCover 11).members.filter (fun e => decide (e ≠ (27,![0,0,0,0])))) 3 r11c0_outside_3 :=
  FullExpansion.step r11c0_outside_2_exp (by decide +kernel)

def r11c0_inside_4 : Cells := [(25,![1,-1,1,-1]),(27,![1,-1,0,0]),(27,![1,-1,1,-1]),(32,![1,-1,1,-1]),(34,![1,-1,0,0]),(34,![1,-1,1,-1]),(37,![1,-1,0,0]),(37,![1,-1,1,-1])]
def r11c0_outside_4 : Cells := [(22,![1,0,0,-1]),(25,![1,0,0,-1]),(27,![1,0,-1,0]),(27,![1,0,0,-1]),(32,![1,0,0,-1]),(34,![1,0,-1,0]),(34,![1,0,0,-1]),(37,![1,0,-1,0]),(37,![1,0,0,-1])]
theorem r11c0_inside_4_exp : FullExpansion [(27,![0,0,0,0])] 4 r11c0_inside_4 :=
  FullExpansion.step r11c0_inside_3_exp (by decide +kernel)
theorem r11c0_outside_4_exp : FullExpansion ((rootCover 11).members.filter (fun e => decide (e ≠ (27,![0,0,0,0])))) 4 r11c0_outside_4 :=
  FullExpansion.step r11c0_outside_3_exp (by decide +kernel)

theorem r11c0_exact : (exactStratum (rootCover 11).members [(27,![0,0,0,0])]).Nonempty :=
  singleton_cylinder_exact 11 (27,![0,0,0,0]) (by decide +kernel) 4 r11c0_inside_4 r11c0_outside_4 (27,![1,-1,0,0])
    r11c0_inside_4_exp r11c0_outside_4_exp (by decide +kernel) (by decide +kernel)

def r11c1_inside_1 : Cells := [(19,![0,0,-1,2])]
def r11c1_outside_1 : Cells := [(6,![0,0,-1,2]),(7,![0,0,-1,2]),(20,![0,0,-1,2]),(35,![0,0,-1,2])]
theorem r11c1_inside_1_exp : FullExpansion [(34,![0,0,0,0])] 1 r11c1_inside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion [(34,![0,0,0,0])] 0 [(34,![0,0,0,0])]) (by decide +kernel)
theorem r11c1_outside_1_exp : FullExpansion ((rootCover 11).members.filter (fun e => decide (e ≠ (34,![0,0,0,0])))) 1 r11c1_outside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion ((rootCover 11).members.filter (fun e => decide (e ≠ (34,![0,0,0,0])))) 0 ((rootCover 11).members.filter (fun e => decide (e ≠ (34,![0,0,0,0]))))) (by decide +kernel)

def r11c1_inside_2 : Cells := [(10,![0,-1,2,0])]
def r11c1_outside_2 : Cells := [(10,![0,-1,2,-1]),(11,![0,-1,2,-1]),(11,![0,-1,2,0]),(12,![0,-1,2,-1]),(30,![0,-1,2,-1]),(30,![0,-1,2,0])]
theorem r11c1_inside_2_exp : FullExpansion [(34,![0,0,0,0])] 2 r11c1_inside_2 :=
  FullExpansion.step r11c1_inside_1_exp (by decide +kernel)
theorem r11c1_outside_2_exp : FullExpansion ((rootCover 11).members.filter (fun e => decide (e ≠ (34,![0,0,0,0])))) 2 r11c1_outside_2 :=
  FullExpansion.step r11c1_outside_1_exp (by decide +kernel)

def r11c1_inside_3 : Cells := [(22,![-1,2,0,-1])]
def r11c1_outside_3 : Cells := [(22,![-1,2,-1,0]),(22,![-1,2,-1,1]),(22,![-1,2,0,0]),(23,![-1,2,-1,0]),(23,![-1,2,0,-1]),(24,![-1,2,-1,0])]
theorem r11c1_inside_3_exp : FullExpansion [(34,![0,0,0,0])] 3 r11c1_inside_3 :=
  FullExpansion.step r11c1_inside_2_exp (by decide +kernel)
theorem r11c1_outside_3_exp : FullExpansion ((rootCover 11).members.filter (fun e => decide (e ≠ (34,![0,0,0,0])))) 3 r11c1_outside_3 :=
  FullExpansion.step r11c1_outside_2_exp (by decide +kernel)

def r11c1_inside_4 : Cells := [(27,![1,0,-1,0]),(34,![1,0,-1,0]),(37,![1,0,-1,0])]
def r11c1_outside_4 : Cells := [(22,![1,0,0,-1]),(25,![1,-1,1,-1]),(25,![1,0,0,-1]),(27,![1,-1,0,0]),(27,![1,-1,1,-1]),(27,![1,0,0,-1]),(32,![1,-1,1,-1]),(32,![1,0,0,-1]),(34,![1,-1,0,0]),(34,![1,-1,1,-1]),(34,![1,0,0,-1]),(37,![1,-1,0,0]),(37,![1,-1,1,-1]),(37,![1,0,0,-1])]
theorem r11c1_inside_4_exp : FullExpansion [(34,![0,0,0,0])] 4 r11c1_inside_4 :=
  FullExpansion.step r11c1_inside_3_exp (by decide +kernel)
theorem r11c1_outside_4_exp : FullExpansion ((rootCover 11).members.filter (fun e => decide (e ≠ (34,![0,0,0,0])))) 4 r11c1_outside_4 :=
  FullExpansion.step r11c1_outside_3_exp (by decide +kernel)

theorem r11c1_exact : (exactStratum (rootCover 11).members [(34,![0,0,0,0])]).Nonempty :=
  singleton_cylinder_exact 11 (34,![0,0,0,0]) (by decide +kernel) 4 r11c1_inside_4 r11c1_outside_4 (34,![1,0,-1,0])
    r11c1_inside_4_exp r11c1_outside_4_exp (by decide +kernel) (by decide +kernel)

def r11c2_inside_1 : Cells := [(7,![0,0,-1,2]),(20,![0,0,-1,2]),(35,![0,0,-1,2])]
def r11c2_outside_1 : Cells := [(6,![0,0,-1,2]),(19,![0,0,-1,2])]
theorem r11c2_inside_1_exp : FullExpansion [(37,![0,0,0,0])] 1 r11c2_inside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion [(37,![0,0,0,0])] 0 [(37,![0,0,0,0])]) (by decide +kernel)
theorem r11c2_outside_1_exp : FullExpansion ((rootCover 11).members.filter (fun e => decide (e ≠ (37,![0,0,0,0])))) 1 r11c2_outside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion ((rootCover 11).members.filter (fun e => decide (e ≠ (37,![0,0,0,0])))) 0 ((rootCover 11).members.filter (fun e => decide (e ≠ (37,![0,0,0,0]))))) (by decide +kernel)

def r11c2_inside_2 : Cells := [(11,![0,-1,2,0]),(12,![0,-1,2,-1]),(30,![0,-1,2,0])]
def r11c2_outside_2 : Cells := [(10,![0,-1,2,-1]),(10,![0,-1,2,0]),(11,![0,-1,2,-1]),(30,![0,-1,2,-1])]
theorem r11c2_inside_2_exp : FullExpansion [(37,![0,0,0,0])] 2 r11c2_inside_2 :=
  FullExpansion.step r11c2_inside_1_exp (by decide +kernel)
theorem r11c2_outside_2_exp : FullExpansion ((rootCover 11).members.filter (fun e => decide (e ≠ (37,![0,0,0,0])))) 2 r11c2_outside_2 :=
  FullExpansion.step r11c2_outside_1_exp (by decide +kernel)

def r11c2_inside_3 : Cells := [(22,![-1,2,0,0]),(23,![-1,2,0,-1]),(24,![-1,2,-1,0])]
def r11c2_outside_3 : Cells := [(22,![-1,2,-1,0]),(22,![-1,2,-1,1]),(22,![-1,2,0,-1]),(23,![-1,2,-1,0])]
theorem r11c2_inside_3_exp : FullExpansion [(37,![0,0,0,0])] 3 r11c2_inside_3 :=
  FullExpansion.step r11c2_inside_2_exp (by decide +kernel)
theorem r11c2_outside_3_exp : FullExpansion ((rootCover 11).members.filter (fun e => decide (e ≠ (37,![0,0,0,0])))) 3 r11c2_outside_3 :=
  FullExpansion.step r11c2_outside_2_exp (by decide +kernel)

def r11c2_inside_4 : Cells := [(22,![1,0,0,-1]),(25,![1,0,0,-1]),(27,![1,0,0,-1]),(32,![1,0,0,-1]),(34,![1,0,0,-1]),(37,![1,0,0,-1])]
def r11c2_outside_4 : Cells := [(25,![1,-1,1,-1]),(27,![1,-1,0,0]),(27,![1,-1,1,-1]),(27,![1,0,-1,0]),(32,![1,-1,1,-1]),(34,![1,-1,0,0]),(34,![1,-1,1,-1]),(34,![1,0,-1,0]),(37,![1,-1,0,0]),(37,![1,-1,1,-1]),(37,![1,0,-1,0])]
theorem r11c2_inside_4_exp : FullExpansion [(37,![0,0,0,0])] 4 r11c2_inside_4 :=
  FullExpansion.step r11c2_inside_3_exp (by decide +kernel)
theorem r11c2_outside_4_exp : FullExpansion ((rootCover 11).members.filter (fun e => decide (e ≠ (37,![0,0,0,0])))) 4 r11c2_outside_4 :=
  FullExpansion.step r11c2_outside_3_exp (by decide +kernel)

theorem r11c2_exact : (exactStratum (rootCover 11).members [(37,![0,0,0,0])]).Nonempty :=
  singleton_cylinder_exact 11 (37,![0,0,0,0]) (by decide +kernel) 4 r11c2_inside_4 r11c2_outside_4 (34,![1,0,0,-1])
    r11c2_inside_4_exp r11c2_outside_4_exp (by decide +kernel) (by decide +kernel)

end RauzyN4.Coloured.Common.Cofaces.ExactStrata.Seed

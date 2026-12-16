import RauzyN4.OriginalRootExclusiveCylinderCertificates

noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.ExactStrata.Seed
open Faces Faces.Finite
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def r04c0_inside_1 : Cells := [(22,![-1,1,0,0])]
def r04c0_outside_1 : Cells := [(22,![-1,1,0,1]),(23,![-1,1,0,0])]
theorem r04c0_inside_1_exp : FullExpansion [(10,![0,-1,1,0])] 1 r04c0_inside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion [(10,![0,-1,1,0])] 0 [(10,![0,-1,1,0])]) (by decide +kernel)
theorem r04c0_outside_1_exp : FullExpansion ((rootCover 4).members.filter (fun e => decide (e ≠ (10,![0,-1,1,0])))) 1 r04c0_outside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion ((rootCover 4).members.filter (fun e => decide (e ≠ (10,![0,-1,1,0])))) 0 ((rootCover 4).members.filter (fun e => decide (e ≠ (10,![0,-1,1,0]))))) (by decide +kernel)

def r04c0_inside_2 : Cells := [(27,![0,0,0,0]),(34,![0,0,0,0]),(37,![0,0,0,0])]
def r04c0_outside_2 : Cells := [(25,![0,0,1,-1]),(27,![0,0,1,-1]),(32,![0,0,1,-1]),(34,![0,0,1,-1]),(37,![0,0,1,-1])]
theorem r04c0_inside_2_exp : FullExpansion [(10,![0,-1,1,0])] 2 r04c0_inside_2 :=
  FullExpansion.step r04c0_inside_1_exp (by decide +kernel)
theorem r04c0_outside_2_exp : FullExpansion ((rootCover 4).members.filter (fun e => decide (e ≠ (10,![0,-1,1,0])))) 2 r04c0_outside_2 :=
  FullExpansion.step r04c0_outside_1_exp (by decide +kernel)

theorem r04c0_exact : (exactStratum (rootCover 4).members [(10,![0,-1,1,0])]).Nonempty :=
  singleton_cylinder_exact 4 (10,![0,-1,1,0]) (by decide +kernel) 2 r04c0_inside_2 r04c0_outside_2 (34,![0,0,0,0])
    r04c0_inside_2_exp r04c0_outside_2_exp (by decide +kernel) (by decide +kernel)

def r04c1_inside_1 : Cells := [(23,![-1,1,0,0])]
def r04c1_outside_1 : Cells := [(22,![-1,1,0,0]),(22,![-1,1,0,1])]
theorem r04c1_inside_1_exp : FullExpansion [(11,![0,-1,1,0])] 1 r04c1_inside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion [(11,![0,-1,1,0])] 0 [(11,![0,-1,1,0])]) (by decide +kernel)
theorem r04c1_outside_1_exp : FullExpansion ((rootCover 4).members.filter (fun e => decide (e ≠ (11,![0,-1,1,0])))) 1 r04c1_outside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion ((rootCover 4).members.filter (fun e => decide (e ≠ (11,![0,-1,1,0])))) 0 ((rootCover 4).members.filter (fun e => decide (e ≠ (11,![0,-1,1,0]))))) (by decide +kernel)

def r04c1_inside_2 : Cells := [(25,![0,0,1,-1]),(32,![0,0,1,-1])]
def r04c1_outside_2 : Cells := [(27,![0,0,0,0]),(27,![0,0,1,-1]),(34,![0,0,0,0]),(34,![0,0,1,-1]),(37,![0,0,0,0]),(37,![0,0,1,-1])]
theorem r04c1_inside_2_exp : FullExpansion [(11,![0,-1,1,0])] 2 r04c1_inside_2 :=
  FullExpansion.step r04c1_inside_1_exp (by decide +kernel)
theorem r04c1_outside_2_exp : FullExpansion ((rootCover 4).members.filter (fun e => decide (e ≠ (11,![0,-1,1,0])))) 2 r04c1_outside_2 :=
  FullExpansion.step r04c1_outside_1_exp (by decide +kernel)

def r04c1_inside_3 : Cells := [(13,![0,0,-1,2]),(14,![0,0,-1,2]),(31,![0,0,-1,2]),(36,![0,0,-1,2])]
def r04c1_outside_3 : Cells := [(6,![0,0,-1,2]),(6,![0,1,-2,2]),(7,![0,0,-1,2]),(7,![0,1,-2,2]),(19,![0,0,-1,2]),(19,![0,1,-2,2]),(20,![0,0,-1,2]),(20,![0,1,-2,2]),(35,![0,0,-1,2]),(35,![0,1,-2,2])]
theorem r04c1_inside_3_exp : FullExpansion [(11,![0,-1,1,0])] 3 r04c1_inside_3 :=
  FullExpansion.step r04c1_inside_2_exp (by decide +kernel)
theorem r04c1_outside_3_exp : FullExpansion ((rootCover 4).members.filter (fun e => decide (e ≠ (11,![0,-1,1,0])))) 3 r04c1_outside_3 :=
  FullExpansion.step r04c1_outside_2_exp (by decide +kernel)

def r04c1_inside_4 : Cells := [(25,![0,-1,2,-1]),(25,![0,-1,2,0]),(26,![0,-1,2,-1]),(32,![0,-1,2,-1]),(32,![0,-1,2,0]),(33,![0,-1,2,-1])]
def r04c1_outside_4 : Cells := [(10,![0,-1,2,-1]),(10,![0,-1,2,0]),(10,![1,-2,2,-1]),(10,![1,-2,2,0]),(11,![0,-1,2,-1]),(11,![0,-1,2,0]),(11,![1,-2,2,-1]),(11,![1,-2,2,0]),(12,![0,-1,2,-1]),(12,![1,-2,2,-1]),(30,![0,-1,2,-1]),(30,![0,-1,2,0]),(30,![1,-2,2,-1]),(30,![1,-2,2,0])]
theorem r04c1_inside_4_exp : FullExpansion [(11,![0,-1,1,0])] 4 r04c1_inside_4 :=
  FullExpansion.step r04c1_inside_3_exp (by decide +kernel)
theorem r04c1_outside_4_exp : FullExpansion ((rootCover 4).members.filter (fun e => decide (e ≠ (11,![0,-1,1,0])))) 4 r04c1_outside_4 :=
  FullExpansion.step r04c1_outside_3_exp (by decide +kernel)

def r04c1_inside_5 : Cells := [(10,![-1,1,0,1]),(11,![-1,1,0,1]),(13,![-1,1,-1,2]),(13,![-1,1,0,1]),(14,![-1,1,-1,2]),(14,![-1,1,0,1]),(30,![-1,1,0,1]),(31,![-1,1,-1,2]),(31,![-1,1,0,1]),(36,![-1,1,-1,2]),(36,![-1,1,0,1])]
def r04c1_outside_5 : Cells := [(22,![-2,2,-1,2]),(22,![-2,2,-1,3]),(22,![-2,2,0,1]),(22,![-2,2,0,2]),(22,![-1,2,-1,0]),(22,![-1,2,-1,1]),(22,![-1,2,0,-1]),(22,![-1,2,0,0]),(23,![-2,2,-1,2]),(23,![-2,2,0,1]),(23,![-1,2,-1,0]),(23,![-1,2,0,-1]),(24,![-2,2,-1,2]),(24,![-1,2,-1,0])]
theorem r04c1_inside_5_exp : FullExpansion [(11,![0,-1,1,0])] 5 r04c1_inside_5 :=
  FullExpansion.step r04c1_inside_4_exp (by decide +kernel)
theorem r04c1_outside_5_exp : FullExpansion ((rootCover 4).members.filter (fun e => decide (e ≠ (11,![0,-1,1,0])))) 5 r04c1_outside_5 :=
  FullExpansion.step r04c1_outside_4_exp (by decide +kernel)

theorem r04c1_exact : (exactStratum (rootCover 4).members [(11,![0,-1,1,0])]).Nonempty :=
  singleton_cylinder_exact 4 (11,![0,-1,1,0]) (by decide +kernel) 5 r04c1_inside_5 r04c1_outside_5 (14,![-1,1,-1,2])
    r04c1_inside_5_exp r04c1_outside_5_exp (by decide +kernel) (by decide +kernel)

def r04c2_inside_1 : Cells := [(22,![-1,1,0,1])]
def r04c2_outside_1 : Cells := [(22,![-1,1,0,0]),(23,![-1,1,0,0])]
theorem r04c2_inside_1_exp : FullExpansion [(30,![0,-1,1,0])] 1 r04c2_inside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion [(30,![0,-1,1,0])] 0 [(30,![0,-1,1,0])]) (by decide +kernel)
theorem r04c2_outside_1_exp : FullExpansion ((rootCover 4).members.filter (fun e => decide (e ≠ (30,![0,-1,1,0])))) 1 r04c2_outside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion ((rootCover 4).members.filter (fun e => decide (e ≠ (30,![0,-1,1,0])))) 0 ((rootCover 4).members.filter (fun e => decide (e ≠ (30,![0,-1,1,0]))))) (by decide +kernel)

def r04c2_inside_2 : Cells := [(27,![0,0,1,-1]),(34,![0,0,1,-1]),(37,![0,0,1,-1])]
def r04c2_outside_2 : Cells := [(25,![0,0,1,-1]),(27,![0,0,0,0]),(32,![0,0,1,-1]),(34,![0,0,0,0]),(37,![0,0,0,0])]
theorem r04c2_inside_2_exp : FullExpansion [(30,![0,-1,1,0])] 2 r04c2_inside_2 :=
  FullExpansion.step r04c2_inside_1_exp (by decide +kernel)
theorem r04c2_outside_2_exp : FullExpansion ((rootCover 4).members.filter (fun e => decide (e ≠ (30,![0,-1,1,0])))) 2 r04c2_outside_2 :=
  FullExpansion.step r04c2_outside_1_exp (by decide +kernel)

def r04c2_inside_3 : Cells := [(6,![0,1,-2,2]),(7,![0,1,-2,2]),(19,![0,1,-2,2]),(20,![0,1,-2,2]),(35,![0,1,-2,2])]
def r04c2_outside_3 : Cells := [(6,![0,0,-1,2]),(7,![0,0,-1,2]),(13,![0,0,-1,2]),(14,![0,0,-1,2]),(19,![0,0,-1,2]),(20,![0,0,-1,2]),(31,![0,0,-1,2]),(35,![0,0,-1,2]),(36,![0,0,-1,2])]
theorem r04c2_inside_3_exp : FullExpansion [(30,![0,-1,1,0])] 3 r04c2_inside_3 :=
  FullExpansion.step r04c2_inside_2_exp (by decide +kernel)
theorem r04c2_outside_3_exp : FullExpansion ((rootCover 4).members.filter (fun e => decide (e ≠ (30,![0,-1,1,0])))) 3 r04c2_outside_3 :=
  FullExpansion.step r04c2_outside_2_exp (by decide +kernel)

theorem r04c2_exact : (exactStratum (rootCover 4).members [(30,![0,-1,1,0])]).Nonempty :=
  singleton_cylinder_exact 4 (30,![0,-1,1,0]) (by decide +kernel) 3 r04c2_inside_3 r04c2_outside_3 (35,![0,1,-2,2])
    r04c2_inside_3_exp r04c2_outside_3_exp (by decide +kernel) (by decide +kernel)

def r07c0_inside_1 : Cells := [(22,![0,0,0,0])]
def r07c0_outside_1 : Cells := [(22,![0,0,0,1]),(23,![0,0,0,0])]
theorem r07c0_inside_1_exp : FullExpansion [(10,![0,0,0,0])] 1 r07c0_inside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion [(10,![0,0,0,0])] 0 [(10,![0,0,0,0])]) (by decide +kernel)
theorem r07c0_outside_1_exp : FullExpansion ((rootCover 7).members.filter (fun e => decide (e ≠ (10,![0,0,0,0])))) 1 r07c0_outside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion ((rootCover 7).members.filter (fun e => decide (e ≠ (10,![0,0,0,0])))) 0 ((rootCover 7).members.filter (fun e => decide (e ≠ (10,![0,0,0,0]))))) (by decide +kernel)

def r07c0_inside_2 : Cells := [(27,![-1,0,0,2]),(34,![-1,0,0,2]),(37,![-1,0,0,2])]
def r07c0_outside_2 : Cells := [(25,![-1,0,1,1]),(27,![-1,0,1,1]),(32,![-1,0,1,1]),(34,![-1,0,1,1]),(37,![-1,0,1,1])]
theorem r07c0_inside_2_exp : FullExpansion [(10,![0,0,0,0])] 2 r07c0_inside_2 :=
  FullExpansion.step r07c0_inside_1_exp (by decide +kernel)
theorem r07c0_outside_2_exp : FullExpansion ((rootCover 7).members.filter (fun e => decide (e ≠ (10,![0,0,0,0])))) 2 r07c0_outside_2 :=
  FullExpansion.step r07c0_outside_1_exp (by decide +kernel)

theorem r07c0_exact : (exactStratum (rootCover 7).members [(10,![0,0,0,0])]).Nonempty :=
  singleton_cylinder_exact 7 (10,![0,0,0,0]) (by decide +kernel) 2 r07c0_inside_2 r07c0_outside_2 (34,![-1,0,0,2])
    r07c0_inside_2_exp r07c0_outside_2_exp (by decide +kernel) (by decide +kernel)

def r07c1_inside_1 : Cells := [(23,![0,0,0,0])]
def r07c1_outside_1 : Cells := [(22,![0,0,0,0]),(22,![0,0,0,1])]
theorem r07c1_inside_1_exp : FullExpansion [(11,![0,0,0,0])] 1 r07c1_inside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion [(11,![0,0,0,0])] 0 [(11,![0,0,0,0])]) (by decide +kernel)
theorem r07c1_outside_1_exp : FullExpansion ((rootCover 7).members.filter (fun e => decide (e ≠ (11,![0,0,0,0])))) 1 r07c1_outside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion ((rootCover 7).members.filter (fun e => decide (e ≠ (11,![0,0,0,0])))) 0 ((rootCover 7).members.filter (fun e => decide (e ≠ (11,![0,0,0,0]))))) (by decide +kernel)

def r07c1_inside_2 : Cells := [(25,![-1,0,1,1]),(32,![-1,0,1,1])]
def r07c1_outside_2 : Cells := [(27,![-1,0,0,2]),(27,![-1,0,1,1]),(34,![-1,0,0,2]),(34,![-1,0,1,1]),(37,![-1,0,0,2]),(37,![-1,0,1,1])]
theorem r07c1_inside_2_exp : FullExpansion [(11,![0,0,0,0])] 2 r07c1_inside_2 :=
  FullExpansion.step r07c1_inside_1_exp (by decide +kernel)
theorem r07c1_outside_2_exp : FullExpansion ((rootCover 7).members.filter (fun e => decide (e ≠ (11,![0,0,0,0])))) 2 r07c1_outside_2 :=
  FullExpansion.step r07c1_outside_1_exp (by decide +kernel)

def r07c1_inside_3 : Cells := [(13,![0,0,1,-1]),(14,![0,0,1,-1]),(31,![0,0,1,-1]),(36,![0,0,1,-1])]
def r07c1_outside_3 : Cells := [(6,![0,0,1,-1]),(6,![0,1,0,-1]),(7,![0,0,1,-1]),(7,![0,1,0,-1]),(19,![0,0,1,-1]),(19,![0,1,0,-1]),(20,![0,0,1,-1]),(20,![0,1,0,-1]),(35,![0,0,1,-1]),(35,![0,1,0,-1])]
theorem r07c1_inside_3_exp : FullExpansion [(11,![0,0,0,0])] 3 r07c1_inside_3 :=
  FullExpansion.step r07c1_inside_2_exp (by decide +kernel)
theorem r07c1_outside_3_exp : FullExpansion ((rootCover 7).members.filter (fun e => decide (e ≠ (11,![0,0,0,0])))) 3 r07c1_outside_3 :=
  FullExpansion.step r07c1_outside_2_exp (by decide +kernel)

def r07c1_inside_4 : Cells := [(25,![0,1,-1,0]),(25,![0,1,-1,1]),(26,![0,1,-1,0]),(32,![0,1,-1,0]),(32,![0,1,-1,1]),(33,![0,1,-1,0])]
def r07c1_outside_4 : Cells := [(10,![0,1,-1,0]),(10,![0,1,-1,1]),(10,![1,0,-1,0]),(10,![1,0,-1,1]),(11,![0,1,-1,0]),(11,![0,1,-1,1]),(11,![1,0,-1,0]),(11,![1,0,-1,1]),(12,![0,1,-1,0]),(12,![1,0,-1,0]),(30,![0,1,-1,0]),(30,![0,1,-1,1]),(30,![1,0,-1,0]),(30,![1,0,-1,1])]
theorem r07c1_inside_4_exp : FullExpansion [(11,![0,0,0,0])] 4 r07c1_inside_4 :=
  FullExpansion.step r07c1_inside_3_exp (by decide +kernel)
theorem r07c1_outside_4_exp : FullExpansion ((rootCover 7).members.filter (fun e => decide (e ≠ (11,![0,0,0,0])))) 4 r07c1_outside_4 :=
  FullExpansion.step r07c1_outside_3_exp (by decide +kernel)

def r07c1_inside_5 : Cells := [(10,![1,-2,1,1]),(11,![1,-2,1,1]),(13,![1,-2,0,2]),(13,![1,-2,1,1]),(14,![1,-2,0,2]),(14,![1,-2,1,1]),(30,![1,-2,1,1]),(31,![1,-2,0,2]),(31,![1,-2,1,1]),(36,![1,-2,0,2]),(36,![1,-2,1,1])]
def r07c1_outside_5 : Cells := [(22,![0,-1,0,2]),(22,![0,-1,0,3]),(22,![0,-1,1,1]),(22,![0,-1,1,2]),(22,![1,-1,0,0]),(22,![1,-1,0,1]),(22,![1,-1,1,-1]),(22,![1,-1,1,0]),(23,![0,-1,0,2]),(23,![0,-1,1,1]),(23,![1,-1,0,0]),(23,![1,-1,1,-1]),(24,![0,-1,0,2]),(24,![1,-1,0,0])]
theorem r07c1_inside_5_exp : FullExpansion [(11,![0,0,0,0])] 5 r07c1_inside_5 :=
  FullExpansion.step r07c1_inside_4_exp (by decide +kernel)
theorem r07c1_outside_5_exp : FullExpansion ((rootCover 7).members.filter (fun e => decide (e ≠ (11,![0,0,0,0])))) 5 r07c1_outside_5 :=
  FullExpansion.step r07c1_outside_4_exp (by decide +kernel)

theorem r07c1_exact : (exactStratum (rootCover 7).members [(11,![0,0,0,0])]).Nonempty :=
  singleton_cylinder_exact 7 (11,![0,0,0,0]) (by decide +kernel) 5 r07c1_inside_5 r07c1_outside_5 (14,![1,-2,0,2])
    r07c1_inside_5_exp r07c1_outside_5_exp (by decide +kernel) (by decide +kernel)

def r07c2_inside_1 : Cells := [(22,![0,0,0,1])]
def r07c2_outside_1 : Cells := [(22,![0,0,0,0]),(23,![0,0,0,0])]
theorem r07c2_inside_1_exp : FullExpansion [(30,![0,0,0,0])] 1 r07c2_inside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion [(30,![0,0,0,0])] 0 [(30,![0,0,0,0])]) (by decide +kernel)
theorem r07c2_outside_1_exp : FullExpansion ((rootCover 7).members.filter (fun e => decide (e ≠ (30,![0,0,0,0])))) 1 r07c2_outside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion ((rootCover 7).members.filter (fun e => decide (e ≠ (30,![0,0,0,0])))) 0 ((rootCover 7).members.filter (fun e => decide (e ≠ (30,![0,0,0,0]))))) (by decide +kernel)

def r07c2_inside_2 : Cells := [(27,![-1,0,1,1]),(34,![-1,0,1,1]),(37,![-1,0,1,1])]
def r07c2_outside_2 : Cells := [(25,![-1,0,1,1]),(27,![-1,0,0,2]),(32,![-1,0,1,1]),(34,![-1,0,0,2]),(37,![-1,0,0,2])]
theorem r07c2_inside_2_exp : FullExpansion [(30,![0,0,0,0])] 2 r07c2_inside_2 :=
  FullExpansion.step r07c2_inside_1_exp (by decide +kernel)
theorem r07c2_outside_2_exp : FullExpansion ((rootCover 7).members.filter (fun e => decide (e ≠ (30,![0,0,0,0])))) 2 r07c2_outside_2 :=
  FullExpansion.step r07c2_outside_1_exp (by decide +kernel)

def r07c2_inside_3 : Cells := [(6,![0,1,0,-1]),(7,![0,1,0,-1]),(19,![0,1,0,-1]),(20,![0,1,0,-1]),(35,![0,1,0,-1])]
def r07c2_outside_3 : Cells := [(6,![0,0,1,-1]),(7,![0,0,1,-1]),(13,![0,0,1,-1]),(14,![0,0,1,-1]),(19,![0,0,1,-1]),(20,![0,0,1,-1]),(31,![0,0,1,-1]),(35,![0,0,1,-1]),(36,![0,0,1,-1])]
theorem r07c2_inside_3_exp : FullExpansion [(30,![0,0,0,0])] 3 r07c2_inside_3 :=
  FullExpansion.step r07c2_inside_2_exp (by decide +kernel)
theorem r07c2_outside_3_exp : FullExpansion ((rootCover 7).members.filter (fun e => decide (e ≠ (30,![0,0,0,0])))) 3 r07c2_outside_3 :=
  FullExpansion.step r07c2_outside_2_exp (by decide +kernel)

theorem r07c2_exact : (exactStratum (rootCover 7).members [(30,![0,0,0,0])]).Nonempty :=
  singleton_cylinder_exact 7 (30,![0,0,0,0]) (by decide +kernel) 3 r07c2_inside_3 r07c2_outside_3 (35,![0,1,0,-1])
    r07c2_inside_3_exp r07c2_outside_3_exp (by decide +kernel) (by decide +kernel)

end RauzyN4.Coloured.Common.Cofaces.ExactStrata.Seed

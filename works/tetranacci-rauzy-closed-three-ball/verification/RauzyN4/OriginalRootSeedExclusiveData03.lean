import RauzyN4.OriginalRootExclusiveCylinderCertificates

noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.ExactStrata.Seed
open Faces Faces.Finite
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def r03c0_inside_1 : Cells := [(25,![-1,0,1,0]),(32,![-1,0,1,0])]
def r03c0_outside_1 : Cells := [(25,![-1,0,1,1]),(26,![-1,0,1,0]),(32,![-1,0,1,1]),(33,![-1,0,1,0])]
theorem r03c0_inside_1_exp : FullExpansion [(13,![0,-1,0,1])] 1 r03c0_inside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion [(13,![0,-1,0,1])] 0 [(13,![0,-1,0,1])]) (by decide +kernel)
theorem r03c0_outside_1_exp : FullExpansion ((rootCover 3).members.filter (fun e => decide (e ≠ (13,![0,-1,0,1])))) 1 r03c0_outside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion ((rootCover 3).members.filter (fun e => decide (e ≠ (13,![0,-1,0,1])))) 0 ((rootCover 3).members.filter (fun e => decide (e ≠ (13,![0,-1,0,1]))))) (by decide +kernel)

def r03c0_inside_2 : Cells := [(13,![0,0,0,0]),(14,![0,0,0,0]),(31,![0,0,0,0]),(36,![0,0,0,0])]
def r03c0_outside_2 : Cells := [(10,![0,0,1,-1]),(11,![0,0,1,-1]),(13,![0,0,1,-1]),(14,![0,0,1,-1]),(30,![0,0,1,-1]),(31,![0,0,1,-1]),(36,![0,0,1,-1])]
theorem r03c0_inside_2_exp : FullExpansion [(13,![0,-1,0,1])] 2 r03c0_inside_2 :=
  FullExpansion.step r03c0_inside_1_exp (by decide +kernel)
theorem r03c0_outside_2_exp : FullExpansion ((rootCover 3).members.filter (fun e => decide (e ≠ (13,![0,-1,0,1])))) 2 r03c0_outside_2 :=
  FullExpansion.step r03c0_outside_1_exp (by decide +kernel)

theorem r03c0_exact : (exactStratum (rootCover 3).members [(13,![0,-1,0,1])]).Nonempty :=
  singleton_cylinder_exact 3 (13,![0,-1,0,1]) (by decide +kernel) 2 r03c0_inside_2 r03c0_outside_2 (31,![0,0,0,0])
    r03c0_inside_2_exp r03c0_outside_2_exp (by decide +kernel) (by decide +kernel)

def r03c1_inside_1 : Cells := [(26,![-1,0,1,0]),(33,![-1,0,1,0])]
def r03c1_outside_1 : Cells := [(25,![-1,0,1,0]),(25,![-1,0,1,1]),(32,![-1,0,1,0]),(32,![-1,0,1,1])]
theorem r03c1_inside_1_exp : FullExpansion [(14,![0,-1,0,1])] 1 r03c1_inside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion [(14,![0,-1,0,1])] 0 [(14,![0,-1,0,1])]) (by decide +kernel)
theorem r03c1_outside_1_exp : FullExpansion ((rootCover 3).members.filter (fun e => decide (e ≠ (14,![0,-1,0,1])))) 1 r03c1_outside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion ((rootCover 3).members.filter (fun e => decide (e ≠ (14,![0,-1,0,1])))) 0 ((rootCover 3).members.filter (fun e => decide (e ≠ (14,![0,-1,0,1]))))) (by decide +kernel)

def r03c1_inside_2 : Cells := [(10,![0,0,1,-1]),(11,![0,0,1,-1]),(30,![0,0,1,-1])]
def r03c1_outside_2 : Cells := [(13,![0,0,0,0]),(13,![0,0,1,-1]),(14,![0,0,0,0]),(14,![0,0,1,-1]),(31,![0,0,0,0]),(31,![0,0,1,-1]),(36,![0,0,0,0]),(36,![0,0,1,-1])]
theorem r03c1_inside_2_exp : FullExpansion [(14,![0,-1,0,1])] 2 r03c1_inside_2 :=
  FullExpansion.step r03c1_inside_1_exp (by decide +kernel)
theorem r03c1_outside_2_exp : FullExpansion ((rootCover 3).members.filter (fun e => decide (e ≠ (14,![0,-1,0,1])))) 2 r03c1_outside_2 :=
  FullExpansion.step r03c1_outside_1_exp (by decide +kernel)

def r03c1_inside_3 : Cells := [(22,![0,1,-1,0]),(22,![0,1,-1,1]),(23,![0,1,-1,0])]
def r03c1_outside_3 : Cells := [(25,![0,0,0,0]),(25,![0,0,0,1]),(25,![0,1,-1,0]),(25,![0,1,-1,1]),(26,![0,0,0,0]),(26,![0,1,-1,0]),(32,![0,0,0,0]),(32,![0,0,0,1]),(32,![0,1,-1,0]),(32,![0,1,-1,1]),(33,![0,0,0,0]),(33,![0,1,-1,0])]
theorem r03c1_inside_3_exp : FullExpansion [(14,![0,-1,0,1])] 3 r03c1_inside_3 :=
  FullExpansion.step r03c1_inside_2_exp (by decide +kernel)
theorem r03c1_outside_3_exp : FullExpansion ((rootCover 3).members.filter (fun e => decide (e ≠ (14,![0,-1,0,1])))) 3 r03c1_outside_3 :=
  FullExpansion.step r03c1_outside_2_exp (by decide +kernel)

def r03c1_inside_4 : Cells := [(25,![0,-1,1,1]),(27,![0,-1,0,2]),(27,![0,-1,1,1]),(32,![0,-1,1,1]),(34,![0,-1,0,2]),(34,![0,-1,1,1]),(37,![0,-1,0,2]),(37,![0,-1,1,1])]
def r03c1_outside_4 : Cells := [(10,![0,-1,1,1]),(10,![1,-2,1,1]),(11,![0,-1,1,1]),(11,![1,-2,1,1]),(13,![0,-1,0,2]),(13,![0,-1,1,1]),(13,![1,-2,0,2]),(13,![1,-2,1,1]),(14,![0,-1,0,2]),(14,![0,-1,1,1]),(14,![1,-2,0,2]),(14,![1,-2,1,1]),(30,![0,-1,1,1]),(30,![1,-2,1,1]),(31,![0,-1,0,2]),(31,![0,-1,1,1]),(31,![1,-2,0,2]),(31,![1,-2,1,1]),(36,![0,-1,0,2]),(36,![0,-1,1,1]),(36,![1,-2,0,2]),(36,![1,-2,1,1])]
theorem r03c1_inside_4_exp : FullExpansion [(14,![0,-1,0,1])] 4 r03c1_inside_4 :=
  FullExpansion.step r03c1_inside_3_exp (by decide +kernel)
theorem r03c1_outside_4_exp : FullExpansion ((rootCover 3).members.filter (fun e => decide (e ≠ (14,![0,-1,0,1])))) 4 r03c1_outside_4 :=
  FullExpansion.step r03c1_outside_3_exp (by decide +kernel)

def r03c1_inside_5 : Cells := [(6,![-1,0,1,1]),(6,![-1,1,0,1]),(7,![-1,0,1,1]),(7,![-1,1,0,1]),(13,![-1,0,1,1]),(14,![-1,0,1,1]),(19,![-1,0,1,1]),(19,![-1,1,0,1]),(20,![-1,0,1,1]),(20,![-1,1,0,1]),(31,![-1,0,1,1]),(35,![-1,0,1,1]),(35,![-1,1,0,1]),(36,![-1,0,1,1])]
def r03c1_outside_5 : Cells := [(22,![-2,1,1,1]),(22,![-2,1,1,2]),(22,![-1,1,1,-1]),(22,![-1,1,1,0]),(23,![-2,1,1,1]),(23,![-1,1,1,-1]),(25,![-2,0,2,1]),(25,![-2,0,2,2]),(25,![-2,1,1,1]),(25,![-2,1,1,2]),(25,![-1,0,2,-1]),(25,![-1,0,2,0]),(25,![-1,1,1,-1]),(25,![-1,1,1,0]),(26,![-2,0,2,1]),(26,![-2,1,1,1]),(26,![-1,0,2,-1]),(26,![-1,1,1,-1]),(32,![-2,0,2,1]),(32,![-2,0,2,2]),(32,![-2,1,1,1]),(32,![-2,1,1,2]),(32,![-1,0,2,-1]),(32,![-1,0,2,0]),(32,![-1,1,1,-1]),(32,![-1,1,1,0]),(33,![-2,0,2,1]),(33,![-2,1,1,1]),(33,![-1,0,2,-1]),(33,![-1,1,1,-1])]
theorem r03c1_inside_5_exp : FullExpansion [(14,![0,-1,0,1])] 5 r03c1_inside_5 :=
  FullExpansion.step r03c1_inside_4_exp (by decide +kernel)
theorem r03c1_outside_5_exp : FullExpansion ((rootCover 3).members.filter (fun e => decide (e ≠ (14,![0,-1,0,1])))) 5 r03c1_outside_5 :=
  FullExpansion.step r03c1_outside_4_exp (by decide +kernel)

theorem r03c1_exact : (exactStratum (rootCover 3).members [(14,![0,-1,0,1])]).Nonempty :=
  singleton_cylinder_exact 3 (14,![0,-1,0,1]) (by decide +kernel) 5 r03c1_inside_5 r03c1_outside_5 (7,![-1,0,1,1])
    r03c1_inside_5_exp r03c1_outside_5_exp (by decide +kernel) (by decide +kernel)

def r03c2_inside_1 : Cells := [(25,![-1,0,1,1])]
def r03c2_outside_1 : Cells := [(25,![-1,0,1,0]),(26,![-1,0,1,0]),(32,![-1,0,1,0]),(32,![-1,0,1,1]),(33,![-1,0,1,0])]
theorem r03c2_inside_1_exp : FullExpansion [(31,![0,-1,0,1])] 1 r03c2_inside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion [(31,![0,-1,0,1])] 0 [(31,![0,-1,0,1])]) (by decide +kernel)
theorem r03c2_outside_1_exp : FullExpansion ((rootCover 3).members.filter (fun e => decide (e ≠ (31,![0,-1,0,1])))) 1 r03c2_outside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion ((rootCover 3).members.filter (fun e => decide (e ≠ (31,![0,-1,0,1])))) 0 ((rootCover 3).members.filter (fun e => decide (e ≠ (31,![0,-1,0,1]))))) (by decide +kernel)

def r03c2_inside_2 : Cells := [(13,![0,0,1,-1])]
def r03c2_outside_2 : Cells := [(10,![0,0,1,-1]),(11,![0,0,1,-1]),(13,![0,0,0,0]),(14,![0,0,0,0]),(14,![0,0,1,-1]),(30,![0,0,1,-1]),(31,![0,0,0,0]),(31,![0,0,1,-1]),(36,![0,0,0,0]),(36,![0,0,1,-1])]
theorem r03c2_inside_2_exp : FullExpansion [(31,![0,-1,0,1])] 2 r03c2_inside_2 :=
  FullExpansion.step r03c2_inside_1_exp (by decide +kernel)
theorem r03c2_outside_2_exp : FullExpansion ((rootCover 3).members.filter (fun e => decide (e ≠ (31,![0,-1,0,1])))) 2 r03c2_outside_2 :=
  FullExpansion.step r03c2_outside_1_exp (by decide +kernel)

def r03c2_inside_3 : Cells := [(25,![0,1,-1,0]),(32,![0,1,-1,0])]
def r03c2_outside_3 : Cells := [(22,![0,1,-1,0]),(22,![0,1,-1,1]),(23,![0,1,-1,0]),(25,![0,0,0,0]),(25,![0,0,0,1]),(25,![0,1,-1,1]),(26,![0,0,0,0]),(26,![0,1,-1,0]),(32,![0,0,0,0]),(32,![0,0,0,1]),(32,![0,1,-1,1]),(33,![0,0,0,0]),(33,![0,1,-1,0])]
theorem r03c2_inside_3_exp : FullExpansion [(31,![0,-1,0,1])] 3 r03c2_inside_3 :=
  FullExpansion.step r03c2_inside_2_exp (by decide +kernel)
theorem r03c2_outside_3_exp : FullExpansion ((rootCover 3).members.filter (fun e => decide (e ≠ (31,![0,-1,0,1])))) 3 r03c2_outside_3 :=
  FullExpansion.step r03c2_outside_2_exp (by decide +kernel)

def r03c2_inside_4 : Cells := [(13,![1,-2,0,2]),(14,![1,-2,0,2]),(31,![1,-2,0,2]),(36,![1,-2,0,2])]
def r03c2_outside_4 : Cells := [(10,![0,-1,1,1]),(10,![1,-2,1,1]),(11,![0,-1,1,1]),(11,![1,-2,1,1]),(13,![0,-1,0,2]),(13,![0,-1,1,1]),(13,![1,-2,1,1]),(14,![0,-1,0,2]),(14,![0,-1,1,1]),(14,![1,-2,1,1]),(25,![0,-1,1,1]),(27,![0,-1,0,2]),(27,![0,-1,1,1]),(30,![0,-1,1,1]),(30,![1,-2,1,1]),(31,![0,-1,0,2]),(31,![0,-1,1,1]),(31,![1,-2,1,1]),(32,![0,-1,1,1]),(34,![0,-1,0,2]),(34,![0,-1,1,1]),(36,![0,-1,0,2]),(36,![0,-1,1,1]),(36,![1,-2,1,1]),(37,![0,-1,0,2]),(37,![0,-1,1,1])]
theorem r03c2_inside_4_exp : FullExpansion [(31,![0,-1,0,1])] 4 r03c2_inside_4 :=
  FullExpansion.step r03c2_inside_3_exp (by decide +kernel)
theorem r03c2_outside_4_exp : FullExpansion ((rootCover 3).members.filter (fun e => decide (e ≠ (31,![0,-1,0,1])))) 4 r03c2_outside_4 :=
  FullExpansion.step r03c2_outside_3_exp (by decide +kernel)

theorem r03c2_exact : (exactStratum (rootCover 3).members [(31,![0,-1,0,1])]).Nonempty :=
  singleton_cylinder_exact 3 (31,![0,-1,0,1]) (by decide +kernel) 4 r03c2_inside_4 r03c2_outside_4 (31,![1,-2,0,2])
    r03c2_inside_4_exp r03c2_outside_4_exp (by decide +kernel) (by decide +kernel)

def r03c3_inside_1 : Cells := [(32,![-1,0,1,1])]
def r03c3_outside_1 : Cells := [(25,![-1,0,1,0]),(25,![-1,0,1,1]),(26,![-1,0,1,0]),(32,![-1,0,1,0]),(33,![-1,0,1,0])]
theorem r03c3_inside_1_exp : FullExpansion [(36,![0,-1,0,1])] 1 r03c3_inside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion [(36,![0,-1,0,1])] 0 [(36,![0,-1,0,1])]) (by decide +kernel)
theorem r03c3_outside_1_exp : FullExpansion ((rootCover 3).members.filter (fun e => decide (e ≠ (36,![0,-1,0,1])))) 1 r03c3_outside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion ((rootCover 3).members.filter (fun e => decide (e ≠ (36,![0,-1,0,1])))) 0 ((rootCover 3).members.filter (fun e => decide (e ≠ (36,![0,-1,0,1]))))) (by decide +kernel)

def r03c3_inside_2 : Cells := [(14,![0,0,1,-1]),(31,![0,0,1,-1]),(36,![0,0,1,-1])]
def r03c3_outside_2 : Cells := [(10,![0,0,1,-1]),(11,![0,0,1,-1]),(13,![0,0,0,0]),(13,![0,0,1,-1]),(14,![0,0,0,0]),(30,![0,0,1,-1]),(31,![0,0,0,0]),(36,![0,0,0,0])]
theorem r03c3_inside_2_exp : FullExpansion [(36,![0,-1,0,1])] 2 r03c3_inside_2 :=
  FullExpansion.step r03c3_inside_1_exp (by decide +kernel)
theorem r03c3_outside_2_exp : FullExpansion ((rootCover 3).members.filter (fun e => decide (e ≠ (36,![0,-1,0,1])))) 2 r03c3_outside_2 :=
  FullExpansion.step r03c3_outside_1_exp (by decide +kernel)

theorem r03c3_exact : (exactStratum (rootCover 3).members [(36,![0,-1,0,1])]).Nonempty :=
  singleton_cylinder_exact 3 (36,![0,-1,0,1]) (by decide +kernel) 2 r03c3_inside_2 r03c3_outside_2 (36,![0,0,1,-1])
    r03c3_inside_2_exp r03c3_outside_2_exp (by decide +kernel) (by decide +kernel)

def r08c0_inside_1 : Cells := [(25,![0,0,0,0]),(32,![0,0,0,0])]
def r08c0_outside_1 : Cells := [(25,![0,0,0,1]),(26,![0,0,0,0]),(32,![0,0,0,1]),(33,![0,0,0,0])]
theorem r08c0_inside_1_exp : FullExpansion [(13,![0,0,0,0])] 1 r08c0_inside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion [(13,![0,0,0,0])] 0 [(13,![0,0,0,0])]) (by decide +kernel)
theorem r08c0_outside_1_exp : FullExpansion ((rootCover 8).members.filter (fun e => decide (e ≠ (13,![0,0,0,0])))) 1 r08c0_outside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion ((rootCover 8).members.filter (fun e => decide (e ≠ (13,![0,0,0,0])))) 0 ((rootCover 8).members.filter (fun e => decide (e ≠ (13,![0,0,0,0]))))) (by decide +kernel)

def r08c0_inside_2 : Cells := [(13,![0,-1,0,2]),(14,![0,-1,0,2]),(31,![0,-1,0,2]),(36,![0,-1,0,2])]
def r08c0_outside_2 : Cells := [(10,![0,-1,1,1]),(11,![0,-1,1,1]),(13,![0,-1,1,1]),(14,![0,-1,1,1]),(30,![0,-1,1,1]),(31,![0,-1,1,1]),(36,![0,-1,1,1])]
theorem r08c0_inside_2_exp : FullExpansion [(13,![0,0,0,0])] 2 r08c0_inside_2 :=
  FullExpansion.step r08c0_inside_1_exp (by decide +kernel)
theorem r08c0_outside_2_exp : FullExpansion ((rootCover 8).members.filter (fun e => decide (e ≠ (13,![0,0,0,0])))) 2 r08c0_outside_2 :=
  FullExpansion.step r08c0_outside_1_exp (by decide +kernel)

theorem r08c0_exact : (exactStratum (rootCover 8).members [(13,![0,0,0,0])]).Nonempty :=
  singleton_cylinder_exact 8 (13,![0,0,0,0]) (by decide +kernel) 2 r08c0_inside_2 r08c0_outside_2 (31,![0,-1,0,2])
    r08c0_inside_2_exp r08c0_outside_2_exp (by decide +kernel) (by decide +kernel)

def r08c1_inside_1 : Cells := [(26,![0,0,0,0]),(33,![0,0,0,0])]
def r08c1_outside_1 : Cells := [(25,![0,0,0,0]),(25,![0,0,0,1]),(32,![0,0,0,0]),(32,![0,0,0,1])]
theorem r08c1_inside_1_exp : FullExpansion [(14,![0,0,0,0])] 1 r08c1_inside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion [(14,![0,0,0,0])] 0 [(14,![0,0,0,0])]) (by decide +kernel)
theorem r08c1_outside_1_exp : FullExpansion ((rootCover 8).members.filter (fun e => decide (e ≠ (14,![0,0,0,0])))) 1 r08c1_outside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion ((rootCover 8).members.filter (fun e => decide (e ≠ (14,![0,0,0,0])))) 0 ((rootCover 8).members.filter (fun e => decide (e ≠ (14,![0,0,0,0]))))) (by decide +kernel)

def r08c1_inside_2 : Cells := [(10,![0,-1,1,1]),(11,![0,-1,1,1]),(30,![0,-1,1,1])]
def r08c1_outside_2 : Cells := [(13,![0,-1,0,2]),(13,![0,-1,1,1]),(14,![0,-1,0,2]),(14,![0,-1,1,1]),(31,![0,-1,0,2]),(31,![0,-1,1,1]),(36,![0,-1,0,2]),(36,![0,-1,1,1])]
theorem r08c1_inside_2_exp : FullExpansion [(14,![0,0,0,0])] 2 r08c1_inside_2 :=
  FullExpansion.step r08c1_inside_1_exp (by decide +kernel)
theorem r08c1_outside_2_exp : FullExpansion ((rootCover 8).members.filter (fun e => decide (e ≠ (14,![0,0,0,0])))) 2 r08c1_outside_2 :=
  FullExpansion.step r08c1_outside_1_exp (by decide +kernel)

def r08c1_inside_3 : Cells := [(22,![-1,1,1,-1]),(22,![-1,1,1,0]),(23,![-1,1,1,-1])]
def r08c1_outside_3 : Cells := [(25,![-1,0,2,-1]),(25,![-1,0,2,0]),(25,![-1,1,1,-1]),(25,![-1,1,1,0]),(26,![-1,0,2,-1]),(26,![-1,1,1,-1]),(32,![-1,0,2,-1]),(32,![-1,0,2,0]),(32,![-1,1,1,-1]),(32,![-1,1,1,0]),(33,![-1,0,2,-1]),(33,![-1,1,1,-1])]
theorem r08c1_inside_3_exp : FullExpansion [(14,![0,0,0,0])] 3 r08c1_inside_3 :=
  FullExpansion.step r08c1_inside_2_exp (by decide +kernel)
theorem r08c1_outside_3_exp : FullExpansion ((rootCover 8).members.filter (fun e => decide (e ≠ (14,![0,0,0,0])))) 3 r08c1_outside_3 :=
  FullExpansion.step r08c1_outside_2_exp (by decide +kernel)

def r08c1_inside_4 : Cells := [(25,![0,1,0,-1]),(27,![0,1,-1,0]),(27,![0,1,0,-1]),(32,![0,1,0,-1]),(34,![0,1,-1,0]),(34,![0,1,0,-1]),(37,![0,1,-1,0]),(37,![0,1,0,-1])]
def r08c1_outside_4 : Cells := [(10,![0,1,0,-1]),(10,![1,0,0,-1]),(11,![0,1,0,-1]),(11,![1,0,0,-1]),(13,![0,1,-1,0]),(13,![0,1,0,-1]),(13,![1,0,-1,0]),(13,![1,0,0,-1]),(14,![0,1,-1,0]),(14,![0,1,0,-1]),(14,![1,0,-1,0]),(14,![1,0,0,-1]),(30,![0,1,0,-1]),(30,![1,0,0,-1]),(31,![0,1,-1,0]),(31,![0,1,0,-1]),(31,![1,0,-1,0]),(31,![1,0,0,-1]),(36,![0,1,-1,0]),(36,![0,1,0,-1]),(36,![1,0,-1,0]),(36,![1,0,0,-1])]
theorem r08c1_inside_4_exp : FullExpansion [(14,![0,0,0,0])] 4 r08c1_inside_4 :=
  FullExpansion.step r08c1_inside_3_exp (by decide +kernel)
theorem r08c1_outside_4_exp : FullExpansion ((rootCover 8).members.filter (fun e => decide (e ≠ (14,![0,0,0,0])))) 4 r08c1_outside_4 :=
  FullExpansion.step r08c1_outside_3_exp (by decide +kernel)

def r08c1_inside_5 : Cells := [(6,![1,-1,-1,2]),(6,![1,0,-2,2]),(7,![1,-1,-1,2]),(7,![1,0,-2,2]),(13,![1,-1,-1,2]),(14,![1,-1,-1,2]),(19,![1,-1,-1,2]),(19,![1,0,-2,2]),(20,![1,-1,-1,2]),(20,![1,0,-2,2]),(31,![1,-1,-1,2]),(35,![1,-1,-1,2]),(35,![1,0,-2,2]),(36,![1,-1,-1,2])]
def r08c1_outside_5 : Cells := [(22,![0,0,-1,2]),(22,![0,0,-1,3]),(22,![1,0,-1,0]),(22,![1,0,-1,1]),(23,![0,0,-1,2]),(23,![1,0,-1,0]),(25,![0,-1,0,2]),(25,![0,-1,0,3]),(25,![0,0,-1,2]),(25,![0,0,-1,3]),(25,![1,-1,0,0]),(25,![1,-1,0,1]),(25,![1,0,-1,0]),(25,![1,0,-1,1]),(26,![0,-1,0,2]),(26,![0,0,-1,2]),(26,![1,-1,0,0]),(26,![1,0,-1,0]),(32,![0,-1,0,2]),(32,![0,-1,0,3]),(32,![0,0,-1,2]),(32,![0,0,-1,3]),(32,![1,-1,0,0]),(32,![1,-1,0,1]),(32,![1,0,-1,0]),(32,![1,0,-1,1]),(33,![0,-1,0,2]),(33,![0,0,-1,2]),(33,![1,-1,0,0]),(33,![1,0,-1,0])]
theorem r08c1_inside_5_exp : FullExpansion [(14,![0,0,0,0])] 5 r08c1_inside_5 :=
  FullExpansion.step r08c1_inside_4_exp (by decide +kernel)
theorem r08c1_outside_5_exp : FullExpansion ((rootCover 8).members.filter (fun e => decide (e ≠ (14,![0,0,0,0])))) 5 r08c1_outside_5 :=
  FullExpansion.step r08c1_outside_4_exp (by decide +kernel)

theorem r08c1_exact : (exactStratum (rootCover 8).members [(14,![0,0,0,0])]).Nonempty :=
  singleton_cylinder_exact 8 (14,![0,0,0,0]) (by decide +kernel) 5 r08c1_inside_5 r08c1_outside_5 (7,![1,-1,-1,2])
    r08c1_inside_5_exp r08c1_outside_5_exp (by decide +kernel) (by decide +kernel)

def r08c2_inside_1 : Cells := [(25,![0,0,0,1])]
def r08c2_outside_1 : Cells := [(25,![0,0,0,0]),(26,![0,0,0,0]),(32,![0,0,0,0]),(32,![0,0,0,1]),(33,![0,0,0,0])]
theorem r08c2_inside_1_exp : FullExpansion [(31,![0,0,0,0])] 1 r08c2_inside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion [(31,![0,0,0,0])] 0 [(31,![0,0,0,0])]) (by decide +kernel)
theorem r08c2_outside_1_exp : FullExpansion ((rootCover 8).members.filter (fun e => decide (e ≠ (31,![0,0,0,0])))) 1 r08c2_outside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion ((rootCover 8).members.filter (fun e => decide (e ≠ (31,![0,0,0,0])))) 0 ((rootCover 8).members.filter (fun e => decide (e ≠ (31,![0,0,0,0]))))) (by decide +kernel)

def r08c2_inside_2 : Cells := [(13,![0,-1,1,1])]
def r08c2_outside_2 : Cells := [(10,![0,-1,1,1]),(11,![0,-1,1,1]),(13,![0,-1,0,2]),(14,![0,-1,0,2]),(14,![0,-1,1,1]),(30,![0,-1,1,1]),(31,![0,-1,0,2]),(31,![0,-1,1,1]),(36,![0,-1,0,2]),(36,![0,-1,1,1])]
theorem r08c2_inside_2_exp : FullExpansion [(31,![0,0,0,0])] 2 r08c2_inside_2 :=
  FullExpansion.step r08c2_inside_1_exp (by decide +kernel)
theorem r08c2_outside_2_exp : FullExpansion ((rootCover 8).members.filter (fun e => decide (e ≠ (31,![0,0,0,0])))) 2 r08c2_outside_2 :=
  FullExpansion.step r08c2_outside_1_exp (by decide +kernel)

def r08c2_inside_3 : Cells := [(25,![-1,1,1,-1]),(32,![-1,1,1,-1])]
def r08c2_outside_3 : Cells := [(22,![-1,1,1,-1]),(22,![-1,1,1,0]),(23,![-1,1,1,-1]),(25,![-1,0,2,-1]),(25,![-1,0,2,0]),(25,![-1,1,1,0]),(26,![-1,0,2,-1]),(26,![-1,1,1,-1]),(32,![-1,0,2,-1]),(32,![-1,0,2,0]),(32,![-1,1,1,0]),(33,![-1,0,2,-1]),(33,![-1,1,1,-1])]
theorem r08c2_inside_3_exp : FullExpansion [(31,![0,0,0,0])] 3 r08c2_inside_3 :=
  FullExpansion.step r08c2_inside_2_exp (by decide +kernel)
theorem r08c2_outside_3_exp : FullExpansion ((rootCover 8).members.filter (fun e => decide (e ≠ (31,![0,0,0,0])))) 3 r08c2_outside_3 :=
  FullExpansion.step r08c2_outside_2_exp (by decide +kernel)

def r08c2_inside_4 : Cells := [(13,![1,0,-1,0]),(14,![1,0,-1,0]),(31,![1,0,-1,0]),(36,![1,0,-1,0])]
def r08c2_outside_4 : Cells := [(10,![0,1,0,-1]),(10,![1,0,0,-1]),(11,![0,1,0,-1]),(11,![1,0,0,-1]),(13,![0,1,-1,0]),(13,![0,1,0,-1]),(13,![1,0,0,-1]),(14,![0,1,-1,0]),(14,![0,1,0,-1]),(14,![1,0,0,-1]),(25,![0,1,0,-1]),(27,![0,1,-1,0]),(27,![0,1,0,-1]),(30,![0,1,0,-1]),(30,![1,0,0,-1]),(31,![0,1,-1,0]),(31,![0,1,0,-1]),(31,![1,0,0,-1]),(32,![0,1,0,-1]),(34,![0,1,-1,0]),(34,![0,1,0,-1]),(36,![0,1,-1,0]),(36,![0,1,0,-1]),(36,![1,0,0,-1]),(37,![0,1,-1,0]),(37,![0,1,0,-1])]
theorem r08c2_inside_4_exp : FullExpansion [(31,![0,0,0,0])] 4 r08c2_inside_4 :=
  FullExpansion.step r08c2_inside_3_exp (by decide +kernel)
theorem r08c2_outside_4_exp : FullExpansion ((rootCover 8).members.filter (fun e => decide (e ≠ (31,![0,0,0,0])))) 4 r08c2_outside_4 :=
  FullExpansion.step r08c2_outside_3_exp (by decide +kernel)

theorem r08c2_exact : (exactStratum (rootCover 8).members [(31,![0,0,0,0])]).Nonempty :=
  singleton_cylinder_exact 8 (31,![0,0,0,0]) (by decide +kernel) 4 r08c2_inside_4 r08c2_outside_4 (31,![1,0,-1,0])
    r08c2_inside_4_exp r08c2_outside_4_exp (by decide +kernel) (by decide +kernel)

def r08c3_inside_1 : Cells := [(32,![0,0,0,1])]
def r08c3_outside_1 : Cells := [(25,![0,0,0,0]),(25,![0,0,0,1]),(26,![0,0,0,0]),(32,![0,0,0,0]),(33,![0,0,0,0])]
theorem r08c3_inside_1_exp : FullExpansion [(36,![0,0,0,0])] 1 r08c3_inside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion [(36,![0,0,0,0])] 0 [(36,![0,0,0,0])]) (by decide +kernel)
theorem r08c3_outside_1_exp : FullExpansion ((rootCover 8).members.filter (fun e => decide (e ≠ (36,![0,0,0,0])))) 1 r08c3_outside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion ((rootCover 8).members.filter (fun e => decide (e ≠ (36,![0,0,0,0])))) 0 ((rootCover 8).members.filter (fun e => decide (e ≠ (36,![0,0,0,0]))))) (by decide +kernel)

def r08c3_inside_2 : Cells := [(14,![0,-1,1,1]),(31,![0,-1,1,1]),(36,![0,-1,1,1])]
def r08c3_outside_2 : Cells := [(10,![0,-1,1,1]),(11,![0,-1,1,1]),(13,![0,-1,0,2]),(13,![0,-1,1,1]),(14,![0,-1,0,2]),(30,![0,-1,1,1]),(31,![0,-1,0,2]),(36,![0,-1,0,2])]
theorem r08c3_inside_2_exp : FullExpansion [(36,![0,0,0,0])] 2 r08c3_inside_2 :=
  FullExpansion.step r08c3_inside_1_exp (by decide +kernel)
theorem r08c3_outside_2_exp : FullExpansion ((rootCover 8).members.filter (fun e => decide (e ≠ (36,![0,0,0,0])))) 2 r08c3_outside_2 :=
  FullExpansion.step r08c3_outside_1_exp (by decide +kernel)

theorem r08c3_exact : (exactStratum (rootCover 8).members [(36,![0,0,0,0])]).Nonempty :=
  singleton_cylinder_exact 8 (36,![0,0,0,0]) (by decide +kernel) 2 r08c3_inside_2 r08c3_outside_2 (36,![0,-1,1,1])
    r08c3_inside_2_exp r08c3_outside_2_exp (by decide +kernel) (by decide +kernel)

end RauzyN4.Coloured.Common.Cofaces.ExactStrata.Seed

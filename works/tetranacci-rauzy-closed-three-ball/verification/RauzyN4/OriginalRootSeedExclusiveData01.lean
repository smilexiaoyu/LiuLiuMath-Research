import RauzyN4.OriginalRootExclusiveCylinderCertificates

noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.ExactStrata.Seed
open Faces Faces.Finite
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

def r01c0_inside_1 : Cells := [(13,![0,0,0,0])]
def r01c0_outside_1 : Cells := [(14,![0,0,0,0]),(31,![0,0,0,0]),(36,![0,0,0,0])]
theorem r01c0_inside_1_exp : FullExpansion [(25,![-1,0,1,0])] 1 r01c0_inside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion [(25,![-1,0,1,0])] 0 [(25,![-1,0,1,0])]) (by decide +kernel)
theorem r01c0_outside_1_exp : FullExpansion ((rootCover 1).members.filter (fun e => decide (e ≠ (25,![-1,0,1,0])))) 1 r01c0_outside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion ((rootCover 1).members.filter (fun e => decide (e ≠ (25,![-1,0,1,0])))) 0 ((rootCover 1).members.filter (fun e => decide (e ≠ (25,![-1,0,1,0]))))) (by decide +kernel)

def r01c0_inside_2 : Cells := [(25,![0,0,0,0]),(32,![0,0,0,0])]
def r01c0_outside_2 : Cells := [(25,![0,0,0,1]),(26,![0,0,0,0]),(32,![0,0,0,1]),(33,![0,0,0,0])]
theorem r01c0_inside_2_exp : FullExpansion [(25,![-1,0,1,0])] 2 r01c0_inside_2 :=
  FullExpansion.step r01c0_inside_1_exp (by decide +kernel)
theorem r01c0_outside_2_exp : FullExpansion ((rootCover 1).members.filter (fun e => decide (e ≠ (25,![-1,0,1,0])))) 2 r01c0_outside_2 :=
  FullExpansion.step r01c0_outside_1_exp (by decide +kernel)

def r01c0_inside_3 : Cells := [(13,![0,-1,0,2]),(14,![0,-1,0,2]),(31,![0,-1,0,2]),(36,![0,-1,0,2])]
def r01c0_outside_3 : Cells := [(10,![0,-1,1,1]),(11,![0,-1,1,1]),(13,![0,-1,1,1]),(14,![0,-1,1,1]),(30,![0,-1,1,1]),(31,![0,-1,1,1]),(36,![0,-1,1,1])]
theorem r01c0_inside_3_exp : FullExpansion [(25,![-1,0,1,0])] 3 r01c0_inside_3 :=
  FullExpansion.step r01c0_inside_2_exp (by decide +kernel)
theorem r01c0_outside_3_exp : FullExpansion ((rootCover 1).members.filter (fun e => decide (e ≠ (25,![-1,0,1,0])))) 3 r01c0_outside_3 :=
  FullExpansion.step r01c0_outside_2_exp (by decide +kernel)

theorem r01c0_exact : (exactStratum (rootCover 1).members [(25,![-1,0,1,0])]).Nonempty :=
  singleton_cylinder_exact 1 (25,![-1,0,1,0]) (by decide +kernel) 3 r01c0_inside_3 r01c0_outside_3 (31,![0,-1,0,2])
    r01c0_inside_3_exp r01c0_outside_3_exp (by decide +kernel) (by decide +kernel)

def r01c1_inside_1 : Cells := [(14,![0,0,0,0]),(31,![0,0,0,0]),(36,![0,0,0,0])]
def r01c1_outside_1 : Cells := [(13,![0,0,0,0])]
theorem r01c1_inside_1_exp : FullExpansion [(32,![-1,0,1,0])] 1 r01c1_inside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion [(32,![-1,0,1,0])] 0 [(32,![-1,0,1,0])]) (by decide +kernel)
theorem r01c1_outside_1_exp : FullExpansion ((rootCover 1).members.filter (fun e => decide (e ≠ (32,![-1,0,1,0])))) 1 r01c1_outside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion ((rootCover 1).members.filter (fun e => decide (e ≠ (32,![-1,0,1,0])))) 0 ((rootCover 1).members.filter (fun e => decide (e ≠ (32,![-1,0,1,0]))))) (by decide +kernel)

theorem r01c1_exact : (exactStratum (rootCover 1).members [(32,![-1,0,1,0])]).Nonempty :=
  singleton_cylinder_exact 1 (32,![-1,0,1,0]) (by decide +kernel) 1 r01c1_inside_1 r01c1_outside_1 (31,![0,0,0,0])
    r01c1_inside_1_exp r01c1_outside_1_exp (by decide +kernel) (by decide +kernel)

def r10c0_inside_1 : Cells := [(13,![0,-1,0,2])]
def r10c0_outside_1 : Cells := [(14,![0,-1,0,2]),(31,![0,-1,0,2]),(36,![0,-1,0,2])]
theorem r10c0_inside_1_exp : FullExpansion [(25,![0,0,0,0])] 1 r10c0_inside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion [(25,![0,0,0,0])] 0 [(25,![0,0,0,0])]) (by decide +kernel)
theorem r10c0_outside_1_exp : FullExpansion ((rootCover 10).members.filter (fun e => decide (e ≠ (25,![0,0,0,0])))) 1 r10c0_outside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion ((rootCover 10).members.filter (fun e => decide (e ≠ (25,![0,0,0,0])))) 0 ((rootCover 10).members.filter (fun e => decide (e ≠ (25,![0,0,0,0]))))) (by decide +kernel)

def r10c0_inside_2 : Cells := [(25,![-1,0,2,-1]),(32,![-1,0,2,-1])]
def r10c0_outside_2 : Cells := [(25,![-1,0,2,0]),(26,![-1,0,2,-1]),(32,![-1,0,2,0]),(33,![-1,0,2,-1])]
theorem r10c0_inside_2_exp : FullExpansion [(25,![0,0,0,0])] 2 r10c0_inside_2 :=
  FullExpansion.step r10c0_inside_1_exp (by decide +kernel)
theorem r10c0_outside_2_exp : FullExpansion ((rootCover 10).members.filter (fun e => decide (e ≠ (25,![0,0,0,0])))) 2 r10c0_outside_2 :=
  FullExpansion.step r10c0_outside_1_exp (by decide +kernel)

def r10c0_inside_3 : Cells := [(13,![0,1,-1,0]),(14,![0,1,-1,0]),(31,![0,1,-1,0]),(36,![0,1,-1,0])]
def r10c0_outside_3 : Cells := [(10,![0,1,0,-1]),(11,![0,1,0,-1]),(13,![0,1,0,-1]),(14,![0,1,0,-1]),(30,![0,1,0,-1]),(31,![0,1,0,-1]),(36,![0,1,0,-1])]
theorem r10c0_inside_3_exp : FullExpansion [(25,![0,0,0,0])] 3 r10c0_inside_3 :=
  FullExpansion.step r10c0_inside_2_exp (by decide +kernel)
theorem r10c0_outside_3_exp : FullExpansion ((rootCover 10).members.filter (fun e => decide (e ≠ (25,![0,0,0,0])))) 3 r10c0_outside_3 :=
  FullExpansion.step r10c0_outside_2_exp (by decide +kernel)

theorem r10c0_exact : (exactStratum (rootCover 10).members [(25,![0,0,0,0])]).Nonempty :=
  singleton_cylinder_exact 10 (25,![0,0,0,0]) (by decide +kernel) 3 r10c0_inside_3 r10c0_outside_3 (31,![0,1,-1,0])
    r10c0_inside_3_exp r10c0_outside_3_exp (by decide +kernel) (by decide +kernel)

def r10c1_inside_1 : Cells := [(14,![0,-1,0,2]),(31,![0,-1,0,2]),(36,![0,-1,0,2])]
def r10c1_outside_1 : Cells := [(13,![0,-1,0,2])]
theorem r10c1_inside_1_exp : FullExpansion [(32,![0,0,0,0])] 1 r10c1_inside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion [(32,![0,0,0,0])] 0 [(32,![0,0,0,0])]) (by decide +kernel)
theorem r10c1_outside_1_exp : FullExpansion ((rootCover 10).members.filter (fun e => decide (e ≠ (32,![0,0,0,0])))) 1 r10c1_outside_1 :=
  FullExpansion.step (FullExpansion.zero : FullExpansion ((rootCover 10).members.filter (fun e => decide (e ≠ (32,![0,0,0,0])))) 0 ((rootCover 10).members.filter (fun e => decide (e ≠ (32,![0,0,0,0]))))) (by decide +kernel)

theorem r10c1_exact : (exactStratum (rootCover 10).members [(32,![0,0,0,0])]).Nonempty :=
  singleton_cylinder_exact 10 (32,![0,0,0,0]) (by decide +kernel) 1 r10c1_inside_1 r10c1_outside_1 (31,![0,-1,0,2])
    r10c1_inside_1_exp r10c1_outside_1_exp (by decide +kernel) (by decide +kernel)

end RauzyN4.Coloured.Common.Cofaces.ExactStrata.Seed

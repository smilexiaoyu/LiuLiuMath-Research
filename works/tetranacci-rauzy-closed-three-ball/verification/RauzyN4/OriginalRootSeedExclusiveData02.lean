import RauzyN4.OriginalRootExclusiveCylinderCertificates

noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.ExactStrata.Seed
open Faces Faces.Finite
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

theorem r02c0_exact : (exactStratum (rootCover 2).members [(22,![-1,1,0,0])]).Nonempty :=
  singleton_cylinder_exact 2 (22,![-1,1,0,0]) (by decide +kernel) 0 [(22,![-1,1,0,0])] [] (22,![-1,1,0,0])
    (FullExpansion.zero : FullExpansion [(22,![-1,1,0,0])] 0 [(22,![-1,1,0,0])]) (FullExpansion.zero : FullExpansion ((rootCover 2).members.filter (fun e => decide (e ≠ (22,![-1,1,0,0])))) 0 ((rootCover 2).members.filter (fun e => decide (e ≠ (22,![-1,1,0,0]))))) (by decide +kernel) (by decide +kernel)

theorem r09c0_exact : (exactStratum (rootCover 9).members [(22,![0,0,0,0])]).Nonempty :=
  singleton_cylinder_exact 9 (22,![0,0,0,0]) (by decide +kernel) 0 [(22,![0,0,0,0])] [] (22,![0,0,0,0])
    (FullExpansion.zero : FullExpansion [(22,![0,0,0,0])] 0 [(22,![0,0,0,0])]) (FullExpansion.zero : FullExpansion ((rootCover 9).members.filter (fun e => decide (e ≠ (22,![0,0,0,0])))) 0 ((rootCover 9).members.filter (fun e => decide (e ≠ (22,![0,0,0,0]))))) (by decide +kernel) (by decide +kernel)

end RauzyN4.Coloured.Common.Cofaces.ExactStrata.Seed

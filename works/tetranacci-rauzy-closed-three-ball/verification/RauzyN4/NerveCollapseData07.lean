import RauzyN4.OriginalNerveCertificates
import RauzyN4.CofaceChildFaces07

noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.Nerves.Table
open Faces
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def nerve_0427 : Data Cofaces.Table.row_0427.expanded where
  classifier := Faces.Finite.childFaces_0427
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{2,3,5},{0,2,3,5},{1,2,3,5},{0,1,2,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{0,2,4,5},{1,2,4,5},{0,1,2,4,5},{3,4,5},{0,3,4,5},{1,3,4,5},{0,1,3,4,5},{2,3,4,5},{0,2,3,4,5},{1,2,3,4,5},{0,1,2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0428 : Data Cofaces.Table.row_0428.expanded where
  classifier := Faces.Finite.childFaces_0428
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0429 : Data Cofaces.Table.row_0429.expanded where
  classifier := Faces.Finite.childFaces_0429
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0430 : Data Cofaces.Table.row_0430.expanded where
  classifier := Faces.Finite.childFaces_0430
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0431 : Data Cofaces.Table.row_0431.expanded where
  classifier := Faces.Finite.childFaces_0431
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0432 : Data Cofaces.Table.row_0432.expanded where
  classifier := Faces.Finite.childFaces_0432
  masks := [1,2,3,4,5,8,9,10,11,12,13]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,3),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_0433 : Data Cofaces.Table.row_0433.expanded where
  classifier := Faces.Finite.childFaces_0433
  masks := [1,2,3,4,5,6,7,8,9,10,11,16,17,18,19,20,21,22,23,24,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,4),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_0434 : Data Cofaces.Table.row_0434.expanded where
  classifier := Faces.Finite.childFaces_0434
  masks := [1,2,3,4,5,8,9,10,11,12,13]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,3),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_0435 : Data Cofaces.Table.row_0435.expanded where
  classifier := Faces.Finite.childFaces_0435
  masks := [1,2,3,4,5,8,9,10,11,16,17,18,19,20,21,24,25,26,27]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,4),(1,3),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_0436 : Data Cofaces.Table.row_0436.expanded where
  classifier := Faces.Finite.childFaces_0436
  masks := [1,2,3,4,5,6,7,8,9,10,11,16,17,18,19,20,22,24,25,26,27]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{1,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,4),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_0437 : Data Cofaces.Table.row_0437.expanded where
  classifier := Faces.Finite.childFaces_0437
  masks := [1,2,3,4,5,6,7,8,9,10,11,16,17,18,19,20,21,22,23,32,33,34,35,36,37,38,39,40,42,48,49,50,51,52,53,54,55]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{1,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{0,2,4,5},{1,2,4,5},{0,1,2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,5),(2,4),(3,5),(4,5)]
               checked := by decide +kernel}

def nerve_0438 : Data Cofaces.Table.row_0438.expanded where
  classifier := Faces.Finite.childFaces_0438
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0439 : Data Cofaces.Table.row_0439.expanded where
  classifier := Faces.Finite.childFaces_0439
  masks := [1,2,3,4,5,8,10,12,16,17,18,19,20,21,24,26,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{1,3},{2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{3,4},{1,3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,4),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0440 : Data Cofaces.Table.row_0440.expanded where
  classifier := Faces.Finite.childFaces_0440
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0441 : Data Cofaces.Table.row_0441.expanded where
  classifier := Faces.Finite.childFaces_0441
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0442 : Data Cofaces.Table.row_0442.expanded where
  classifier := Faces.Finite.childFaces_0442
  masks := [1,2,4,5,8,10,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_0443 : Data Cofaces.Table.row_0443.expanded where
  classifier := Faces.Finite.childFaces_0443
  masks := [1,2,4,6,8,9,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,3),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0444 : Data Cofaces.Table.row_0444.expanded where
  classifier := Faces.Finite.childFaces_0444
  masks := [1,2,4,5,8,10,16,17,20,21,24]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{0,4},{2,4},{0,2,4},{3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,2),(1,3),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_0445 : Data Cofaces.Table.row_0445.expanded where
  classifier := Faces.Finite.childFaces_0445
  masks := [1,2,4,5,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,2),(1,2)]
               checked := by decide +kernel}

def nerve_0446 : Data Cofaces.Table.row_0446.expanded where
  classifier := Faces.Finite.childFaces_0446
  masks := [1,2,3,4,5,8,9,10,11,12,13]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,3),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_0447 : Data Cofaces.Table.row_0447.expanded where
  classifier := Faces.Finite.childFaces_0447
  masks := [1,2,4,5,8,16,18,20,32,34,40,48,50]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{4},{1,4},{2,4},{5},{1,5},{3,5},{4,5},{1,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(1,4),(2,4),(3,5),(4,5)]
               checked := by decide +kernel}

def nerve_0448 : Data Cofaces.Table.row_0448.expanded where
  classifier := Faces.Finite.childFaces_0448
  masks := [1,2,4,6,8,9,16,17,20,32,33,40,41,48,49]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{4},{0,4},{2,4},{5},{0,5},{3,5},{0,3,5},{4,5},{0,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,5),(1,2),(2,4),(3,5),(4,5)]
               checked := by decide +kernel}

def nerve_0449 : Data Cofaces.Table.row_0449.expanded where
  classifier := Faces.Finite.childFaces_0449
  masks := [1,2,4,5,8,10,16,17,32,33,36,37,40,64,65,68,69,80,81,96,97,100,101]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{0,4},{5},{0,5},{2,5},{0,2,5},{3,5},{6},{0,6},{2,6},{0,2,6},{4,6},{0,4,6},{5,6},{0,5,6},{2,5,6},{0,2,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,6),(1,3),(2,5),(3,5),(4,6),(5,6)]
               checked := by decide +kernel}

def nerve_0450 : Data Cofaces.Table.row_0450.expanded where
  classifier := Faces.Finite.childFaces_0450
  masks := [1,2,3,4,8,10,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{1,3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_0451 : Data Cofaces.Table.row_0451.expanded where
  classifier := Faces.Finite.childFaces_0451
  masks := [1,2,4,5,8,10,16,18,20,24,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{1,4},{2,4},{3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,2),(1,3),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_0452 : Data Cofaces.Table.row_0452.expanded where
  classifier := Faces.Finite.childFaces_0452
  masks := [1,2,3,4,5,6,7,8,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0453 : Data Cofaces.Table.row_0453.expanded where
  classifier := Faces.Finite.childFaces_0453
  masks := [1,2,3,4,5,6,7,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0454 : Data Cofaces.Table.row_0454.expanded where
  classifier := Faces.Finite.childFaces_0454
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0455 : Data Cofaces.Table.row_0455.expanded where
  classifier := Faces.Finite.childFaces_0455
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,32,33,40,41]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{2,4},{5},{0,5},{3,5},{0,3,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,3),(1,2),(4,2),(2,3),(3,5)]
               checked := by decide +kernel}

def nerve_0456 : Data Cofaces.Table.row_0456.expanded where
  classifier := Faces.Finite.childFaces_0456
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,40,64,65,66,67,80,82]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,3,4},{5},{3,5},{6},{0,6},{1,6},{0,1,6},{4,6},{1,4,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,4),(2,3),(5,3),(3,4),(4,6)]
               checked := by decide +kernel}

def nerve_0457 : Data Cofaces.Table.row_0457.expanded where
  classifier := Faces.Finite.childFaces_0457
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,36,40,44,64,65,80,81]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,3,4},{5},{2,5},{3,5},{2,3,5},{6},{0,6},{4,6},{0,4,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,4),(1,2),(2,3),(5,3),(3,4),(4,6)]
               checked := by decide +kernel}

def nerve_0458 : Data Cofaces.Table.row_0458.expanded where
  classifier := Faces.Finite.childFaces_0458
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,72,80,88,128,129,130,131,160,162]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{2,3,5},{0,2,3,5},{1,2,3,5},{0,1,2,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{0,2,4,5},{1,2,4,5},{0,1,2,4,5},{3,4,5},{0,3,4,5},{1,3,4,5},{0,1,3,4,5},{2,3,4,5},{0,2,3,4,5},{1,2,3,4,5},{0,1,2,3,4,5},{6},{3,6},{4,6},{3,4,6},{7},{0,7},{1,7},{0,1,7},{5,7},{1,5,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,5),(2,3),(3,4),(6,4),(4,5),(5,7)]
               checked := by decide +kernel}

def nerve_0459 : Data Cofaces.Table.row_0459.expanded where
  classifier := Faces.Finite.childFaces_0459
  masks := [1,2,3,4,5,6,7,8,12,16,18,20,22,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0460 : Data Cofaces.Table.row_0460.expanded where
  classifier := Faces.Finite.childFaces_0460
  masks := [1,2,4,5,8,9,10,12,13,16,18,20,24,26,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3},{4},{1,4},{2,4},{3,4},{1,3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,2),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0461 : Data Cofaces.Table.row_0461.expanded where
  classifier := Faces.Finite.childFaces_0461
  masks := [1,2,4,5,8,9,10,12,13,16,18,24,26,32,34,36,40,42,44,48,50,56,58]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3},{4},{1,4},{3,4},{1,3,4},{5},{1,5},{2,5},{3,5},{1,3,5},{2,3,5},{4,5},{1,4,5},{3,4,5},{1,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(1,3),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0462 : Data Cofaces.Table.row_0462.expanded where
  classifier := Faces.Finite.childFaces_0462
  masks := [1,2,3,4,5,6,7,8,9,10,11,16,20,32,33,40,41]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{4},{2,4},{5},{0,5},{3,5},{0,3,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(1,0),(3,0),(4,2),(2,0),(0,5)]
               checked := by decide +kernel}

def nerve_0463 : Data Cofaces.Table.row_0463.expanded where
  classifier := Faces.Finite.childFaces_0463
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0464 : Data Cofaces.Table.row_0464.expanded where
  classifier := Faces.Finite.childFaces_0464
  masks := [1,2,3,4,6,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0465 : Data Cofaces.Table.row_0465.expanded where
  classifier := Faces.Finite.childFaces_0465
  masks := [1,2,3,4,5,6,7,8,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0466 : Data Cofaces.Table.row_0466.expanded where
  classifier := Faces.Finite.childFaces_0466
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0467 : Data Cofaces.Table.row_0467.expanded where
  classifier := Faces.Finite.childFaces_0467
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0468 : Data Cofaces.Table.row_0468.expanded where
  classifier := Faces.Finite.childFaces_0468
  masks := [1,2,3,4,6,8,9,10,11,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0469 : Data Cofaces.Table.row_0469.expanded where
  classifier := Faces.Finite.childFaces_0469
  masks := [1,2,3,4,5,8,9,10,11,12,13]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,3),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_0470 : Data Cofaces.Table.row_0470.expanded where
  classifier := Faces.Finite.childFaces_0470
  masks := [1,2,3,4,5,6,7,8,10,16,17,18,19,20,21,22,23,24,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,4),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_0471 : Data Cofaces.Table.row_0471.expanded where
  classifier := Faces.Finite.childFaces_0471
  masks := [1,2,3,4,5,6,7,8,12,16,17,20,21,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{0,4},{2,4},{0,2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,2),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0472 : Data Cofaces.Table.row_0472.expanded where
  classifier := Faces.Finite.childFaces_0472
  masks := [1,2,3,4,5,6,7,8,12,16,18,20,22,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0473 : Data Cofaces.Table.row_0473.expanded where
  classifier := Faces.Finite.childFaces_0473
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,24,32,34,40,42,48,56]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{3,4},{5},{1,5},{3,5},{1,3,5},{4,5},{3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,3),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0474 : Data Cofaces.Table.row_0474.expanded where
  classifier := Faces.Finite.childFaces_0474
  masks := [1,2,4,5,8,9,10,12,13]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_0475 : Data Cofaces.Table.row_0475.expanded where
  classifier := Faces.Finite.childFaces_0475
  masks := [1,2,4,5,8,9,16,18,24,32,33,36,37,40,41,48,56,64,66,68,72,80,82,88,96,100,104,112,120]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{4},{1,4},{3,4},{5},{0,5},{2,5},{0,2,5},{3,5},{0,3,5},{4,5},{3,4,5},{6},{1,6},{2,6},{3,6},{4,6},{1,4,6},{3,4,6},{5,6},{2,5,6},{3,5,6},{4,5,6},{3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,5),(1,4),(2,5),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0476 : Data Cofaces.Table.row_0476.expanded where
  classifier := Faces.Finite.childFaces_0476
  masks := [1,2,3,4,5,8,10,16,17,18,19,20,21,24,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,4),(1,3),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_0477 : Data Cofaces.Table.row_0477.expanded where
  classifier := Faces.Finite.childFaces_0477
  masks := [1,2,3,4,6,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0478 : Data Cofaces.Table.row_0478.expanded where
  classifier := Faces.Finite.childFaces_0478
  masks := [1,2,3,4,5,8,9,10,11,12,13]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,3),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_0479 : Data Cofaces.Table.row_0479.expanded where
  classifier := Faces.Finite.childFaces_0479
  masks := [1,2,3,4,5,6,7,8,10,16,18,20,22,24,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,4),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_0480 : Data Cofaces.Table.row_0480.expanded where
  classifier := Faces.Finite.childFaces_0480
  masks := [1,2,3,4,6,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0481 : Data Cofaces.Table.row_0481.expanded where
  classifier := Faces.Finite.childFaces_0481
  masks := [1,2,3,4,5,6,7,8,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0482 : Data Cofaces.Table.row_0482.expanded where
  classifier := Faces.Finite.childFaces_0482
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0483 : Data Cofaces.Table.row_0483.expanded where
  classifier := Faces.Finite.childFaces_0483
  masks := [1,2,3,4,5,6,7,8,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0484 : Data Cofaces.Table.row_0484.expanded where
  classifier := Faces.Finite.childFaces_0484
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0485 : Data Cofaces.Table.row_0485.expanded where
  classifier := Faces.Finite.childFaces_0485
  masks := [1,2,3,4,5,6,7,8,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0486 : Data Cofaces.Table.row_0486.expanded where
  classifier := Faces.Finite.childFaces_0486
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,24,32,40,48,56]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{3,4},{5},{3,5},{4,5},{3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0487 : Data Cofaces.Table.row_0487.expanded where
  classifier := Faces.Finite.childFaces_0487
  masks := [1,2,4,5,8,10,16,18,20,32,33,36,37,40,48,52,64,66,68,72,74,80,82,84,96,100,104,112,116]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{1,4},{2,4},{5},{0,5},{2,5},{0,2,5},{3,5},{4,5},{2,4,5},{6},{1,6},{2,6},{3,6},{1,3,6},{4,6},{1,4,6},{2,4,6},{5,6},{2,5,6},{3,5,6},{4,5,6},{2,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,2),(1,6),(2,4),(3,5),(4,5),(5,6)]
               checked := by decide +kernel}

end RauzyN4.Coloured.Common.Cofaces.Nerves.Table

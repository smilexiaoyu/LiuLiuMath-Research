import RauzyN4.OriginalNerveCertificates
import RauzyN4.CofaceChildFaces09

noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.Nerves.Table
open Faces
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def nerve_0549 : Data Cofaces.Table.row_0549.expanded where
  classifier := Faces.Finite.childFaces_0549
  masks := [1,2,3,4,8,9,10,11,16,17,18,19,24,25,26,27,32,33,34,35,36,40,41,42,43,48,49,50,51,56,57,58,59,64,80,128,144,192,208]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{3,4,5},{0,3,4,5},{1,3,4,5},{0,1,3,4,5},{6},{4,6},{7},{4,7},{6,7},{4,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,3),(2,5),(3,4),(5,4),(4,6),(6,7)]
               checked := by decide +kernel}

def nerve_0550 : Data Cofaces.Table.row_0550.expanded where
  classifier := Faces.Finite.childFaces_0550
  masks := [1,2,3,4,5,6,7,8,16,17,18,19,20,21,22,23,32,33,34,35,36,37,38,39,40,48,49,50,51,52,53,54,55,64,80,128,130,136,160,162,168,256,272,320,336]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{0,2,4,5},{1,2,4,5},{0,1,2,4,5},{6},{4,6},{7},{1,7},{3,7},{5,7},{1,5,7},{3,5,7},{8},{4,8},{6,8},{4,6,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,1),(1,5),(2,4),(3,5),(6,4),(7,5),(5,4),(4,8)]
               checked := by decide +kernel}

def nerve_0551 : Data Cofaces.Table.row_0551.expanded where
  classifier := Faces.Finite.childFaces_0551
  masks := [1,2,3,4,8,9,10,11,16,20,32,33,34,35,40,41,42,43,64,65,66,67,68,72,73,74,75,80,84,96,97,98,99,104,105,106,107,128,129,130,131,132,136,137,138,139,144,148,160,161,162,163,168,169,170,171,192,193,194,195,196,200,201,202,203,208,212,224,225,226,227,232,233,234,235,256,288,512,514,516,528,532,576,580,592,596,640,642,644,656,660,704,708,720,724,1024,1056,1280,1312]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{2,4},{5},{0,5},{1,5},{0,1,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{6},{0,6},{1,6},{0,1,6},{2,6},{3,6},{0,3,6},{1,3,6},{0,1,3,6},{4,6},{2,4,6},{5,6},{0,5,6},{1,5,6},{0,1,5,6},{3,5,6},{0,3,5,6},{1,3,5,6},{0,1,3,5,6},{7},{0,7},{1,7},{0,1,7},{2,7},{3,7},{0,3,7},{1,3,7},{0,1,3,7},{4,7},{2,4,7},{5,7},{0,5,7},{1,5,7},{0,1,5,7},{3,5,7},{0,3,5,7},{1,3,5,7},{0,1,3,5,7},{6,7},{0,6,7},{1,6,7},{0,1,6,7},{2,6,7},{3,6,7},{0,3,6,7},{1,3,6,7},{0,1,3,6,7},{4,6,7},{2,4,6,7},{5,6,7},{0,5,6,7},{1,5,6,7},{0,1,5,6,7},{3,5,6,7},{0,3,5,6,7},{1,3,5,6,7},{0,1,3,5,6,7},{8},{5,8},{9},{1,9},{2,9},{4,9},{2,4,9},{6,9},{2,6,9},{4,6,9},{2,4,6,9},{7,9},{1,7,9},{2,7,9},{4,7,9},{2,4,7,9},{6,7,9},{2,6,7,9},{4,6,7,9},{2,4,6,7,9},{10},{5,10},{8,10},{5,8,10}}
  complex_binding := by decide +kernel
  collapse := {point := 10
               steps := [(0,1),(1,7),(2,4),(3,5),(4,6),(6,7),(8,5),(9,7),(7,5),(5,10)]
               checked := by decide +kernel}

def nerve_0552 : Data Cofaces.Table.row_0552.expanded where
  classifier := Faces.Finite.childFaces_0552
  masks := [1,2,4,5,6,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0553 : Data Cofaces.Table.row_0553.expanded where
  classifier := Faces.Finite.childFaces_0553
  masks := [1,2,4,6,8,9,10,12,14,16,17,18,20,22,24,25,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{0,4},{1,4},{2,4},{1,2,4},{3,4},{0,3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{1,3,5},{2,3,5},{1,2,3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{1,3,4,5},{2,3,4,5},{1,2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,3),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0554 : Data Cofaces.Table.row_0554.expanded where
  classifier := Faces.Finite.childFaces_0554
  masks := [1,2,4,5,6,8,10,16,18,24,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{1,3},{4},{1,4},{3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,2),(2,1),(1,3),(3,4)]
               checked := by decide +kernel}

def nerve_0555 : Data Cofaces.Table.row_0555.expanded where
  classifier := Faces.Finite.childFaces_0555
  masks := [1,2,3,4,8,9,10,11,12,16,17,18,19,20,24,25,26,27,28,32,36,64,65,66,67,72,73,74,75,80,81,82,83,88,89,90,91,128,132,160,164]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{5},{2,5},{6},{0,6},{1,6},{0,1,6},{3,6},{0,3,6},{1,3,6},{0,1,3,6},{4,6},{0,4,6},{1,4,6},{0,1,4,6},{3,4,6},{0,3,4,6},{1,3,4,6},{0,1,3,4,6},{7},{2,7},{5,7},{2,5,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,3),(3,4),(5,2),(6,4),(4,2),(2,7)]
               checked := by decide +kernel}

def nerve_0556 : Data Cofaces.Table.row_0556.expanded where
  classifier := Faces.Finite.childFaces_0556
  masks := [1,2,3,4,6,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0557 : Data Cofaces.Table.row_0557.expanded where
  classifier := Faces.Finite.childFaces_0557
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{1,3,5},{2,3,5},{1,2,3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{1,3,4,5},{2,3,4,5},{1,2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0558 : Data Cofaces.Table.row_0558.expanded where
  classifier := Faces.Finite.childFaces_0558
  masks := [1,2,4,5,8,9,10,12,13,16,20,32,36,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3},{4},{2,4},{5},{2,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(1,3),(3,2),(2,4),(4,5)]
               checked := by decide +kernel}

def nerve_0559 : Data Cofaces.Table.row_0559.expanded where
  classifier := Faces.Finite.childFaces_0559
  masks := [1,2,4,5,8,9,10,12,13,16,20,32,34,40,42,64,68,80,84]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3},{4},{2,4},{5},{1,5},{3,5},{1,3,5},{6},{2,6},{4,6},{2,4,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,2),(1,3),(4,2),(5,3),(3,2),(2,6)]
               checked := by decide +kernel}

def nerve_0560 : Data Cofaces.Table.row_0560.expanded where
  classifier := Faces.Finite.childFaces_0560
  masks := [1,2,4,6,8,9,16,17,18,20,22,24,25,32,33,34,36,38,40,41,48,49,50,52,54,56,57,64,72,128,130,132,134,144,146,148,150,160,162,164,166,176,178,180,182,256,264,320,328]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{4},{0,4},{1,4},{2,4},{1,2,4},{3,4},{0,3,4},{5},{0,5},{1,5},{2,5},{1,2,5},{3,5},{0,3,5},{4,5},{0,4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{0,3,4,5},{6},{3,6},{7},{1,7},{2,7},{1,2,7},{4,7},{1,4,7},{2,4,7},{1,2,4,7},{5,7},{1,5,7},{2,5,7},{1,2,5,7},{4,5,7},{1,4,5,7},{2,4,5,7},{1,2,4,5,7},{8},{3,8},{6,8},{3,6,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,3),(1,2),(2,4),(4,5),(6,3),(7,5),(5,3),(3,8)]
               checked := by decide +kernel}

def nerve_0561 : Data Cofaces.Table.row_0561.expanded where
  classifier := Faces.Finite.childFaces_0561
  masks := [1,2,4,5,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,2),(1,2)]
               checked := by decide +kernel}

def nerve_0562 : Data Cofaces.Table.row_0562.expanded where
  classifier := Faces.Finite.childFaces_0562
  masks := [1,2,4,5,6,8,10]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{1,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(2,1),(1,3)]
               checked := by decide +kernel}

def nerve_0563 : Data Cofaces.Table.row_0563.expanded where
  classifier := Faces.Finite.childFaces_0563
  masks := [1,2,4,5,8,9,10,12,13,16,20]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3},{4},{2,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,2),(1,3),(3,2),(2,4)]
               checked := by decide +kernel}

def nerve_0564 : Data Cofaces.Table.row_0564.expanded where
  classifier := Faces.Finite.childFaces_0564
  masks := [1,2,4,6,8,9,10,12,14,16,17,18,20,22,24,25,26,28,30,32,33,34,36,38,40,42,44,46,48,49,50,52,54,56,58,60,62]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{0,4},{1,4},{2,4},{1,2,4},{3,4},{0,3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{0,5},{1,5},{2,5},{1,2,5},{3,5},{1,3,5},{2,3,5},{1,2,3,5},{4,5},{0,4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{1,3,4,5},{2,3,4,5},{1,2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,4),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0565 : Data Cofaces.Table.row_0565.expanded where
  classifier := Faces.Finite.childFaces_0565
  masks := [1,2,4,5,8,9,10,12,13,16,18,32,33,34,36,37,40,41,42,44,45,64,65,68,69,72,73,76,77,96,97,100,101,104,105,108,109]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3},{4},{1,4},{5},{0,5},{1,5},{2,5},{0,2,5},{3,5},{0,3,5},{1,3,5},{2,3,5},{0,2,3,5},{6},{0,6},{2,6},{0,2,6},{3,6},{0,3,6},{2,3,6},{0,2,3,6},{5,6},{0,5,6},{2,5,6},{0,2,5,6},{3,5,6},{0,3,5,6},{2,3,5,6},{0,2,3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,2),(2,3),(3,5),(4,1),(1,5),(5,6)]
               checked := by decide +kernel}

def nerve_0566 : Data Cofaces.Table.row_0566.expanded where
  classifier := Faces.Finite.childFaces_0566
  masks := [1,2,4,5,8,10,16,17,18,20,21,24,26,32,36,64,65,66,68,69,72,74,80,81,82,84,85,88,90,128,129,130,136,138,144,146,152,154,192,193,194,200,202,208,210,216,218]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{0,4},{1,4},{2,4},{0,2,4},{3,4},{1,3,4},{5},{2,5},{6},{0,6},{1,6},{2,6},{0,2,6},{3,6},{1,3,6},{4,6},{0,4,6},{1,4,6},{2,4,6},{0,2,4,6},{3,4,6},{1,3,4,6},{7},{0,7},{1,7},{3,7},{1,3,7},{4,7},{1,4,7},{3,4,7},{1,3,4,7},{6,7},{0,6,7},{1,6,7},{3,6,7},{1,3,6,7},{4,6,7},{1,4,6,7},{3,4,6,7},{1,3,4,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,6),(1,3),(3,4),(4,6),(5,2),(2,6),(6,7)]
               checked := by decide +kernel}

def nerve_0567 : Data Cofaces.Table.row_0567.expanded where
  classifier := Faces.Finite.childFaces_0567
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0568 : Data Cofaces.Table.row_0568.expanded where
  classifier := Faces.Finite.childFaces_0568
  masks := [1,2,3,4,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0569 : Data Cofaces.Table.row_0569.expanded where
  classifier := Faces.Finite.childFaces_0569
  masks := [1,2,3,4,5,6,7,8,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0570 : Data Cofaces.Table.row_0570.expanded where
  classifier := Faces.Finite.childFaces_0570
  masks := [1,2,3,4,8,9,10,11,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_0571 : Data Cofaces.Table.row_0571.expanded where
  classifier := Faces.Finite.childFaces_0571
  masks := [1,2,4,5,8,9,10,12,13,16,20]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3},{4},{2,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,2),(1,3),(3,2),(2,4)]
               checked := by decide +kernel}

def nerve_0572 : Data Cofaces.Table.row_0572.expanded where
  classifier := Faces.Finite.childFaces_0572
  masks := [1,2,3,4,8,9,10,11,16,17,18,19,20,24,25,26,27,32,40]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{3,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,3),(2,4),(4,3),(3,5)]
               checked := by decide +kernel}

def nerve_0573 : Data Cofaces.Table.row_0573.expanded where
  classifier := Faces.Finite.childFaces_0573
  masks := [1,2,3,4,8,9,10,11,12,16,18,20,24,26,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{1,4},{2,4},{3,4},{1,3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0574 : Data Cofaces.Table.row_0574.expanded where
  classifier := Faces.Finite.childFaces_0574
  masks := [1,2,3,4,8,10,16,17,18,19,20,32,36,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{5},{2,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(2,4),(3,1),(1,4),(4,5)]
               checked := by decide +kernel}

def nerve_0575 : Data Cofaces.Table.row_0575.expanded where
  classifier := Faces.Finite.childFaces_0575
  masks := [1,2,3,4,5,6,7,8,16,20,32,33,34,35,36,37,38,39,40,64,66,72,96,98,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{2,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{6},{1,6},{3,6},{5,6},{1,5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,5),(3,5),(4,2),(2,5),(5,6)]
               checked := by decide +kernel}

def nerve_0576 : Data Cofaces.Table.row_0576.expanded where
  classifier := Faces.Finite.childFaces_0576
  masks := [1,2,3,4,8,12,16,17,18,19,20,24,28,32,33,34,35,36,40,44,48,49,50,51,52,56,60,64,66,68,72,76,80,84,88,92,96,98,100,104,108,112,116,120,124]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{2,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{2,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{1,6},{2,6},{3,6},{2,3,6},{4,6},{2,4,6},{3,4,6},{2,3,4,6},{5,6},{1,5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{2,4,5,6},{3,4,5,6},{2,3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,5),(2,3),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0577 : Data Cofaces.Table.row_0577.expanded where
  classifier := Faces.Finite.childFaces_0577
  masks := [1,2,4,5,8,10,16,17,18,20,21,24,26,32,36,64,65,66,68,69,72,74,80,81,82,84,85,88,90,128,130,136,138,144,146,152,154,192,194,200,202,208,210,216,218]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{0,4},{1,4},{2,4},{0,2,4},{3,4},{1,3,4},{5},{2,5},{6},{0,6},{1,6},{2,6},{0,2,6},{3,6},{1,3,6},{4,6},{0,4,6},{1,4,6},{2,4,6},{0,2,4,6},{3,4,6},{1,3,4,6},{7},{1,7},{3,7},{1,3,7},{4,7},{1,4,7},{3,4,7},{1,3,4,7},{6,7},{1,6,7},{3,6,7},{1,3,6,7},{4,6,7},{1,4,6,7},{3,4,6,7},{1,3,4,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,2),(1,3),(3,4),(4,6),(5,2),(2,6),(6,7)]
               checked := by decide +kernel}

def nerve_0578 : Data Cofaces.Table.row_0578.expanded where
  classifier := Faces.Finite.childFaces_0578
  masks := [1,2,3,4,8,9,10,11,16,20,32,33,34,35,36,40,41,42,43,48,52,64,72,128,129,130,131,132,136,137,138,139,144,148,160,161,162,163,164,168,169,170,171,176,180,256,258,260,272,276,288,292,304,308,384,386,388,400,404,416,420,432,436]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{2,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{4,5},{2,4,5},{6},{3,6},{7},{0,7},{1,7},{0,1,7},{2,7},{3,7},{0,3,7},{1,3,7},{0,1,3,7},{4,7},{2,4,7},{5,7},{0,5,7},{1,5,7},{0,1,5,7},{2,5,7},{3,5,7},{0,3,5,7},{1,3,5,7},{0,1,3,5,7},{4,5,7},{2,4,5,7},{8},{1,8},{2,8},{4,8},{2,4,8},{5,8},{2,5,8},{4,5,8},{2,4,5,8},{7,8},{1,7,8},{2,7,8},{4,7,8},{2,4,7,8},{5,7,8},{2,5,7,8},{4,5,7,8},{2,4,5,7,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,1),(1,7),(2,4),(4,5),(5,7),(6,3),(3,7),(7,8)]
               checked := by decide +kernel}

def nerve_0579 : Data Cofaces.Table.row_0579.expanded where
  classifier := Faces.Finite.childFaces_0579
  masks := [1,2,4,5,8,9,10,12,13,16,20,32,36,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3},{4},{2,4},{5},{2,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(1,3),(3,2),(2,4),(4,5)]
               checked := by decide +kernel}

def nerve_0580 : Data Cofaces.Table.row_0580.expanded where
  classifier := Faces.Finite.childFaces_0580
  masks := [1,2,4,6,8,9,10,12,14,16,18,20,22,32,36,64,68,80,84,96,100]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{1,4},{2,4},{1,2,4},{5},{2,5},{6},{2,6},{4,6},{2,4,6},{5,6},{2,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,3),(1,2),(3,2),(2,6),(4,6),(5,6)]
               checked := by decide +kernel}

def nerve_0581 : Data Cofaces.Table.row_0581.expanded where
  classifier := Faces.Finite.childFaces_0581
  masks := [1,2,4,5,8,9,12,13,16,17,18,20,21,24,25,28,29,32,36,40,44,64,72,128,136,160,168,192,200]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{2,3},{0,2,3},{4},{0,4},{1,4},{2,4},{0,2,4},{3,4},{0,3,4},{2,3,4},{0,2,3,4},{5},{2,5},{3,5},{2,3,5},{6},{3,6},{7},{3,7},{5,7},{3,5,7},{6,7},{3,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,2),(1,4),(2,3),(4,3),(3,7),(5,7),(6,7)]
               checked := by decide +kernel}

def nerve_0582 : Data Cofaces.Table.row_0582.expanded where
  classifier := Faces.Finite.childFaces_0582
  masks := [1,2,4,6,8,9,16,17,18,20,22,24,25,32,33,34,36,38,40,41,48,49,50,52,54,56,57,64,72,128,129,130,132,134,144,146,148,150,160,161,162,164,166,176,178,180,182,256,264,320,328]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{4},{0,4},{1,4},{2,4},{1,2,4},{3,4},{0,3,4},{5},{0,5},{1,5},{2,5},{1,2,5},{3,5},{0,3,5},{4,5},{0,4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{0,3,4,5},{6},{3,6},{7},{0,7},{1,7},{2,7},{1,2,7},{4,7},{1,4,7},{2,4,7},{1,2,4,7},{5,7},{0,5,7},{1,5,7},{2,5,7},{1,2,5,7},{4,5,7},{1,4,5,7},{2,4,5,7},{1,2,4,5,7},{8},{3,8},{6,8},{3,6,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,5),(1,2),(2,4),(4,5),(6,3),(7,5),(5,3),(3,8)]
               checked := by decide +kernel}

def nerve_0583 : Data Cofaces.Table.row_0583.expanded where
  classifier := Faces.Finite.childFaces_0583
  masks := [1,2,4,5,8,10,16,17,18,20,21,24,26,32,34,40,42,64,65,66,68,69,72,74,80,81,82,84,85,88,90,128,136,256,257,260,261,272,273,276,277,320,321,324,325,336,337,340,341,512,520,544,552,640,648]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{0,4},{1,4},{2,4},{0,2,4},{3,4},{1,3,4},{5},{1,5},{3,5},{1,3,5},{6},{0,6},{1,6},{2,6},{0,2,6},{3,6},{1,3,6},{4,6},{0,4,6},{1,4,6},{2,4,6},{0,2,4,6},{3,4,6},{1,3,4,6},{7},{3,7},{8},{0,8},{2,8},{0,2,8},{4,8},{0,4,8},{2,4,8},{0,2,4,8},{6,8},{0,6,8},{2,6,8},{0,2,6,8},{4,6,8},{0,4,6,8},{2,4,6,8},{0,2,4,6,8},{9},{3,9},{5,9},{3,5,9},{7,9},{3,7,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,2),(1,3),(2,4),(4,6),(5,3),(7,3),(8,6),(6,3),(3,9)]
               checked := by decide +kernel}

def nerve_0584 : Data Cofaces.Table.row_0584.expanded where
  classifier := Faces.Finite.childFaces_0584
  masks := [1,2,4,5,8,10,16,17,20,21,32,33,34,36,37,40,42,48,49,52,53,64,68,80,84,128,129,130,132,133,136,138,144,145,148,149,160,161,162,164,165,168,170,176,177,180,181,256,272,512,513,514,520,522,544,546,552,554,640,641,642,648,650,672,674,680,682,1024,1040,1088,1104,1280,1296]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{0,4},{2,4},{0,2,4},{5},{0,5},{1,5},{2,5},{0,2,5},{3,5},{1,3,5},{4,5},{0,4,5},{2,4,5},{0,2,4,5},{6},{2,6},{4,6},{2,4,6},{7},{0,7},{1,7},{2,7},{0,2,7},{3,7},{1,3,7},{4,7},{0,4,7},{2,4,7},{0,2,4,7},{5,7},{0,5,7},{1,5,7},{2,5,7},{0,2,5,7},{3,5,7},{1,3,5,7},{4,5,7},{0,4,5,7},{2,4,5,7},{0,2,4,5,7},{8},{4,8},{9},{0,9},{1,9},{3,9},{1,3,9},{5,9},{1,5,9},{3,5,9},{1,3,5,9},{7,9},{0,7,9},{1,7,9},{3,7,9},{1,3,7,9},{5,7,9},{1,5,7,9},{3,5,7,9},{1,3,5,7,9},{10},{4,10},{6,10},{4,6,10},{8,10},{4,8,10}}
  complex_binding := by decide +kernel
  collapse := {point := 10
               steps := [(0,7),(1,3),(2,4),(3,5),(5,7),(6,4),(8,4),(9,7),(7,4),(4,10)]
               checked := by decide +kernel}

def nerve_0585 : Data Cofaces.Table.row_0585.expanded where
  classifier := Faces.Finite.childFaces_0585
  masks := [1,2,3,4,5,6,7,8,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0586 : Data Cofaces.Table.row_0586.expanded where
  classifier := Faces.Finite.childFaces_0586
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,20,32,36,40,44,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{2,4},{5},{2,5},{3,5},{2,3,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,5),(3,5),(4,5)]
               checked := by decide +kernel}

def nerve_0587 : Data Cofaces.Table.row_0587.expanded where
  classifier := Faces.Finite.childFaces_0587
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,40,64,72,80,88,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{2,4},{3,4},{2,3,4},{5},{3,5},{6},{3,6},{4,6},{3,4,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,2),(2,3),(3,6),(4,6),(5,6)]
               checked := by decide +kernel}

def nerve_0588 : Data Cofaces.Table.row_0588.expanded where
  classifier := Faces.Finite.childFaces_0588
  masks := [1,2,3,4,8,9,10,11,16,17,18,19,20,24,25,26,27,32,40,64,72,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{3,5},{6},{3,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,3),(2,4),(4,3),(3,5),(5,6)]
               checked := by decide +kernel}

def nerve_0589 : Data Cofaces.Table.row_0589.expanded where
  classifier := Faces.Finite.childFaces_0589
  masks := [1,2,4,5,8,9,12,13,16,17,18,20,21,24,25,28,29,32,36,40,44,64,72,128,136,160,168,192,200]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{2,3},{0,2,3},{4},{0,4},{1,4},{2,4},{0,2,4},{3,4},{0,3,4},{2,3,4},{0,2,3,4},{5},{2,5},{3,5},{2,3,5},{6},{3,6},{7},{3,7},{5,7},{3,5,7},{6,7},{3,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,2),(1,4),(2,3),(4,3),(3,7),(5,7),(6,7)]
               checked := by decide +kernel}

def nerve_0590 : Data Cofaces.Table.row_0590.expanded where
  classifier := Faces.Finite.childFaces_0590
  masks := [1,2,3,4,8,9,10,11,16,17,18,19,24,25,26,27,32,33,34,35,36,40,41,42,43,48,49,50,51,56,57,58,59,64,72,80,88,128,144,256,272,320,336,384,400]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{3,4,5},{0,3,4,5},{1,3,4,5},{0,1,3,4,5},{6},{3,6},{4,6},{3,4,6},{7},{4,7},{8},{4,8},{6,8},{4,6,8},{7,8},{4,7,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,1),(1,3),(2,5),(3,4),(5,4),(4,8),(6,8),(7,8)]
               checked := by decide +kernel}

def nerve_0591 : Data Cofaces.Table.row_0591.expanded where
  classifier := Faces.Finite.childFaces_0591
  masks := [1,2,3,4,8,9,10,11,16,17,18,19,20,24,25,26,27,32,40,64,66,68,80,82,84,128,136,160,168]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{3,5},{6},{1,6},{2,6},{4,6},{1,4,6},{2,4,6},{7},{3,7},{5,7},{3,5,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,4),(2,4),(5,3),(6,4),(4,3),(3,7)]
               checked := by decide +kernel}

def nerve_0592 : Data Cofaces.Table.row_0592.expanded where
  classifier := Faces.Finite.childFaces_0592
  masks := [1,2,3,4,8,9,10,11,16,18,24,26,32,33,34,35,36,40,41,42,43,64,72,128,132,160,164,256,264,272,280,320,328]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{1,4},{3,4},{1,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{6},{3,6},{7},{2,7},{5,7},{2,5,7},{8},{3,8},{4,8},{3,4,8},{6,8},{3,6,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,1),(1,3),(2,5),(4,3),(6,3),(7,5),(5,3),(3,8)]
               checked := by decide +kernel}

def nerve_0593 : Data Cofaces.Table.row_0593.expanded where
  classifier := Faces.Finite.childFaces_0593
  masks := [1,2,3,4,5,6,7,8,16,17,18,19,20,21,22,23,32,36,48,52,64,65,66,67,68,69,70,71,72,80,81,82,83,84,85,86,87,128,144,256,258,264,320,322,328,512,528,544,560,640,656]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{5},{2,5},{4,5},{2,4,5},{6},{0,6},{1,6},{0,1,6},{2,6},{0,2,6},{1,2,6},{0,1,2,6},{3,6},{4,6},{0,4,6},{1,4,6},{0,1,4,6},{2,4,6},{0,2,4,6},{1,2,4,6},{0,1,2,4,6},{7},{4,7},{8},{1,8},{3,8},{6,8},{1,6,8},{3,6,8},{9},{4,9},{5,9},{4,5,9},{7,9},{4,7,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,1),(1,6),(2,4),(3,6),(5,4),(7,4),(8,6),(6,4),(4,9)]
               checked := by decide +kernel}

def nerve_0594 : Data Cofaces.Table.row_0594.expanded where
  classifier := Faces.Finite.childFaces_0594
  masks := [1,2,3,4,8,12,16,17,18,19,32,33,34,35,36,40,44,48,49,50,51,64,65,66,67,68,72,76,80,81,82,83,96,97,98,99,100,104,108,112,113,114,115,128,144,256,258,260,264,268,288,292,296,300,320,322,324,328,332,352,356,360,364,512,528,640,656]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{0,4},{1,4},{0,1,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{2,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{6},{0,6},{1,6},{0,1,6},{2,6},{3,6},{2,3,6},{4,6},{0,4,6},{1,4,6},{0,1,4,6},{5,6},{0,5,6},{1,5,6},{0,1,5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{0,4,5,6},{1,4,5,6},{0,1,4,5,6},{7},{4,7},{8},{1,8},{2,8},{3,8},{2,3,8},{5,8},{2,5,8},{3,5,8},{2,3,5,8},{6,8},{1,6,8},{2,6,8},{3,6,8},{2,3,6,8},{5,6,8},{2,5,6,8},{3,5,6,8},{2,3,5,6,8},{9},{4,9},{7,9},{4,7,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,1),(1,6),(2,3),(3,5),(5,6),(7,4),(8,6),(6,4),(4,9)]
               checked := by decide +kernel}

def nerve_0595 : Data Cofaces.Table.row_0595.expanded where
  classifier := Faces.Finite.childFaces_0595
  masks := [1,2,4,5,8,10,16,17,20,21,32,33,34,36,37,40,42,48,49,52,53,64,68,80,84,128,129,130,132,133,136,138,144,145,148,149,160,161,162,164,165,168,170,176,177,180,181,256,272,512,514,520,522,544,546,552,554,640,642,648,650,672,674,680,682,1024,1040,1088,1104,1280,1296]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{0,4},{2,4},{0,2,4},{5},{0,5},{1,5},{2,5},{0,2,5},{3,5},{1,3,5},{4,5},{0,4,5},{2,4,5},{0,2,4,5},{6},{2,6},{4,6},{2,4,6},{7},{0,7},{1,7},{2,7},{0,2,7},{3,7},{1,3,7},{4,7},{0,4,7},{2,4,7},{0,2,4,7},{5,7},{0,5,7},{1,5,7},{2,5,7},{0,2,5,7},{3,5,7},{1,3,5,7},{4,5,7},{0,4,5,7},{2,4,5,7},{0,2,4,5,7},{8},{4,8},{9},{1,9},{3,9},{1,3,9},{5,9},{1,5,9},{3,5,9},{1,3,5,9},{7,9},{1,7,9},{3,7,9},{1,3,7,9},{5,7,9},{1,5,7,9},{3,5,7,9},{1,3,5,7,9},{10},{4,10},{6,10},{4,6,10},{8,10},{4,8,10}}
  complex_binding := by decide +kernel
  collapse := {point := 10
               steps := [(0,2),(1,3),(2,4),(3,5),(5,7),(6,4),(8,4),(9,7),(7,4),(4,10)]
               checked := by decide +kernel}

def nerve_0596 : Data Cofaces.Table.row_0596.expanded where
  classifier := Faces.Finite.childFaces_0596
  masks := [1,2,3,4,8,9,10,11,16,20,32,33,34,35,40,41,42,43,64,65,66,67,68,72,73,74,75,80,84,96,97,98,99,104,105,106,107,128,136,160,168,256,257,258,259,260,264,265,266,267,272,276,288,289,290,291,296,297,298,299,320,321,322,323,324,328,329,330,331,336,340,352,353,354,355,360,361,362,363,512,544,1024,1026,1028,1040,1044,1088,1092,1104,1108,1280,1282,1284,1296,1300,1344,1348,1360,1364,2048,2080,2176,2208,2560,2592]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{2,4},{5},{0,5},{1,5},{0,1,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{6},{0,6},{1,6},{0,1,6},{2,6},{3,6},{0,3,6},{1,3,6},{0,1,3,6},{4,6},{2,4,6},{5,6},{0,5,6},{1,5,6},{0,1,5,6},{3,5,6},{0,3,5,6},{1,3,5,6},{0,1,3,5,6},{7},{3,7},{5,7},{3,5,7},{8},{0,8},{1,8},{0,1,8},{2,8},{3,8},{0,3,8},{1,3,8},{0,1,3,8},{4,8},{2,4,8},{5,8},{0,5,8},{1,5,8},{0,1,5,8},{3,5,8},{0,3,5,8},{1,3,5,8},{0,1,3,5,8},{6,8},{0,6,8},{1,6,8},{0,1,6,8},{2,6,8},{3,6,8},{0,3,6,8},{1,3,6,8},{0,1,3,6,8},{4,6,8},{2,4,6,8},{5,6,8},{0,5,6,8},{1,5,6,8},{0,1,5,6,8},{3,5,6,8},{0,3,5,6,8},{1,3,5,6,8},{0,1,3,5,6,8},{9},{5,9},{10},{1,10},{2,10},{4,10},{2,4,10},{6,10},{2,6,10},{4,6,10},{2,4,6,10},{8,10},{1,8,10},{2,8,10},{4,8,10},{2,4,8,10},{6,8,10},{2,6,8,10},{4,6,8,10},{2,4,6,8,10},{11},{5,11},{7,11},{5,7,11},{9,11},{5,9,11}}
  complex_binding := by decide +kernel
  collapse := {point := 11
               steps := [(0,1),(1,8),(2,4),(3,5),(4,6),(6,8),(7,5),(9,5),(10,8),(8,5),(5,11)]
               checked := by decide +kernel}

def nerve_0597 : Data Cofaces.Table.row_0597.expanded where
  classifier := Faces.Finite.childFaces_0597
  masks := [1,2,3,4,8,10,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{1,3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_0598 : Data Cofaces.Table.row_0598.expanded where
  classifier := Faces.Finite.childFaces_0598
  masks := [1,2,3,4,6,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0599 : Data Cofaces.Table.row_0599.expanded where
  classifier := Faces.Finite.childFaces_0599
  masks := [1,2,3,4,6,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0600 : Data Cofaces.Table.row_0600.expanded where
  classifier := Faces.Finite.childFaces_0600
  masks := [1,2,3,4,6,8,10,12,14,16,18,20,22,24,26,28,30]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{1,3},{2,3},{1,2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0601 : Data Cofaces.Table.row_0601.expanded where
  classifier := Faces.Finite.childFaces_0601
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0602 : Data Cofaces.Table.row_0602.expanded where
  classifier := Faces.Finite.childFaces_0602
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0603 : Data Cofaces.Table.row_0603.expanded where
  classifier := Faces.Finite.childFaces_0603
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0604 : Data Cofaces.Table.row_0604.expanded where
  classifier := Faces.Finite.childFaces_0604
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,18,20,22,24,26,28,30]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0605 : Data Cofaces.Table.row_0605.expanded where
  classifier := Faces.Finite.childFaces_0605
  masks := [1,2,3,4,6,8,10,12,14,16,18,20,22,24,26,28,30]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{1,3},{2,3},{1,2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0606 : Data Cofaces.Table.row_0606.expanded where
  classifier := Faces.Finite.childFaces_0606
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{1,3,5},{2,3,5},{1,2,3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{1,3,4,5},{2,3,4,5},{1,2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0607 : Data Cofaces.Table.row_0607.expanded where
  classifier := Faces.Finite.childFaces_0607
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0608 : Data Cofaces.Table.row_0608.expanded where
  classifier := Faces.Finite.childFaces_0608
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0609 : Data Cofaces.Table.row_0609.expanded where
  classifier := Faces.Finite.childFaces_0609
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

end RauzyN4.Coloured.Common.Cofaces.Nerves.Table

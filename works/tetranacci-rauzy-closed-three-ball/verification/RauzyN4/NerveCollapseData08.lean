import RauzyN4.OriginalNerveCertificates
import RauzyN4.CofaceChildFaces08

noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.Nerves.Table
open Faces
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def nerve_0488 : Data Cofaces.Table.row_0488.expanded where
  classifier := Faces.Finite.childFaces_0488
  masks := [1,2,4,5,6,8,9,16,17,18,20,21,22,24,25]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{0,3},{4},{0,4},{1,4},{2,4},{0,2,4},{1,2,4},{3,4},{0,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,4),(1,2),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_0489 : Data Cofaces.Table.row_0489.expanded where
  classifier := Faces.Finite.childFaces_0489
  masks := [1,2,4,5,8,9,16,18,20,32,34,40,64,65,68,69,72,73,80,84,96,104,128,130,132,136,144,146,148,160,162,168,192,196,200,208,212,224,232]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{4},{1,4},{2,4},{5},{1,5},{3,5},{6},{0,6},{2,6},{0,2,6},{3,6},{0,3,6},{4,6},{2,4,6},{5,6},{3,5,6},{7},{1,7},{2,7},{3,7},{4,7},{1,4,7},{2,4,7},{5,7},{1,5,7},{3,5,7},{6,7},{2,6,7},{3,6,7},{4,6,7},{2,4,6,7},{5,6,7},{3,5,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,6),(1,7),(2,4),(3,5),(4,6),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0490 : Data Cofaces.Table.row_0490.expanded where
  classifier := Faces.Finite.childFaces_0490
  masks := [1,2,3,4,5,6,7,8,10]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(2,1),(1,3)]
               checked := by decide +kernel}

def nerve_0491 : Data Cofaces.Table.row_0491.expanded where
  classifier := Faces.Finite.childFaces_0491
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,18,20,22,24,26,28,30,32,36,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{2,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0492 : Data Cofaces.Table.row_0492.expanded where
  classifier := Faces.Finite.childFaces_0492
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,24,26,32,34,40,42,48,50,56,58,64,72,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{1,4},{3,4},{1,3,4},{5},{1,5},{3,5},{1,3,5},{4,5},{1,4,5},{3,4,5},{1,3,4,5},{6},{3,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,3),(2,3),(3,5),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0493 : Data Cofaces.Table.row_0493.expanded where
  classifier := Faces.Finite.childFaces_0493
  masks := [1,2,4,5,8,10,12,16,17,20,21]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{2,3},{4},{0,4},{2,4},{0,2,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,2),(1,3),(3,2),(2,4)]
               checked := by decide +kernel}

def nerve_0494 : Data Cofaces.Table.row_0494.expanded where
  classifier := Faces.Finite.childFaces_0494
  masks := [1,2,3,4,5,6,7,8,16,18,20,22,32,34,36,38,48,50,52,54,64,72,80,96,112,128,132,160,164]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{1,4},{2,4},{1,2,4},{5},{1,5},{2,5},{1,2,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{6},{3,6},{4,6},{5,6},{4,5,6},{7},{2,7},{5,7},{2,5,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,2),(2,5),(3,6),(4,5),(6,5),(5,7)]
               checked := by decide +kernel}

def nerve_0495 : Data Cofaces.Table.row_0495.expanded where
  classifier := Faces.Finite.childFaces_0495
  masks := [1,2,3,4,8,10,16,20,24,32,36,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{1,3},{4},{2,4},{3,4},{5},{2,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,3),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0496 : Data Cofaces.Table.row_0496.expanded where
  classifier := Faces.Finite.childFaces_0496
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0497 : Data Cofaces.Table.row_0497.expanded where
  classifier := Faces.Finite.childFaces_0497
  masks := [1,2,3,4,5,8,10,16,20,32,36,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{1,3},{4},{2,4},{5},{2,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(3,1),(1,0),(0,2),(2,4),(4,5)]
               checked := by decide +kernel}

def nerve_0498 : Data Cofaces.Table.row_0498.expanded where
  classifier := Faces.Finite.childFaces_0498
  masks := [1,2,3,4,5,8,9,12,13,16,18,32,36,40,44,64,68,72,76,96,100,104,108,128,132,136,140,160,164,168,172,192,196,200,204,224,228,232,236]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{2,3},{0,2,3},{4},{1,4},{5},{2,5},{3,5},{2,3,5},{6},{2,6},{3,6},{2,3,6},{5,6},{2,5,6},{3,5,6},{2,3,5,6},{7},{2,7},{3,7},{2,3,7},{5,7},{2,5,7},{3,5,7},{2,3,5,7},{6,7},{2,6,7},{3,6,7},{2,3,6,7},{5,6,7},{2,5,6,7},{3,5,6,7},{2,3,5,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(2,3),(4,1),(1,0),(0,3),(3,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0499 : Data Cofaces.Table.row_0499.expanded where
  classifier := Faces.Finite.childFaces_0499
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{1,3,5},{2,3,5},{1,2,3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{1,3,4,5},{2,3,4,5},{1,2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0500 : Data Cofaces.Table.row_0500.expanded where
  classifier := Faces.Finite.childFaces_0500
  masks := [1,2,3,4,5,6,7,8,9,12,13,16,18,32,40]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{2,3},{0,2,3},{4},{1,4},{5},{3,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(4,1),(1,2),(2,3),(3,5)]
               checked := by decide +kernel}

def nerve_0501 : Data Cofaces.Table.row_0501.expanded where
  classifier := Faces.Finite.childFaces_0501
  masks := [1,2,3,4,5,6,7,8,9,12,13,16,18,32,40,64,72,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{2,3},{0,2,3},{4},{1,4},{5},{3,5},{6},{3,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,2),(4,1),(1,2),(2,3),(3,5),(5,6)]
               checked := by decide +kernel}

def nerve_0502 : Data Cofaces.Table.row_0502.expanded where
  classifier := Faces.Finite.childFaces_0502
  masks := [1,2,3,4,5,6,7,8,9,12,13,16,17,20,21,24,25,28,29,32,34,64,72,80,88,128,136,144,152,192,200,208,216,256,264,272,280,320,328,336,344,384,392,400,408,448,456,464,472]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{2,3},{0,2,3},{4},{0,4},{2,4},{0,2,4},{3,4},{0,3,4},{2,3,4},{0,2,3,4},{5},{1,5},{6},{3,6},{4,6},{3,4,6},{7},{3,7},{4,7},{3,4,7},{6,7},{3,6,7},{4,6,7},{3,4,6,7},{8},{3,8},{4,8},{3,4,8},{6,8},{3,6,8},{4,6,8},{3,4,6,8},{7,8},{3,7,8},{4,7,8},{3,4,7,8},{6,7,8},{3,6,7,8},{4,6,7,8},{3,4,6,7,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,2),(3,4),(5,1),(1,2),(2,4),(4,6),(6,7),(7,8)]
               checked := by decide +kernel}

def nerve_0503 : Data Cofaces.Table.row_0503.expanded where
  classifier := Faces.Finite.childFaces_0503
  masks := [1,2,3,4,8,12,16,18,32,36,40,44,48,64,68,72,76,80,96,100,104,108,112,128,132,136,140,160,164,168,172,192,196,200,204,224,228,232,236]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{1,4},{5},{2,5},{3,5},{2,3,5},{4,5},{6},{2,6},{3,6},{2,3,6},{4,6},{5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{7},{2,7},{3,7},{2,3,7},{5,7},{2,5,7},{3,5,7},{2,3,5,7},{6,7},{2,6,7},{3,6,7},{2,3,6,7},{5,6,7},{2,5,6,7},{3,5,6,7},{2,3,5,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,4),(2,3),(3,5),(4,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0504 : Data Cofaces.Table.row_0504.expanded where
  classifier := Faces.Finite.childFaces_0504
  masks := [1,2,3,4,5,6,7,8,16,18,20,22,32,34,36,38,48,50,52,54,64,72,80,96,112,128,132,160,164,192,224,256,264,288,320,328,352,384,416,448,480]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{1,4},{2,4},{1,2,4},{5},{1,5},{2,5},{1,2,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{6},{3,6},{4,6},{5,6},{4,5,6},{7},{2,7},{5,7},{2,5,7},{6,7},{5,6,7},{8},{3,8},{5,8},{6,8},{3,6,8},{5,6,8},{7,8},{5,7,8},{6,7,8},{5,6,7,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,1),(1,2),(2,5),(3,6),(4,5),(5,6),(6,7),(7,8)]
               checked := by decide +kernel}

def nerve_0505 : Data Cofaces.Table.row_0505.expanded where
  classifier := Faces.Finite.childFaces_0505
  masks := [1,2,4,6,8,9,16,18,20,22,24,32,34,36,38,40,48,50,52,54,56,64,65,72,73,96,104,128,130,132,134,136,144,146,148,150,160,162,164,166,168,176,178,180,182,192,200,224,232]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{4},{1,4},{2,4},{1,2,4},{3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{6},{0,6},{3,6},{0,3,6},{5,6},{3,5,6},{7},{1,7},{2,7},{1,2,7},{3,7},{4,7},{1,4,7},{2,4,7},{1,2,4,7},{5,7},{1,5,7},{2,5,7},{1,2,5,7},{3,5,7},{4,5,7},{1,4,5,7},{2,4,5,7},{1,2,4,5,7},{6,7},{3,6,7},{5,6,7},{3,5,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,3),(1,2),(2,4),(3,5),(4,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0506 : Data Cofaces.Table.row_0506.expanded where
  classifier := Faces.Finite.childFaces_0506
  masks := [1,2,3,4,5,6,7,8,16,24,32,34,36,38,64,66,68,70,96,98,100,102,128,136,144,152,160,192,224,256,264,272,280,288,320,352,384,392,400,408,416,448,480,512,516,576,580,768,832,1024,1032,1040,1048,1088,1152,1160,1168,1176,1280,1288,1296,1304,1344,1408,1416,1424,1432,1536,1600,1792,1856]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{3,4},{5},{1,5},{2,5},{1,2,5},{6},{1,6},{2,6},{1,2,6},{5,6},{1,5,6},{2,5,6},{1,2,5,6},{7},{3,7},{4,7},{3,4,7},{5,7},{6,7},{5,6,7},{8},{3,8},{4,8},{3,4,8},{5,8},{6,8},{5,6,8},{7,8},{3,7,8},{4,7,8},{3,4,7,8},{5,7,8},{6,7,8},{5,6,7,8},{9},{2,9},{6,9},{2,6,9},{8,9},{6,8,9},{10},{3,10},{4,10},{3,4,10},{6,10},{7,10},{3,7,10},{4,7,10},{3,4,7,10},{8,10},{3,8,10},{4,8,10},{3,4,8,10},{6,8,10},{7,8,10},{3,7,8,10},{4,7,8,10},{3,4,7,8,10},{9,10},{6,9,10},{8,9,10},{6,8,9,10}}
  complex_binding := by decide +kernel
  collapse := {point := 10
               steps := [(0,1),(1,2),(2,6),(3,4),(4,7),(5,6),(6,8),(7,8),(8,9),(9,10)]
               checked := by decide +kernel}

def nerve_0507 : Data Cofaces.Table.row_0507.expanded where
  classifier := Faces.Finite.childFaces_0507
  masks := [1,2,4,5,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,2),(1,2)]
               checked := by decide +kernel}

def nerve_0508 : Data Cofaces.Table.row_0508.expanded where
  classifier := Faces.Finite.childFaces_0508
  masks := [1,2,4,5,6,8,9,10,12,13,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{0,3},{1,3},{2,3},{0,2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0509 : Data Cofaces.Table.row_0509.expanded where
  classifier := Faces.Finite.childFaces_0509
  masks := [1,2,4,6,8,9,10,12,14,16,17,18,20,22,24,25,26,28,30,32,33,34,36,38,40,42,44,46,48,49,50,52,54,56,58,60,62]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{0,4},{1,4},{2,4},{1,2,4},{3,4},{0,3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{0,5},{1,5},{2,5},{1,2,5},{3,5},{1,3,5},{2,3,5},{1,2,3,5},{4,5},{0,4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{1,3,4,5},{2,3,4,5},{1,2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,4),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0510 : Data Cofaces.Table.row_0510.expanded where
  classifier := Faces.Finite.childFaces_0510
  masks := [1,2,4,5,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,2),(1,2)]
               checked := by decide +kernel}

def nerve_0511 : Data Cofaces.Table.row_0511.expanded where
  classifier := Faces.Finite.childFaces_0511
  masks := [1,2,4,5,6,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0512 : Data Cofaces.Table.row_0512.expanded where
  classifier := Faces.Finite.childFaces_0512
  masks := [1,2,4,5,8,9,10,12,13,16,17,18,20,21,24,25,26,28,29,32,33,36,37,40,41,44,45,48,49,52,53,56,57,60,61]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3},{4},{0,4},{1,4},{2,4},{0,2,4},{3,4},{0,3,4},{1,3,4},{2,3,4},{0,2,3,4},{5},{0,5},{2,5},{0,2,5},{3,5},{0,3,5},{2,3,5},{0,2,3,5},{4,5},{0,4,5},{2,4,5},{0,2,4,5},{3,4,5},{0,3,4,5},{2,3,4,5},{0,2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(1,3),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0513 : Data Cofaces.Table.row_0513.expanded where
  classifier := Faces.Finite.childFaces_0513
  masks := [1,2,4,5,8,9,10,12,13]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_0514 : Data Cofaces.Table.row_0514.expanded where
  classifier := Faces.Finite.childFaces_0514
  masks := [1,2,3,4,8,9,10,11,12,16,17,20,24,25,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{0,4},{2,4},{3,4},{0,3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,3),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0515 : Data Cofaces.Table.row_0515.expanded where
  classifier := Faces.Finite.childFaces_0515
  masks := [1,2,4,5,8,10,16,17,18,20,21,24,26,32,33,34,36,37,40,42,48,49,50,52,53,56,58,64,65,66,72,74,80,82,88,90,96,97,98,104,106,112,114,120,122]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{0,4},{1,4},{2,4},{0,2,4},{3,4},{1,3,4},{5},{0,5},{1,5},{2,5},{0,2,5},{3,5},{1,3,5},{4,5},{0,4,5},{1,4,5},{2,4,5},{0,2,4,5},{3,4,5},{1,3,4,5},{6},{0,6},{1,6},{3,6},{1,3,6},{4,6},{1,4,6},{3,4,6},{1,3,4,6},{5,6},{0,5,6},{1,5,6},{3,5,6},{1,3,5,6},{4,5,6},{1,4,5,6},{3,4,5,6},{1,3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,5),(1,3),(2,4),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0516 : Data Cofaces.Table.row_0516.expanded where
  classifier := Faces.Finite.childFaces_0516
  masks := [1,2,4,5,6,8,9,10,16,17,18,20,21,22,24,25,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{0,3},{1,3},{4},{0,4},{1,4},{2,4},{0,2,4},{1,2,4},{3,4},{0,3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,4),(1,4),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_0517 : Data Cofaces.Table.row_0517.expanded where
  classifier := Faces.Finite.childFaces_0517
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0518 : Data Cofaces.Table.row_0518.expanded where
  classifier := Faces.Finite.childFaces_0518
  masks := [1,2,3,4,6,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0519 : Data Cofaces.Table.row_0519.expanded where
  classifier := Faces.Finite.childFaces_0519
  masks := [1,2,3,4,5,6,7,8,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0520 : Data Cofaces.Table.row_0520.expanded where
  classifier := Faces.Finite.childFaces_0520
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0521 : Data Cofaces.Table.row_0521.expanded where
  classifier := Faces.Finite.childFaces_0521
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0522 : Data Cofaces.Table.row_0522.expanded where
  classifier := Faces.Finite.childFaces_0522
  masks := [1,2,3,4,5,6,7,8,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0523 : Data Cofaces.Table.row_0523.expanded where
  classifier := Faces.Finite.childFaces_0523
  masks := [1,2,3,4,5,6,7,8,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0524 : Data Cofaces.Table.row_0524.expanded where
  classifier := Faces.Finite.childFaces_0524
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,24,32,40,48,56]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{3,4},{5},{3,5},{4,5},{3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0525 : Data Cofaces.Table.row_0525.expanded where
  classifier := Faces.Finite.childFaces_0525
  masks := [1,2,3,4,8,9,10,11,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_0526 : Data Cofaces.Table.row_0526.expanded where
  classifier := Faces.Finite.childFaces_0526
  masks := [1,2,3,4,8,9,10,11,12,16,18,20,24,26,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{1,4},{2,4},{3,4},{1,3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0527 : Data Cofaces.Table.row_0527.expanded where
  classifier := Faces.Finite.childFaces_0527
  masks := [1,2,3,4,8,12,16,17,18,19,20,24,28,32,33,34,35,36,40,44,48,49,50,51,52,56,60,64,66,68,72,76,80,84,88,92,96,98,100,104,108,112,116,120,124]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{2,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{2,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{1,6},{2,6},{3,6},{2,3,6},{4,6},{2,4,6},{3,4,6},{2,3,4,6},{5,6},{1,5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{2,4,5,6},{3,4,5,6},{2,3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,5),(2,3),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0528 : Data Cofaces.Table.row_0528.expanded where
  classifier := Faces.Finite.childFaces_0528
  masks := [1,2,4,5,8,9,10,12,13,16,20,32,36,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3},{4},{2,4},{5},{2,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(1,3),(3,2),(2,4),(4,5)]
               checked := by decide +kernel}

def nerve_0529 : Data Cofaces.Table.row_0529.expanded where
  classifier := Faces.Finite.childFaces_0529
  masks := [1,2,4,5,8,9,10,12,13,16,20,32,33,34,40,41,42,64,68,80,84]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3},{4},{2,4},{5},{0,5},{1,5},{3,5},{0,3,5},{1,3,5},{6},{2,6},{4,6},{2,4,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,3),(1,3),(4,2),(5,3),(3,2),(2,6)]
               checked := by decide +kernel}

def nerve_0530 : Data Cofaces.Table.row_0530.expanded where
  classifier := Faces.Finite.childFaces_0530
  masks := [1,2,4,6,8,9,16,17,18,20,22,24,25,32,33,34,36,38,40,41,48,49,50,52,54,56,57,64,72,128,129,130,132,134,144,146,148,150,160,161,162,164,166,176,178,180,182,256,264,320,328]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{4},{0,4},{1,4},{2,4},{1,2,4},{3,4},{0,3,4},{5},{0,5},{1,5},{2,5},{1,2,5},{3,5},{0,3,5},{4,5},{0,4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{0,3,4,5},{6},{3,6},{7},{0,7},{1,7},{2,7},{1,2,7},{4,7},{1,4,7},{2,4,7},{1,2,4,7},{5,7},{0,5,7},{1,5,7},{2,5,7},{1,2,5,7},{4,5,7},{1,4,5,7},{2,4,5,7},{1,2,4,5,7},{8},{3,8},{6,8},{3,6,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,5),(1,2),(2,4),(4,5),(6,3),(7,5),(5,3),(3,8)]
               checked := by decide +kernel}

def nerve_0531 : Data Cofaces.Table.row_0531.expanded where
  classifier := Faces.Finite.childFaces_0531
  masks := [1,2,3,4,8,9,10,11,16,17,18,19,20,24,25,26,27,32,40,64,72,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{3,5},{6},{3,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,3),(2,4),(4,3),(3,5),(5,6)]
               checked := by decide +kernel}

def nerve_0532 : Data Cofaces.Table.row_0532.expanded where
  classifier := Faces.Finite.childFaces_0532
  masks := [1,2,3,4,8,9,10,11,16,17,18,19,20,24,25,26,27,32,40,64,66,68,80,82,84,128,136,160,168]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{3,5},{6},{1,6},{2,6},{4,6},{1,4,6},{2,4,6},{7},{3,7},{5,7},{3,5,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,4),(2,4),(5,3),(6,4),(4,3),(3,7)]
               checked := by decide +kernel}

def nerve_0533 : Data Cofaces.Table.row_0533.expanded where
  classifier := Faces.Finite.childFaces_0533
  masks := [1,2,3,4,8,12,16,17,18,19,32,33,34,35,36,40,44,48,49,50,51,64,65,66,67,68,72,76,80,81,82,83,96,97,98,99,100,104,108,112,113,114,115,128,144,256,258,260,264,268,288,292,296,300,320,322,324,328,332,352,356,360,364,512,528,640,656]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{0,4},{1,4},{0,1,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{2,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{6},{0,6},{1,6},{0,1,6},{2,6},{3,6},{2,3,6},{4,6},{0,4,6},{1,4,6},{0,1,4,6},{5,6},{0,5,6},{1,5,6},{0,1,5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{0,4,5,6},{1,4,5,6},{0,1,4,5,6},{7},{4,7},{8},{1,8},{2,8},{3,8},{2,3,8},{5,8},{2,5,8},{3,5,8},{2,3,5,8},{6,8},{1,6,8},{2,6,8},{3,6,8},{2,3,6,8},{5,6,8},{2,5,6,8},{3,5,6,8},{2,3,5,6,8},{9},{4,9},{7,9},{4,7,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,1),(1,6),(2,3),(3,5),(5,6),(7,4),(8,6),(6,4),(4,9)]
               checked := by decide +kernel}

def nerve_0534 : Data Cofaces.Table.row_0534.expanded where
  classifier := Faces.Finite.childFaces_0534
  masks := [1,2,4,5,8,9,10,12,13]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_0535 : Data Cofaces.Table.row_0535.expanded where
  classifier := Faces.Finite.childFaces_0535
  masks := [1,2,3,4,8,9,10,11,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0536 : Data Cofaces.Table.row_0536.expanded where
  classifier := Faces.Finite.childFaces_0536
  masks := [1,2,4,5,8,10,16,17,18,20,21,24,26,32,33,34,36,37,40,42,48,49,50,52,53,56,58,64,66,72,74,80,82,88,90,96,98,104,106,112,114,120,122]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{0,4},{1,4},{2,4},{0,2,4},{3,4},{1,3,4},{5},{0,5},{1,5},{2,5},{0,2,5},{3,5},{1,3,5},{4,5},{0,4,5},{1,4,5},{2,4,5},{0,2,4,5},{3,4,5},{1,3,4,5},{6},{1,6},{3,6},{1,3,6},{4,6},{1,4,6},{3,4,6},{1,3,4,6},{5,6},{1,5,6},{3,5,6},{1,3,5,6},{4,5,6},{1,4,5,6},{3,4,5,6},{1,3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,2),(1,3),(2,4),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0537 : Data Cofaces.Table.row_0537.expanded where
  classifier := Faces.Finite.childFaces_0537
  masks := [1,2,3,4,8,9,10,11,16,17,18,19,20,24,25,26,27]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_0538 : Data Cofaces.Table.row_0538.expanded where
  classifier := Faces.Finite.childFaces_0538
  masks := [1,2,3,4,5,6,7,8,16,17,18,19,20,21,22,23,24,32,34,40,48,50,56]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{5},{1,5},{3,5},{4,5},{1,4,5},{3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,4),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0539 : Data Cofaces.Table.row_0539.expanded where
  classifier := Faces.Finite.childFaces_0539
  masks := [1,2,3,4,8,9,10,11,16,20,32,33,34,35,36,40,41,42,43,48,52,64,65,66,67,68,72,73,74,75,80,84,96,97,98,99,100,104,105,106,107,112,116,128,130,132,144,148,160,164,176,180,192,194,196,208,212,224,228,240,244]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{2,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{4,5},{2,4,5},{6},{0,6},{1,6},{0,1,6},{2,6},{3,6},{0,3,6},{1,3,6},{0,1,3,6},{4,6},{2,4,6},{5,6},{0,5,6},{1,5,6},{0,1,5,6},{2,5,6},{3,5,6},{0,3,5,6},{1,3,5,6},{0,1,3,5,6},{4,5,6},{2,4,5,6},{7},{1,7},{2,7},{4,7},{2,4,7},{5,7},{2,5,7},{4,5,7},{2,4,5,7},{6,7},{1,6,7},{2,6,7},{4,6,7},{2,4,6,7},{5,6,7},{2,5,6,7},{4,5,6,7},{2,4,5,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,6),(2,4),(3,5),(4,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0540 : Data Cofaces.Table.row_0540.expanded where
  classifier := Faces.Finite.childFaces_0540
  masks := [1,2,4,6,8,9,10,12,14,16,20,32,36,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{2,4},{5},{2,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,3),(1,2),(3,2),(2,4),(4,5)]
               checked := by decide +kernel}

def nerve_0541 : Data Cofaces.Table.row_0541.expanded where
  classifier := Faces.Finite.childFaces_0541
  masks := [1,2,4,5,8,9,10,12,13,16,20,32,34,40,42,64,68,80,84]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3},{4},{2,4},{5},{1,5},{3,5},{1,3,5},{6},{2,6},{4,6},{2,4,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,2),(1,3),(4,2),(5,3),(3,2),(2,6)]
               checked := by decide +kernel}

def nerve_0542 : Data Cofaces.Table.row_0542.expanded where
  classifier := Faces.Finite.childFaces_0542
  masks := [1,2,4,5,8,10,16,17,18,20,21,24,26,32,33,34,36,37,40,42,48,49,50,52,53,56,58,64,72,128,129,132,133,144,145,148,149,160,161,164,165,176,177,180,181,256,264,320,328]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{0,4},{1,4},{2,4},{0,2,4},{3,4},{1,3,4},{5},{0,5},{1,5},{2,5},{0,2,5},{3,5},{1,3,5},{4,5},{0,4,5},{1,4,5},{2,4,5},{0,2,4,5},{3,4,5},{1,3,4,5},{6},{3,6},{7},{0,7},{2,7},{0,2,7},{4,7},{0,4,7},{2,4,7},{0,2,4,7},{5,7},{0,5,7},{2,5,7},{0,2,5,7},{4,5,7},{0,4,5,7},{2,4,5,7},{0,2,4,5,7},{8},{3,8},{6,8},{3,6,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,2),(1,3),(2,4),(4,5),(6,3),(7,5),(5,3),(3,8)]
               checked := by decide +kernel}

def nerve_0543 : Data Cofaces.Table.row_0543.expanded where
  classifier := Faces.Finite.childFaces_0543
  masks := [1,2,4,5,8,9,12,13,16,17,18,20,21,24,25,28,29,32,40,64,72,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{2,3},{0,2,3},{4},{0,4},{1,4},{2,4},{0,2,4},{3,4},{0,3,4},{2,3,4},{0,2,3,4},{5},{3,5},{6},{3,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,2),(1,4),(2,3),(4,3),(3,5),(5,6)]
               checked := by decide +kernel}

def nerve_0544 : Data Cofaces.Table.row_0544.expanded where
  classifier := Faces.Finite.childFaces_0544
  masks := [1,2,3,4,8,9,10,11,16,17,18,19,20,24,25,26,27,32,40,64,68,80,84,128,136,160,168]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{3,5},{6},{2,6},{4,6},{2,4,6},{7},{3,7},{5,7},{3,5,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,3),(2,4),(5,3),(6,4),(4,3),(3,7)]
               checked := by decide +kernel}

def nerve_0545 : Data Cofaces.Table.row_0545.expanded where
  classifier := Faces.Finite.childFaces_0545
  masks := [1,2,4,5,8,10,16,17,20,21,32,33,34,36,37,40,42,48,49,52,53,64,65,66,68,69,72,74,80,81,84,85,96,97,98,100,101,104,106,112,113,116,117,128,144,256,258,264,266,288,290,296,298,320,322,328,330,352,354,360,362,512,528,640,656]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{0,4},{2,4},{0,2,4},{5},{0,5},{1,5},{2,5},{0,2,5},{3,5},{1,3,5},{4,5},{0,4,5},{2,4,5},{0,2,4,5},{6},{0,6},{1,6},{2,6},{0,2,6},{3,6},{1,3,6},{4,6},{0,4,6},{2,4,6},{0,2,4,6},{5,6},{0,5,6},{1,5,6},{2,5,6},{0,2,5,6},{3,5,6},{1,3,5,6},{4,5,6},{0,4,5,6},{2,4,5,6},{0,2,4,5,6},{7},{4,7},{8},{1,8},{3,8},{1,3,8},{5,8},{1,5,8},{3,5,8},{1,3,5,8},{6,8},{1,6,8},{3,6,8},{1,3,6,8},{5,6,8},{1,5,6,8},{3,5,6,8},{1,3,5,6,8},{9},{4,9},{7,9},{4,7,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,2),(1,3),(2,4),(3,5),(5,6),(7,4),(8,6),(6,4),(4,9)]
               checked := by decide +kernel}

def nerve_0546 : Data Cofaces.Table.row_0546.expanded where
  classifier := Faces.Finite.childFaces_0546
  masks := [1,2,4,5,8,9,12,13,16,17,18,20,21,24,25,28,29,32,40,64,72,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{2,3},{0,2,3},{4},{0,4},{1,4},{2,4},{0,2,4},{3,4},{0,3,4},{2,3,4},{0,2,3,4},{5},{3,5},{6},{3,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,2),(1,4),(2,3),(4,3),(3,5),(5,6)]
               checked := by decide +kernel}

def nerve_0547 : Data Cofaces.Table.row_0547.expanded where
  classifier := Faces.Finite.childFaces_0547
  masks := [1,2,3,4,8,9,10,11,16,17,18,19,20,24,25,26,27,32,40,64,65,68,80,81,84,128,136,160,168]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{3,5},{6},{0,6},{2,6},{4,6},{0,4,6},{2,4,6},{7},{3,7},{5,7},{3,5,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,4),(1,3),(2,4),(5,3),(6,4),(4,3),(3,7)]
               checked := by decide +kernel}

def nerve_0548 : Data Cofaces.Table.row_0548.expanded where
  classifier := Faces.Finite.childFaces_0548
  masks := [1,2,4,5,8,10,16,17,20,21,32,33,34,36,37,40,42,48,49,52,53,64,65,66,68,69,72,74,80,81,84,85,96,97,98,100,101,104,106,112,113,116,117,128,144,256,257,258,264,266,288,290,296,298,320,321,322,328,330,352,354,360,362,512,528,640,656]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{0,4},{2,4},{0,2,4},{5},{0,5},{1,5},{2,5},{0,2,5},{3,5},{1,3,5},{4,5},{0,4,5},{2,4,5},{0,2,4,5},{6},{0,6},{1,6},{2,6},{0,2,6},{3,6},{1,3,6},{4,6},{0,4,6},{2,4,6},{0,2,4,6},{5,6},{0,5,6},{1,5,6},{2,5,6},{0,2,5,6},{3,5,6},{1,3,5,6},{4,5,6},{0,4,5,6},{2,4,5,6},{0,2,4,5,6},{7},{4,7},{8},{0,8},{1,8},{3,8},{1,3,8},{5,8},{1,5,8},{3,5,8},{1,3,5,8},{6,8},{0,6,8},{1,6,8},{3,6,8},{1,3,6,8},{5,6,8},{1,5,6,8},{3,5,6,8},{1,3,5,6,8},{9},{4,9},{7,9},{4,7,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,6),(1,3),(2,4),(3,5),(5,6),(7,4),(8,6),(6,4),(4,9)]
               checked := by decide +kernel}

end RauzyN4.Coloured.Common.Cofaces.Nerves.Table

import RauzyN4.OriginalNerveCertificates
import RauzyN4.CofaceChildFaces06

noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.Nerves.Table
open Faces
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def nerve_0366 : Data Cofaces.Table.row_0366.expanded where
  classifier := Faces.Finite.childFaces_0366
  masks := [1,2,4,6,8,9,10,12,14,16,17,24,25]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{0,4},{3,4},{0,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,3),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0367 : Data Cofaces.Table.row_0367.expanded where
  classifier := Faces.Finite.childFaces_0367
  masks := [1,2,4,6,8,10,12,14,16,17,18,20,22,24,26,28,30,32,33,48,49]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{1,3},{2,3},{1,2,3},{4},{0,4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{0,5},{4,5},{0,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,4),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0368 : Data Cofaces.Table.row_0368.expanded where
  classifier := Faces.Finite.childFaces_0368
  masks := [1,2,3,4,8,12,16,17,18,19,20,24,28,32,33,34,35,36,40,44,48,49,50,51,52,56,60,64,66,96,98]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{2,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{2,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{1,6},{5,6},{1,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,5),(2,3),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0369 : Data Cofaces.Table.row_0369.expanded where
  classifier := Faces.Finite.childFaces_0369
  masks := [1,2,3,4,8,12,16,17,18,19,20,24,28,32,33,34,35,36,40,44,48,49,50,51,52,56,60,64,66,96,98]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{2,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{2,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{1,6},{5,6},{1,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,5),(2,3),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0370 : Data Cofaces.Table.row_0370.expanded where
  classifier := Faces.Finite.childFaces_0370
  masks := [1,2,3,4,8,12,16,20,24,28,32,33,34,35,36,40,44,48,52,56,60,64,65,66,67,68,72,76,80,84,88,92,96,97,98,99,100,104,108,112,116,120,124,128,130,192,194]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{2,4},{3,4},{2,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{2,3,5},{4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{0,6},{1,6},{0,1,6},{2,6},{3,6},{2,3,6},{4,6},{2,4,6},{3,4,6},{2,3,4,6},{5,6},{0,5,6},{1,5,6},{0,1,5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{2,4,5,6},{3,4,5,6},{2,3,4,5,6},{7},{1,7},{6,7},{1,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,6),(2,3),(3,4),(4,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0371 : Data Cofaces.Table.row_0371.expanded where
  classifier := Faces.Finite.childFaces_0371
  masks := [1,2,4,6,8,9,10,12,14,16,17,18,24,25,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{0,4},{1,4},{3,4},{0,3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,3),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0372 : Data Cofaces.Table.row_0372.expanded where
  classifier := Faces.Finite.childFaces_0372
  masks := [1,2,4,6,8,9,10,12,14,16,17,20,24,25,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{0,4},{2,4},{3,4},{0,3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,3),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0373 : Data Cofaces.Table.row_0373.expanded where
  classifier := Faces.Finite.childFaces_0373
  masks := [1,2,4,6,8,10,12,14,16,17,18,20,22,24,26,28,30,32,33,36,48,49,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{1,3},{2,3},{1,2,3},{4},{0,4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{0,5},{2,5},{4,5},{0,4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,4),(1,2),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0374 : Data Cofaces.Table.row_0374.expanded where
  classifier := Faces.Finite.childFaces_0374
  masks := [1,2,4,6,8,10,12,14,16,17,18,20,22,24,26,28,30,32,33,34,48,49,50]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{1,3},{2,3},{1,2,3},{4},{0,4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{0,5},{1,5},{4,5},{0,4,5},{1,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,4),(1,4),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0375 : Data Cofaces.Table.row_0375.expanded where
  classifier := Faces.Finite.childFaces_0375
  masks := [1,2,4,6,8,10,12,14,16,17,18,20,22,24,26,28,30,32,33,36,48,49,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{1,3},{2,3},{1,2,3},{4},{0,4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{0,5},{2,5},{4,5},{0,4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,4),(1,2),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0376 : Data Cofaces.Table.row_0376.expanded where
  classifier := Faces.Finite.childFaces_0376
  masks := [1,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,33,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,65,68,96,97,100]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{1,3},{2,3},{1,2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{0,5},{1,5},{2,5},{1,2,5},{3,5},{1,3,5},{2,3,5},{1,2,3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{1,3,4,5},{2,3,4,5},{1,2,3,4,5},{6},{0,6},{2,6},{5,6},{0,5,6},{2,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,5),(1,2),(2,5),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0377 : Data Cofaces.Table.row_0377.expanded where
  classifier := Faces.Finite.childFaces_0377
  masks := [1,2,3,4,8,12,16,17,18,19,20,24,28,32,33,34,35,36,40,44,48,49,50,51,52,56,60,64,66,68,96,98,100]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{2,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{2,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{1,6},{2,6},{5,6},{1,5,6},{2,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,5),(2,5),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0378 : Data Cofaces.Table.row_0378.expanded where
  classifier := Faces.Finite.childFaces_0378
  masks := [1,2,3,4,8,12,16,17,18,19,20,24,28,32,33,34,35,36,40,44,48,49,50,51,52,56,60,64,66,72,96,98,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{2,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{2,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{1,6},{3,6},{5,6},{1,5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,5),(2,3),(3,5),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0379 : Data Cofaces.Table.row_0379.expanded where
  classifier := Faces.Finite.childFaces_0379
  masks := [1,2,3,4,8,12,16,20,24,28,32,33,34,35,36,40,44,48,52,56,60,64,65,66,67,68,72,76,80,84,88,92,96,97,98,99,100,104,108,112,116,120,124,128,130,136,192,194,200]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{2,4},{3,4},{2,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{2,3,5},{4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{0,6},{1,6},{0,1,6},{2,6},{3,6},{2,3,6},{4,6},{2,4,6},{3,4,6},{2,3,4,6},{5,6},{0,5,6},{1,5,6},{0,1,5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{2,4,5,6},{3,4,5,6},{2,3,4,5,6},{7},{1,7},{3,7},{6,7},{1,6,7},{3,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,6),(2,3),(3,6),(4,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0380 : Data Cofaces.Table.row_0380.expanded where
  classifier := Faces.Finite.childFaces_0380
  masks := [1,2,3,4,8,12,16,20,24,28,32,33,34,35,36,40,44,48,52,56,60,64,65,66,67,68,72,76,80,84,88,92,96,97,98,99,100,104,108,112,116,120,124,128,130,132,192,194,196]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{2,4},{3,4},{2,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{2,3,5},{4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{0,6},{1,6},{0,1,6},{2,6},{3,6},{2,3,6},{4,6},{2,4,6},{3,4,6},{2,3,4,6},{5,6},{0,5,6},{1,5,6},{0,1,5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{2,4,5,6},{3,4,5,6},{2,3,4,5,6},{7},{1,7},{2,7},{6,7},{1,6,7},{2,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,6),(2,6),(3,4),(4,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0381 : Data Cofaces.Table.row_0381.expanded where
  classifier := Faces.Finite.childFaces_0381
  masks := [1,2,3,4,8,12,16,20,24,28,32,33,34,35,36,40,44,48,52,56,60,64,65,66,67,68,72,76,80,84,88,92,96,97,98,99,100,104,108,112,116,120,124,128,130,136,192,194,200]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{2,4},{3,4},{2,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{2,3,5},{4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{0,6},{1,6},{0,1,6},{2,6},{3,6},{2,3,6},{4,6},{2,4,6},{3,4,6},{2,3,4,6},{5,6},{0,5,6},{1,5,6},{0,1,5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{2,4,5,6},{3,4,5,6},{2,3,4,5,6},{7},{1,7},{3,7},{6,7},{1,6,7},{3,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,6),(2,3),(3,6),(4,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0382 : Data Cofaces.Table.row_0382.expanded where
  classifier := Faces.Finite.childFaces_0382
  masks := [1,2,3,4,8,12,16,20,24,28,32,36,40,44,48,52,56,60,64,65,66,67,68,72,76,80,84,88,92,96,100,104,108,112,116,120,124,128,129,130,131,132,136,140,144,148,152,156,160,164,168,172,176,180,184,188,192,193,194,195,196,200,204,208,212,216,220,224,228,232,236,240,244,248,252,256,258,264,384,386,392]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{2,4},{3,4},{2,3,4},{5},{2,5},{3,5},{2,3,5},{4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{0,6},{1,6},{0,1,6},{2,6},{3,6},{2,3,6},{4,6},{2,4,6},{3,4,6},{2,3,4,6},{5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{2,4,5,6},{3,4,5,6},{2,3,4,5,6},{7},{0,7},{1,7},{0,1,7},{2,7},{3,7},{2,3,7},{4,7},{2,4,7},{3,4,7},{2,3,4,7},{5,7},{2,5,7},{3,5,7},{2,3,5,7},{4,5,7},{2,4,5,7},{3,4,5,7},{2,3,4,5,7},{6,7},{0,6,7},{1,6,7},{0,1,6,7},{2,6,7},{3,6,7},{2,3,6,7},{4,6,7},{2,4,6,7},{3,4,6,7},{2,3,4,6,7},{5,6,7},{2,5,6,7},{3,5,6,7},{2,3,5,6,7},{4,5,6,7},{2,4,5,6,7},{3,4,5,6,7},{2,3,4,5,6,7},{8},{1,8},{3,8},{7,8},{1,7,8},{3,7,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,1),(1,7),(2,3),(3,7),(4,5),(5,6),(6,7),(7,8)]
               checked := by decide +kernel}

def nerve_0383 : Data Cofaces.Table.row_0383.expanded where
  classifier := Faces.Finite.childFaces_0383
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0384 : Data Cofaces.Table.row_0384.expanded where
  classifier := Faces.Finite.childFaces_0384
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0385 : Data Cofaces.Table.row_0385.expanded where
  classifier := Faces.Finite.childFaces_0385
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0386 : Data Cofaces.Table.row_0386.expanded where
  classifier := Faces.Finite.childFaces_0386
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0387 : Data Cofaces.Table.row_0387.expanded where
  classifier := Faces.Finite.childFaces_0387
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0388 : Data Cofaces.Table.row_0388.expanded where
  classifier := Faces.Finite.childFaces_0388
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0389 : Data Cofaces.Table.row_0389.expanded where
  classifier := Faces.Finite.childFaces_0389
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0390 : Data Cofaces.Table.row_0390.expanded where
  classifier := Faces.Finite.childFaces_0390
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0391 : Data Cofaces.Table.row_0391.expanded where
  classifier := Faces.Finite.childFaces_0391
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0392 : Data Cofaces.Table.row_0392.expanded where
  classifier := Faces.Finite.childFaces_0392
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0393 : Data Cofaces.Table.row_0393.expanded where
  classifier := Faces.Finite.childFaces_0393
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0394 : Data Cofaces.Table.row_0394.expanded where
  classifier := Faces.Finite.childFaces_0394
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0395 : Data Cofaces.Table.row_0395.expanded where
  classifier := Faces.Finite.childFaces_0395
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0396 : Data Cofaces.Table.row_0396.expanded where
  classifier := Faces.Finite.childFaces_0396
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0397 : Data Cofaces.Table.row_0397.expanded where
  classifier := Faces.Finite.childFaces_0397
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0398 : Data Cofaces.Table.row_0398.expanded where
  classifier := Faces.Finite.childFaces_0398
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0399 : Data Cofaces.Table.row_0399.expanded where
  classifier := Faces.Finite.childFaces_0399
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0400 : Data Cofaces.Table.row_0400.expanded where
  classifier := Faces.Finite.childFaces_0400
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0401 : Data Cofaces.Table.row_0401.expanded where
  classifier := Faces.Finite.childFaces_0401
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0402 : Data Cofaces.Table.row_0402.expanded where
  classifier := Faces.Finite.childFaces_0402
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0403 : Data Cofaces.Table.row_0403.expanded where
  classifier := Faces.Finite.childFaces_0403
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0404 : Data Cofaces.Table.row_0404.expanded where
  classifier := Faces.Finite.childFaces_0404
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0405 : Data Cofaces.Table.row_0405.expanded where
  classifier := Faces.Finite.childFaces_0405
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0406 : Data Cofaces.Table.row_0406.expanded where
  classifier := Faces.Finite.childFaces_0406
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0407 : Data Cofaces.Table.row_0407.expanded where
  classifier := Faces.Finite.childFaces_0407
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0408 : Data Cofaces.Table.row_0408.expanded where
  classifier := Faces.Finite.childFaces_0408
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0409 : Data Cofaces.Table.row_0409.expanded where
  classifier := Faces.Finite.childFaces_0409
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0410 : Data Cofaces.Table.row_0410.expanded where
  classifier := Faces.Finite.childFaces_0410
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0411 : Data Cofaces.Table.row_0411.expanded where
  classifier := Faces.Finite.childFaces_0411
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0412 : Data Cofaces.Table.row_0412.expanded where
  classifier := Faces.Finite.childFaces_0412
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0413 : Data Cofaces.Table.row_0413.expanded where
  classifier := Faces.Finite.childFaces_0413
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0414 : Data Cofaces.Table.row_0414.expanded where
  classifier := Faces.Finite.childFaces_0414
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0415 : Data Cofaces.Table.row_0415.expanded where
  classifier := Faces.Finite.childFaces_0415
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0416 : Data Cofaces.Table.row_0416.expanded where
  classifier := Faces.Finite.childFaces_0416
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0417 : Data Cofaces.Table.row_0417.expanded where
  classifier := Faces.Finite.childFaces_0417
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0418 : Data Cofaces.Table.row_0418.expanded where
  classifier := Faces.Finite.childFaces_0418
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0419 : Data Cofaces.Table.row_0419.expanded where
  classifier := Faces.Finite.childFaces_0419
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0420 : Data Cofaces.Table.row_0420.expanded where
  classifier := Faces.Finite.childFaces_0420
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0421 : Data Cofaces.Table.row_0421.expanded where
  classifier := Faces.Finite.childFaces_0421
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0422 : Data Cofaces.Table.row_0422.expanded where
  classifier := Faces.Finite.childFaces_0422
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0423 : Data Cofaces.Table.row_0423.expanded where
  classifier := Faces.Finite.childFaces_0423
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0424 : Data Cofaces.Table.row_0424.expanded where
  classifier := Faces.Finite.childFaces_0424
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0425 : Data Cofaces.Table.row_0425.expanded where
  classifier := Faces.Finite.childFaces_0425
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0426 : Data Cofaces.Table.row_0426.expanded where
  classifier := Faces.Finite.childFaces_0426
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

end RauzyN4.Coloured.Common.Cofaces.Nerves.Table

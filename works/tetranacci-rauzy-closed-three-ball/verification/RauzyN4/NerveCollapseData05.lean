import RauzyN4.OriginalNerveCertificates
import RauzyN4.CofaceChildFaces05

noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.Nerves.Table
open Faces
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def nerve_0305 : Data Cofaces.Table.row_0305.expanded where
  classifier := Faces.Finite.childFaces_0305
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,17,20,21,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{0,4},{2,4},{0,2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,2),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0306 : Data Cofaces.Table.row_0306.expanded where
  classifier := Faces.Finite.childFaces_0306
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,18,20,22,24,26,28,30,32,33,36,37,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{0,5},{2,5},{0,2,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(1,2),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0307 : Data Cofaces.Table.row_0307.expanded where
  classifier := Faces.Finite.childFaces_0307
  masks := [1,2,3,4,8,9,10,11,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_0308 : Data Cofaces.Table.row_0308.expanded where
  classifier := Faces.Finite.childFaces_0308
  masks := [1,2,3,4,8,10,12,16,17,18,19,20,24,26,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{1,3},{2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{1,3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0309 : Data Cofaces.Table.row_0309.expanded where
  classifier := Faces.Finite.childFaces_0309
  masks := [1,2,3,4,8,9,10,11,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_0310 : Data Cofaces.Table.row_0310.expanded where
  classifier := Faces.Finite.childFaces_0310
  masks := [1,2,3,4,5,8,10,16,20,32,33,34,35,36,37,48,52,64,65,66,67,72,74,80,96,97,98,99,112]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{1,3},{4},{2,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{4,5},{2,4,5},{6},{0,6},{1,6},{0,1,6},{3,6},{1,3,6},{4,6},{5,6},{0,5,6},{1,5,6},{0,1,5,6},{4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,5),(1,6),(2,4),(3,6),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0311 : Data Cofaces.Table.row_0311.expanded where
  classifier := Faces.Finite.childFaces_0311
  masks := [1,2,4,5,6,8,9,10,12,13,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{0,3},{1,3},{2,3},{0,2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0312 : Data Cofaces.Table.row_0312.expanded where
  classifier := Faces.Finite.childFaces_0312
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0313 : Data Cofaces.Table.row_0313.expanded where
  classifier := Faces.Finite.childFaces_0313
  masks := [1,2,3,4,6,8,9,10,11,12,14,16,17,20,24,25,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{1,2,3},{4},{0,4},{2,4},{3,4},{0,3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,3),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0314 : Data Cofaces.Table.row_0314.expanded where
  classifier := Faces.Finite.childFaces_0314
  masks := [1,2,4,5,6,8,9,12,13]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{0,3},{2,3},{0,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0315 : Data Cofaces.Table.row_0315.expanded where
  classifier := Faces.Finite.childFaces_0315
  masks := [1,2,4,6,8,9,10,12,14,16,17,18,24,25,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{0,4},{1,4},{3,4},{0,3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,3),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0316 : Data Cofaces.Table.row_0316.expanded where
  classifier := Faces.Finite.childFaces_0316
  masks := [1,2,3,4,6,8,9,10,11,12,14,16,17,24,25]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{1,2,3},{4},{0,4},{3,4},{0,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,3),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0317 : Data Cofaces.Table.row_0317.expanded where
  classifier := Faces.Finite.childFaces_0317
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0318 : Data Cofaces.Table.row_0318.expanded where
  classifier := Faces.Finite.childFaces_0318
  masks := [1,2,3,4,6,8,10,12,14,16,17,18,19,20,22,24,26,28,30,32,33,36,48,49,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{1,3},{2,3},{1,2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{0,5},{2,5},{4,5},{0,4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,4),(1,2),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0319 : Data Cofaces.Table.row_0319.expanded where
  classifier := Faces.Finite.childFaces_0319
  masks := [1,2,4,5,6,8,10,16,17,18,20,21,22,24,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{1,3},{4},{0,4},{1,4},{2,4},{0,2,4},{1,2,4},{3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,2),(1,4),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_0320 : Data Cofaces.Table.row_0320.expanded where
  classifier := Faces.Finite.childFaces_0320
  masks := [1,2,3,4,5,8,16,18,24,32,33,34,35,36,37,40,64,65,66,67,72,80,82,88,96,97,98,99,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{4},{1,4},{3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{3,5},{6},{0,6},{1,6},{0,1,6},{3,6},{4,6},{1,4,6},{3,4,6},{5,6},{0,5,6},{1,5,6},{0,1,5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,5),(1,6),(2,5),(3,6),(4,6),(5,6)]
               checked := by decide +kernel}

def nerve_0321 : Data Cofaces.Table.row_0321.expanded where
  classifier := Faces.Finite.childFaces_0321
  masks := [1,2,3,4,5,8,16,18,24,32,36,40,64,65,66,67,68,69,72,96,100,104,128,129,130,131,136,144,146,152,160,168,192,193,194,195,200,224,232]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{4},{1,4},{3,4},{5},{2,5},{3,5},{6},{0,6},{1,6},{0,1,6},{2,6},{0,2,6},{3,6},{5,6},{2,5,6},{3,5,6},{7},{0,7},{1,7},{0,1,7},{3,7},{4,7},{1,4,7},{3,4,7},{5,7},{3,5,7},{6,7},{0,6,7},{1,6,7},{0,1,6,7},{3,6,7},{5,6,7},{3,5,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,6),(1,7),(2,5),(3,7),(4,7),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0322 : Data Cofaces.Table.row_0322.expanded where
  classifier := Faces.Finite.childFaces_0322
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0323 : Data Cofaces.Table.row_0323.expanded where
  classifier := Faces.Finite.childFaces_0323
  masks := [1,2,4,5,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,2),(1,2)]
               checked := by decide +kernel}

def nerve_0324 : Data Cofaces.Table.row_0324.expanded where
  classifier := Faces.Finite.childFaces_0324
  masks := [1,2,3,4,5,8,9,10,11,12,13]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,3),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_0325 : Data Cofaces.Table.row_0325.expanded where
  classifier := Faces.Finite.childFaces_0325
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0326 : Data Cofaces.Table.row_0326.expanded where
  classifier := Faces.Finite.childFaces_0326
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0327 : Data Cofaces.Table.row_0327.expanded where
  classifier := Faces.Finite.childFaces_0327
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0328 : Data Cofaces.Table.row_0328.expanded where
  classifier := Faces.Finite.childFaces_0328
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0329 : Data Cofaces.Table.row_0329.expanded where
  classifier := Faces.Finite.childFaces_0329
  masks := [1,2,3,4,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0330 : Data Cofaces.Table.row_0330.expanded where
  classifier := Faces.Finite.childFaces_0330
  masks := [1,2,3,4,5,6,7,8,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0331 : Data Cofaces.Table.row_0331.expanded where
  classifier := Faces.Finite.childFaces_0331
  masks := [1,2,3,4,5,6,7,8,9,12,13]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{2,3},{0,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0332 : Data Cofaces.Table.row_0332.expanded where
  classifier := Faces.Finite.childFaces_0332
  masks := [1,2,3,4,5,6,7,8,9,12,13]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{2,3},{0,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0333 : Data Cofaces.Table.row_0333.expanded where
  classifier := Faces.Finite.childFaces_0333
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,24,25]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{3,4},{0,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,3),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0334 : Data Cofaces.Table.row_0334.expanded where
  classifier := Faces.Finite.childFaces_0334
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0335 : Data Cofaces.Table.row_0335.expanded where
  classifier := Faces.Finite.childFaces_0335
  masks := [1,2,3,4,5,8,9,10,11,12,13]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,3),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_0336 : Data Cofaces.Table.row_0336.expanded where
  classifier := Faces.Finite.childFaces_0336
  masks := [1,2,3,4,8,9,10,11,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_0337 : Data Cofaces.Table.row_0337.expanded where
  classifier := Faces.Finite.childFaces_0337
  masks := [1,2,3,4,5,6,7,8,9,16,17,18,19,20,21,22,23,24,25]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,4),(1,2),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_0338 : Data Cofaces.Table.row_0338.expanded where
  classifier := Faces.Finite.childFaces_0338
  masks := [1,2,4,5,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,2),(1,2)]
               checked := by decide +kernel}

def nerve_0339 : Data Cofaces.Table.row_0339.expanded where
  classifier := Faces.Finite.childFaces_0339
  masks := [1,2,4,5,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,2),(1,2)]
               checked := by decide +kernel}

def nerve_0340 : Data Cofaces.Table.row_0340.expanded where
  classifier := Faces.Finite.childFaces_0340
  masks := [1,2,4,6,8,9,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,3),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0341 : Data Cofaces.Table.row_0341.expanded where
  classifier := Faces.Finite.childFaces_0341
  masks := [1,2,4,5,6,8,9,12,13]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{0,3},{2,3},{0,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0342 : Data Cofaces.Table.row_0342.expanded where
  classifier := Faces.Finite.childFaces_0342
  masks := [1,2,4,5,6,8,9,12,13]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{0,3},{2,3},{0,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0343 : Data Cofaces.Table.row_0343.expanded where
  classifier := Faces.Finite.childFaces_0343
  masks := [1,2,4,6,8,9,10,12,14,16,17,24,25]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{0,4},{3,4},{0,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,3),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0344 : Data Cofaces.Table.row_0344.expanded where
  classifier := Faces.Finite.childFaces_0344
  masks := [1,2,3,4,8,9,10,11,12,16,17,18,19,20,24,25,26,27,28,32,34,48,50]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{5},{1,5},{4,5},{1,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,4),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0345 : Data Cofaces.Table.row_0345.expanded where
  classifier := Faces.Finite.childFaces_0345
  masks := [1,2,3,4,8,9,10,11,12,16,17,18,19,20,24,25,26,27,28,32,34,48,50]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{5},{1,5},{4,5},{1,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,4),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0346 : Data Cofaces.Table.row_0346.expanded where
  classifier := Faces.Finite.childFaces_0346
  masks := [1,2,3,4,8,12,16,17,18,19,20,24,28,32,33,34,35,36,40,44,48,49,50,51,52,56,60,64,66,96,98]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{2,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{2,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{1,6},{5,6},{1,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,5),(2,3),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0347 : Data Cofaces.Table.row_0347.expanded where
  classifier := Faces.Finite.childFaces_0347
  masks := [1,2,3,4,8,9,10,11,12,16,18,20,32,33,34,35,36,40,41,42,43,44,48,50,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{1,4},{2,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{2,3,5},{4,5},{1,4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,5),(2,5),(3,5),(4,5)]
               checked := by decide +kernel}

def nerve_0348 : Data Cofaces.Table.row_0348.expanded where
  classifier := Faces.Finite.childFaces_0348
  masks := [1,2,4,5,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,2),(1,2)]
               checked := by decide +kernel}

def nerve_0349 : Data Cofaces.Table.row_0349.expanded where
  classifier := Faces.Finite.childFaces_0349
  masks := [1,2,4,5,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,2),(1,2)]
               checked := by decide +kernel}

def nerve_0350 : Data Cofaces.Table.row_0350.expanded where
  classifier := Faces.Finite.childFaces_0350
  masks := [1,2,4,6,8,9,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,3),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0351 : Data Cofaces.Table.row_0351.expanded where
  classifier := Faces.Finite.childFaces_0351
  masks := [1,2,4,5,6,8,9,12,13]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{0,3},{2,3},{0,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0352 : Data Cofaces.Table.row_0352.expanded where
  classifier := Faces.Finite.childFaces_0352
  masks := [1,2,3,4,8,9,10,11,12,16,17,18,19,20,24,25,26,27,28,32,34,48,50]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{5},{1,5},{4,5},{1,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,4),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0353 : Data Cofaces.Table.row_0353.expanded where
  classifier := Faces.Finite.childFaces_0353
  masks := [1,2,4,6,8,9,10,12,14,16,17,18,24,25,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{0,4},{1,4},{3,4},{0,3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,3),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0354 : Data Cofaces.Table.row_0354.expanded where
  classifier := Faces.Finite.childFaces_0354
  masks := [1,2,3,4,8,9,10,11,12,16,17,18,19,20,24,25,26,27,28,32,34,36,48,50,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{5},{1,5},{2,5},{4,5},{1,4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,4),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0355 : Data Cofaces.Table.row_0355.expanded where
  classifier := Faces.Finite.childFaces_0355
  masks := [1,2,3,4,8,12,16,17,18,19,20,24,28,32,33,34,35,36,40,44,48,49,50,51,52,56,60,64,66,68,96,98,100]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{2,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{2,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{1,6},{2,6},{5,6},{1,5,6},{2,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,5),(2,5),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0356 : Data Cofaces.Table.row_0356.expanded where
  classifier := Faces.Finite.childFaces_0356
  masks := [1,2,4,6,8,9,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,3),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0357 : Data Cofaces.Table.row_0357.expanded where
  classifier := Faces.Finite.childFaces_0357
  masks := [1,2,4,6,8,9,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,3),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0358 : Data Cofaces.Table.row_0358.expanded where
  classifier := Faces.Finite.childFaces_0358
  masks := [1,2,4,6,8,10,12,14,16,17,18,20,22,24,26,28,30]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{1,3},{2,3},{1,2,3},{4},{0,4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,4),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0359 : Data Cofaces.Table.row_0359.expanded where
  classifier := Faces.Finite.childFaces_0359
  masks := [1,2,4,6,8,9,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,3),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0360 : Data Cofaces.Table.row_0360.expanded where
  classifier := Faces.Finite.childFaces_0360
  masks := [1,2,4,6,8,9,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,3),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0361 : Data Cofaces.Table.row_0361.expanded where
  classifier := Faces.Finite.childFaces_0361
  masks := [1,2,4,6,8,10,12,14,16,17,18,20,22,24,26,28,30]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{1,3},{2,3},{1,2,3},{4},{0,4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,4),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0362 : Data Cofaces.Table.row_0362.expanded where
  classifier := Faces.Finite.childFaces_0362
  masks := [1,2,4,6,8,10,12,14,16,17,18,20,22,24,26,28,30]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{1,3},{2,3},{1,2,3},{4},{0,4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,4),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0363 : Data Cofaces.Table.row_0363.expanded where
  classifier := Faces.Finite.childFaces_0363
  masks := [1,2,4,6,8,10,12,14,16,17,18,20,22,24,26,28,30]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{1,3},{2,3},{1,2,3},{4},{0,4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,4),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0364 : Data Cofaces.Table.row_0364.expanded where
  classifier := Faces.Finite.childFaces_0364
  masks := [1,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,33,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{1,3},{2,3},{1,2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{0,5},{1,5},{2,5},{1,2,5},{3,5},{1,3,5},{2,3,5},{1,2,3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{1,3,4,5},{2,3,4,5},{1,2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,5),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0365 : Data Cofaces.Table.row_0365.expanded where
  classifier := Faces.Finite.childFaces_0365
  masks := [1,2,4,6,8,9,10,12,14,16,17,24,25]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{0,4},{3,4},{0,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,3),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

end RauzyN4.Coloured.Common.Cofaces.Nerves.Table

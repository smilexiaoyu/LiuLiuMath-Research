import RauzyN4.OriginalNerveCertificates
import RauzyN4.CofaceChildFaces04

noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.Nerves.Table
open Faces
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def nerve_0244 : Data Cofaces.Table.row_0244.expanded where
  classifier := Faces.Finite.childFaces_0244
  masks := [1,2,3,4,5,6,7,8,9,12,13,16,18,20,22,32,40]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{2,3},{0,2,3},{4},{1,4},{2,4},{1,2,4},{5},{3,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(1,2),(4,2),(2,3),(3,5)]
               checked := by decide +kernel}

def nerve_0245 : Data Cofaces.Table.row_0245.expanded where
  classifier := Faces.Finite.childFaces_0245
  masks := [1,2,3,4,5,8,9,12,13,16,18,32,40]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{2,3},{0,2,3},{4},{1,4},{5},{3,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(2,0),(4,1),(1,0),(0,3),(3,5)]
               checked := by decide +kernel}

def nerve_0246 : Data Cofaces.Table.row_0246.expanded where
  classifier := Faces.Finite.childFaces_0246
  masks := [1,2,3,4,5,8,9,10,11,12,13,16,17,20,21,24,25,28,29,32,34,40,42,64,80]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{4},{0,4},{2,4},{0,2,4},{3,4},{0,3,4},{2,3,4},{0,2,3,4},{5},{1,5},{3,5},{1,3,5},{6},{4,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,3),(1,3),(2,3),(5,3),(3,4),(4,6)]
               checked := by decide +kernel}

def nerve_0247 : Data Cofaces.Table.row_0247.expanded where
  classifier := Faces.Finite.childFaces_0247
  masks := [1,2,3,4,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0248 : Data Cofaces.Table.row_0248.expanded where
  classifier := Faces.Finite.childFaces_0248
  masks := [1,2,3,4,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0249 : Data Cofaces.Table.row_0249.expanded where
  classifier := Faces.Finite.childFaces_0249
  masks := [1,2,3,4,5,6,7,8,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0250 : Data Cofaces.Table.row_0250.expanded where
  classifier := Faces.Finite.childFaces_0250
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,18,20,22,24,26,28,30]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0251 : Data Cofaces.Table.row_0251.expanded where
  classifier := Faces.Finite.childFaces_0251
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,18,20,22,24,26,28,30]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0252 : Data Cofaces.Table.row_0252.expanded where
  classifier := Faces.Finite.childFaces_0252
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,36,40,44,48,52,56,60]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{2,4},{3,4},{2,3,4},{5},{2,5},{3,5},{2,3,5},{4,5},{2,4,5},{3,4,5},{2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0253 : Data Cofaces.Table.row_0253.expanded where
  classifier := Faces.Finite.childFaces_0253
  masks := [1,2,3,4,5,6,7,8,9,12,13,16,18,20,22,32,40]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{2,3},{0,2,3},{4},{1,4},{2,4},{1,2,4},{5},{3,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(1,2),(4,2),(2,3),(3,5)]
               checked := by decide +kernel}

def nerve_0254 : Data Cofaces.Table.row_0254.expanded where
  classifier := Faces.Finite.childFaces_0254
  masks := [1,2,3,4,5,8,9,12,13,16,18,32,40]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{2,3},{0,2,3},{4},{1,4},{5},{3,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(2,0),(4,1),(1,0),(0,3),(3,5)]
               checked := by decide +kernel}

def nerve_0255 : Data Cofaces.Table.row_0255.expanded where
  classifier := Faces.Finite.childFaces_0255
  masks := [1,2,3,4,5,8,9,10,11,12,13,16,17,20,21,24,25,28,29,32,34,40,42,64,80]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{4},{0,4},{2,4},{0,2,4},{3,4},{0,3,4},{2,3,4},{0,2,3,4},{5},{1,5},{3,5},{1,3,5},{6},{4,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,3),(1,3),(2,3),(5,3),(3,4),(4,6)]
               checked := by decide +kernel}

def nerve_0256 : Data Cofaces.Table.row_0256.expanded where
  classifier := Faces.Finite.childFaces_0256
  masks := [1,2,3,4,5,6,7,8,9,12,13,16,17,20,21,24,25,28,29,32,34,36,38,64,72,80,88,128,136,144,152,192,200,208,216]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{2,3},{0,2,3},{4},{0,4},{2,4},{0,2,4},{3,4},{0,3,4},{2,3,4},{0,2,3,4},{5},{1,5},{2,5},{1,2,5},{6},{3,6},{4,6},{3,4,6},{7},{3,7},{4,7},{3,4,7},{6,7},{3,6,7},{4,6,7},{3,4,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,2),(1,2),(3,4),(5,2),(2,4),(4,6),(6,7)]
               checked := by decide +kernel}

def nerve_0257 : Data Cofaces.Table.row_0257.expanded where
  classifier := Faces.Finite.childFaces_0257
  masks := [1,2,3,4,5,8,9,12,13,16,17,20,21,24,25,28,29,32,34,64,72,80,88,128,136,144,152,192,200,208,216]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{2,3},{0,2,3},{4},{0,4},{2,4},{0,2,4},{3,4},{0,3,4},{2,3,4},{0,2,3,4},{5},{1,5},{6},{3,6},{4,6},{3,4,6},{7},{3,7},{4,7},{3,4,7},{6,7},{3,6,7},{4,6,7},{3,4,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(2,0),(3,4),(5,1),(1,0),(0,4),(4,6),(6,7)]
               checked := by decide +kernel}

def nerve_0258 : Data Cofaces.Table.row_0258.expanded where
  classifier := Faces.Finite.childFaces_0258
  masks := [1,2,3,4,5,8,9,10,11,12,13,16,17,20,21,24,25,28,29,32,33,36,37,40,41,44,45,48,49,52,53,56,57,60,61,64,66,72,74,128,144,160,176,256,272,288,304,384,400,416,432]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{4},{0,4},{2,4},{0,2,4},{3,4},{0,3,4},{2,3,4},{0,2,3,4},{5},{0,5},{2,5},{0,2,5},{3,5},{0,3,5},{2,3,5},{0,2,3,5},{4,5},{0,4,5},{2,4,5},{0,2,4,5},{3,4,5},{0,3,4,5},{2,3,4,5},{0,2,3,4,5},{6},{1,6},{3,6},{1,3,6},{7},{4,7},{5,7},{4,5,7},{8},{4,8},{5,8},{4,5,8},{7,8},{4,7,8},{5,7,8},{4,5,7,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,3),(1,3),(2,3),(4,5),(6,3),(3,5),(5,7),(7,8)]
               checked := by decide +kernel}

def nerve_0259 : Data Cofaces.Table.row_0259.expanded where
  classifier := Faces.Finite.childFaces_0259
  masks := [1,2,3,4,5,6,7,8,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0260 : Data Cofaces.Table.row_0260.expanded where
  classifier := Faces.Finite.childFaces_0260
  masks := [1,2,3,4,5,6,7,8,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0261 : Data Cofaces.Table.row_0261.expanded where
  classifier := Faces.Finite.childFaces_0261
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,24]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0262 : Data Cofaces.Table.row_0262.expanded where
  classifier := Faces.Finite.childFaces_0262
  masks := [1,2,3,4,5,8,9,10,11,12,13,16,17,18,19,24,25,26,27,32,36,40,44,64,80]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{4},{0,4},{1,4},{0,1,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{2,5},{3,5},{2,3,5},{6},{4,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,3),(1,3),(2,3),(5,3),(3,4),(4,6)]
               checked := by decide +kernel}

def nerve_0263 : Data Cofaces.Table.row_0263.expanded where
  classifier := Faces.Finite.childFaces_0263
  masks := [1,2,3,4,5,8,9,10,11,16,17,18,19,24,25,26,27,32,36,64,80]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{2,5},{6},{4,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(1,0),(3,0),(5,2),(2,0),(0,4),(4,6)]
               checked := by decide +kernel}

def nerve_0264 : Data Cofaces.Table.row_0264.expanded where
  classifier := Faces.Finite.childFaces_0264
  masks := [1,2,3,4,5,8,9,10,11,16,17,18,19,20,21,24,25,26,27,32,33,34,35,40,41,42,43,48,49,50,51,56,57,58,59,64,68,80,84,128,160]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{0,5},{1,5},{0,1,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{3,4,5},{0,3,4,5},{1,3,4,5},{0,1,3,4,5},{6},{2,6},{4,6},{2,4,6},{7},{5,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,4),(1,3),(2,4),(3,4),(6,4),(4,5),(5,7)]
               checked := by decide +kernel}

def nerve_0265 : Data Cofaces.Table.row_0265.expanded where
  classifier := Faces.Finite.childFaces_0265
  masks := [1,2,3,4,5,6,7,8,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0266 : Data Cofaces.Table.row_0266.expanded where
  classifier := Faces.Finite.childFaces_0266
  masks := [1,2,3,4,5,6,7,8,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0267 : Data Cofaces.Table.row_0267.expanded where
  classifier := Faces.Finite.childFaces_0267
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,24]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0268 : Data Cofaces.Table.row_0268.expanded where
  classifier := Faces.Finite.childFaces_0268
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,36,40,44,48,52,56,60]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{2,4},{3,4},{2,3,4},{5},{2,5},{3,5},{2,3,5},{4,5},{2,4,5},{3,4,5},{2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0269 : Data Cofaces.Table.row_0269.expanded where
  classifier := Faces.Finite.childFaces_0269
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,36,40,44,48,52,56,60]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{2,4},{3,4},{2,3,4},{5},{2,5},{3,5},{2,3,5},{4,5},{2,4,5},{3,4,5},{2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0270 : Data Cofaces.Table.row_0270.expanded where
  classifier := Faces.Finite.childFaces_0270
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,40,48,56,64,72,80,88,96,104,112,120]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,3,4},{5},{3,5},{4,5},{3,4,5},{6},{3,6},{4,6},{3,4,6},{5,6},{3,5,6},{4,5,6},{3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0271 : Data Cofaces.Table.row_0271.expanded where
  classifier := Faces.Finite.childFaces_0271
  masks := [1,2,3,4,5,8,9,10,11,12,13,16,17,18,19,24,25,26,27,32,36,40,44,64,80]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{4},{0,4},{1,4},{0,1,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{2,5},{3,5},{2,3,5},{6},{4,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,3),(1,3),(2,3),(5,3),(3,4),(4,6)]
               checked := by decide +kernel}

def nerve_0272 : Data Cofaces.Table.row_0272.expanded where
  classifier := Faces.Finite.childFaces_0272
  masks := [1,2,3,4,5,8,9,10,11,16,17,18,19,24,25,26,27,32,36,64,80]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{2,5},{6},{4,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(1,0),(3,0),(5,2),(2,0),(0,4),(4,6)]
               checked := by decide +kernel}

def nerve_0273 : Data Cofaces.Table.row_0273.expanded where
  classifier := Faces.Finite.childFaces_0273
  masks := [1,2,3,4,5,8,9,10,11,16,17,18,19,20,21,24,25,26,27,32,33,34,35,40,41,42,43,48,49,50,51,56,57,58,59,64,68,80,84,128,160]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{0,5},{1,5},{0,1,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{3,4,5},{0,3,4,5},{1,3,4,5},{0,1,3,4,5},{6},{2,6},{4,6},{2,4,6},{7},{5,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,4),(1,3),(2,4),(3,4),(6,4),(4,5),(5,7)]
               checked := by decide +kernel}

def nerve_0274 : Data Cofaces.Table.row_0274.expanded where
  classifier := Faces.Finite.childFaces_0274
  masks := [1,2,3,4,5,8,9,10,11,12,13,16,17,18,19,24,25,26,27,32,33,34,35,40,41,42,43,48,49,50,51,56,57,58,59,64,68,72,76,128,144,160,176,256,272,288,304,384,400,416,432]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{4},{0,4},{1,4},{0,1,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{0,5},{1,5},{0,1,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{3,4,5},{0,3,4,5},{1,3,4,5},{0,1,3,4,5},{6},{2,6},{3,6},{2,3,6},{7},{4,7},{5,7},{4,5,7},{8},{4,8},{5,8},{4,5,8},{7,8},{4,7,8},{5,7,8},{4,5,7,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,3),(1,3),(2,3),(4,5),(6,3),(3,5),(5,7),(7,8)]
               checked := by decide +kernel}

def nerve_0275 : Data Cofaces.Table.row_0275.expanded where
  classifier := Faces.Finite.childFaces_0275
  masks := [1,2,3,4,5,8,9,10,11,16,17,18,19,24,25,26,27,32,33,34,35,40,41,42,43,48,49,50,51,56,57,58,59,64,68,128,144,160,176,256,272,288,304,384,400,416,432]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{0,5},{1,5},{0,1,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{3,4,5},{0,3,4,5},{1,3,4,5},{0,1,3,4,5},{6},{2,6},{7},{4,7},{5,7},{4,5,7},{8},{4,8},{5,8},{4,5,8},{7,8},{4,7,8},{5,7,8},{4,5,7,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(1,0),(3,0),(4,5),(6,2),(2,0),(0,5),(5,7),(7,8)]
               checked := by decide +kernel}

def nerve_0276 : Data Cofaces.Table.row_0276.expanded where
  classifier := Faces.Finite.childFaces_0276
  masks := [1,2,3,4,5,8,9,10,11,16,17,18,19,20,21,24,25,26,27,32,33,34,35,40,41,42,43,48,49,50,51,56,57,58,59,64,65,66,67,72,73,74,75,80,81,82,83,88,89,90,91,96,97,98,99,104,105,106,107,112,113,114,115,120,121,122,123,128,132,144,148,256,288,320,352,512,544,576,608,768,800,832,864]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{0,5},{1,5},{0,1,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{3,4,5},{0,3,4,5},{1,3,4,5},{0,1,3,4,5},{6},{0,6},{1,6},{0,1,6},{3,6},{0,3,6},{1,3,6},{0,1,3,6},{4,6},{0,4,6},{1,4,6},{0,1,4,6},{3,4,6},{0,3,4,6},{1,3,4,6},{0,1,3,4,6},{5,6},{0,5,6},{1,5,6},{0,1,5,6},{3,5,6},{0,3,5,6},{1,3,5,6},{0,1,3,5,6},{4,5,6},{0,4,5,6},{1,4,5,6},{0,1,4,5,6},{3,4,5,6},{0,3,4,5,6},{1,3,4,5,6},{0,1,3,4,5,6},{7},{2,7},{4,7},{2,4,7},{8},{5,8},{6,8},{5,6,8},{9},{5,9},{6,9},{5,6,9},{8,9},{5,8,9},{6,8,9},{5,6,8,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,4),(1,3),(2,4),(3,4),(5,6),(7,4),(4,6),(6,8),(8,9)]
               checked := by decide +kernel}

def nerve_0277 : Data Cofaces.Table.row_0277.expanded where
  classifier := Faces.Finite.childFaces_0277
  masks := [1,2,3,4,6,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0278 : Data Cofaces.Table.row_0278.expanded where
  classifier := Faces.Finite.childFaces_0278
  masks := [1,2,3,4,6,8,12,16,17,18,19,20,22,32,34,36,38,40,44,48,50,52,54]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{1,2,4},{5},{1,5},{2,5},{1,2,5},{3,5},{2,3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,5),(3,5),(4,5)]
               checked := by decide +kernel}

def nerve_0279 : Data Cofaces.Table.row_0279.expanded where
  classifier := Faces.Finite.childFaces_0279
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,24,32,33,36,37,40,44,64,68,72,76,80,88,96,100,104,108]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{3,4},{5},{0,5},{2,5},{0,2,5},{3,5},{2,3,5},{6},{2,6},{3,6},{2,3,6},{4,6},{3,4,6},{5,6},{2,5,6},{3,5,6},{2,3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,2),(1,2),(2,3),(3,6),(4,6),(5,6)]
               checked := by decide +kernel}

def nerve_0280 : Data Cofaces.Table.row_0280.expanded where
  classifier := Faces.Finite.childFaces_0280
  masks := [1,2,3,4,5,8,12,16,18,32,40,48,64,65,66,67,68,69,72,76,128,129,130,131,144,146,160,176,192,193,194,195,256,260,264,268,272,288,296,304,320,324,328,332,384,400,416,432,448]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{2,3},{4},{1,4},{5},{3,5},{4,5},{6},{0,6},{1,6},{0,1,6},{2,6},{0,2,6},{3,6},{2,3,6},{7},{0,7},{1,7},{0,1,7},{4,7},{1,4,7},{5,7},{4,5,7},{6,7},{0,6,7},{1,6,7},{0,1,6,7},{8},{2,8},{3,8},{2,3,8},{4,8},{5,8},{3,5,8},{4,5,8},{6,8},{2,6,8},{3,6,8},{2,3,6,8},{7,8},{4,7,8},{5,7,8},{4,5,7,8},{6,7,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,6),(1,7),(2,3),(3,8),(4,5),(5,7),(6,7),(7,8)]
               checked := by decide +kernel}

def nerve_0281 : Data Cofaces.Table.row_0281.expanded where
  classifier := Faces.Finite.childFaces_0281
  masks := [1,2,4,5,6,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0282 : Data Cofaces.Table.row_0282.expanded where
  classifier := Faces.Finite.childFaces_0282
  masks := [1,2,3,4,8,9,10,11,16,18,20,24,26,32,33,40,41,48,56,64,68,72,80,84,88,96,104,112,120]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{1,4},{2,4},{3,4},{1,3,4},{5},{0,5},{3,5},{0,3,5},{4,5},{3,4,5},{6},{2,6},{3,6},{4,6},{2,4,6},{3,4,6},{5,6},{3,5,6},{4,5,6},{3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,3),(1,3),(2,4),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0283 : Data Cofaces.Table.row_0283.expanded where
  classifier := Faces.Finite.childFaces_0283
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0284 : Data Cofaces.Table.row_0284.expanded where
  classifier := Faces.Finite.childFaces_0284
  masks := [1,2,3,4,6,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0285 : Data Cofaces.Table.row_0285.expanded where
  classifier := Faces.Finite.childFaces_0285
  masks := [1,2,3,4,5,6,7,8,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0286 : Data Cofaces.Table.row_0286.expanded where
  classifier := Faces.Finite.childFaces_0286
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0287 : Data Cofaces.Table.row_0287.expanded where
  classifier := Faces.Finite.childFaces_0287
  masks := [1,2,3,4,5,6,7,8,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0288 : Data Cofaces.Table.row_0288.expanded where
  classifier := Faces.Finite.childFaces_0288
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0289 : Data Cofaces.Table.row_0289.expanded where
  classifier := Faces.Finite.childFaces_0289
  masks := [1,2,3,4,5,6,7,8,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0290 : Data Cofaces.Table.row_0290.expanded where
  classifier := Faces.Finite.childFaces_0290
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,24,32,40,48,56]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{3,4},{5},{3,5},{4,5},{3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0291 : Data Cofaces.Table.row_0291.expanded where
  classifier := Faces.Finite.childFaces_0291
  masks := [1,2,4,5,6,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0292 : Data Cofaces.Table.row_0292.expanded where
  classifier := Faces.Finite.childFaces_0292
  masks := [1,2,4,5,6,8,9,10,12,13,14,16,18,24,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{0,3},{1,3},{2,3},{0,2,3},{1,2,3},{4},{1,4},{3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,2),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0293 : Data Cofaces.Table.row_0293.expanded where
  classifier := Faces.Finite.childFaces_0293
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0294 : Data Cofaces.Table.row_0294.expanded where
  classifier := Faces.Finite.childFaces_0294
  masks := [1,2,4,5,8,9,10,16,17,20,21,24,25,32,34,40,42,48,56,64,65,68,69,72,80,81,84,85,88,96,104,112,120]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{4},{0,4},{2,4},{0,2,4},{3,4},{0,3,4},{5},{1,5},{3,5},{1,3,5},{4,5},{3,4,5},{6},{0,6},{2,6},{0,2,6},{3,6},{4,6},{0,4,6},{2,4,6},{0,2,4,6},{3,4,6},{5,6},{3,5,6},{4,5,6},{3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,4),(1,3),(2,4),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0295 : Data Cofaces.Table.row_0295.expanded where
  classifier := Faces.Finite.childFaces_0295
  masks := [1,2,3,4,5,8,9,10,11,12,13,16,17,20,21,24,25,28,29]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{4},{0,4},{2,4},{0,2,4},{3,4},{0,3,4},{2,3,4},{0,2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,3),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0296 : Data Cofaces.Table.row_0296.expanded where
  classifier := Faces.Finite.childFaces_0296
  masks := [1,2,4,5,6,8,9,16,17,18,20,21,22,32,33,36,37,40,41,48,49,52,53,64,66,80,82,96,112,128,129,136,137,144,160,161,168,169,176,192,208,224,240]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{0,3},{4},{0,4},{1,4},{2,4},{0,2,4},{1,2,4},{5},{0,5},{2,5},{0,2,5},{3,5},{0,3,5},{4,5},{0,4,5},{2,4,5},{0,2,4,5},{6},{1,6},{4,6},{1,4,6},{5,6},{4,5,6},{7},{0,7},{3,7},{0,3,7},{4,7},{5,7},{0,5,7},{3,5,7},{0,3,5,7},{4,5,7},{6,7},{4,6,7},{5,6,7},{4,5,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,5),(1,4),(2,4),(3,5),(4,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0297 : Data Cofaces.Table.row_0297.expanded where
  classifier := Faces.Finite.childFaces_0297
  masks := [1,2,3,4,5,6,7,8,9,12,13,16,17,20,21,24,25,28,29]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{2,3},{0,2,3},{4},{0,4},{2,4},{0,2,4},{3,4},{0,3,4},{2,3,4},{0,2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,2),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0298 : Data Cofaces.Table.row_0298.expanded where
  classifier := Faces.Finite.childFaces_0298
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0299 : Data Cofaces.Table.row_0299.expanded where
  classifier := Faces.Finite.childFaces_0299
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0300 : Data Cofaces.Table.row_0300.expanded where
  classifier := Faces.Finite.childFaces_0300
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0301 : Data Cofaces.Table.row_0301.expanded where
  classifier := Faces.Finite.childFaces_0301
  masks := [1,2,3,4,6,8,9,10,11]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{0,3},{1,3},{0,1,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(2,1),(1,3)]
               checked := by decide +kernel}

def nerve_0302 : Data Cofaces.Table.row_0302.expanded where
  classifier := Faces.Finite.childFaces_0302
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,17,20,21]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{0,4},{2,4},{0,2,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,2),(1,2),(3,2),(2,4)]
               checked := by decide +kernel}

def nerve_0303 : Data Cofaces.Table.row_0303.expanded where
  classifier := Faces.Finite.childFaces_0303
  masks := [1,2,3,4,6,8,9,10,11,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0304 : Data Cofaces.Table.row_0304.expanded where
  classifier := Faces.Finite.childFaces_0304
  masks := [1,2,3,4,6,8,10,12,14,16,17,18,19,24,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{1,3},{2,3},{1,2,3},{4},{0,4},{1,4},{0,1,4},{3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

end RauzyN4.Coloured.Common.Cofaces.Nerves.Table

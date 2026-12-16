import RauzyN4.OriginalNerveCertificates
import RauzyN4.CofaceChildFaces03

noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.Nerves.Table
open Faces
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def nerve_0183 : Data Cofaces.Table.row_0183.expanded where
  classifier := Faces.Finite.childFaces_0183
  masks := [1,2,4,5,8,10,12,16,17,20,21]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{2,3},{4},{0,4},{2,4},{0,2,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,2),(1,3),(3,2),(2,4)]
               checked := by decide +kernel}

def nerve_0184 : Data Cofaces.Table.row_0184.expanded where
  classifier := Faces.Finite.childFaces_0184
  masks := [1,2,3,4,8,9,10,11,16,17,18,19,24,25,26,27,32,36,40,48,56,64,66,80,82]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{2,5},{3,5},{4,5},{3,4,5},{6},{1,6},{4,6},{1,4,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,4),(2,5),(3,4),(5,4),(4,6)]
               checked := by decide +kernel}

def nerve_0185 : Data Cofaces.Table.row_0185.expanded where
  classifier := Faces.Finite.childFaces_0185
  masks := [1,2,4,6,8,9,16,18,20,22,24,32,34,36,38,40,48,50,52,54,56,64,65,72,73,96,104,128,130,132,134,136,144,146,148,150,160,162,164,166,168,176,178,180,182,192,200,224,232]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{4},{1,4},{2,4},{1,2,4},{3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{6},{0,6},{3,6},{0,3,6},{5,6},{3,5,6},{7},{1,7},{2,7},{1,2,7},{3,7},{4,7},{1,4,7},{2,4,7},{1,2,4,7},{5,7},{1,5,7},{2,5,7},{1,2,5,7},{3,5,7},{4,5,7},{1,4,5,7},{2,4,5,7},{1,2,4,5,7},{6,7},{3,6,7},{5,6,7},{3,5,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,3),(1,2),(2,4),(3,5),(4,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0186 : Data Cofaces.Table.row_0186.expanded where
  classifier := Faces.Finite.childFaces_0186
  masks := [1,2,3,4,8,9,10,11,16,17,18,19,24,25,26,27,32,36,40,48,56,64,66,80,82,96,112,128,132,144,160,164,176,192,208,224,240]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{2,5},{3,5},{4,5},{3,4,5},{6},{1,6},{4,6},{1,4,6},{5,6},{4,5,6},{7},{2,7},{4,7},{5,7},{2,5,7},{4,5,7},{6,7},{4,6,7},{5,6,7},{4,5,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,4),(2,5),(3,4),(4,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0187 : Data Cofaces.Table.row_0187.expanded where
  classifier := Faces.Finite.childFaces_0187
  masks := [1,2,3,4,8,12,16,17,18,19,32,33,34,35,48,49,50,51,64,68,72,76,80,96,112,128,132,136,140,144,160,176,192,196,200,204,208,224,240,256,258,288,290,384,416,512,516,520,524,544,576,580,584,588,640,644,648,652,672,704,708,712,716,768,800,896,928]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{0,4},{1,4},{0,1,4},{5},{0,5},{1,5},{0,1,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{6},{2,6},{3,6},{2,3,6},{4,6},{5,6},{4,5,6},{7},{2,7},{3,7},{2,3,7},{4,7},{5,7},{4,5,7},{6,7},{2,6,7},{3,6,7},{2,3,6,7},{4,6,7},{5,6,7},{4,5,6,7},{8},{1,8},{5,8},{1,5,8},{7,8},{5,7,8},{9},{2,9},{3,9},{2,3,9},{5,9},{6,9},{2,6,9},{3,6,9},{2,3,6,9},{7,9},{2,7,9},{3,7,9},{2,3,7,9},{5,7,9},{6,7,9},{2,6,7,9},{3,6,7,9},{2,3,6,7,9},{8,9},{5,8,9},{7,8,9},{5,7,8,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,1),(1,5),(2,3),(3,6),(4,5),(5,7),(6,7),(7,8),(8,9)]
               checked := by decide +kernel}

def nerve_0188 : Data Cofaces.Table.row_0188.expanded where
  classifier := Faces.Finite.childFaces_0188
  masks := [1,2,3,4,8,9,10,11,16,18,32,36,40,64,65,66,67,72,73,74,75,80,82,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{1,4},{5},{2,5},{3,5},{6},{0,6},{1,6},{0,1,6},{3,6},{0,3,6},{1,3,6},{0,1,3,6},{4,6},{1,4,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,6),(2,5),(3,5),(4,6),(5,6)]
               checked := by decide +kernel}

def nerve_0189 : Data Cofaces.Table.row_0189.expanded where
  classifier := Faces.Finite.childFaces_0189
  masks := [1,2,4,6,8,9,16,18,20,22,24,32,36,64,68,72,80,84,88,96,100]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{4},{1,4},{2,4},{1,2,4},{3,4},{5},{2,5},{6},{2,6},{3,6},{4,6},{2,4,6},{3,4,6},{5,6},{2,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,3),(1,2),(2,6),(3,4),(4,6),(5,6)]
               checked := by decide +kernel}

def nerve_0190 : Data Cofaces.Table.row_0190.expanded where
  classifier := Faces.Finite.childFaces_0190
  masks := [1,2,3,4,8,12,16,17,18,19,32,34,64,68,72,76,80,128,136,160,256,257,258,259,272,273,274,275,288,290,320,336,384,416,512,520,528,544,576,584,592,640,648,672,768,784,800,832,848,896,928]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{0,4},{1,4},{0,1,4},{5},{1,5},{6},{2,6},{3,6},{2,3,6},{4,6},{7},{3,7},{5,7},{8},{0,8},{1,8},{0,1,8},{4,8},{0,4,8},{1,4,8},{0,1,4,8},{5,8},{1,5,8},{6,8},{4,6,8},{7,8},{5,7,8},{9},{3,9},{4,9},{5,9},{6,9},{3,6,9},{4,6,9},{7,9},{3,7,9},{5,7,9},{8,9},{4,8,9},{5,8,9},{6,8,9},{4,6,8,9},{7,8,9},{5,7,8,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,1),(1,8),(2,3),(3,9),(4,6),(5,7),(6,8),(7,8),(8,9)]
               checked := by decide +kernel}

def nerve_0191 : Data Cofaces.Table.row_0191.expanded where
  classifier := Faces.Finite.childFaces_0191
  masks := [1,2,3,4,6,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0192 : Data Cofaces.Table.row_0192.expanded where
  classifier := Faces.Finite.childFaces_0192
  masks := [1,2,3,4,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0193 : Data Cofaces.Table.row_0193.expanded where
  classifier := Faces.Finite.childFaces_0193
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,20,32,36,40,44,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{2,4},{5},{2,5},{3,5},{2,3,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,5),(3,5),(4,5)]
               checked := by decide +kernel}

def nerve_0194 : Data Cofaces.Table.row_0194.expanded where
  classifier := Faces.Finite.childFaces_0194
  masks := [1,2,3,4,6,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0195 : Data Cofaces.Table.row_0195.expanded where
  classifier := Faces.Finite.childFaces_0195
  masks := [1,2,3,4,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0196 : Data Cofaces.Table.row_0196.expanded where
  classifier := Faces.Finite.childFaces_0196
  masks := [1,2,3,4,6,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0197 : Data Cofaces.Table.row_0197.expanded where
  classifier := Faces.Finite.childFaces_0197
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{1,3,5},{2,3,5},{1,2,3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{1,3,4,5},{2,3,4,5},{1,2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0198 : Data Cofaces.Table.row_0198.expanded where
  classifier := Faces.Finite.childFaces_0198
  masks := [1,2,3,4,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0199 : Data Cofaces.Table.row_0199.expanded where
  classifier := Faces.Finite.childFaces_0199
  masks := [1,2,3,4,5,6,7,8,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0200 : Data Cofaces.Table.row_0200.expanded where
  classifier := Faces.Finite.childFaces_0200
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{1,3,5},{2,3,5},{1,2,3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{1,3,4,5},{2,3,4,5},{1,2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0201 : Data Cofaces.Table.row_0201.expanded where
  classifier := Faces.Finite.childFaces_0201
  masks := [1,2,3,4,5,6,7,8,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0202 : Data Cofaces.Table.row_0202.expanded where
  classifier := Faces.Finite.childFaces_0202
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,36,40,44,48,52,56,60,64,68,72,76,80,84,88,92,96,100,104,108,112,116,120,124]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{2,4},{3,4},{2,3,4},{5},{2,5},{3,5},{2,3,5},{4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{2,6},{3,6},{2,3,6},{4,6},{2,4,6},{3,4,6},{2,3,4,6},{5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{2,4,5,6},{3,4,5,6},{2,3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0203 : Data Cofaces.Table.row_0203.expanded where
  classifier := Faces.Finite.childFaces_0203
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,20,32,36,40,44,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{2,4},{5},{2,5},{3,5},{2,3,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,5),(3,5),(4,5)]
               checked := by decide +kernel}

def nerve_0204 : Data Cofaces.Table.row_0204.expanded where
  classifier := Faces.Finite.childFaces_0204
  masks := [1,2,3,4,5,6,7,8,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0205 : Data Cofaces.Table.row_0205.expanded where
  classifier := Faces.Finite.childFaces_0205
  masks := [1,2,3,4,5,6,7,8,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0206 : Data Cofaces.Table.row_0206.expanded where
  classifier := Faces.Finite.childFaces_0206
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,40,64,72,80,88,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{2,4},{3,4},{2,3,4},{5},{3,5},{6},{3,6},{4,6},{3,4,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,2),(2,3),(3,6),(4,6),(5,6)]
               checked := by decide +kernel}

def nerve_0207 : Data Cofaces.Table.row_0207.expanded where
  classifier := Faces.Finite.childFaces_0207
  masks := [1,2,3,4,8,10,16,20,24]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{1,3},{4},{2,4},{3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_0208 : Data Cofaces.Table.row_0208.expanded where
  classifier := Faces.Finite.childFaces_0208
  masks := [1,2,3,4,8,10,16,18,20,24,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{1,3},{4},{1,4},{2,4},{3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_0209 : Data Cofaces.Table.row_0209.expanded where
  classifier := Faces.Finite.childFaces_0209
  masks := [1,2,3,4,6,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0210 : Data Cofaces.Table.row_0210.expanded where
  classifier := Faces.Finite.childFaces_0210
  masks := [1,2,3,4,8,10,16,18,20,24,26,32,34,36,40,42,48,50,52,56,58]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{1,3},{4},{1,4},{2,4},{3,4},{1,3,4},{5},{1,5},{2,5},{3,5},{1,3,5},{4,5},{1,4,5},{2,4,5},{3,4,5},{1,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,3),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0211 : Data Cofaces.Table.row_0211.expanded where
  classifier := Faces.Finite.childFaces_0211
  masks := [1,2,3,4,8,12,16,18,32,36,40,44,48,64,66,68,72,76,80,82,96,100,104,108,112]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{1,4},{5},{2,5},{3,5},{2,3,5},{4,5},{6},{1,6},{2,6},{3,6},{2,3,6},{4,6},{1,4,6},{5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,4),(2,3),(3,5),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0212 : Data Cofaces.Table.row_0212.expanded where
  classifier := Faces.Finite.childFaces_0212
  masks := [1,2,4,5,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,2),(1,2)]
               checked := by decide +kernel}

def nerve_0213 : Data Cofaces.Table.row_0213.expanded where
  classifier := Faces.Finite.childFaces_0213
  masks := [1,2,4,5,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,2),(1,2)]
               checked := by decide +kernel}

def nerve_0214 : Data Cofaces.Table.row_0214.expanded where
  classifier := Faces.Finite.childFaces_0214
  masks := [1,2,4,5,8,9,10,12,13]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_0215 : Data Cofaces.Table.row_0215.expanded where
  classifier := Faces.Finite.childFaces_0215
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0216 : Data Cofaces.Table.row_0216.expanded where
  classifier := Faces.Finite.childFaces_0216
  masks := [1,2,4,5,6,8,9,10,12,13,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{0,3},{1,3},{2,3},{0,2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0217 : Data Cofaces.Table.row_0217.expanded where
  classifier := Faces.Finite.childFaces_0217
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0218 : Data Cofaces.Table.row_0218.expanded where
  classifier := Faces.Finite.childFaces_0218
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0219 : Data Cofaces.Table.row_0219.expanded where
  classifier := Faces.Finite.childFaces_0219
  masks := [1,2,4,5,6,8,9,10,12,13,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{0,3},{1,3},{2,3},{0,2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0220 : Data Cofaces.Table.row_0220.expanded where
  classifier := Faces.Finite.childFaces_0220
  masks := [1,2,4,5,8,9,10,12,13,16,17,18,20,21,24,25,26,28,29]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3},{4},{0,4},{1,4},{2,4},{0,2,4},{3,4},{0,3,4},{1,3,4},{2,3,4},{0,2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,2),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0221 : Data Cofaces.Table.row_0221.expanded where
  classifier := Faces.Finite.childFaces_0221
  masks := [1,2,3,4,5,6,7,8,16,18,20,22,32,34,36,38,40,48,50,52,54]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{1,4},{2,4},{1,2,4},{5},{1,5},{2,5},{1,2,5},{3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,4),(3,5),(4,5)]
               checked := by decide +kernel}

def nerve_0222 : Data Cofaces.Table.row_0222.expanded where
  classifier := Faces.Finite.childFaces_0222
  masks := [1,2,3,4,8,10,16,18,24,26,32,34,36,40,42,48,50,56,58]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{1,3},{4},{1,4},{3,4},{1,3,4},{5},{1,5},{2,5},{3,5},{1,3,5},{4,5},{1,4,5},{3,4,5},{1,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,3),(2,5),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0223 : Data Cofaces.Table.row_0223.expanded where
  classifier := Faces.Finite.childFaces_0223
  masks := [1,2,3,4,5,6,7,8,16,18,20,22,32,34,36,38,48,50,52,54,64,66,68,70,72,80,82,84,86,96,98,100,102,112,114,116,118]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{1,4},{2,4},{1,2,4},{5},{1,5},{2,5},{1,2,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{6},{1,6},{2,6},{1,2,6},{3,6},{4,6},{1,4,6},{2,4,6},{1,2,4,6},{5,6},{1,5,6},{2,5,6},{1,2,5,6},{4,5,6},{1,4,5,6},{2,4,5,6},{1,2,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,2),(2,4),(3,6),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0224 : Data Cofaces.Table.row_0224.expanded where
  classifier := Faces.Finite.childFaces_0224
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,18,20,22,24,26,28,30]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0225 : Data Cofaces.Table.row_0225.expanded where
  classifier := Faces.Finite.childFaces_0225
  masks := [1,2,3,4,5,6,7,8,16,18,20,22,32,34,36,38,40,48,50,52,54,64,66,68,70,72,80,82,84,86,96,98,100,102,104,112,114,116,118]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{1,4},{2,4},{1,2,4},{5},{1,5},{2,5},{1,2,5},{3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{6},{1,6},{2,6},{1,2,6},{3,6},{4,6},{1,4,6},{2,4,6},{1,2,4,6},{5,6},{1,5,6},{2,5,6},{1,2,5,6},{3,5,6},{4,5,6},{1,4,5,6},{2,4,5,6},{1,2,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,2),(2,4),(3,5),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0226 : Data Cofaces.Table.row_0226.expanded where
  classifier := Faces.Finite.childFaces_0226
  masks := [1,2,3,4,6,8,10,12,14,16,18,20,22,24,26,28,30]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{1,3},{2,3},{1,2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0227 : Data Cofaces.Table.row_0227.expanded where
  classifier := Faces.Finite.childFaces_0227
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{1,3,5},{2,3,5},{1,2,3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{1,3,4,5},{2,3,4,5},{1,2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0228 : Data Cofaces.Table.row_0228.expanded where
  classifier := Faces.Finite.childFaces_0228
  masks := [1,2,3,4,8,10,16,18,24,26,32,34,36,40,42,48,50,56,58,64,66,68,72,74,80,82,88,90,96,98,100,104,106,112,114,120,122]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{1,3},{4},{1,4},{3,4},{1,3,4},{5},{1,5},{2,5},{3,5},{1,3,5},{4,5},{1,4,5},{3,4,5},{1,3,4,5},{6},{1,6},{2,6},{3,6},{1,3,6},{4,6},{1,4,6},{3,4,6},{1,3,4,6},{5,6},{1,5,6},{2,5,6},{3,5,6},{1,3,5,6},{4,5,6},{1,4,5,6},{3,4,5,6},{1,3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,3),(2,5),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0229 : Data Cofaces.Table.row_0229.expanded where
  classifier := Faces.Finite.childFaces_0229
  masks := [1,2,3,4,5,6,7,8,16,18,20,22,32,34,36,38,48,50,52,54,64,66,68,70,72,80,82,84,86,96,98,100,102,112,114,116,118,128,130,132,134,136,144,146,148,150,160,162,164,166,176,178,180,182,192,194,196,198,200,208,210,212,214,224,226,228,230,240,242,244,246]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{1,4},{2,4},{1,2,4},{5},{1,5},{2,5},{1,2,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{6},{1,6},{2,6},{1,2,6},{3,6},{4,6},{1,4,6},{2,4,6},{1,2,4,6},{5,6},{1,5,6},{2,5,6},{1,2,5,6},{4,5,6},{1,4,5,6},{2,4,5,6},{1,2,4,5,6},{7},{1,7},{2,7},{1,2,7},{3,7},{4,7},{1,4,7},{2,4,7},{1,2,4,7},{5,7},{1,5,7},{2,5,7},{1,2,5,7},{4,5,7},{1,4,5,7},{2,4,5,7},{1,2,4,5,7},{6,7},{1,6,7},{2,6,7},{1,2,6,7},{3,6,7},{4,6,7},{1,4,6,7},{2,4,6,7},{1,2,4,6,7},{5,6,7},{1,5,6,7},{2,5,6,7},{1,2,5,6,7},{4,5,6,7},{1,4,5,6,7},{2,4,5,6,7},{1,2,4,5,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,2),(2,4),(3,6),(4,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0230 : Data Cofaces.Table.row_0230.expanded where
  classifier := Faces.Finite.childFaces_0230
  masks := [1,2,3,4,5,8,10,16,20]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{1,3},{4},{2,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(3,1),(1,0),(0,2),(2,4)]
               checked := by decide +kernel}

def nerve_0231 : Data Cofaces.Table.row_0231.expanded where
  classifier := Faces.Finite.childFaces_0231
  masks := [1,2,3,4,5,8,10,16,20]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{1,3},{4},{2,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(3,1),(1,0),(0,2),(2,4)]
               checked := by decide +kernel}

def nerve_0232 : Data Cofaces.Table.row_0232.expanded where
  classifier := Faces.Finite.childFaces_0232
  masks := [1,2,3,4,5,8,9,12,13,16,18,32,36,40,44,64,68,72,76,96,100,104,108]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{2,3},{0,2,3},{4},{1,4},{5},{2,5},{3,5},{2,3,5},{6},{2,6},{3,6},{2,3,6},{5,6},{2,5,6},{3,5,6},{2,3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(2,3),(4,1),(1,0),(0,3),(3,5),(5,6)]
               checked := by decide +kernel}

def nerve_0233 : Data Cofaces.Table.row_0233.expanded where
  classifier := Faces.Finite.childFaces_0233
  masks := [1,2,3,4,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0234 : Data Cofaces.Table.row_0234.expanded where
  classifier := Faces.Finite.childFaces_0234
  masks := [1,2,3,4,5,8,9,10,11,16,20,32,40]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{4},{2,4},{5},{3,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(1,0),(4,2),(2,0),(0,3),(3,5)]
               checked := by decide +kernel}

def nerve_0235 : Data Cofaces.Table.row_0235.expanded where
  classifier := Faces.Finite.childFaces_0235
  masks := [1,2,3,4,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0236 : Data Cofaces.Table.row_0236.expanded where
  classifier := Faces.Finite.childFaces_0236
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0237 : Data Cofaces.Table.row_0237.expanded where
  classifier := Faces.Finite.childFaces_0237
  masks := [1,2,3,4,5,6,7,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0238 : Data Cofaces.Table.row_0238.expanded where
  classifier := Faces.Finite.childFaces_0238
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,18,20,22,24,26,28,30]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0239 : Data Cofaces.Table.row_0239.expanded where
  classifier := Faces.Finite.childFaces_0239
  masks := [1,2,3,4,5,8,9,10,11,16,20,32,40]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{4},{2,4},{5},{3,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(1,0),(4,2),(2,0),(0,3),(3,5)]
               checked := by decide +kernel}

def nerve_0240 : Data Cofaces.Table.row_0240.expanded where
  classifier := Faces.Finite.childFaces_0240
  masks := [1,2,3,4,5,8,9,10,11,16,17,18,19,24,25,26,27,32,36,64,72,80,88,128,136,144,152,192,200,208,216]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{2,5},{6},{3,6},{4,6},{3,4,6},{7},{3,7},{4,7},{3,4,7},{6,7},{3,6,7},{4,6,7},{3,4,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(1,0),(3,4),(5,2),(2,0),(0,4),(4,6),(6,7)]
               checked := by decide +kernel}

def nerve_0241 : Data Cofaces.Table.row_0241.expanded where
  classifier := Faces.Finite.childFaces_0241
  masks := [1,2,3,4,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0242 : Data Cofaces.Table.row_0242.expanded where
  classifier := Faces.Finite.childFaces_0242
  masks := [1,2,3,4,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0243 : Data Cofaces.Table.row_0243.expanded where
  classifier := Faces.Finite.childFaces_0243
  masks := [1,2,3,4,5,6,7,8,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

end RauzyN4.Coloured.Common.Cofaces.Nerves.Table

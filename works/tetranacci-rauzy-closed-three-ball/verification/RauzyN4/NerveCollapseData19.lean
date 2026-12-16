import RauzyN4.OriginalNerveCertificates
import RauzyN4.CofaceChildFaces19

noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.Nerves.Table
open Faces
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def nerve_1159 : Data Cofaces.Table.row_1159.expanded where
  classifier := Faces.Finite.childFaces_1159
  masks := [1,2,3,4,5,6,7,8,16,24,32,40,48,56,64,66,68,70,72,80,88,96,104,112,120,128,130,132,134,136,144,152,160,168,176,184,192,194,196,198,200,208,216,224,232,240,248,256,260,272,384,388,400]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{3,4},{5},{3,5},{4,5},{3,4,5},{6},{1,6},{2,6},{1,2,6},{3,6},{4,6},{3,4,6},{5,6},{3,5,6},{4,5,6},{3,4,5,6},{7},{1,7},{2,7},{1,2,7},{3,7},{4,7},{3,4,7},{5,7},{3,5,7},{4,5,7},{3,4,5,7},{6,7},{1,6,7},{2,6,7},{1,2,6,7},{3,6,7},{4,6,7},{3,4,6,7},{5,6,7},{3,5,6,7},{4,5,6,7},{3,4,5,6,7},{8},{2,8},{4,8},{7,8},{2,7,8},{4,7,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,1),(1,2),(2,7),(3,4),(4,7),(5,6),(6,7),(7,8)]
               checked := by decide +kernel}

def nerve_1160 : Data Cofaces.Table.row_1160.expanded where
  classifier := Faces.Finite.childFaces_1160
  masks := [1,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,33,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,80,128,129,132,160,161,164,256,272,320,336]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{1,3},{2,3},{1,2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{0,5},{1,5},{2,5},{1,2,5},{3,5},{1,3,5},{2,3,5},{1,2,3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{1,3,4,5},{2,3,4,5},{1,2,3,4,5},{6},{4,6},{7},{0,7},{2,7},{5,7},{0,5,7},{2,5,7},{8},{4,8},{6,8},{4,6,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,5),(1,2),(2,5),(3,4),(6,4),(7,5),(5,4),(4,8)]
               checked := by decide +kernel}

def nerve_1161 : Data Cofaces.Table.row_1161.expanded where
  classifier := Faces.Finite.childFaces_1161
  masks := [1,2,3,4,5,6,7,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,130,132,134,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,258,260,262,264,272,280,288,296,304,312,320,328,336,344,352,360,368,376,384,386,388,390,392,400,408,416,424,432,440,448,456,464,472,480,488,496,504,512,576,1024,1028,1040,1280,1284,1296,2048,2112,2560,2624]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{3,4},{5},{3,5},{4,5},{3,4,5},{6},{3,6},{4,6},{3,4,6},{5,6},{3,5,6},{4,5,6},{3,4,5,6},{7},{1,7},{2,7},{1,2,7},{3,7},{4,7},{3,4,7},{5,7},{3,5,7},{4,5,7},{3,4,5,7},{6,7},{3,6,7},{4,6,7},{3,4,6,7},{5,6,7},{3,5,6,7},{4,5,6,7},{3,4,5,6,7},{8},{1,8},{2,8},{1,2,8},{3,8},{4,8},{3,4,8},{5,8},{3,5,8},{4,5,8},{3,4,5,8},{6,8},{3,6,8},{4,6,8},{3,4,6,8},{5,6,8},{3,5,6,8},{4,5,6,8},{3,4,5,6,8},{7,8},{1,7,8},{2,7,8},{1,2,7,8},{3,7,8},{4,7,8},{3,4,7,8},{5,7,8},{3,5,7,8},{4,5,7,8},{3,4,5,7,8},{6,7,8},{3,6,7,8},{4,6,7,8},{3,4,6,7,8},{5,6,7,8},{3,5,6,7,8},{4,5,6,7,8},{3,4,5,6,7,8},{9},{6,9},{10},{2,10},{4,10},{8,10},{2,8,10},{4,8,10},{11},{6,11},{9,11},{6,9,11}}
  complex_binding := by decide +kernel
  collapse := {point := 11
               steps := [(0,1),(1,2),(2,8),(3,4),(4,8),(5,6),(7,6),(9,6),(10,8),(8,6),(6,11)]
               checked := by decide +kernel}

def nerve_1162 : Data Cofaces.Table.row_1162.expanded where
  classifier := Faces.Finite.childFaces_1162
  masks := [1,2,4,6,8,9,10,12,14,16,17,18,20,22,24,25,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{0,4},{1,4},{2,4},{1,2,4},{3,4},{0,3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{1,3,5},{2,3,5},{1,2,3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{1,3,4,5},{2,3,4,5},{1,2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,3),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_1163 : Data Cofaces.Table.row_1163.expanded where
  classifier := Faces.Finite.childFaces_1163
  masks := [1,2,3,4,8,9,10,11,16,18,20,24,26,32,33,40,41]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{1,4},{2,4},{3,4},{1,3,4},{5},{0,5},{3,5},{0,3,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,3),(1,3),(2,4),(4,3),(3,5)]
               checked := by decide +kernel}

def nerve_1164 : Data Cofaces.Table.row_1164.expanded where
  classifier := Faces.Finite.childFaces_1164
  masks := [1,2,3,4,8,12,16,17,18,19,32,34,36,40,44,48,50,64,66,68,72,76,80,82,96,98,100,104,108,112,114,128,129,144,145,192,208,256,260,264,268,272,288,292,296,300,320,324,328,332,336,352,356,360,364,384,400,448,464]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{0,4},{1,4},{0,1,4},{5},{1,5},{2,5},{3,5},{2,3,5},{4,5},{1,4,5},{6},{1,6},{2,6},{3,6},{2,3,6},{4,6},{1,4,6},{5,6},{1,5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{1,4,5,6},{7},{0,7},{4,7},{0,4,7},{6,7},{4,6,7},{8},{2,8},{3,8},{2,3,8},{4,8},{5,8},{2,5,8},{3,5,8},{2,3,5,8},{6,8},{2,6,8},{3,6,8},{2,3,6,8},{4,6,8},{5,6,8},{2,5,6,8},{3,5,6,8},{2,3,5,6,8},{7,8},{4,7,8},{6,7,8},{4,6,7,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,4),(1,4),(2,3),(3,5),(4,6),(5,6),(6,7),(7,8)]
               checked := by decide +kernel}

def nerve_1165 : Data Cofaces.Table.row_1165.expanded where
  classifier := Faces.Finite.childFaces_1165
  masks := [1,2,4,8,9,10,16,18,20,24,26,32,33,40,41]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{3},{0,3},{1,3},{4},{1,4},{2,4},{3,4},{1,3,4},{5},{0,5},{3,5},{0,3,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,3),(1,3),(2,4),(4,3),(3,5)]
               checked := by decide +kernel}

def nerve_1166 : Data Cofaces.Table.row_1166.expanded where
  classifier := Faces.Finite.childFaces_1166
  masks := [1,2,4,8,9,10,16,18,20,24,26,32,33,40,41,48,56,64,68,72,80,84,88,96,104,112,120]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{3},{0,3},{1,3},{4},{1,4},{2,4},{3,4},{1,3,4},{5},{0,5},{3,5},{0,3,5},{4,5},{3,4,5},{6},{2,6},{3,6},{4,6},{2,4,6},{3,4,6},{5,6},{3,5,6},{4,5,6},{3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,3),(1,3),(2,4),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_1167 : Data Cofaces.Table.row_1167.expanded where
  classifier := Faces.Finite.childFaces_1167
  masks := [1,2,4,8,12,16,17,18,32,34,36,40,44,48,50,64,66,68,72,76,80,82,96,98,100,104,108,112,114,128,129,144,145,192,208,256,260,264,268,272,288,292,296,300,320,324,328,332,336,352,356,360,364,384,400,448,464]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{3},{2,3},{4},{0,4},{1,4},{5},{1,5},{2,5},{3,5},{2,3,5},{4,5},{1,4,5},{6},{1,6},{2,6},{3,6},{2,3,6},{4,6},{1,4,6},{5,6},{1,5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{1,4,5,6},{7},{0,7},{4,7},{0,4,7},{6,7},{4,6,7},{8},{2,8},{3,8},{2,3,8},{4,8},{5,8},{2,5,8},{3,5,8},{2,3,5,8},{6,8},{2,6,8},{3,6,8},{2,3,6,8},{4,6,8},{5,6,8},{2,5,6,8},{3,5,6,8},{2,3,5,6,8},{7,8},{4,7,8},{6,7,8},{4,6,7,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,4),(1,4),(2,3),(3,5),(4,6),(5,6),(6,7),(7,8)]
               checked := by decide +kernel}

def nerve_1168 : Data Cofaces.Table.row_1168.expanded where
  classifier := Faces.Finite.childFaces_1168
  masks := [1,2,4,8,9,12,16,18,20,24,28,32,36,64,65,72,73,128,132,160,164]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{3},{0,3},{2,3},{4},{1,4},{2,4},{3,4},{2,3,4},{5},{2,5},{6},{0,6},{3,6},{0,3,6},{7},{2,7},{5,7},{2,5,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,3),(1,4),(4,2),(5,2),(6,3),(3,2),(2,7)]
               checked := by decide +kernel}

def nerve_1169 : Data Cofaces.Table.row_1169.expanded where
  classifier := Faces.Finite.childFaces_1169
  masks := [1,2,4,6,8,16,17,24,32,34,36,38,40,48,56,64,66,68,70,72,80,88,96,98,100,102,104,112,120,128,136,256,257,272,273,320,336,512,514,516,518,528,544,546,548,550,576,578,580,582,592,608,610,612,614,768,784,832,848,1024,1032,1152,1160]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{4},{0,4},{3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{4,5},{3,4,5},{6},{1,6},{2,6},{1,2,6},{3,6},{4,6},{3,4,6},{5,6},{1,5,6},{2,5,6},{1,2,5,6},{3,5,6},{4,5,6},{3,4,5,6},{7},{3,7},{8},{0,8},{4,8},{0,4,8},{6,8},{4,6,8},{9},{1,9},{2,9},{1,2,9},{4,9},{5,9},{1,5,9},{2,5,9},{1,2,5,9},{6,9},{1,6,9},{2,6,9},{1,2,6,9},{4,6,9},{5,6,9},{1,5,6,9},{2,5,6,9},{1,2,5,6,9},{8,9},{4,8,9},{6,8,9},{4,6,8,9},{10},{3,10},{7,10},{3,7,10}}
  complex_binding := by decide +kernel
  collapse := {point := 10
               steps := [(0,4),(1,2),(2,5),(4,6),(5,6),(7,3),(8,6),(9,6),(6,3),(3,10)]
               checked := by decide +kernel}

def nerve_1170 : Data Cofaces.Table.row_1170.expanded where
  classifier := Faces.Finite.childFaces_1170
  masks := [1,2,4,8,10,16,17,18,24,26,32,34,36,40,42,48,50,56,58,64,72,128,129,144,145,256,264,320,328]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{3},{1,3},{4},{0,4},{1,4},{3,4},{1,3,4},{5},{1,5},{2,5},{3,5},{1,3,5},{4,5},{1,4,5},{3,4,5},{1,3,4,5},{6},{3,6},{7},{0,7},{4,7},{0,4,7},{8},{3,8},{6,8},{3,6,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,4),(1,3),(2,5),(5,3),(6,3),(7,4),(4,3),(3,8)]
               checked := by decide +kernel}

def nerve_1171 : Data Cofaces.Table.row_1171.expanded where
  classifier := Faces.Finite.childFaces_1171
  masks := [1,2,4,8,10,16,17,18,24,26,32,34,36,40,42,48,50,56,58,64,72,128,129,144,145,160,176,256,260,272,288,292,304,384,400,416,432,512,520,576,584]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{3},{1,3},{4},{0,4},{1,4},{3,4},{1,3,4},{5},{1,5},{2,5},{3,5},{1,3,5},{4,5},{1,4,5},{3,4,5},{1,3,4,5},{6},{3,6},{7},{0,7},{4,7},{0,4,7},{5,7},{4,5,7},{8},{2,8},{4,8},{5,8},{2,5,8},{4,5,8},{7,8},{4,7,8},{5,7,8},{4,5,7,8},{9},{3,9},{6,9},{3,6,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,4),(1,3),(2,5),(4,5),(6,3),(7,5),(8,5),(5,3),(3,9)]
               checked := by decide +kernel}

def nerve_1172 : Data Cofaces.Table.row_1172.expanded where
  classifier := Faces.Finite.childFaces_1172
  masks := [1,2,4,8,12,16,18,32,33,34,48,50,64,66,68,72,76,80,82,96,98,112,114,128,130,132,136,140,144,146,160,162,176,178,192,194,196,200,204,208,210,224,226,240,242,256,272,512,513,544,545,640,672,1024,1028,1032,1036,1056,1088,1092,1096,1100,1152,1156,1160,1164,1184,1216,1220,1224,1228,1536,1568,1664,1696,2048,2064,2304,2320]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{3},{2,3},{4},{1,4},{5},{0,5},{1,5},{4,5},{1,4,5},{6},{1,6},{2,6},{3,6},{2,3,6},{4,6},{1,4,6},{5,6},{1,5,6},{4,5,6},{1,4,5,6},{7},{1,7},{2,7},{3,7},{2,3,7},{4,7},{1,4,7},{5,7},{1,5,7},{4,5,7},{1,4,5,7},{6,7},{1,6,7},{2,6,7},{3,6,7},{2,3,6,7},{4,6,7},{1,4,6,7},{5,6,7},{1,5,6,7},{4,5,6,7},{1,4,5,6,7},{8},{4,8},{9},{0,9},{5,9},{0,5,9},{7,9},{5,7,9},{10},{2,10},{3,10},{2,3,10},{5,10},{6,10},{2,6,10},{3,6,10},{2,3,6,10},{7,10},{2,7,10},{3,7,10},{2,3,7,10},{5,7,10},{6,7,10},{2,6,7,10},{3,6,7,10},{2,3,6,7,10},{9,10},{5,9,10},{7,9,10},{5,7,9,10},{11},{4,11},{8,11},{4,8,11}}
  complex_binding := by decide +kernel
  collapse := {point := 11
               steps := [(0,5),(1,4),(2,3),(3,6),(5,7),(6,7),(8,4),(9,7),(10,7),(7,4),(4,11)]
               checked := by decide +kernel}

def nerve_1173 : Data Cofaces.Table.row_1173.expanded where
  classifier := Faces.Finite.childFaces_1173
  masks := [1,2,3,4,5,6,7,8,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_1174 : Data Cofaces.Table.row_1174.expanded where
  classifier := Faces.Finite.childFaces_1174
  masks := [1,2,3,4,6,8,9,10,11,12,14,16,17,24,25]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{1,2,3},{4},{0,4},{3,4},{0,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,3),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_1175 : Data Cofaces.Table.row_1175.expanded where
  classifier := Faces.Finite.childFaces_1175
  masks := [1,2,3,4,6,8,10,12,14,16,17,18,19,20,22,24,26,28,30,32,40,64,65,80,81,128,136,160,168]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{1,3},{2,3},{1,2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{3,5},{6},{0,6},{4,6},{0,4,6},{7},{3,7},{5,7},{3,5,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,4),(1,2),(2,3),(5,3),(6,4),(4,3),(3,7)]
               checked := by decide +kernel}

def nerve_1176 : Data Cofaces.Table.row_1176.expanded where
  classifier := Faces.Finite.childFaces_1176
  masks := [1,2,3,4,8,9,10,11,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_1177 : Data Cofaces.Table.row_1177.expanded where
  classifier := Faces.Finite.childFaces_1177
  masks := [1,2,3,4,8,9,10,11,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_1178 : Data Cofaces.Table.row_1178.expanded where
  classifier := Faces.Finite.childFaces_1178
  masks := [1,2,3,4,8,12,16,17,18,19,20,24,28,32,33,34,35,36,40,44,48,49,50,51,52,56,60,64,68,72,76,80,84,88,92,96,100,104,108,112,116,120,124]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{2,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{2,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{2,6},{3,6},{2,3,6},{4,6},{2,4,6},{3,4,6},{2,3,4,6},{5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{2,4,5,6},{3,4,5,6},{2,3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,4),(2,3),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_1179 : Data Cofaces.Table.row_1179.expanded where
  classifier := Faces.Finite.childFaces_1179
  masks := [1,2,4,6,8,9,16,17,18,20,22,24,25,32,33,34,36,38,40,41,48,49,50,52,54,56,57,64,72,128,130,132,134,144,146,148,150,160,162,164,166,176,178,180,182,256,264,320,328]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{4},{0,4},{1,4},{2,4},{1,2,4},{3,4},{0,3,4},{5},{0,5},{1,5},{2,5},{1,2,5},{3,5},{0,3,5},{4,5},{0,4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{0,3,4,5},{6},{3,6},{7},{1,7},{2,7},{1,2,7},{4,7},{1,4,7},{2,4,7},{1,2,4,7},{5,7},{1,5,7},{2,5,7},{1,2,5,7},{4,5,7},{1,4,5,7},{2,4,5,7},{1,2,4,5,7},{8},{3,8},{6,8},{3,6,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,3),(1,2),(2,4),(4,5),(6,3),(7,5),(5,3),(3,8)]
               checked := by decide +kernel}

def nerve_1180 : Data Cofaces.Table.row_1180.expanded where
  classifier := Faces.Finite.childFaces_1180
  masks := [1,2,3,4,8,9,10,11,16,17,18,19,20,24,25,26,27,32,40,64,72,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{3,5},{6},{3,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,3),(2,4),(4,3),(3,5),(5,6)]
               checked := by decide +kernel}

def nerve_1181 : Data Cofaces.Table.row_1181.expanded where
  classifier := Faces.Finite.childFaces_1181
  masks := [1,2,3,4,8,9,10,11,16,17,18,19,20,24,25,26,27,32,40,64,68,80,84,128,136,160,168]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{3,5},{6},{2,6},{4,6},{2,4,6},{7},{3,7},{5,7},{3,5,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,3),(2,4),(5,3),(6,4),(4,3),(3,7)]
               checked := by decide +kernel}

def nerve_1182 : Data Cofaces.Table.row_1182.expanded where
  classifier := Faces.Finite.childFaces_1182
  masks := [1,2,3,4,8,12,16,17,18,19,32,33,34,35,36,40,44,48,49,50,51,64,65,66,67,68,72,76,80,81,82,83,96,97,98,99,100,104,108,112,113,114,115,128,144,256,260,264,268,288,292,296,300,320,324,328,332,352,356,360,364,512,528,640,656]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{0,4},{1,4},{0,1,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{2,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{6},{0,6},{1,6},{0,1,6},{2,6},{3,6},{2,3,6},{4,6},{0,4,6},{1,4,6},{0,1,4,6},{5,6},{0,5,6},{1,5,6},{0,1,5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{0,4,5,6},{1,4,5,6},{0,1,4,5,6},{7},{4,7},{8},{2,8},{3,8},{2,3,8},{5,8},{2,5,8},{3,5,8},{2,3,5,8},{6,8},{2,6,8},{3,6,8},{2,3,6,8},{5,6,8},{2,5,6,8},{3,5,6,8},{2,3,5,6,8},{9},{4,9},{7,9},{4,7,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,1),(1,4),(2,3),(3,5),(5,6),(7,4),(8,6),(6,4),(4,9)]
               checked := by decide +kernel}

def nerve_1183 : Data Cofaces.Table.row_1183.expanded where
  classifier := Faces.Finite.childFaces_1183
  masks := [1,2,3,4,6,8,16,17,18,19,20,22,32,34,36,38,40,48,50,52,54,64,65,80,81]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{4},{0,4},{1,4},{0,1,4},{2,4},{1,2,4},{5},{1,5},{2,5},{1,2,5},{3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{6},{0,6},{4,6},{0,4,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,4),(1,2),(2,4),(3,5),(5,4),(4,6)]
               checked := by decide +kernel}

def nerve_1184 : Data Cofaces.Table.row_1184.expanded where
  classifier := Faces.Finite.childFaces_1184
  masks := [1,2,3,4,6,8,16,17,18,19,20,22,32,34,36,38,40,48,50,52,54,64,65,80,81,96,112,128,136,144,160,168,176,192,208,224,240]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{4},{0,4},{1,4},{0,1,4},{2,4},{1,2,4},{5},{1,5},{2,5},{1,2,5},{3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{6},{0,6},{4,6},{0,4,6},{5,6},{4,5,6},{7},{3,7},{4,7},{5,7},{3,5,7},{4,5,7},{6,7},{4,6,7},{5,6,7},{4,5,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,4),(1,2),(2,4),(3,5),(4,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_1185 : Data Cofaces.Table.row_1185.expanded where
  classifier := Faces.Finite.childFaces_1185
  masks := [1,2,3,4,6,8,16,24,32,33,34,35,36,38,64,66,68,70,72,80,88,96,98,100,102,128,130,132,134,136,144,152,160,162,164,166,192,194,196,198,200,208,216,224,226,228,230,256,257,288,289,384,416,512,520,528,536,544,576,584,592,600,640,648,656,664,672,704,712,720,728,768,800,896,928]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{4},{3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{1,2,5},{6},{1,6},{2,6},{1,2,6},{3,6},{4,6},{3,4,6},{5,6},{1,5,6},{2,5,6},{1,2,5,6},{7},{1,7},{2,7},{1,2,7},{3,7},{4,7},{3,4,7},{5,7},{1,5,7},{2,5,7},{1,2,5,7},{6,7},{1,6,7},{2,6,7},{1,2,6,7},{3,6,7},{4,6,7},{3,4,6,7},{5,6,7},{1,5,6,7},{2,5,6,7},{1,2,5,6,7},{8},{0,8},{5,8},{0,5,8},{7,8},{5,7,8},{9},{3,9},{4,9},{3,4,9},{5,9},{6,9},{3,6,9},{4,6,9},{3,4,6,9},{7,9},{3,7,9},{4,7,9},{3,4,7,9},{5,7,9},{6,7,9},{3,6,7,9},{4,6,7,9},{3,4,6,7,9},{8,9},{5,8,9},{7,8,9},{5,7,8,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,5),(1,2),(2,5),(3,4),(4,6),(5,7),(6,7),(7,8),(8,9)]
               checked := by decide +kernel}

def nerve_1186 : Data Cofaces.Table.row_1186.expanded where
  classifier := Faces.Finite.childFaces_1186
  masks := [1,2,3,4,8,10,16,17,18,19,24,26,32,34,36,40,42,48,50,56,58,64,72,128,129,144,145,256,264,320,328]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{1,3},{4},{0,4},{1,4},{0,1,4},{3,4},{1,3,4},{5},{1,5},{2,5},{3,5},{1,3,5},{4,5},{1,4,5},{3,4,5},{1,3,4,5},{6},{3,6},{7},{0,7},{4,7},{0,4,7},{8},{3,8},{6,8},{3,6,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,4),(1,3),(2,5),(5,3),(6,3),(7,4),(4,3),(3,8)]
               checked := by decide +kernel}

def nerve_1187 : Data Cofaces.Table.row_1187.expanded where
  classifier := Faces.Finite.childFaces_1187
  masks := [1,2,3,4,8,12,16,18,32,33,34,35,48,50,64,66,68,72,76,80,82,96,98,112,114,128,130,132,136,140,144,146,160,162,176,178,192,194,196,200,204,208,210,224,226,240,242,256,272,512,513,544,545,640,672,1024,1028,1032,1036,1056,1088,1092,1096,1100,1152,1156,1160,1164,1184,1216,1220,1224,1228,1536,1568,1664,1696,2048,2064,2304,2320]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{1,4},{5},{0,5},{1,5},{0,1,5},{4,5},{1,4,5},{6},{1,6},{2,6},{3,6},{2,3,6},{4,6},{1,4,6},{5,6},{1,5,6},{4,5,6},{1,4,5,6},{7},{1,7},{2,7},{3,7},{2,3,7},{4,7},{1,4,7},{5,7},{1,5,7},{4,5,7},{1,4,5,7},{6,7},{1,6,7},{2,6,7},{3,6,7},{2,3,6,7},{4,6,7},{1,4,6,7},{5,6,7},{1,5,6,7},{4,5,6,7},{1,4,5,6,7},{8},{4,8},{9},{0,9},{5,9},{0,5,9},{7,9},{5,7,9},{10},{2,10},{3,10},{2,3,10},{5,10},{6,10},{2,6,10},{3,6,10},{2,3,6,10},{7,10},{2,7,10},{3,7,10},{2,3,7,10},{5,7,10},{6,7,10},{2,6,7,10},{3,6,7,10},{2,3,6,7,10},{9,10},{5,9,10},{7,9,10},{5,7,9,10},{11},{4,11},{8,11},{4,8,11}}
  complex_binding := by decide +kernel
  collapse := {point := 11
               steps := [(0,5),(1,4),(2,3),(3,6),(5,7),(6,7),(8,4),(9,7),(10,7),(7,4),(4,11)]
               checked := by decide +kernel}

def nerve_1188 : Data Cofaces.Table.row_1188.expanded where
  classifier := Faces.Finite.childFaces_1188
  masks := [1,2,3,4,6,8,16,18,20,22,32,33,34,35,36,38,48,50,52,54,64,66,68,70,72,80,82,84,86,96,98,100,102,112,114,116,118,128,144,256,257,288,289,512,528,640,656]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{4},{1,4},{2,4},{1,2,4},{5},{0,5},{1,5},{0,1,5},{2,5},{1,2,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{6},{1,6},{2,6},{1,2,6},{3,6},{4,6},{1,4,6},{2,4,6},{1,2,4,6},{5,6},{1,5,6},{2,5,6},{1,2,5,6},{4,5,6},{1,4,5,6},{2,4,5,6},{1,2,4,5,6},{7},{4,7},{8},{0,8},{5,8},{0,5,8},{9},{4,9},{7,9},{4,7,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,5),(1,2),(2,4),(3,6),(6,4),(7,4),(8,5),(5,4),(4,9)]
               checked := by decide +kernel}

def nerve_1189 : Data Cofaces.Table.row_1189.expanded where
  classifier := Faces.Finite.childFaces_1189
  masks := [1,2,3,4,6,8,16,18,20,22,32,33,34,35,36,38,48,50,52,54,64,66,68,70,72,80,82,84,86,96,98,100,102,112,114,116,118,128,144,256,257,288,289,320,352,512,520,544,576,584,608,768,800,832,864,1024,1040,1152,1168]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{4},{1,4},{2,4},{1,2,4},{5},{0,5},{1,5},{0,1,5},{2,5},{1,2,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{6},{1,6},{2,6},{1,2,6},{3,6},{4,6},{1,4,6},{2,4,6},{1,2,4,6},{5,6},{1,5,6},{2,5,6},{1,2,5,6},{4,5,6},{1,4,5,6},{2,4,5,6},{1,2,4,5,6},{7},{4,7},{8},{0,8},{5,8},{0,5,8},{6,8},{5,6,8},{9},{3,9},{5,9},{6,9},{3,6,9},{5,6,9},{8,9},{5,8,9},{6,8,9},{5,6,8,9},{10},{4,10},{7,10},{4,7,10}}
  complex_binding := by decide +kernel
  collapse := {point := 10
               steps := [(0,5),(1,2),(2,4),(3,6),(5,6),(7,4),(8,6),(9,6),(6,4),(4,10)]
               checked := by decide +kernel}

def nerve_1190 : Data Cofaces.Table.row_1190.expanded where
  classifier := Faces.Finite.childFaces_1190
  masks := [1,2,3,4,6,8,16,24,32,34,36,38,64,65,66,67,68,70,96,98,100,102,128,130,132,134,136,144,152,160,162,164,166,192,194,196,198,224,226,228,230,256,258,260,262,264,272,280,288,290,292,294,320,322,324,326,352,354,356,358,384,386,388,390,392,400,408,416,418,420,422,448,450,452,454,480,482,484,486,512,544,1024,1025,1088,1089,1280,1344,2048,2056,2064,2072,2112,2176,2184,2192,2200,2304,2312,2320,2328,2368,2432,2440,2448,2456,3072,3136,3328,3392,4096,4128,4608,4640]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{4},{3,4},{5},{1,5},{2,5},{1,2,5},{6},{0,6},{1,6},{0,1,6},{2,6},{1,2,6},{5,6},{1,5,6},{2,5,6},{1,2,5,6},{7},{1,7},{2,7},{1,2,7},{3,7},{4,7},{3,4,7},{5,7},{1,5,7},{2,5,7},{1,2,5,7},{6,7},{1,6,7},{2,6,7},{1,2,6,7},{5,6,7},{1,5,6,7},{2,5,6,7},{1,2,5,6,7},{8},{1,8},{2,8},{1,2,8},{3,8},{4,8},{3,4,8},{5,8},{1,5,8},{2,5,8},{1,2,5,8},{6,8},{1,6,8},{2,6,8},{1,2,6,8},{5,6,8},{1,5,6,8},{2,5,6,8},{1,2,5,6,8},{7,8},{1,7,8},{2,7,8},{1,2,7,8},{3,7,8},{4,7,8},{3,4,7,8},{5,7,8},{1,5,7,8},{2,5,7,8},{1,2,5,7,8},{6,7,8},{1,6,7,8},{2,6,7,8},{1,2,6,7,8},{5,6,7,8},{1,5,6,7,8},{2,5,6,7,8},{1,2,5,6,7,8},{9},{5,9},{10},{0,10},{6,10},{0,6,10},{8,10},{6,8,10},{11},{3,11},{4,11},{3,4,11},{6,11},{7,11},{3,7,11},{4,7,11},{3,4,7,11},{8,11},{3,8,11},{4,8,11},{3,4,8,11},{6,8,11},{7,8,11},{3,7,8,11},{4,7,8,11},{3,4,7,8,11},{10,11},{6,10,11},{8,10,11},{6,8,10,11},{12},{5,12},{9,12},{5,9,12}}
  complex_binding := by decide +kernel
  collapse := {point := 12
               steps := [(0,6),(1,2),(2,5),(3,4),(4,7),(6,8),(7,8),(9,5),(10,8),(11,8),(8,5),(5,12)]
               checked := by decide +kernel}

def nerve_1191 : Data Cofaces.Table.row_1191.expanded where
  classifier := Faces.Finite.childFaces_1191
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_1192 : Data Cofaces.Table.row_1192.expanded where
  classifier := Faces.Finite.childFaces_1192
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_1193 : Data Cofaces.Table.row_1193.expanded where
  classifier := Faces.Finite.childFaces_1193
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_1194 : Data Cofaces.Table.row_1194.expanded where
  classifier := Faces.Finite.childFaces_1194
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_1195 : Data Cofaces.Table.row_1195.expanded where
  classifier := Faces.Finite.childFaces_1195
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_1196 : Data Cofaces.Table.row_1196.expanded where
  classifier := Faces.Finite.childFaces_1196
  masks := [1,2,3,4,5,8,9,10,11,12,13,16,17,18,20,21,24,25,26,28,29]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{4},{0,4},{1,4},{2,4},{0,2,4},{3,4},{0,3,4},{1,3,4},{2,3,4},{0,2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,3),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_1197 : Data Cofaces.Table.row_1197.expanded where
  classifier := Faces.Finite.childFaces_1197
  masks := [1,2,3,4,5,6,7,8,9,16,17,18,19,20,21,22,23,24,25,32,33,36,40,41,48,49,52,56,57]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{5},{0,5},{2,5},{3,5},{0,3,5},{4,5},{0,4,5},{2,4,5},{3,4,5},{0,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,4),(1,2),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_1198 : Data Cofaces.Table.row_1198.expanded where
  classifier := Faces.Finite.childFaces_1198
  masks := [1,2,3,4,5,6,7,8,9,16,17,18,19,20,21,22,23,24,25,32,33,34,40,41,48,49,50,56,57]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{5},{0,5},{1,5},{3,5},{0,3,5},{4,5},{0,4,5},{1,4,5},{3,4,5},{0,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,4),(1,4),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_1199 : Data Cofaces.Table.row_1199.expanded where
  classifier := Faces.Finite.childFaces_1199
  masks := [1,2,3,4,8,9,10,11,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_1200 : Data Cofaces.Table.row_1200.expanded where
  classifier := Faces.Finite.childFaces_1200
  masks := [1,2,3,4,5,6,7,8,16,17,18,19,20,21,22,23,24,32,34,40,48,50,56]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{5},{1,5},{3,5},{4,5},{1,4,5},{3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,4),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_1201 : Data Cofaces.Table.row_1201.expanded where
  classifier := Faces.Finite.childFaces_1201
  masks := [1,2,3,4,5,6,7,8,9,16,17,18,19,20,21,22,23,24,25,32,33,40,41,48,49,56,57]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{5},{0,5},{3,5},{0,3,5},{4,5},{0,4,5},{3,4,5},{0,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,4),(1,2),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_1202 : Data Cofaces.Table.row_1202.expanded where
  classifier := Faces.Finite.childFaces_1202
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,64,65,68,80,81,96,97,100,112,113]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{2,3,5},{0,2,3,5},{1,2,3,5},{0,1,2,3,5},{4,5},{0,4,5},{6},{0,6},{2,6},{4,6},{0,4,6},{5,6},{0,5,6},{2,5,6},{4,5,6},{0,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,5),(1,2),(2,5),(3,5),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_1203 : Data Cofaces.Table.row_1203.expanded where
  classifier := Faces.Finite.childFaces_1203
  masks := [1,2,3,4,5,6,7,8,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_1204 : Data Cofaces.Table.row_1204.expanded where
  classifier := Faces.Finite.childFaces_1204
  masks := [1,2,3,4,5,6,7,8,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_1205 : Data Cofaces.Table.row_1205.expanded where
  classifier := Faces.Finite.childFaces_1205
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,24,32,40,48,56]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{3,4},{5},{3,5},{4,5},{3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_1206 : Data Cofaces.Table.row_1206.expanded where
  classifier := Faces.Finite.childFaces_1206
  masks := [1,2,3,4,5,6,7,8,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_1207 : Data Cofaces.Table.row_1207.expanded where
  classifier := Faces.Finite.childFaces_1207
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,24,32,40,48,56]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{3,4},{5},{3,5},{4,5},{3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_1208 : Data Cofaces.Table.row_1208.expanded where
  classifier := Faces.Finite.childFaces_1208
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,24,32,40,48,56]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{3,4},{5},{3,5},{4,5},{3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_1209 : Data Cofaces.Table.row_1209.expanded where
  classifier := Faces.Finite.childFaces_1209
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,24,32,40,48,56]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{3,4},{5},{3,5},{4,5},{3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_1210 : Data Cofaces.Table.row_1210.expanded where
  classifier := Faces.Finite.childFaces_1210
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,48,64,80,96,112]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,3,4},{5},{4,5},{6},{4,6},{5,6},{4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_1211 : Data Cofaces.Table.row_1211.expanded where
  classifier := Faces.Finite.childFaces_1211
  masks := [1,2,3,4,5,8,9,10,11,16,17,18,19,20,21,24,25,26,27,32,40,64,65,66,68,69,80,81,82,84,85,128,136,160,168]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{3,5},{6},{0,6},{1,6},{2,6},{0,2,6},{4,6},{0,4,6},{1,4,6},{2,4,6},{0,2,4,6},{7},{3,7},{5,7},{3,5,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,4),(1,4),(2,4),(5,3),(6,4),(4,3),(3,7)]
               checked := by decide +kernel}

def nerve_1212 : Data Cofaces.Table.row_1212.expanded where
  classifier := Faces.Finite.childFaces_1212
  masks := [1,2,3,4,8,9,10,11,16,17,18,19,20,24,25,26,27,32,40,64,66,68,80,82,84,128,136,160,168]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{3,5},{6},{1,6},{2,6},{4,6},{1,4,6},{2,4,6},{7},{3,7},{5,7},{3,5,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,4),(2,4),(5,3),(6,4),(4,3),(3,7)]
               checked := by decide +kernel}

def nerve_1213 : Data Cofaces.Table.row_1213.expanded where
  classifier := Faces.Finite.childFaces_1213
  masks := [1,2,3,4,5,6,7,8,9,16,17,18,19,20,21,22,23,32,33,34,35,36,37,38,39,40,41,48,49,50,51,52,53,54,55,64,80,128,129,132,136,137,160,161,164,168,169,256,272,320,336]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{0,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{0,2,4,5},{1,2,4,5},{0,1,2,4,5},{6},{4,6},{7},{0,7},{2,7},{3,7},{0,3,7},{5,7},{0,5,7},{2,5,7},{3,5,7},{0,3,5,7},{8},{4,8},{6,8},{4,6,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,5),(1,2),(2,5),(3,5),(6,4),(7,5),(5,4),(4,8)]
               checked := by decide +kernel}

def nerve_1214 : Data Cofaces.Table.row_1214.expanded where
  classifier := Faces.Finite.childFaces_1214
  masks := [1,2,3,4,5,8,9,10,11,16,17,18,19,20,21,24,25,26,27,32,40,64,65,68,69,80,81,84,85,128,136,160,168]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{3,5},{6},{0,6},{2,6},{0,2,6},{4,6},{0,4,6},{2,4,6},{0,2,4,6},{7},{3,7},{5,7},{3,5,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,4),(1,3),(2,4),(5,3),(6,4),(4,3),(3,7)]
               checked := by decide +kernel}

def nerve_1215 : Data Cofaces.Table.row_1215.expanded where
  classifier := Faces.Finite.childFaces_1215
  masks := [1,2,3,4,5,6,7,8,9,16,17,18,19,20,21,22,23,32,33,34,35,36,37,38,39,40,41,48,49,50,51,52,53,54,55,64,80,128,129,130,136,137,160,161,162,168,169,256,272,320,336]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{0,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{0,2,4,5},{1,2,4,5},{0,1,2,4,5},{6},{4,6},{7},{0,7},{1,7},{3,7},{0,3,7},{5,7},{0,5,7},{1,5,7},{3,5,7},{0,3,5,7},{8},{4,8},{6,8},{4,6,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,5),(1,5),(2,4),(3,5),(6,4),(7,5),(5,4),(4,8)]
               checked := by decide +kernel}

def nerve_1216 : Data Cofaces.Table.row_1216.expanded where
  classifier := Faces.Finite.childFaces_1216
  masks := [1,2,3,4,8,9,10,11,16,17,18,19,20,24,25,26,27,32,40,64,68,80,84,128,136,160,168]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{3,5},{6},{2,6},{4,6},{2,4,6},{7},{3,7},{5,7},{3,5,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,3),(2,4),(5,3),(6,4),(4,3),(3,7)]
               checked := by decide +kernel}

def nerve_1217 : Data Cofaces.Table.row_1217.expanded where
  classifier := Faces.Finite.childFaces_1217
  masks := [1,2,3,4,5,6,7,8,16,17,18,19,20,21,22,23,32,33,34,35,36,37,38,39,40,48,49,50,51,52,53,54,55,64,80,128,130,136,160,162,168,256,272,320,336]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{0,2,4,5},{1,2,4,5},{0,1,2,4,5},{6},{4,6},{7},{1,7},{3,7},{5,7},{1,5,7},{3,5,7},{8},{4,8},{6,8},{4,6,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,1),(1,5),(2,4),(3,5),(6,4),(7,5),(5,4),(4,8)]
               checked := by decide +kernel}

def nerve_1218 : Data Cofaces.Table.row_1218.expanded where
  classifier := Faces.Finite.childFaces_1218
  masks := [1,2,3,4,5,6,7,8,9,16,17,18,19,20,21,22,23,32,33,34,35,36,37,38,39,40,41,48,49,50,51,52,53,54,55,64,80,128,129,136,137,160,161,168,169,256,272,320,336]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{0,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{0,2,4,5},{1,2,4,5},{0,1,2,4,5},{6},{4,6},{7},{0,7},{3,7},{0,3,7},{5,7},{0,5,7},{3,5,7},{0,3,5,7},{8},{4,8},{6,8},{4,6,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,5),(1,2),(2,4),(3,5),(6,4),(7,5),(5,4),(4,8)]
               checked := by decide +kernel}

def nerve_1219 : Data Cofaces.Table.row_1219.expanded where
  classifier := Faces.Finite.childFaces_1219
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,128,160,256,257,260,272,273,320,321,324,336,337,512,544,640,672]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{2,3,5},{0,2,3,5},{1,2,3,5},{0,1,2,3,5},{6},{0,6},{1,6},{0,1,6},{2,6},{0,2,6},{1,2,6},{0,1,2,6},{3,6},{0,3,6},{1,3,6},{0,1,3,6},{2,3,6},{0,2,3,6},{1,2,3,6},{0,1,2,3,6},{4,6},{0,4,6},{5,6},{0,5,6},{1,5,6},{0,1,5,6},{2,5,6},{0,2,5,6},{1,2,5,6},{0,1,2,5,6},{3,5,6},{0,3,5,6},{1,3,5,6},{0,1,3,5,6},{2,3,5,6},{0,2,3,5,6},{1,2,3,5,6},{0,1,2,3,5,6},{7},{5,7},{8},{0,8},{2,8},{4,8},{0,4,8},{6,8},{0,6,8},{2,6,8},{4,6,8},{0,4,6,8},{9},{5,9},{7,9},{5,7,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,6),(1,2),(2,6),(3,5),(4,6),(7,5),(8,6),(6,5),(5,9)]
               checked := by decide +kernel}

end RauzyN4.Coloured.Common.Cofaces.Nerves.Table

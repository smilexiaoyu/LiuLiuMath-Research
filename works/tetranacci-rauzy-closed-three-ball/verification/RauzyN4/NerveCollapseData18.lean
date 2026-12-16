import RauzyN4.OriginalNerveCertificates
import RauzyN4.CofaceChildFaces18

noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.Nerves.Table
open Faces
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def nerve_1098 : Data Cofaces.Table.row_1098.expanded where
  classifier := Faces.Finite.childFaces_1098
  masks := [1,2,4,5,8,9,12,13,16,32,34,36,40,44,64,66,68,72,76,96,98,100,104,108,128,130,144,160,162,192,194,224,226,256,264,320,328]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{2,3},{0,2,3},{4},{5},{1,5},{2,5},{3,5},{2,3,5},{6},{1,6},{2,6},{3,6},{2,3,6},{5,6},{1,5,6},{2,5,6},{3,5,6},{2,3,5,6},{7},{1,7},{4,7},{5,7},{1,5,7},{6,7},{1,6,7},{5,6,7},{1,5,6,7},{8},{3,8},{6,8},{3,6,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,2),(1,5),(2,3),(3,6),(4,7),(5,6),(7,6),(6,8)]
               checked := by decide +kernel}

def nerve_1099 : Data Cofaces.Table.row_1099.expanded where
  classifier := Faces.Finite.childFaces_1099
  masks := [1,2,4,5,8,10,16,18,24,26,32,33,64,65,68,69,72,80,88,128,129,132,133,136,144,152,192,193,196,197,200,208,216,256,257,260,261,288,289,320,321,324,325,384,385,388,389,448,449,452,453,512,528,640,656]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{1,4},{3,4},{1,3,4},{5},{0,5},{6},{0,6},{2,6},{0,2,6},{3,6},{4,6},{3,4,6},{7},{0,7},{2,7},{0,2,7},{3,7},{4,7},{3,4,7},{6,7},{0,6,7},{2,6,7},{0,2,6,7},{3,6,7},{4,6,7},{3,4,6,7},{8},{0,8},{2,8},{0,2,8},{5,8},{0,5,8},{6,8},{0,6,8},{2,6,8},{0,2,6,8},{7,8},{0,7,8},{2,7,8},{0,2,7,8},{6,7,8},{0,6,7,8},{2,6,7,8},{0,2,6,7,8},{9},{4,9},{7,9},{4,7,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,8),(1,3),(2,6),(3,4),(4,7),(5,8),(6,7),(8,7),(7,9)]
               checked := by decide +kernel}

def nerve_1100 : Data Cofaces.Table.row_1100.expanded where
  classifier := Faces.Finite.childFaces_1100
  masks := [1,2,4,5,8,9,12,13,16,18,32,64,66,68,72,76,80,82,128,130,132,136,140,144,146,192,194,196,200,204,208,210,256,258,272,274,288,320,322,336,338,384,386,400,402,448,450,464,466,512,520,528,640,648,656]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{2,3},{0,2,3},{4},{1,4},{5},{6},{1,6},{2,6},{3,6},{2,3,6},{4,6},{1,4,6},{7},{1,7},{2,7},{3,7},{2,3,7},{4,7},{1,4,7},{6,7},{1,6,7},{2,6,7},{3,6,7},{2,3,6,7},{4,6,7},{1,4,6,7},{8},{1,8},{4,8},{1,4,8},{5,8},{6,8},{1,6,8},{4,6,8},{1,4,6,8},{7,8},{1,7,8},{4,7,8},{1,4,7,8},{6,7,8},{1,6,7,8},{4,6,7,8},{1,4,6,7,8},{9},{3,9},{4,9},{7,9},{3,7,9},{4,7,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,2),(1,4),(2,3),(3,7),(4,7),(5,8),(6,7),(8,7),(7,9)]
               checked := by decide +kernel}

def nerve_1101 : Data Cofaces.Table.row_1101.expanded where
  classifier := Faces.Finite.childFaces_1101
  masks := [1,2,4,5,8,10,16,18,24,26,32,33,36,37,64,65,128,129,132,133,136,144,152,160,161,164,165,256,257,260,261,264,272,280,288,289,292,293,384,385,388,389,392,400,408,416,417,420,421,512,513,516,517,544,545,548,549,576,577,640,641,644,645,672,673,676,677,768,769,772,773,800,801,804,805,896,897,900,901,928,929,932,933,1024,1040,1056,1280,1296,1312]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{1,4},{3,4},{1,3,4},{5},{0,5},{2,5},{0,2,5},{6},{0,6},{7},{0,7},{2,7},{0,2,7},{3,7},{4,7},{3,4,7},{5,7},{0,5,7},{2,5,7},{0,2,5,7},{8},{0,8},{2,8},{0,2,8},{3,8},{4,8},{3,4,8},{5,8},{0,5,8},{2,5,8},{0,2,5,8},{7,8},{0,7,8},{2,7,8},{0,2,7,8},{3,7,8},{4,7,8},{3,4,7,8},{5,7,8},{0,5,7,8},{2,5,7,8},{0,2,5,7,8},{9},{0,9},{2,9},{0,2,9},{5,9},{0,5,9},{2,5,9},{0,2,5,9},{6,9},{0,6,9},{7,9},{0,7,9},{2,7,9},{0,2,7,9},{5,7,9},{0,5,7,9},{2,5,7,9},{0,2,5,7,9},{8,9},{0,8,9},{2,8,9},{0,2,8,9},{5,8,9},{0,5,8,9},{2,5,8,9},{0,2,5,8,9},{7,8,9},{0,7,8,9},{2,7,8,9},{0,2,7,8,9},{5,7,8,9},{0,5,7,8,9},{2,5,7,8,9},{0,2,5,7,8,9},{10},{4,10},{5,10},{8,10},{4,8,10},{5,8,10}}
  complex_binding := by decide +kernel
  collapse := {point := 10
               steps := [(0,9),(1,3),(2,5),(3,4),(4,8),(5,8),(6,9),(7,8),(9,8),(8,10)]
               checked := by decide +kernel}

def nerve_1102 : Data Cofaces.Table.row_1102.expanded where
  classifier := Faces.Finite.childFaces_1102
  masks := [1,2,3,4,8,9,10,11,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_1103 : Data Cofaces.Table.row_1103.expanded where
  classifier := Faces.Finite.childFaces_1103
  masks := [1,2,4,6,8,9,10,12,14,16,17,18,20,22,24,25,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{0,4},{1,4},{2,4},{1,2,4},{3,4},{0,3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{1,3,5},{2,3,5},{1,2,3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{1,3,4,5},{2,3,4,5},{1,2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,3),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_1104 : Data Cofaces.Table.row_1104.expanded where
  classifier := Faces.Finite.childFaces_1104
  masks := [1,2,3,4,8,12,16,17,18,19,20,24,28,32,33,34,35,36,40,44,48,49,50,51,52,56,60,64,68,72,76,80,84,88,92,96,100,104,108,112,116,120,124]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{2,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{2,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{2,6},{3,6},{2,3,6},{4,6},{2,4,6},{3,4,6},{2,3,4,6},{5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{2,4,5,6},{3,4,5,6},{2,3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,4),(2,3),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_1105 : Data Cofaces.Table.row_1105.expanded where
  classifier := Faces.Finite.childFaces_1105
  masks := [1,2,3,4,8,9,10,11,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_1106 : Data Cofaces.Table.row_1106.expanded where
  classifier := Faces.Finite.childFaces_1106
  masks := [1,2,3,4,8,9,10,11,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_1107 : Data Cofaces.Table.row_1107.expanded where
  classifier := Faces.Finite.childFaces_1107
  masks := [1,2,3,4,5,6,7,8,16,17,18,19,20,21,22,23,24]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_1108 : Data Cofaces.Table.row_1108.expanded where
  classifier := Faces.Finite.childFaces_1108
  masks := [1,2,3,4,8,9,10,11,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_1109 : Data Cofaces.Table.row_1109.expanded where
  classifier := Faces.Finite.childFaces_1109
  masks := [1,2,3,4,5,6,7,8,16,17,18,19,20,21,22,23,24]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_1110 : Data Cofaces.Table.row_1110.expanded where
  classifier := Faces.Finite.childFaces_1110
  masks := [1,2,3,4,5,6,7,8,16,17,18,19,20,21,22,23,24]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_1111 : Data Cofaces.Table.row_1111.expanded where
  classifier := Faces.Finite.childFaces_1111
  masks := [1,2,3,4,5,6,7,8,16,17,18,19,20,21,22,23,24]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_1112 : Data Cofaces.Table.row_1112.expanded where
  classifier := Faces.Finite.childFaces_1112
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{2,3,5},{0,2,3,5},{1,2,3,5},{0,1,2,3,5},{4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,3),(3,5),(4,5)]
               checked := by decide +kernel}

def nerve_1113 : Data Cofaces.Table.row_1113.expanded where
  classifier := Faces.Finite.childFaces_1113
  masks := [1,2,3,4,8,9,10,11,12,16,18,20,24,26,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{1,4},{2,4},{3,4},{1,3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_1114 : Data Cofaces.Table.row_1114.expanded where
  classifier := Faces.Finite.childFaces_1114
  masks := [1,2,4,6,8,9,10,12,14,16,17,18,20,22,24,25,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{0,4},{1,4},{2,4},{1,2,4},{3,4},{0,3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{1,3,5},{2,3,5},{1,2,3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{1,3,4,5},{2,3,4,5},{1,2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,3),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_1115 : Data Cofaces.Table.row_1115.expanded where
  classifier := Faces.Finite.childFaces_1115
  masks := [1,2,3,4,8,12,16,17,18,19,20,24,28,32,33,34,35,36,40,44,48,49,50,51,52,56,60,64,66,68,72,76,80,84,88,92,96,98,100,104,108,112,116,120,124]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{2,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{2,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{1,6},{2,6},{3,6},{2,3,6},{4,6},{2,4,6},{3,4,6},{2,3,4,6},{5,6},{1,5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{2,4,5,6},{3,4,5,6},{2,3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,5),(2,3),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_1116 : Data Cofaces.Table.row_1116.expanded where
  classifier := Faces.Finite.childFaces_1116
  masks := [1,2,3,4,8,9,10,11,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_1117 : Data Cofaces.Table.row_1117.expanded where
  classifier := Faces.Finite.childFaces_1117
  masks := [1,2,3,4,8,9,10,11,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_1118 : Data Cofaces.Table.row_1118.expanded where
  classifier := Faces.Finite.childFaces_1118
  masks := [1,2,3,4,5,6,7,8,16,17,18,19,20,21,22,23,24,32,40,48,56]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{5},{3,5},{4,5},{3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_1119 : Data Cofaces.Table.row_1119.expanded where
  classifier := Faces.Finite.childFaces_1119
  masks := [1,2,3,4,8,9,10,11,12,16,18,20,24,26,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{1,4},{2,4},{3,4},{1,3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_1120 : Data Cofaces.Table.row_1120.expanded where
  classifier := Faces.Finite.childFaces_1120
  masks := [1,2,3,4,5,6,7,8,16,17,18,19,20,21,22,23,24,32,36,40,48,52,56]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{5},{2,5},{3,5},{4,5},{2,4,5},{3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_1121 : Data Cofaces.Table.row_1121.expanded where
  classifier := Faces.Finite.childFaces_1121
  masks := [1,2,3,4,5,6,7,8,16,17,18,19,20,21,22,23,24,32,36,40,48,52,56]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{5},{2,5},{3,5},{4,5},{2,4,5},{3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_1122 : Data Cofaces.Table.row_1122.expanded where
  classifier := Faces.Finite.childFaces_1122
  masks := [1,2,3,4,5,6,7,8,16,17,18,19,20,21,22,23,24,32,36,40,48,52,56]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{5},{2,5},{3,5},{4,5},{2,4,5},{3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_1123 : Data Cofaces.Table.row_1123.expanded where
  classifier := Faces.Finite.childFaces_1123
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,64,72,80,96,104,112]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{2,3,5},{0,2,3,5},{1,2,3,5},{0,1,2,3,5},{4,5},{6},{3,6},{4,6},{5,6},{3,5,6},{4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,2),(2,3),(3,5),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_1124 : Data Cofaces.Table.row_1124.expanded where
  classifier := Faces.Finite.childFaces_1124
  masks := [1,2,3,4,8,12,16,17,18,19,20,24,28,32,33,34,35,36,40,44,48,49,50,51,52,56,60,64,68,72,76,80,84,88,92,96,100,104,108,112,116,120,124]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{2,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{2,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{2,6},{3,6},{2,3,6},{4,6},{2,4,6},{3,4,6},{2,3,4,6},{5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{2,4,5,6},{3,4,5,6},{2,3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,4),(2,3),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_1125 : Data Cofaces.Table.row_1125.expanded where
  classifier := Faces.Finite.childFaces_1125
  masks := [1,2,3,4,8,12,16,17,18,19,20,24,28,32,33,34,35,36,40,44,48,49,50,51,52,56,60,64,68,72,76,80,84,88,92,96,100,104,108,112,116,120,124]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{2,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{2,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{2,6},{3,6},{2,3,6},{4,6},{2,4,6},{3,4,6},{2,3,4,6},{5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{2,4,5,6},{3,4,5,6},{2,3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,4),(2,3),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_1126 : Data Cofaces.Table.row_1126.expanded where
  classifier := Faces.Finite.childFaces_1126
  masks := [1,2,3,4,5,6,7,8,16,24,32,33,34,35,36,37,38,39,40,48,56,64,65,66,67,68,69,70,71,72,80,88,96,97,98,99,100,101,102,103,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{4,5},{3,4,5},{6},{0,6},{1,6},{0,1,6},{2,6},{0,2,6},{1,2,6},{0,1,2,6},{3,6},{4,6},{3,4,6},{5,6},{0,5,6},{1,5,6},{0,1,5,6},{2,5,6},{0,2,5,6},{1,2,5,6},{0,1,2,5,6},{3,5,6},{4,5,6},{3,4,5,6},{7},{3,7},{4,7},{3,4,7},{5,7},{3,5,7},{4,5,7},{3,4,5,7},{6,7},{3,6,7},{4,6,7},{3,4,6,7},{5,6,7},{3,5,6,7},{4,5,6,7},{3,4,5,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,2),(2,5),(3,4),(4,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_1127 : Data Cofaces.Table.row_1127.expanded where
  classifier := Faces.Finite.childFaces_1127
  masks := [1,2,3,4,8,12,16,17,18,19,20,24,28,32,33,34,35,36,40,44,48,49,50,51,52,56,60,64,66,68,72,76,80,84,88,92,96,98,100,104,108,112,116,120,124]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{2,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{2,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{1,6},{2,6},{3,6},{2,3,6},{4,6},{2,4,6},{3,4,6},{2,3,4,6},{5,6},{1,5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{2,4,5,6},{3,4,5,6},{2,3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,5),(2,3),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_1128 : Data Cofaces.Table.row_1128.expanded where
  classifier := Faces.Finite.childFaces_1128
  masks := [1,2,3,4,5,6,7,8,16,24,32,33,34,35,36,37,38,39,40,48,56,64,65,66,67,68,69,70,71,72,80,88,96,97,98,99,100,101,102,103,104,112,120,128,132,136,144,152,160,168,176,184,192,196,200,208,216,224,232,240,248]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{4,5},{3,4,5},{6},{0,6},{1,6},{0,1,6},{2,6},{0,2,6},{1,2,6},{0,1,2,6},{3,6},{4,6},{3,4,6},{5,6},{0,5,6},{1,5,6},{0,1,5,6},{2,5,6},{0,2,5,6},{1,2,5,6},{0,1,2,5,6},{3,5,6},{4,5,6},{3,4,5,6},{7},{2,7},{3,7},{4,7},{3,4,7},{5,7},{3,5,7},{4,5,7},{3,4,5,7},{6,7},{2,6,7},{3,6,7},{4,6,7},{3,4,6,7},{5,6,7},{3,5,6,7},{4,5,6,7},{3,4,5,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,2),(2,6),(3,4),(4,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_1129 : Data Cofaces.Table.row_1129.expanded where
  classifier := Faces.Finite.childFaces_1129
  masks := [1,2,3,4,5,6,7,8,16,24,32,33,34,35,36,37,38,39,40,48,56,64,65,66,67,68,69,70,71,72,80,88,96,97,98,99,100,101,102,103,104,112,120,128,132,136,144,152,160,168,176,184,192,196,200,208,216,224,232,240,248]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{4,5},{3,4,5},{6},{0,6},{1,6},{0,1,6},{2,6},{0,2,6},{1,2,6},{0,1,2,6},{3,6},{4,6},{3,4,6},{5,6},{0,5,6},{1,5,6},{0,1,5,6},{2,5,6},{0,2,5,6},{1,2,5,6},{0,1,2,5,6},{3,5,6},{4,5,6},{3,4,5,6},{7},{2,7},{3,7},{4,7},{3,4,7},{5,7},{3,5,7},{4,5,7},{3,4,5,7},{6,7},{2,6,7},{3,6,7},{4,6,7},{3,4,6,7},{5,6,7},{3,5,6,7},{4,5,6,7},{3,4,5,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,2),(2,6),(3,4),(4,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_1130 : Data Cofaces.Table.row_1130.expanded where
  classifier := Faces.Finite.childFaces_1130
  masks := [1,2,3,4,5,6,7,8,16,24,32,33,34,35,36,37,38,39,40,48,56,64,65,66,67,68,69,70,71,72,80,88,96,97,98,99,100,101,102,103,104,112,120,128,132,136,144,152,160,168,176,184,192,196,200,208,216,224,232,240,248]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{4,5},{3,4,5},{6},{0,6},{1,6},{0,1,6},{2,6},{0,2,6},{1,2,6},{0,1,2,6},{3,6},{4,6},{3,4,6},{5,6},{0,5,6},{1,5,6},{0,1,5,6},{2,5,6},{0,2,5,6},{1,2,5,6},{0,1,2,5,6},{3,5,6},{4,5,6},{3,4,5,6},{7},{2,7},{3,7},{4,7},{3,4,7},{5,7},{3,5,7},{4,5,7},{3,4,5,7},{6,7},{2,6,7},{3,6,7},{4,6,7},{3,4,6,7},{5,6,7},{3,5,6,7},{4,5,6,7},{3,4,5,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,2),(2,6),(3,4),(4,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_1131 : Data Cofaces.Table.row_1131.expanded where
  classifier := Faces.Finite.childFaces_1131
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,32,48,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,96,112,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,160,176,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,224,240,256,264,272,288,304,320,336,352,368,384,392,400,416,432,448,464,480,496]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{5},{4,5},{6},{0,6},{1,6},{0,1,6},{2,6},{0,2,6},{1,2,6},{0,1,2,6},{3,6},{0,3,6},{1,3,6},{0,1,3,6},{2,3,6},{0,2,3,6},{1,2,3,6},{0,1,2,3,6},{4,6},{5,6},{4,5,6},{7},{0,7},{1,7},{0,1,7},{2,7},{0,2,7},{1,2,7},{0,1,2,7},{3,7},{0,3,7},{1,3,7},{0,1,3,7},{2,3,7},{0,2,3,7},{1,2,3,7},{0,1,2,3,7},{4,7},{5,7},{4,5,7},{6,7},{0,6,7},{1,6,7},{0,1,6,7},{2,6,7},{0,2,6,7},{1,2,6,7},{0,1,2,6,7},{3,6,7},{0,3,6,7},{1,3,6,7},{0,1,3,6,7},{2,3,6,7},{0,2,3,6,7},{1,2,3,6,7},{0,1,2,3,6,7},{4,6,7},{5,6,7},{4,5,6,7},{8},{3,8},{4,8},{5,8},{4,5,8},{6,8},{4,6,8},{5,6,8},{4,5,6,8},{7,8},{3,7,8},{4,7,8},{5,7,8},{4,5,7,8},{6,7,8},{4,6,7,8},{5,6,7,8},{4,5,6,7,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,1),(1,2),(2,3),(3,7),(4,5),(5,6),(6,7),(7,8)]
               checked := by decide +kernel}

def nerve_1132 : Data Cofaces.Table.row_1132.expanded where
  classifier := Faces.Finite.childFaces_1132
  masks := [1,2,3,4,8,12,16,18,20,24,28,32,40,64,72,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{1,4},{2,4},{3,4},{2,3,4},{5},{3,5},{6},{3,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,4),(2,3),(4,3),(3,5),(5,6)]
               checked := by decide +kernel}

def nerve_1133 : Data Cofaces.Table.row_1133.expanded where
  classifier := Faces.Finite.childFaces_1133
  masks := [1,2,3,4,5,6,7,8,16,18,20,22,24,32,34,36,38,40,48,50,52,54,56,64,72,128,132,160,164,256,264,320,328]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{1,4},{2,4},{1,2,4},{3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{6},{3,6},{7},{2,7},{5,7},{2,5,7},{8},{3,8},{6,8},{3,6,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,1),(1,2),(2,5),(4,3),(6,3),(7,5),(5,3),(3,8)]
               checked := by decide +kernel}

def nerve_1134 : Data Cofaces.Table.row_1134.expanded where
  classifier := Faces.Finite.childFaces_1134
  masks := [1,2,3,4,5,6,7,8,16,18,20,22,24,32,34,36,38,40,48,50,52,54,56,64,68,96,100]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{1,4},{2,4},{1,2,4},{3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{6},{2,6},{5,6},{2,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,2),(2,5),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_1135 : Data Cofaces.Table.row_1135.expanded where
  classifier := Faces.Finite.childFaces_1135
  masks := [1,2,4,6,8,9,10,12,14,16,20,32,33,40,41,64,68,80,84]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{2,4},{5},{0,5},{3,5},{0,3,5},{6},{2,6},{4,6},{2,4,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,3),(1,2),(4,2),(5,3),(3,2),(2,6)]
               checked := by decide +kernel}

def nerve_1136 : Data Cofaces.Table.row_1136.expanded where
  classifier := Faces.Finite.childFaces_1136
  masks := [1,2,3,4,5,6,7,8,16,24,32,34,36,38,40,48,56,64,66,68,70,72,80,88,96,98,100,102,104,112,120,128,144,256,260,320,324,512,528,640,656]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{4,5},{3,4,5},{6},{1,6},{2,6},{1,2,6},{3,6},{4,6},{3,4,6},{5,6},{1,5,6},{2,5,6},{1,2,5,6},{3,5,6},{4,5,6},{3,4,5,6},{7},{4,7},{8},{2,8},{6,8},{2,6,8},{9},{4,9},{7,9},{4,7,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,1),(1,2),(2,6),(3,4),(5,4),(7,4),(8,6),(6,4),(4,9)]
               checked := by decide +kernel}

def nerve_1137 : Data Cofaces.Table.row_1137.expanded where
  classifier := Faces.Finite.childFaces_1137
  masks := [1,2,3,4,8,12,16,18,20,24,28,32,40,64,72,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{1,4},{2,4},{3,4},{2,3,4},{5},{3,5},{6},{3,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,4),(2,3),(4,3),(3,5),(5,6)]
               checked := by decide +kernel}

def nerve_1138 : Data Cofaces.Table.row_1138.expanded where
  classifier := Faces.Finite.childFaces_1138
  masks := [1,2,3,4,8,12,16,20,24,28,32,34,36,40,44,48,52,56,60,64,80,128,144,192,208]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{2,4},{3,4},{2,3,4},{5},{1,5},{2,5},{3,5},{2,3,5},{4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{4,6},{7},{4,7},{6,7},{4,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,5),(2,3),(3,4),(5,4),(4,6),(6,7)]
               checked := by decide +kernel}

def nerve_1139 : Data Cofaces.Table.row_1139.expanded where
  classifier := Faces.Finite.childFaces_1139
  masks := [1,2,4,6,8,9,10,12,14,16,20,32,33,40,41,64,68,80,84]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{2,4},{5},{0,5},{3,5},{0,3,5},{6},{2,6},{4,6},{2,4,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,3),(1,2),(4,2),(5,3),(3,2),(2,6)]
               checked := by decide +kernel}

def nerve_1140 : Data Cofaces.Table.row_1140.expanded where
  classifier := Faces.Finite.childFaces_1140
  masks := [1,2,3,4,5,6,7,8,16,24,32,34,36,38,40,48,56,64,66,68,70,72,80,88,96,98,100,102,104,112,120,128,144,256,260,320,324,512,528,640,656]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{4,5},{3,4,5},{6},{1,6},{2,6},{1,2,6},{3,6},{4,6},{3,4,6},{5,6},{1,5,6},{2,5,6},{1,2,5,6},{3,5,6},{4,5,6},{3,4,5,6},{7},{4,7},{8},{2,8},{6,8},{2,6,8},{9},{4,9},{7,9},{4,7,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,1),(1,2),(2,6),(3,4),(5,4),(7,4),(8,6),(6,4),(4,9)]
               checked := by decide +kernel}

def nerve_1141 : Data Cofaces.Table.row_1141.expanded where
  classifier := Faces.Finite.childFaces_1141
  masks := [1,2,4,6,8,9,10,12,14,16,17,24,25]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{0,4},{3,4},{0,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,3),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_1142 : Data Cofaces.Table.row_1142.expanded where
  classifier := Faces.Finite.childFaces_1142
  masks := [1,2,3,4,5,6,7,8,16,24,32,34,36,38,40,48,56,64,66,68,70,72,80,88,96,98,100,102,104,112,120,128,132,192,196]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{4,5},{3,4,5},{6},{1,6},{2,6},{1,2,6},{3,6},{4,6},{3,4,6},{5,6},{1,5,6},{2,5,6},{1,2,5,6},{3,5,6},{4,5,6},{3,4,5,6},{7},{2,7},{6,7},{2,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,2),(2,6),(3,4),(4,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_1143 : Data Cofaces.Table.row_1143.expanded where
  classifier := Faces.Finite.childFaces_1143
  masks := [1,2,4,6,8,10,12,14,16,17,18,20,22,24,26,28,30,32,40,64,65,80,81,128,136,160,168]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{1,3},{2,3},{1,2,3},{4},{0,4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{3,5},{6},{0,6},{4,6},{0,4,6},{7},{3,7},{5,7},{3,5,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,4),(1,2),(2,3),(5,3),(6,4),(4,3),(3,7)]
               checked := by decide +kernel}

def nerve_1144 : Data Cofaces.Table.row_1144.expanded where
  classifier := Faces.Finite.childFaces_1144
  masks := [1,2,3,4,5,6,7,8,16,24,32,40,48,56,64,66,68,70,72,80,88,96,104,112,120,128,130,132,134,136,144,152,160,168,176,184,192,194,196,198,200,208,216,224,232,240,248,256,288,512,516,640,644,1024,1056,1280,1312]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{3,4},{5},{3,5},{4,5},{3,4,5},{6},{1,6},{2,6},{1,2,6},{3,6},{4,6},{3,4,6},{5,6},{3,5,6},{4,5,6},{3,4,5,6},{7},{1,7},{2,7},{1,2,7},{3,7},{4,7},{3,4,7},{5,7},{3,5,7},{4,5,7},{3,4,5,7},{6,7},{1,6,7},{2,6,7},{1,2,6,7},{3,6,7},{4,6,7},{3,4,6,7},{5,6,7},{3,5,6,7},{4,5,6,7},{3,4,5,6,7},{8},{5,8},{9},{2,9},{7,9},{2,7,9},{10},{5,10},{8,10},{5,8,10}}
  complex_binding := by decide +kernel
  collapse := {point := 10
               steps := [(0,1),(1,2),(2,7),(3,4),(4,5),(6,5),(8,5),(9,7),(7,5),(5,10)]
               checked := by decide +kernel}

def nerve_1145 : Data Cofaces.Table.row_1145.expanded where
  classifier := Faces.Finite.childFaces_1145
  masks := [1,2,3,4,8,12,16,18,20,24,28,32,40,64,72,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{1,4},{2,4},{3,4},{2,3,4},{5},{3,5},{6},{3,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,4),(2,3),(4,3),(3,5),(5,6)]
               checked := by decide +kernel}

def nerve_1146 : Data Cofaces.Table.row_1146.expanded where
  classifier := Faces.Finite.childFaces_1146
  masks := [1,2,3,4,8,12,16,18,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{1,4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,4),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_1147 : Data Cofaces.Table.row_1147.expanded where
  classifier := Faces.Finite.childFaces_1147
  masks := [1,2,3,4,8,12,16,20,24,28,32,34,36,40,44,48,52,56,60,64,80,128,144,192,208]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{2,4},{3,4},{2,3,4},{5},{1,5},{2,5},{3,5},{2,3,5},{4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{4,6},{7},{4,7},{6,7},{4,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,5),(2,3),(3,4),(5,4),(4,6),(6,7)]
               checked := by decide +kernel}

def nerve_1148 : Data Cofaces.Table.row_1148.expanded where
  classifier := Faces.Finite.childFaces_1148
  masks := [1,2,4,6,8,9,10,12,14,16,20,32,33,34,40,41,42,64,68,80,84]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{2,4},{5},{0,5},{1,5},{3,5},{0,3,5},{1,3,5},{6},{2,6},{4,6},{2,4,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,3),(1,3),(4,2),(5,3),(3,2),(2,6)]
               checked := by decide +kernel}

def nerve_1149 : Data Cofaces.Table.row_1149.expanded where
  classifier := Faces.Finite.childFaces_1149
  masks := [1,2,3,4,5,6,7,8,16,24,32,34,36,38,40,48,56,64,66,68,70,72,80,88,96,98,100,102,104,112,120,128,144,256,260,264,320,324,328,512,528,640,656]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{4,5},{3,4,5},{6},{1,6},{2,6},{1,2,6},{3,6},{4,6},{3,4,6},{5,6},{1,5,6},{2,5,6},{1,2,5,6},{3,5,6},{4,5,6},{3,4,5,6},{7},{4,7},{8},{2,8},{3,8},{6,8},{2,6,8},{3,6,8},{9},{4,9},{7,9},{4,7,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,1),(1,2),(2,6),(3,6),(5,4),(7,4),(8,6),(6,4),(4,9)]
               checked := by decide +kernel}

def nerve_1150 : Data Cofaces.Table.row_1150.expanded where
  classifier := Faces.Finite.childFaces_1150
  masks := [1,2,3,4,5,6,7,8,16,24,32,34,36,38,40,48,56,64,66,68,70,72,80,88,96,98,100,102,104,112,120,128,132,136,192,196,200]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{4,5},{3,4,5},{6},{1,6},{2,6},{1,2,6},{3,6},{4,6},{3,4,6},{5,6},{1,5,6},{2,5,6},{1,2,5,6},{3,5,6},{4,5,6},{3,4,5,6},{7},{2,7},{3,7},{6,7},{2,6,7},{3,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,2),(2,6),(3,6),(4,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_1151 : Data Cofaces.Table.row_1151.expanded where
  classifier := Faces.Finite.childFaces_1151
  masks := [1,2,4,6,8,10,12,14,16,17,18,20,22,24,26,28,30,32,40,64,65,66,80,81,82,128,136,160,168]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{1,3},{2,3},{1,2,3},{4},{0,4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{3,5},{6},{0,6},{1,6},{4,6},{0,4,6},{1,4,6},{7},{3,7},{5,7},{3,5,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,4),(1,4),(2,3),(5,3),(6,4),(4,3),(3,7)]
               checked := by decide +kernel}

def nerve_1152 : Data Cofaces.Table.row_1152.expanded where
  classifier := Faces.Finite.childFaces_1152
  masks := [1,2,3,4,5,6,7,8,16,24,32,40,48,56,64,66,68,70,72,80,88,96,104,112,120,128,130,132,134,136,144,152,160,168,176,184,192,194,196,198,200,208,216,224,232,240,248,256,288,512,516,520,640,644,648,1024,1056,1280,1312]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{3,4},{5},{3,5},{4,5},{3,4,5},{6},{1,6},{2,6},{1,2,6},{3,6},{4,6},{3,4,6},{5,6},{3,5,6},{4,5,6},{3,4,5,6},{7},{1,7},{2,7},{1,2,7},{3,7},{4,7},{3,4,7},{5,7},{3,5,7},{4,5,7},{3,4,5,7},{6,7},{1,6,7},{2,6,7},{1,2,6,7},{3,6,7},{4,6,7},{3,4,6,7},{5,6,7},{3,5,6,7},{4,5,6,7},{3,4,5,6,7},{8},{5,8},{9},{2,9},{3,9},{7,9},{2,7,9},{3,7,9},{10},{5,10},{8,10},{5,8,10}}
  complex_binding := by decide +kernel
  collapse := {point := 10
               steps := [(0,1),(1,2),(2,7),(3,7),(4,5),(6,5),(8,5),(9,7),(7,5),(5,10)]
               checked := by decide +kernel}

def nerve_1153 : Data Cofaces.Table.row_1153.expanded where
  classifier := Faces.Finite.childFaces_1153
  masks := [1,2,3,4,8,12,16,20,24,28,32,34,36,40,44,48,52,56,60,64,80,128,144,192,208]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{2,4},{3,4},{2,3,4},{5},{1,5},{2,5},{3,5},{2,3,5},{4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{4,6},{7},{4,7},{6,7},{4,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,5),(2,3),(3,4),(5,4),(4,6),(6,7)]
               checked := by decide +kernel}

def nerve_1154 : Data Cofaces.Table.row_1154.expanded where
  classifier := Faces.Finite.childFaces_1154
  masks := [1,2,3,4,8,12,16,20,24,28,32,34,36,40,44,48,52,56,60]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{2,4},{3,4},{2,3,4},{5},{1,5},{2,5},{3,5},{2,3,5},{4,5},{2,4,5},{3,4,5},{2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,5),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_1155 : Data Cofaces.Table.row_1155.expanded where
  classifier := Faces.Finite.childFaces_1155
  masks := [1,2,3,4,8,12,16,20,24,28,32,36,40,44,48,52,56,60,64,66,68,72,76,80,84,88,92,96,100,104,108,112,116,120,124,128,160,256,288,384,416]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{2,4},{3,4},{2,3,4},{5},{2,5},{3,5},{2,3,5},{4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{1,6},{2,6},{3,6},{2,3,6},{4,6},{2,4,6},{3,4,6},{2,3,4,6},{5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{2,4,5,6},{3,4,5,6},{2,3,4,5,6},{7},{5,7},{8},{5,8},{7,8},{5,7,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,1),(1,6),(2,3),(3,4),(4,5),(6,5),(5,7),(7,8)]
               checked := by decide +kernel}

def nerve_1156 : Data Cofaces.Table.row_1156.expanded where
  classifier := Faces.Finite.childFaces_1156
  masks := [1,2,4,6,8,10,12,14,16,17,18,20,22,24,26,28,30,32,40,64,65,68,80,81,84,128,136,160,168]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{1,3},{2,3},{1,2,3},{4},{0,4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{3,5},{6},{0,6},{2,6},{4,6},{0,4,6},{2,4,6},{7},{3,7},{5,7},{3,5,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,4),(1,2),(2,4),(5,3),(6,4),(4,3),(3,7)]
               checked := by decide +kernel}

def nerve_1157 : Data Cofaces.Table.row_1157.expanded where
  classifier := Faces.Finite.childFaces_1157
  masks := [1,2,3,4,5,6,7,8,16,24,32,40,48,56,64,66,68,70,72,80,88,96,104,112,120,128,130,132,134,136,144,152,160,168,176,184,192,194,196,198,200,208,216,224,232,240,248,256,288,512,516,528,640,644,656,1024,1056,1280,1312]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{3,4},{5},{3,5},{4,5},{3,4,5},{6},{1,6},{2,6},{1,2,6},{3,6},{4,6},{3,4,6},{5,6},{3,5,6},{4,5,6},{3,4,5,6},{7},{1,7},{2,7},{1,2,7},{3,7},{4,7},{3,4,7},{5,7},{3,5,7},{4,5,7},{3,4,5,7},{6,7},{1,6,7},{2,6,7},{1,2,6,7},{3,6,7},{4,6,7},{3,4,6,7},{5,6,7},{3,5,6,7},{4,5,6,7},{3,4,5,6,7},{8},{5,8},{9},{2,9},{4,9},{7,9},{2,7,9},{4,7,9},{10},{5,10},{8,10},{5,8,10}}
  complex_binding := by decide +kernel
  collapse := {point := 10
               steps := [(0,1),(1,2),(2,7),(3,4),(4,7),(6,5),(8,5),(9,7),(7,5),(5,10)]
               checked := by decide +kernel}

def nerve_1158 : Data Cofaces.Table.row_1158.expanded where
  classifier := Faces.Finite.childFaces_1158
  masks := [1,2,4,6,8,10,12,14,16,17,18,20,22,24,26,28,30,32,33,36,48,49,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{1,3},{2,3},{1,2,3},{4},{0,4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{0,5},{2,5},{4,5},{0,4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,4),(1,2),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

end RauzyN4.Coloured.Common.Cofaces.Nerves.Table

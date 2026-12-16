import RauzyN4.OriginalNerveCertificates
import RauzyN4.CofaceChildFaces02

noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.Nerves.Table
open Faces
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def nerve_0122 : Data Cofaces.Table.row_0122.expanded where
  classifier := Faces.Finite.childFaces_0122
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0123 : Data Cofaces.Table.row_0123.expanded where
  classifier := Faces.Finite.childFaces_0123
  masks := [1,2,3,4,5,6,7,8,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0124 : Data Cofaces.Table.row_0124.expanded where
  classifier := Faces.Finite.childFaces_0124
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,18,20,22,24,26,28,30]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0125 : Data Cofaces.Table.row_0125.expanded where
  classifier := Faces.Finite.childFaces_0125
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,18,20,22,24,26,28,30]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0126 : Data Cofaces.Table.row_0126.expanded where
  classifier := Faces.Finite.childFaces_0126
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,36,40,44,48,52,56,60]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{2,4},{3,4},{2,3,4},{5},{2,5},{3,5},{2,3,5},{4,5},{2,4,5},{3,4,5},{2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0127 : Data Cofaces.Table.row_0127.expanded where
  classifier := Faces.Finite.childFaces_0127
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0128 : Data Cofaces.Table.row_0128.expanded where
  classifier := Faces.Finite.childFaces_0128
  masks := [1,2,3,4,6,8,9,10,11,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0129 : Data Cofaces.Table.row_0129.expanded where
  classifier := Faces.Finite.childFaces_0129
  masks := [1,2,3,4,5,6,7,8,12,16,17,20,21,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{0,4},{2,4},{0,2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,2),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0130 : Data Cofaces.Table.row_0130.expanded where
  classifier := Faces.Finite.childFaces_0130
  masks := [1,2,3,4,5,8,10,16,17,18,19,20,21,32,33,34,35,40,42,48,49,50,51]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{5},{0,5},{1,5},{0,1,5},{3,5},{1,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,4),(1,5),(2,4),(3,5),(4,5)]
               checked := by decide +kernel}

def nerve_0131 : Data Cofaces.Table.row_0131.expanded where
  classifier := Faces.Finite.childFaces_0131
  masks := [1,2,3,4,5,6,7,8,9,10,11,16,20,32,33,34,35,36,37,38,39,40,42,64,65,66,67,68,69,70,71,80,84,96,97,98,99,100,101,102,103]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{4},{2,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{1,3,5},{6},{0,6},{1,6},{0,1,6},{2,6},{0,2,6},{1,2,6},{0,1,2,6},{4,6},{2,4,6},{5,6},{0,5,6},{1,5,6},{0,1,5,6},{2,5,6},{0,2,5,6},{1,2,5,6},{0,1,2,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,5),(2,6),(3,5),(4,6),(5,6)]
               checked := by decide +kernel}

def nerve_0132 : Data Cofaces.Table.row_0132.expanded where
  classifier := Faces.Finite.childFaces_0132
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0133 : Data Cofaces.Table.row_0133.expanded where
  classifier := Faces.Finite.childFaces_0133
  masks := [1,2,3,4,6,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0134 : Data Cofaces.Table.row_0134.expanded where
  classifier := Faces.Finite.childFaces_0134
  masks := [1,2,3,4,5,6,7,8,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0135 : Data Cofaces.Table.row_0135.expanded where
  classifier := Faces.Finite.childFaces_0135
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0136 : Data Cofaces.Table.row_0136.expanded where
  classifier := Faces.Finite.childFaces_0136
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0137 : Data Cofaces.Table.row_0137.expanded where
  classifier := Faces.Finite.childFaces_0137
  masks := [1,2,3,4,5,6,7,8,9,12,13]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{2,3},{0,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0138 : Data Cofaces.Table.row_0138.expanded where
  classifier := Faces.Finite.childFaces_0138
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,18,24,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{1,4},{3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0139 : Data Cofaces.Table.row_0139.expanded where
  classifier := Faces.Finite.childFaces_0139
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,18,24,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{1,4},{3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0140 : Data Cofaces.Table.row_0140.expanded where
  classifier := Faces.Finite.childFaces_0140
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,36,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{2,4},{3,4},{2,3,4},{5},{2,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0141 : Data Cofaces.Table.row_0141.expanded where
  classifier := Faces.Finite.childFaces_0141
  masks := [1,2,3,4,5,6,7,8,9,12,13]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{2,3},{0,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0142 : Data Cofaces.Table.row_0142.expanded where
  classifier := Faces.Finite.childFaces_0142
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,24,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{1,4},{0,1,4},{3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0143 : Data Cofaces.Table.row_0143.expanded where
  classifier := Faces.Finite.childFaces_0143
  masks := [1,2,3,4,5,6,7,8,10,16,17,20,21,32,34,40,42]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{4},{0,4},{2,4},{0,2,4},{5},{1,5},{3,5},{1,3,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(3,1),(4,2),(2,1),(1,5)]
               checked := by decide +kernel}

def nerve_0144 : Data Cofaces.Table.row_0144.expanded where
  classifier := Faces.Finite.childFaces_0144
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,32,33,40,41,64,68,80,84]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{2,4},{5},{0,5},{3,5},{0,3,5},{6},{2,6},{4,6},{2,4,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,3),(1,2),(4,2),(5,3),(3,2),(2,6)]
               checked := by decide +kernel}

def nerve_0145 : Data Cofaces.Table.row_0145.expanded where
  classifier := Faces.Finite.childFaces_0145
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,32,33,34,35,40,42,64,68,80,84]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{2,4},{5},{0,5},{1,5},{0,1,5},{3,5},{1,3,5},{6},{2,6},{4,6},{2,4,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,3),(4,2),(5,3),(3,2),(2,6)]
               checked := by decide +kernel}

def nerve_0146 : Data Cofaces.Table.row_0146.expanded where
  classifier := Faces.Finite.childFaces_0146
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,40,64,65,66,67,80,82,128,136,160,168]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,3,4},{5},{3,5},{6},{0,6},{1,6},{0,1,6},{4,6},{1,4,6},{7},{3,7},{5,7},{3,5,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,4),(2,3),(5,3),(6,4),(4,3),(3,7)]
               checked := by decide +kernel}

def nerve_0147 : Data Cofaces.Table.row_0147.expanded where
  classifier := Faces.Finite.childFaces_0147
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,24,25]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{3,4},{0,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,3),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0148 : Data Cofaces.Table.row_0148.expanded where
  classifier := Faces.Finite.childFaces_0148
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,48,50]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,3,4},{5},{0,5},{1,5},{0,1,5},{4,5},{1,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,4),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0149 : Data Cofaces.Table.row_0149.expanded where
  classifier := Faces.Finite.childFaces_0149
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,20,22,32,33,40,41,64,66,80,82]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{1,4},{2,4},{1,2,4},{5},{0,5},{3,5},{0,3,5},{6},{1,6},{4,6},{1,4,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,3),(2,1),(4,1),(5,3),(3,1),(1,6)]
               checked := by decide +kernel}

def nerve_0150 : Data Cofaces.Table.row_0150.expanded where
  classifier := Faces.Finite.childFaces_0150
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,36,40,44,64,65,80,81,128,132,160,164]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,3,4},{5},{2,5},{3,5},{2,3,5},{6},{0,6},{4,6},{0,4,6},{7},{2,7},{5,7},{2,5,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,4),(1,2),(3,2),(5,2),(6,4),(4,2),(2,7)]
               checked := by decide +kernel}

def nerve_0151 : Data Cofaces.Table.row_0151.expanded where
  classifier := Faces.Finite.childFaces_0151
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,36,40,44,64,65,66,67,80,82,128,132,160,164]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,3,4},{5},{2,5},{3,5},{2,3,5},{6},{0,6},{1,6},{0,1,6},{4,6},{1,4,6},{7},{2,7},{5,7},{2,5,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,4),(3,2),(5,2),(6,4),(4,2),(2,7)]
               checked := by decide +kernel}

def nerve_0152 : Data Cofaces.Table.row_0152.expanded where
  classifier := Faces.Finite.childFaces_0152
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,72,80,88,128,129,130,131,160,162,256,264,320,328]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{2,3,5},{0,2,3,5},{1,2,3,5},{0,1,2,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{0,2,4,5},{1,2,4,5},{0,1,2,4,5},{3,4,5},{0,3,4,5},{1,3,4,5},{0,1,3,4,5},{2,3,4,5},{0,2,3,4,5},{1,2,3,4,5},{0,1,2,3,4,5},{6},{3,6},{4,6},{3,4,6},{7},{0,7},{1,7},{0,1,7},{5,7},{1,5,7},{8},{3,8},{6,8},{3,6,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,1),(1,5),(2,3),(4,3),(6,3),(7,5),(5,3),(3,8)]
               checked := by decide +kernel}

def nerve_0153 : Data Cofaces.Table.row_0153.expanded where
  classifier := Faces.Finite.childFaces_0153
  masks := [1]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0}}
  complex_binding := by decide +kernel
  collapse := {point := 0
               steps := []
               checked := by decide +kernel}

def nerve_0154 : Data Cofaces.Table.row_0154.expanded where
  classifier := Faces.Finite.childFaces_0154
  masks := [1,2,4,5,6,8,9,10,12,13,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{0,3},{1,3},{2,3},{0,2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0155 : Data Cofaces.Table.row_0155.expanded where
  classifier := Faces.Finite.childFaces_0155
  masks := [1,2,4,5,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,2),(1,2)]
               checked := by decide +kernel}

def nerve_0156 : Data Cofaces.Table.row_0156.expanded where
  classifier := Faces.Finite.childFaces_0156
  masks := [1,2,4,6,8,9,10,12,14,16,17,20,32,33,36,40,41,44,48,49,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{0,4},{2,4},{5},{0,5},{2,5},{3,5},{0,3,5},{2,3,5},{4,5},{0,4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,5),(1,2),(2,5),(3,5),(4,5)]
               checked := by decide +kernel}

def nerve_0157 : Data Cofaces.Table.row_0157.expanded where
  classifier := Faces.Finite.childFaces_0157
  masks := [1,2,4,5,6,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0158 : Data Cofaces.Table.row_0158.expanded where
  classifier := Faces.Finite.childFaces_0158
  masks := [1,2,4,6,8,9,10,12,14,16,17,18,20,22,24,25,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{0,4},{1,4},{2,4},{1,2,4},{3,4},{0,3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{1,3,5},{2,3,5},{1,2,3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{1,3,4,5},{2,3,4,5},{1,2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,3),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0159 : Data Cofaces.Table.row_0159.expanded where
  classifier := Faces.Finite.childFaces_0159
  masks := [1,2,4,5,6,8,10,16,17,20,21,32,34,40,42]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{1,3},{4},{0,4},{2,4},{0,2,4},{5},{1,5},{3,5},{1,3,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(3,1),(4,2),(2,1),(1,5)]
               checked := by decide +kernel}

def nerve_0160 : Data Cofaces.Table.row_0160.expanded where
  classifier := Faces.Finite.childFaces_0160
  masks := [1,2,3,4,6,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0161 : Data Cofaces.Table.row_0161.expanded where
  classifier := Faces.Finite.childFaces_0161
  masks := [1,2,4,5,8,9,10,12,13,16,20,32,33,34,40,41,42,64,68,80,84]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3},{4},{2,4},{5},{0,5},{1,5},{3,5},{0,3,5},{1,3,5},{6},{2,6},{4,6},{2,4,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,3),(1,3),(4,2),(5,3),(3,2),(2,6)]
               checked := by decide +kernel}

def nerve_0162 : Data Cofaces.Table.row_0162.expanded where
  classifier := Faces.Finite.childFaces_0162
  masks := [1,2,4,5,8,9,10,16,18,24,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{4},{1,4},{3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(1,3),(2,0),(0,3),(3,4)]
               checked := by decide +kernel}

def nerve_0163 : Data Cofaces.Table.row_0163.expanded where
  classifier := Faces.Finite.childFaces_0163
  masks := [1,2,3,4,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0164 : Data Cofaces.Table.row_0164.expanded where
  classifier := Faces.Finite.childFaces_0164
  masks := [1,2,3,4,8,10,16,17,18,19,20,32,33,36,48,49,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{5},{0,5},{2,5},{4,5},{0,4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,4),(2,4),(3,1),(1,4),(4,5)]
               checked := by decide +kernel}

def nerve_0165 : Data Cofaces.Table.row_0165.expanded where
  classifier := Faces.Finite.childFaces_0165
  masks := [1,2,4,5,8,9,12,13,16,17,18,20,21,32,36,64,66,80,82,128,132,136,140,160,164]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{2,3},{0,2,3},{4},{0,4},{1,4},{2,4},{0,2,4},{5},{2,5},{6},{1,6},{4,6},{1,4,6},{7},{2,7},{3,7},{2,3,7},{5,7},{2,5,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,2),(1,4),(3,2),(5,2),(6,4),(4,2),(2,7)]
               checked := by decide +kernel}

def nerve_0166 : Data Cofaces.Table.row_0166.expanded where
  classifier := Faces.Finite.childFaces_0166
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,20,32,36,40,44,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{2,4},{5},{2,5},{3,5},{2,3,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,5),(3,5),(4,5)]
               checked := by decide +kernel}

def nerve_0167 : Data Cofaces.Table.row_0167.expanded where
  classifier := Faces.Finite.childFaces_0167
  masks := [1,2,3,4,8,9,10,11,16,18,24,26,32,33,34,35,36,40,41,42,43,64,72,128,129,132,160,161,164,256,264,272,280,320,328]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{1,4},{3,4},{1,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{6},{3,6},{7},{0,7},{2,7},{5,7},{0,5,7},{2,5,7},{8},{3,8},{4,8},{3,4,8},{6,8},{3,6,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,5),(1,3),(2,5),(4,3),(6,3),(7,5),(5,3),(3,8)]
               checked := by decide +kernel}

def nerve_0168 : Data Cofaces.Table.row_0168.expanded where
  classifier := Faces.Finite.childFaces_0168
  masks := [1,2,4,5,6,8,10,16,18,24,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{1,3},{4},{1,4},{3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,2),(2,1),(1,3),(3,4)]
               checked := by decide +kernel}

def nerve_0169 : Data Cofaces.Table.row_0169.expanded where
  classifier := Faces.Finite.childFaces_0169
  masks := [1,2,3,4,8,9,10,11,12,16,17,18,19,20,24,25,26,27,28,32,36,64,65,66,67,72,73,74,75,80,81,82,83,88,89,90,91,128,132,160,164]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{5},{2,5},{6},{0,6},{1,6},{0,1,6},{3,6},{0,3,6},{1,3,6},{0,1,3,6},{4,6},{0,4,6},{1,4,6},{0,1,4,6},{3,4,6},{0,3,4,6},{1,3,4,6},{0,1,3,4,6},{7},{2,7},{5,7},{2,5,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,3),(3,4),(5,2),(6,4),(4,2),(2,7)]
               checked := by decide +kernel}

def nerve_0170 : Data Cofaces.Table.row_0170.expanded where
  classifier := Faces.Finite.childFaces_0170
  masks := [1,2,3,4,6,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0171 : Data Cofaces.Table.row_0171.expanded where
  classifier := Faces.Finite.childFaces_0171
  masks := [1,2,4,5,8,9,10,12,13,16,20,32,36,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3},{4},{2,4},{5},{2,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(1,3),(3,2),(2,4),(4,5)]
               checked := by decide +kernel}

def nerve_0172 : Data Cofaces.Table.row_0172.expanded where
  classifier := Faces.Finite.childFaces_0172
  masks := [1,2,4,5,8,9,10,12,13,16,20,32,34,40,42,64,68,80,84]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3},{4},{2,4},{5},{1,5},{3,5},{1,3,5},{6},{2,6},{4,6},{2,4,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,2),(1,3),(4,2),(5,3),(3,2),(2,6)]
               checked := by decide +kernel}

def nerve_0173 : Data Cofaces.Table.row_0173.expanded where
  classifier := Faces.Finite.childFaces_0173
  masks := [1,2,4,6,8,9,16,17,18,20,22,24,25,32,33,34,36,38,40,41,48,49,50,52,54,56,57,64,72,128,130,132,134,144,146,148,150,160,162,164,166,176,178,180,182,256,264,320,328]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{4},{0,4},{1,4},{2,4},{1,2,4},{3,4},{0,3,4},{5},{0,5},{1,5},{2,5},{1,2,5},{3,5},{0,3,5},{4,5},{0,4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{0,3,4,5},{6},{3,6},{7},{1,7},{2,7},{1,2,7},{4,7},{1,4,7},{2,4,7},{1,2,4,7},{5,7},{1,5,7},{2,5,7},{1,2,5,7},{4,5,7},{1,4,5,7},{2,4,5,7},{1,2,4,5,7},{8},{3,8},{6,8},{3,6,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,3),(1,2),(2,4),(4,5),(6,3),(7,5),(5,3),(3,8)]
               checked := by decide +kernel}

def nerve_0174 : Data Cofaces.Table.row_0174.expanded where
  classifier := Faces.Finite.childFaces_0174
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{1,3,5},{2,3,5},{1,2,3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{1,3,4,5},{2,3,4,5},{1,2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0175 : Data Cofaces.Table.row_0175.expanded where
  classifier := Faces.Finite.childFaces_0175
  masks := [1,2,4,5,8,10,12,16,17,20,21,24,28,32,34,36,40,42,44,48,52,56,60]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{2,3},{4},{0,4},{2,4},{0,2,4},{3,4},{2,3,4},{5},{1,5},{2,5},{3,5},{1,3,5},{2,3,5},{4,5},{2,4,5},{3,4,5},{2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(1,3),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0176 : Data Cofaces.Table.row_0176.expanded where
  classifier := Faces.Finite.childFaces_0176
  masks := [1,2,4,5,8,10,16,18,20,24,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{1,4},{2,4},{3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,2),(1,3),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_0177 : Data Cofaces.Table.row_0177.expanded where
  classifier := Faces.Finite.childFaces_0177
  masks := [1,2,3,4,8,9,10,11,16,18,32,36,48,64,65,66,67,72,73,74,75,80,82,96,112,128,132,136,144,160,164,176,192,200,208,224,240]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{1,4},{5},{2,5},{4,5},{6},{0,6},{1,6},{0,1,6},{3,6},{0,3,6},{1,3,6},{0,1,3,6},{4,6},{1,4,6},{5,6},{4,5,6},{7},{2,7},{3,7},{4,7},{5,7},{2,5,7},{4,5,7},{6,7},{3,6,7},{4,6,7},{5,6,7},{4,5,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,6),(2,5),(3,6),(4,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0178 : Data Cofaces.Table.row_0178.expanded where
  classifier := Faces.Finite.childFaces_0178
  masks := [1,2,4,5,8,10,16,17,20,21,24]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{0,4},{2,4},{0,2,4},{3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,2),(1,3),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_0179 : Data Cofaces.Table.row_0179.expanded where
  classifier := Faces.Finite.childFaces_0179
  masks := [1,2,4,6,8,9,16,18,20,22,32,36,40,64,65,72,73,80,96,104,128,132,136,144,148,160,164,168,192,200,208,224,232]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{4},{1,4},{2,4},{1,2,4},{5},{2,5},{3,5},{6},{0,6},{3,6},{0,3,6},{4,6},{5,6},{3,5,6},{7},{2,7},{3,7},{4,7},{2,4,7},{5,7},{2,5,7},{3,5,7},{6,7},{3,6,7},{4,6,7},{5,6,7},{3,5,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,3),(1,2),(2,7),(3,5),(4,6),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0180 : Data Cofaces.Table.row_0180.expanded where
  classifier := Faces.Finite.childFaces_0180
  masks := [1,2,4,5,8,10,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_0181 : Data Cofaces.Table.row_0181.expanded where
  classifier := Faces.Finite.childFaces_0181
  masks := [1,2,4,5,8,10,12,16,18,24,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{2,3},{4},{1,4},{3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,2),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0182 : Data Cofaces.Table.row_0182.expanded where
  classifier := Faces.Finite.childFaces_0182
  masks := [1,2,4,6,8,9,16,18,20,22,24,32,34,36,38,40,48,50,52,54,56,64,66,68,70,80,82,84,86,96,98,100,102,112,114,116,118]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{4},{1,4},{2,4},{1,2,4},{3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{6},{1,6},{2,6},{1,2,6},{4,6},{1,4,6},{2,4,6},{1,2,4,6},{5,6},{1,5,6},{2,5,6},{1,2,5,6},{4,5,6},{1,4,5,6},{2,4,5,6},{1,2,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,3),(1,2),(2,4),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

end RauzyN4.Coloured.Common.Cofaces.Nerves.Table

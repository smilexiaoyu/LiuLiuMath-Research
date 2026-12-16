import RauzyN4.OriginalNerveCertificates
import RauzyN4.CofaceChildFaces17

noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.Nerves.Table
open Faces
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def nerve_1037 : Data Cofaces.Table.row_1037.expanded where
  classifier := Faces.Finite.childFaces_1037
  masks := [1,2,3,4,8,9,10,11,16,17,18,19,24,25,26,27,32,33,34,35,36,40,41,42,43,48,49,50,51,56,57,58,59,64,80,128,144,192,208]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{3,4,5},{0,3,4,5},{1,3,4,5},{0,1,3,4,5},{6},{4,6},{7},{4,7},{6,7},{4,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,3),(2,5),(3,4),(5,4),(4,6),(6,7)]
               checked := by decide +kernel}

def nerve_1038 : Data Cofaces.Table.row_1038.expanded where
  classifier := Faces.Finite.childFaces_1038
  masks := [1,2,3,4,5,6,7,8,16,17,18,19,20,21,22,23,32,33,34,35,36,37,38,39,40,48,49,50,51,52,53,54,55,64,80,128,130,136,160,162,168,256,272,320,336]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{0,2,4,5},{1,2,4,5},{0,1,2,4,5},{6},{4,6},{7},{1,7},{3,7},{5,7},{1,5,7},{3,5,7},{8},{4,8},{6,8},{4,6,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,1),(1,5),(2,4),(3,5),(6,4),(7,5),(5,4),(4,8)]
               checked := by decide +kernel}

def nerve_1039 : Data Cofaces.Table.row_1039.expanded where
  classifier := Faces.Finite.childFaces_1039
  masks := [1,2,3,4,8,9,10,11,16,20,32,33,34,35,40,41,42,43,64,65,66,67,68,72,73,74,75,80,84,96,97,98,99,104,105,106,107,128,129,130,131,132,136,137,138,139,144,148,160,161,162,163,168,169,170,171,192,193,194,195,196,200,201,202,203,208,212,224,225,226,227,232,233,234,235,256,288,512,514,516,528,532,576,580,592,596,640,642,644,656,660,704,708,720,724,1024,1056,1280,1312]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{2,4},{5},{0,5},{1,5},{0,1,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{6},{0,6},{1,6},{0,1,6},{2,6},{3,6},{0,3,6},{1,3,6},{0,1,3,6},{4,6},{2,4,6},{5,6},{0,5,6},{1,5,6},{0,1,5,6},{3,5,6},{0,3,5,6},{1,3,5,6},{0,1,3,5,6},{7},{0,7},{1,7},{0,1,7},{2,7},{3,7},{0,3,7},{1,3,7},{0,1,3,7},{4,7},{2,4,7},{5,7},{0,5,7},{1,5,7},{0,1,5,7},{3,5,7},{0,3,5,7},{1,3,5,7},{0,1,3,5,7},{6,7},{0,6,7},{1,6,7},{0,1,6,7},{2,6,7},{3,6,7},{0,3,6,7},{1,3,6,7},{0,1,3,6,7},{4,6,7},{2,4,6,7},{5,6,7},{0,5,6,7},{1,5,6,7},{0,1,5,6,7},{3,5,6,7},{0,3,5,6,7},{1,3,5,6,7},{0,1,3,5,6,7},{8},{5,8},{9},{1,9},{2,9},{4,9},{2,4,9},{6,9},{2,6,9},{4,6,9},{2,4,6,9},{7,9},{1,7,9},{2,7,9},{4,7,9},{2,4,7,9},{6,7,9},{2,6,7,9},{4,6,7,9},{2,4,6,7,9},{10},{5,10},{8,10},{5,8,10}}
  complex_binding := by decide +kernel
  collapse := {point := 10
               steps := [(0,1),(1,7),(2,4),(3,5),(4,6),(6,7),(8,5),(9,7),(7,5),(5,10)]
               checked := by decide +kernel}

def nerve_1040 : Data Cofaces.Table.row_1040.expanded where
  classifier := Faces.Finite.childFaces_1040
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_1041 : Data Cofaces.Table.row_1041.expanded where
  classifier := Faces.Finite.childFaces_1041
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_1042 : Data Cofaces.Table.row_1042.expanded where
  classifier := Faces.Finite.childFaces_1042
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_1043 : Data Cofaces.Table.row_1043.expanded where
  classifier := Faces.Finite.childFaces_1043
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_1044 : Data Cofaces.Table.row_1044.expanded where
  classifier := Faces.Finite.childFaces_1044
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_1045 : Data Cofaces.Table.row_1045.expanded where
  classifier := Faces.Finite.childFaces_1045
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_1046 : Data Cofaces.Table.row_1046.expanded where
  classifier := Faces.Finite.childFaces_1046
  masks := [1,2,3,4,8,12,16,18,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{1,4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,4),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_1047 : Data Cofaces.Table.row_1047.expanded where
  classifier := Faces.Finite.childFaces_1047
  masks := [1,2,4,5,8,10,16,18,24,26,32,34,36,40,42,48,50,56,58]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{1,4},{3,4},{1,3,4},{5},{1,5},{2,5},{3,5},{1,3,5},{4,5},{1,4,5},{3,4,5},{1,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(1,3),(2,5),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_1048 : Data Cofaces.Table.row_1048.expanded where
  classifier := Faces.Finite.childFaces_1048
  masks := [1,2,3,4,8,9,10,11,12,16,20,24,28,32,34,36,40,42,44,48,52,56,60]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{2,4},{3,4},{2,3,4},{5},{1,5},{2,5},{3,5},{1,3,5},{2,3,5},{4,5},{2,4,5},{3,4,5},{2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,3),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_1049 : Data Cofaces.Table.row_1049.expanded where
  classifier := Faces.Finite.childFaces_1049
  masks := [1,2,4,5,8,10,16,17,18,20,21,24,26,32,34,36,40,42,48,50,52,56,58]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{0,4},{1,4},{2,4},{0,2,4},{3,4},{1,3,4},{5},{1,5},{2,5},{3,5},{1,3,5},{4,5},{1,4,5},{2,4,5},{3,4,5},{1,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(1,3),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_1050 : Data Cofaces.Table.row_1050.expanded where
  classifier := Faces.Finite.childFaces_1050
  masks := [1,2,4,5,8,10,16,17,18,20,21,24,26,32,34,40,42,48,50,56,58,64,66,68,72,74,80,82,84,88,90,96,98,104,106,112,114,120,122]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{0,4},{1,4},{2,4},{0,2,4},{3,4},{1,3,4},{5},{1,5},{3,5},{1,3,5},{4,5},{1,4,5},{3,4,5},{1,3,4,5},{6},{1,6},{2,6},{3,6},{1,3,6},{4,6},{1,4,6},{2,4,6},{3,4,6},{1,3,4,6},{5,6},{1,5,6},{3,5,6},{1,3,5,6},{4,5,6},{1,4,5,6},{3,4,5,6},{1,3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,2),(1,3),(2,4),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_1051 : Data Cofaces.Table.row_1051.expanded where
  classifier := Faces.Finite.childFaces_1051
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_1052 : Data Cofaces.Table.row_1052.expanded where
  classifier := Faces.Finite.childFaces_1052
  masks := [1,2,3,4,5,6,7,8,12,16,18,20,22,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_1053 : Data Cofaces.Table.row_1053.expanded where
  classifier := Faces.Finite.childFaces_1053
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_1054 : Data Cofaces.Table.row_1054.expanded where
  classifier := Faces.Finite.childFaces_1054
  masks := [1,2,3,4,8,9,10,11,12,16,20,24,28,32,34,36,40,42,44,48,52,56,60]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{2,4},{3,4},{2,3,4},{5},{1,5},{2,5},{3,5},{1,3,5},{2,3,5},{4,5},{2,4,5},{3,4,5},{2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,3),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_1055 : Data Cofaces.Table.row_1055.expanded where
  classifier := Faces.Finite.childFaces_1055
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_1056 : Data Cofaces.Table.row_1056.expanded where
  classifier := Faces.Finite.childFaces_1056
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_1057 : Data Cofaces.Table.row_1057.expanded where
  classifier := Faces.Finite.childFaces_1057
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_1058 : Data Cofaces.Table.row_1058.expanded where
  classifier := Faces.Finite.childFaces_1058
  masks := [1,2,3,4,8,12,16,18,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{1,4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,4),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_1059 : Data Cofaces.Table.row_1059.expanded where
  classifier := Faces.Finite.childFaces_1059
  masks := [1,2,4,5,8,10,16,18,24,26,32,34,36,40,42,48,50,56,58]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{1,4},{3,4},{1,3,4},{5},{1,5},{2,5},{3,5},{1,3,5},{4,5},{1,4,5},{3,4,5},{1,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(1,3),(2,5),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_1060 : Data Cofaces.Table.row_1060.expanded where
  classifier := Faces.Finite.childFaces_1060
  masks := [1,2,3,4,5,6,7,8,12,16,20,24,28,32,34,36,38,40,44,48,52,56,60]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{2,4},{3,4},{2,3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{2,3,5},{4,5},{2,4,5},{3,4,5},{2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_1061 : Data Cofaces.Table.row_1061.expanded where
  classifier := Faces.Finite.childFaces_1061
  masks := [1,2,4,5,8,9,10,12,13,16,18,24,26,32,34,36,40,42,44,48,50,56,58]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3},{4},{1,4},{3,4},{1,3,4},{5},{1,5},{2,5},{3,5},{1,3,5},{2,3,5},{4,5},{1,4,5},{3,4,5},{1,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(1,3),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_1062 : Data Cofaces.Table.row_1062.expanded where
  classifier := Faces.Finite.childFaces_1062
  masks := [1,2,4,5,8,9,10,12,13,16,18,24,26,32,34,40,42,48,50,56,58,64,66,68,72,74,76,80,82,88,90,96,98,104,106,112,114,120,122]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3},{4},{1,4},{3,4},{1,3,4},{5},{1,5},{3,5},{1,3,5},{4,5},{1,4,5},{3,4,5},{1,3,4,5},{6},{1,6},{2,6},{3,6},{1,3,6},{2,3,6},{4,6},{1,4,6},{3,4,6},{1,3,4,6},{5,6},{1,5,6},{3,5,6},{1,3,5,6},{4,5,6},{1,4,5,6},{3,4,5,6},{1,3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,2),(1,3),(2,3),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_1063 : Data Cofaces.Table.row_1063.expanded where
  classifier := Faces.Finite.childFaces_1063
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_1064 : Data Cofaces.Table.row_1064.expanded where
  classifier := Faces.Finite.childFaces_1064
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_1065 : Data Cofaces.Table.row_1065.expanded where
  classifier := Faces.Finite.childFaces_1065
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_1066 : Data Cofaces.Table.row_1066.expanded where
  classifier := Faces.Finite.childFaces_1066
  masks := [1,2,3,4,8,12,16,20,24,28,32,34,36,40,44,48,52,56,60]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{2,4},{3,4},{2,3,4},{5},{1,5},{2,5},{3,5},{2,3,5},{4,5},{2,4,5},{3,4,5},{2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,5),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_1067 : Data Cofaces.Table.row_1067.expanded where
  classifier := Faces.Finite.childFaces_1067
  masks := [1,2,4,5,8,10,16,18,24,26,32,34,40,42,48,50,56,58,64,66,68,72,74,80,82,88,90,96,98,104,106,112,114,120,122]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{1,4},{3,4},{1,3,4},{5},{1,5},{3,5},{1,3,5},{4,5},{1,4,5},{3,4,5},{1,3,4,5},{6},{1,6},{2,6},{3,6},{1,3,6},{4,6},{1,4,6},{3,4,6},{1,3,4,6},{5,6},{1,5,6},{3,5,6},{1,3,5,6},{4,5,6},{1,4,5,6},{3,4,5,6},{1,3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,2),(1,3),(2,6),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_1068 : Data Cofaces.Table.row_1068.expanded where
  classifier := Faces.Finite.childFaces_1068
  masks := [1,2,3,4,8,9,10,11,12,16,20,24,28,32,36,40,44,48,52,56,60,64,66,68,72,74,76,80,84,88,92,96,100,104,108,112,116,120,124]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{2,4},{3,4},{2,3,4},{5},{2,5},{3,5},{2,3,5},{4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{1,6},{2,6},{3,6},{1,3,6},{2,3,6},{4,6},{2,4,6},{3,4,6},{2,3,4,6},{5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{2,4,5,6},{3,4,5,6},{2,3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,3),(2,3),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_1069 : Data Cofaces.Table.row_1069.expanded where
  classifier := Faces.Finite.childFaces_1069
  masks := [1,2,4,5,8,10,16,17,18,20,21,24,26,32,34,40,42,48,50,56,58,64,66,68,72,74,80,82,84,88,90,96,98,104,106,112,114,120,122]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{0,4},{1,4},{2,4},{0,2,4},{3,4},{1,3,4},{5},{1,5},{3,5},{1,3,5},{4,5},{1,4,5},{3,4,5},{1,3,4,5},{6},{1,6},{2,6},{3,6},{1,3,6},{4,6},{1,4,6},{2,4,6},{3,4,6},{1,3,4,6},{5,6},{1,5,6},{3,5,6},{1,3,5,6},{4,5,6},{1,4,5,6},{3,4,5,6},{1,3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,2),(1,3),(2,4),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_1070 : Data Cofaces.Table.row_1070.expanded where
  classifier := Faces.Finite.childFaces_1070
  masks := [1,2,4,5,8,10,16,17,18,20,21,24,26,32,34,40,42,48,50,56,58,64,66,72,74,80,82,88,90,96,98,104,106,112,114,120,122,128,130,132,136,138,144,146,148,152,154,160,162,168,170,176,178,184,186,192,194,200,202,208,210,216,218,224,226,232,234,240,242,248,250]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{0,4},{1,4},{2,4},{0,2,4},{3,4},{1,3,4},{5},{1,5},{3,5},{1,3,5},{4,5},{1,4,5},{3,4,5},{1,3,4,5},{6},{1,6},{3,6},{1,3,6},{4,6},{1,4,6},{3,4,6},{1,3,4,6},{5,6},{1,5,6},{3,5,6},{1,3,5,6},{4,5,6},{1,4,5,6},{3,4,5,6},{1,3,4,5,6},{7},{1,7},{2,7},{3,7},{1,3,7},{4,7},{1,4,7},{2,4,7},{3,4,7},{1,3,4,7},{5,7},{1,5,7},{3,5,7},{1,3,5,7},{4,5,7},{1,4,5,7},{3,4,5,7},{1,3,4,5,7},{6,7},{1,6,7},{3,6,7},{1,3,6,7},{4,6,7},{1,4,6,7},{3,4,6,7},{1,3,4,6,7},{5,6,7},{1,5,6,7},{3,5,6,7},{1,3,5,6,7},{4,5,6,7},{1,4,5,6,7},{3,4,5,6,7},{1,3,4,5,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,2),(1,3),(2,4),(3,4),(4,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_1071 : Data Cofaces.Table.row_1071.expanded where
  classifier := Faces.Finite.childFaces_1071
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_1072 : Data Cofaces.Table.row_1072.expanded where
  classifier := Faces.Finite.childFaces_1072
  masks := [1,2,4,5,8,9,10,12,13,16,18,20,24,26,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3},{4},{1,4},{2,4},{3,4},{1,3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,2),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_1073 : Data Cofaces.Table.row_1073.expanded where
  classifier := Faces.Finite.childFaces_1073
  masks := [1,2,3,4,5,8,9,10,11,12,13]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,3),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_1074 : Data Cofaces.Table.row_1074.expanded where
  classifier := Faces.Finite.childFaces_1074
  masks := [1,2,4,5,8,9,10,16,17,20,21,24,25,32,34,40,42]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{4},{0,4},{2,4},{0,2,4},{3,4},{0,3,4},{5},{1,5},{3,5},{1,3,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,4),(1,3),(2,4),(4,3),(3,5)]
               checked := by decide +kernel}

def nerve_1075 : Data Cofaces.Table.row_1075.expanded where
  classifier := Faces.Finite.childFaces_1075
  masks := [1,2,4,8,9,10,16,18,20,24,26,32,33,34,40,41,42]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{3},{0,3},{1,3},{4},{1,4},{2,4},{3,4},{1,3,4},{5},{0,5},{1,5},{3,5},{0,3,5},{1,3,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,3),(1,3),(2,4),(4,3),(3,5)]
               checked := by decide +kernel}

def nerve_1076 : Data Cofaces.Table.row_1076.expanded where
  classifier := Faces.Finite.childFaces_1076
  masks := [1,2,4,5,8,9,16,17,18,20,21,32,33,36,37,40,41,48,49,52,53,64,66,68,80,82,84]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{4},{0,4},{1,4},{2,4},{0,2,4},{5},{0,5},{2,5},{0,2,5},{3,5},{0,3,5},{4,5},{0,4,5},{2,4,5},{0,2,4,5},{6},{1,6},{2,6},{4,6},{1,4,6},{2,4,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,5),(1,4),(2,4),(3,5),(5,4),(4,6)]
               checked := by decide +kernel}

def nerve_1077 : Data Cofaces.Table.row_1077.expanded where
  classifier := Faces.Finite.childFaces_1077
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_1078 : Data Cofaces.Table.row_1078.expanded where
  classifier := Faces.Finite.childFaces_1078
  masks := [1,2,3,4,8,9,10,11,16,17,18,19,20,24,25,26,27,32,36,40,48,52,56]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{2,5},{3,5},{4,5},{2,4,5},{3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,3),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_1079 : Data Cofaces.Table.row_1079.expanded where
  classifier := Faces.Finite.childFaces_1079
  masks := [1,2,3,4,8,9,10,11,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_1080 : Data Cofaces.Table.row_1080.expanded where
  classifier := Faces.Finite.childFaces_1080
  masks := [1,2,3,4,5,6,7,8,9,16,17,18,19,20,21,22,23,24,25]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,4),(1,2),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_1081 : Data Cofaces.Table.row_1081.expanded where
  classifier := Faces.Finite.childFaces_1081
  masks := [1,2,4,8,9,10,16,17,20,24,25,32,34,40,42]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{3},{0,3},{1,3},{4},{0,4},{2,4},{3,4},{0,3,4},{5},{1,5},{3,5},{1,3,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,3),(1,3),(2,4),(4,3),(3,5)]
               checked := by decide +kernel}

def nerve_1082 : Data Cofaces.Table.row_1082.expanded where
  classifier := Faces.Finite.childFaces_1082
  masks := [1,2,3,4,8,9,16,17,18,19,20,32,33,34,35,40,41,48,49,50,51,64,68,80,84]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{4},{0,4},{1,4},{0,1,4},{2,4},{5},{0,5},{1,5},{0,1,5},{3,5},{0,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{6},{2,6},{4,6},{2,4,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,5),(1,4),(2,4),(3,5),(5,4),(4,6)]
               checked := by decide +kernel}

def nerve_1083 : Data Cofaces.Table.row_1083.expanded where
  classifier := Faces.Finite.childFaces_1083
  masks := [1,2,4,5,8,16,17,18,20,21,32,33,36,37,40,48,49,52,53,64,66,68,80,82,84]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{4},{0,4},{1,4},{2,4},{0,2,4},{5},{0,5},{2,5},{0,2,5},{3,5},{4,5},{0,4,5},{2,4,5},{0,2,4,5},{6},{1,6},{2,6},{4,6},{1,4,6},{2,4,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,2),(1,4),(2,4),(3,5),(5,4),(4,6)]
               checked := by decide +kernel}

def nerve_1084 : Data Cofaces.Table.row_1084.expanded where
  classifier := Faces.Finite.childFaces_1084
  masks := [1,2,3,4,8,9,10,11,16,17,32,33,34,35,36,40,41,42,43,64,65,66,67,72,73,74,75,80,81,96,97,98,99,104,105,106,107,128,132,136,160,164,168]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{6},{0,6},{1,6},{0,1,6},{3,6},{0,3,6},{1,3,6},{0,1,3,6},{4,6},{0,4,6},{5,6},{0,5,6},{1,5,6},{0,1,5,6},{3,5,6},{0,3,5,6},{1,3,5,6},{0,1,3,5,6},{7},{2,7},{3,7},{5,7},{2,5,7},{3,5,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,6),(1,3),(2,5),(3,5),(4,6),(6,5),(5,7)]
               checked := by decide +kernel}

def nerve_1085 : Data Cofaces.Table.row_1085.expanded where
  classifier := Faces.Finite.childFaces_1085
  masks := [1,2,4,6,8,9,16,17,20,24,25]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{4},{0,4},{2,4},{3,4},{0,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,3),(1,2),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_1086 : Data Cofaces.Table.row_1086.expanded where
  classifier := Faces.Finite.childFaces_1086
  masks := [1,2,4,6,8,10,12,14,16,17,20,24,28,32,33,36,40,44,48,49,52,56,60,64,72,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{1,3},{2,3},{1,2,3},{4},{0,4},{2,4},{3,4},{2,3,4},{5},{0,5},{2,5},{3,5},{2,3,5},{4,5},{0,4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{3,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,4),(1,2),(2,3),(3,5),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_1087 : Data Cofaces.Table.row_1087.expanded where
  classifier := Faces.Finite.childFaces_1087
  masks := [1,2,4,6,8,10,12,14,16,17,32,33,36,40,44,48,49,64,65,68,72,76,80,81,96,97,100,104,108,112,113,128,136,144,192,200,208]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{1,3},{2,3},{1,2,3},{4},{0,4},{5},{0,5},{2,5},{3,5},{2,3,5},{4,5},{0,4,5},{6},{0,6},{2,6},{3,6},{2,3,6},{4,6},{0,4,6},{5,6},{0,5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{0,4,5,6},{7},{3,7},{4,7},{6,7},{3,6,7},{4,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,4),(1,2),(2,3),(3,6),(4,6),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_1088 : Data Cofaces.Table.row_1088.expanded where
  classifier := Faces.Finite.childFaces_1088
  masks := [1,2,3,4,8,16,18,20,32,36,40,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{4},{1,4},{2,4},{5},{2,5},{3,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,4),(2,4),(3,5),(4,5)]
               checked := by decide +kernel}

def nerve_1089 : Data Cofaces.Table.row_1089.expanded where
  classifier := Faces.Finite.childFaces_1089
  masks := [1,2,4,6,8,9,16,17,32,33,36,40,41,64,65,72,73,80,81,96,97,104,105]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{4},{0,4},{5},{0,5},{2,5},{3,5},{0,3,5},{6},{0,6},{3,6},{0,3,6},{4,6},{0,4,6},{5,6},{0,5,6},{3,5,6},{0,3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,6),(1,2),(2,5),(3,5),(4,6),(5,6)]
               checked := by decide +kernel}

def nerve_1090 : Data Cofaces.Table.row_1090.expanded where
  classifier := Faces.Finite.childFaces_1090
  masks := [1,2,4,6,8,10,12,14,16,17,32,33,36,40,44,64,65,68,72,76,96,97,100,104,108,128,129,144,145,160,161,192,193,224,225,256,264,320,328]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{1,3},{2,3},{1,2,3},{4},{0,4},{5},{0,5},{2,5},{3,5},{2,3,5},{6},{0,6},{2,6},{3,6},{2,3,6},{5,6},{0,5,6},{2,5,6},{3,5,6},{2,3,5,6},{7},{0,7},{4,7},{0,4,7},{5,7},{0,5,7},{6,7},{0,6,7},{5,6,7},{0,5,6,7},{8},{3,8},{6,8},{3,6,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,7),(1,2),(2,3),(3,6),(4,7),(5,6),(7,6),(6,8)]
               checked := by decide +kernel}

def nerve_1091 : Data Cofaces.Table.row_1091.expanded where
  classifier := Faces.Finite.childFaces_1091
  masks := [1,2,3,4,5,6,7,8,16,32,34,36,38,40,64,66,68,70,72,96,98,100,102,104,128,136,144,160,168,192,200,224,232,256,260,264,320,324,328]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{5},{1,5},{2,5},{1,2,5},{3,5},{6},{1,6},{2,6},{1,2,6},{3,6},{5,6},{1,5,6},{2,5,6},{1,2,5,6},{3,5,6},{7},{3,7},{4,7},{5,7},{3,5,7},{6,7},{3,6,7},{5,6,7},{3,5,6,7},{8},{2,8},{3,8},{6,8},{2,6,8},{3,6,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,1),(1,2),(2,6),(3,6),(4,7),(5,6),(7,6),(6,8)]
               checked := by decide +kernel}

def nerve_1092 : Data Cofaces.Table.row_1092.expanded where
  classifier := Faces.Finite.childFaces_1092
  masks := [1,2,4,6,8,10,12,14,16,17,32,33,64,65,68,72,76,80,81,128,129,132,136,140,144,145,192,193,196,200,204,208,209,256,257,272,273,288,289,320,321,336,337,384,385,400,401,448,449,464,465,512,520,528,640,648,656]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{1,3},{2,3},{1,2,3},{4},{0,4},{5},{0,5},{6},{0,6},{2,6},{3,6},{2,3,6},{4,6},{0,4,6},{7},{0,7},{2,7},{3,7},{2,3,7},{4,7},{0,4,7},{6,7},{0,6,7},{2,6,7},{3,6,7},{2,3,6,7},{4,6,7},{0,4,6,7},{8},{0,8},{4,8},{0,4,8},{5,8},{0,5,8},{6,8},{0,6,8},{4,6,8},{0,4,6,8},{7,8},{0,7,8},{4,7,8},{0,4,7,8},{6,7,8},{0,6,7,8},{4,6,7,8},{0,4,6,7,8},{9},{3,9},{4,9},{7,9},{3,7,9},{4,7,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,8),(1,2),(2,3),(3,7),(4,7),(5,8),(6,7),(8,7),(7,9)]
               checked := by decide +kernel}

def nerve_1093 : Data Cofaces.Table.row_1093.expanded where
  classifier := Faces.Finite.childFaces_1093
  masks := [1,2,4,5,8,10,16,17,20,21,32,33,36,37,40,48,49,52,53]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{0,4},{2,4},{0,2,4},{5},{0,5},{2,5},{0,2,5},{3,5},{4,5},{0,4,5},{2,4,5},{0,2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(1,3),(2,4),(3,5),(4,5)]
               checked := by decide +kernel}

def nerve_1094 : Data Cofaces.Table.row_1094.expanded where
  classifier := Faces.Finite.childFaces_1094
  masks := [1,2,4,5,8,10,16,18,24,26,32,33,36,37,40,48,56,64,65,68,69,72,80,88,96,97,100,101,104,112,120,128,144,192,208]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{1,4},{3,4},{1,3,4},{5},{0,5},{2,5},{0,2,5},{3,5},{4,5},{3,4,5},{6},{0,6},{2,6},{0,2,6},{3,6},{4,6},{3,4,6},{5,6},{0,5,6},{2,5,6},{0,2,5,6},{3,5,6},{4,5,6},{3,4,5,6},{7},{4,7},{6,7},{4,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,2),(1,3),(2,5),(3,4),(4,6),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_1095 : Data Cofaces.Table.row_1095.expanded where
  classifier := Faces.Finite.childFaces_1095
  masks := [1,2,4,5,8,10,16,18,24,26,32,33,36,37,64,65,68,69,72,80,88,96,97,100,101,128,129,132,133,136,144,152,160,161,164,165,192,193,196,197,200,208,216,224,225,228,229,256,272,288,384,400,416]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{1,4},{3,4},{1,3,4},{5},{0,5},{2,5},{0,2,5},{6},{0,6},{2,6},{0,2,6},{3,6},{4,6},{3,4,6},{5,6},{0,5,6},{2,5,6},{0,2,5,6},{7},{0,7},{2,7},{0,2,7},{3,7},{4,7},{3,4,7},{5,7},{0,5,7},{2,5,7},{0,2,5,7},{6,7},{0,6,7},{2,6,7},{0,2,6,7},{3,6,7},{4,6,7},{3,4,6,7},{5,6,7},{0,5,6,7},{2,5,6,7},{0,2,5,6,7},{8},{4,8},{5,8},{7,8},{4,7,8},{5,7,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,2),(1,3),(2,5),(3,4),(4,7),(5,7),(6,7),(7,8)]
               checked := by decide +kernel}

def nerve_1096 : Data Cofaces.Table.row_1096.expanded where
  classifier := Faces.Finite.childFaces_1096
  masks := [1,2,4,5,8,10,16,32,34,36,40,42,64,66,72,74,80,96,98,104,106]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{5},{1,5},{2,5},{3,5},{1,3,5},{6},{1,6},{3,6},{1,3,6},{4,6},{5,6},{1,5,6},{3,5,6},{1,3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,2),(1,3),(2,5),(3,5),(4,6),(5,6)]
               checked := by decide +kernel}

def nerve_1097 : Data Cofaces.Table.row_1097.expanded where
  classifier := Faces.Finite.childFaces_1097
  masks := [1,2,4,5,8,10,16,17,20,21,32,33,64,65,68,69,72,80,81,84,85,128,129,132,133,144,145,148,149,160,161,192,193,196,197,208,209,212,213]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{0,4},{2,4},{0,2,4},{5},{0,5},{6},{0,6},{2,6},{0,2,6},{3,6},{4,6},{0,4,6},{2,4,6},{0,2,4,6},{7},{0,7},{2,7},{0,2,7},{4,7},{0,4,7},{2,4,7},{0,2,4,7},{5,7},{0,5,7},{6,7},{0,6,7},{2,6,7},{0,2,6,7},{4,6,7},{0,4,6,7},{2,4,6,7},{0,2,4,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,7),(1,3),(2,4),(3,6),(4,6),(5,7),(6,7)]
               checked := by decide +kernel}

end RauzyN4.Coloured.Common.Cofaces.Nerves.Table

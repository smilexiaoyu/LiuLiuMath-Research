import RauzyN4.OriginalNerveCertificates
import RauzyN4.CofaceChildFaces15

noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.Nerves.Table
open Faces
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def nerve_0915 : Data Cofaces.Table.row_0915.expanded where
  classifier := Faces.Finite.childFaces_0915
  masks := [1,2,4,5,8,9,12,13,16,18,20,24,28,32,34,36,40,44,48,50,52,56,60,64,72,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{2,3},{0,2,3},{4},{1,4},{2,4},{3,4},{2,3,4},{5},{1,5},{2,5},{3,5},{2,3,5},{4,5},{1,4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{3,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,2),(1,4),(2,3),(3,5),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0916 : Data Cofaces.Table.row_0916.expanded where
  classifier := Faces.Finite.childFaces_0916
  masks := [1,2,4,5,8,9,10,12,13,16,18,20,24,26,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3},{4},{1,4},{2,4},{3,4},{1,3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,2),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0917 : Data Cofaces.Table.row_0917.expanded where
  classifier := Faces.Finite.childFaces_0917
  masks := [1,2,4,5,8,9,12,13,16,18,32,34,36,40,44,48,50,64,66,68,72,76,80,82,96,98,100,104,108,112,114,128,136,144,192,200,208]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{2,3},{0,2,3},{4},{1,4},{5},{1,5},{2,5},{3,5},{2,3,5},{4,5},{1,4,5},{6},{1,6},{2,6},{3,6},{2,3,6},{4,6},{1,4,6},{5,6},{1,5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{1,4,5,6},{7},{3,7},{4,7},{6,7},{3,6,7},{4,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,2),(1,4),(2,3),(3,6),(4,6),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0918 : Data Cofaces.Table.row_0918.expanded where
  classifier := Faces.Finite.childFaces_0918
  masks := [1,2,4,5,8,10,16,18,20,24,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{1,4},{2,4},{3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,2),(1,3),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_0919 : Data Cofaces.Table.row_0919.expanded where
  classifier := Faces.Finite.childFaces_0919
  masks := [1,2,4,5,8,10,16,18,20,24,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{1,4},{2,4},{3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,2),(1,3),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_0920 : Data Cofaces.Table.row_0920.expanded where
  classifier := Faces.Finite.childFaces_0920
  masks := [1,2,4,5,8,10,16,18,24,26,32,34,36,40,42,48,50,56,58]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{1,4},{3,4},{1,3,4},{5},{1,5},{2,5},{3,5},{1,3,5},{4,5},{1,4,5},{3,4,5},{1,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(1,3),(2,5),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0921 : Data Cofaces.Table.row_0921.expanded where
  classifier := Faces.Finite.childFaces_0921
  masks := [1,2,3,4,8,12,16,18,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{1,4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,4),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0922 : Data Cofaces.Table.row_0922.expanded where
  classifier := Faces.Finite.childFaces_0922
  masks := [1,2,3,4,8,12,16,20,24,28,32,34,36,40,44,48,52,56,60]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{2,4},{3,4},{2,3,4},{5},{1,5},{2,5},{3,5},{2,3,5},{4,5},{2,4,5},{3,4,5},{2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,5),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0923 : Data Cofaces.Table.row_0923.expanded where
  classifier := Faces.Finite.childFaces_0923
  masks := [1,2,4,5,8,10,16,18,24,26,32,34,36,40,42,48,50,56,58]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{1,4},{3,4},{1,3,4},{5},{1,5},{2,5},{3,5},{1,3,5},{4,5},{1,4,5},{3,4,5},{1,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(1,3),(2,5),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0924 : Data Cofaces.Table.row_0924.expanded where
  classifier := Faces.Finite.childFaces_0924
  masks := [1,2,4,5,8,10,16,18,24,26,32,34,36,40,42,48,50,56,58]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{1,4},{3,4},{1,3,4},{5},{1,5},{2,5},{3,5},{1,3,5},{4,5},{1,4,5},{3,4,5},{1,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(1,3),(2,5),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0925 : Data Cofaces.Table.row_0925.expanded where
  classifier := Faces.Finite.childFaces_0925
  masks := [1,2,4,5,8,10,16,18,24,26,32,34,40,42,48,50,56,58,64,66,68,72,74,80,82,88,90,96,98,104,106,112,114,120,122]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{1,4},{3,4},{1,3,4},{5},{1,5},{3,5},{1,3,5},{4,5},{1,4,5},{3,4,5},{1,3,4,5},{6},{1,6},{2,6},{3,6},{1,3,6},{4,6},{1,4,6},{3,4,6},{1,3,4,6},{5,6},{1,5,6},{3,5,6},{1,3,5,6},{4,5,6},{1,4,5,6},{3,4,5,6},{1,3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,2),(1,3),(2,6),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0926 : Data Cofaces.Table.row_0926.expanded where
  classifier := Faces.Finite.childFaces_0926
  masks := [1,2,3,4,8,9,10,11,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0927 : Data Cofaces.Table.row_0927.expanded where
  classifier := Faces.Finite.childFaces_0927
  masks := [1,2,4,5,8,9,10,12,13,16,18,24,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3},{4},{1,4},{3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,2),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0928 : Data Cofaces.Table.row_0928.expanded where
  classifier := Faces.Finite.childFaces_0928
  masks := [1,2,3,4,8,9,10,11,16,17,18,19,20,24,25,26,27,32,36,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{2,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,3),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0929 : Data Cofaces.Table.row_0929.expanded where
  classifier := Faces.Finite.childFaces_0929
  masks := [1,2,4,5,8,10,16,17,20,21,32,34,36,40,42,48,52,64,66,68,72,74,80,84,96,98,100,104,106,112,116,128,144,192,208]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{0,4},{2,4},{0,2,4},{5},{1,5},{2,5},{3,5},{1,3,5},{4,5},{2,4,5},{6},{1,6},{2,6},{3,6},{1,3,6},{4,6},{2,4,6},{5,6},{1,5,6},{2,5,6},{3,5,6},{1,3,5,6},{4,5,6},{2,4,5,6},{7},{4,7},{6,7},{4,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,2),(1,3),(2,4),(3,5),(4,6),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0930 : Data Cofaces.Table.row_0930.expanded where
  classifier := Faces.Finite.childFaces_0930
  masks := [1,2,4,5,8,9,12,13,16,18,32,34,36,40,44,48,50,64,66,68,72,76,80,82,96,98,100,104,108,112,114,128,136,192,200]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{2,3},{0,2,3},{4},{1,4},{5},{1,5},{2,5},{3,5},{2,3,5},{4,5},{1,4,5},{6},{1,6},{2,6},{3,6},{2,3,6},{4,6},{1,4,6},{5,6},{1,5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{1,4,5,6},{7},{3,7},{6,7},{3,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,2),(1,4),(2,3),(3,6),(4,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0931 : Data Cofaces.Table.row_0931.expanded where
  classifier := Faces.Finite.childFaces_0931
  masks := [1,2,4,5,8,10,16,17,20,21,32,34,40,42,64,66,68,72,74,80,84,96,98,104,106,128,130,132,136,138,144,148,160,162,168,170,192,194,196,200,202,208,212,224,226,232,234,256,272,384,400]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{0,4},{2,4},{0,2,4},{5},{1,5},{3,5},{1,3,5},{6},{1,6},{2,6},{3,6},{1,3,6},{4,6},{2,4,6},{5,6},{1,5,6},{3,5,6},{1,3,5,6},{7},{1,7},{2,7},{3,7},{1,3,7},{4,7},{2,4,7},{5,7},{1,5,7},{3,5,7},{1,3,5,7},{6,7},{1,6,7},{2,6,7},{3,6,7},{1,3,6,7},{4,6,7},{2,4,6,7},{5,6,7},{1,5,6,7},{3,5,6,7},{1,3,5,6,7},{8},{4,8},{7,8},{4,7,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,2),(1,3),(2,4),(3,5),(4,7),(5,6),(6,7),(7,8)]
               checked := by decide +kernel}

def nerve_0932 : Data Cofaces.Table.row_0932.expanded where
  classifier := Faces.Finite.childFaces_0932
  masks := [1,2,4,5,8,9,10,12,13,16,18,20,24,26,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3},{4},{1,4},{2,4},{3,4},{1,3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,2),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0933 : Data Cofaces.Table.row_0933.expanded where
  classifier := Faces.Finite.childFaces_0933
  masks := [1,2,4,5,8,9,12,13,16,17,18,20,21,24,25,28,29,32,34,40,48,50,56]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{2,3},{0,2,3},{4},{0,4},{1,4},{2,4},{0,2,4},{3,4},{0,3,4},{2,3,4},{0,2,3,4},{5},{1,5},{3,5},{4,5},{1,4,5},{3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(1,4),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0934 : Data Cofaces.Table.row_0934.expanded where
  classifier := Faces.Finite.childFaces_0934
  masks := [1,2,3,4,8,9,10,11,16,17,18,19,20,24,25,26,27,32,36,40,48,52,56]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{2,5},{3,5},{4,5},{2,4,5},{3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,3),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0935 : Data Cofaces.Table.row_0935.expanded where
  classifier := Faces.Finite.childFaces_0935
  masks := [1,2,4,5,8,9,12,13,16,17,18,20,21,24,25,28,29,32,34,40,48,50,56]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{2,3},{0,2,3},{4},{0,4},{1,4},{2,4},{0,2,4},{3,4},{0,3,4},{2,3,4},{0,2,3,4},{5},{1,5},{3,5},{4,5},{1,4,5},{3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(1,4),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0936 : Data Cofaces.Table.row_0936.expanded where
  classifier := Faces.Finite.childFaces_0936
  masks := [1,2,3,4,8,9,10,11,16,17,18,19,24,25,26,27,32,33,34,35,36,40,41,42,43,48,49,50,51,56,57,58,59,64,68,80,96,100,112]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{3,4,5},{0,3,4,5},{1,3,4,5},{0,1,3,4,5},{6},{2,6},{4,6},{5,6},{2,5,6},{4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,3),(2,5),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0937 : Data Cofaces.Table.row_0937.expanded where
  classifier := Faces.Finite.childFaces_0937
  masks := [1,2,3,4,8,9,10,11,16,20,32,34,36,40,42,48,52,64,66,68,72,74,80,84,96,98,100,104,106,112,116,128,136,144,192,200,208]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{2,4},{5},{1,5},{2,5},{3,5},{1,3,5},{4,5},{2,4,5},{6},{1,6},{2,6},{3,6},{1,3,6},{4,6},{2,4,6},{5,6},{1,5,6},{2,5,6},{3,5,6},{1,3,5,6},{4,5,6},{2,4,5,6},{7},{3,7},{4,7},{6,7},{3,6,7},{4,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,3),(2,4),(3,6),(4,6),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0938 : Data Cofaces.Table.row_0938.expanded where
  classifier := Faces.Finite.childFaces_0938
  masks := [1,2,3,4,8,9,10,11,16,20,32,36,48,52,64,66,68,72,74,80,84,96,100,112,116,128,130,132,136,138,144,148,160,164,176,180,192,194,196,200,202,208,212,224,228,240,244,256,264,288,384,392,416]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{2,4},{5},{2,5},{4,5},{2,4,5},{6},{1,6},{2,6},{3,6},{1,3,6},{4,6},{2,4,6},{5,6},{2,5,6},{4,5,6},{2,4,5,6},{7},{1,7},{2,7},{3,7},{1,3,7},{4,7},{2,4,7},{5,7},{2,5,7},{4,5,7},{2,4,5,7},{6,7},{1,6,7},{2,6,7},{3,6,7},{1,3,6,7},{4,6,7},{2,4,6,7},{5,6,7},{2,5,6,7},{4,5,6,7},{2,4,5,6,7},{8},{3,8},{5,8},{7,8},{3,7,8},{5,7,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,1),(1,3),(2,4),(3,7),(4,5),(5,7),(6,7),(7,8)]
               checked := by decide +kernel}

def nerve_0939 : Data Cofaces.Table.row_0939.expanded where
  classifier := Faces.Finite.childFaces_0939
  masks := [1,2,4,5,8,10,16,17,20,21,32,34,40,42,64,66,68,72,74,80,84,96,98,104,106,128,130,132,136,138,144,148,160,162,168,170,192,194,196,200,202,208,212,224,226,232,234,256,272,288,384,400,416]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{0,4},{2,4},{0,2,4},{5},{1,5},{3,5},{1,3,5},{6},{1,6},{2,6},{3,6},{1,3,6},{4,6},{2,4,6},{5,6},{1,5,6},{3,5,6},{1,3,5,6},{7},{1,7},{2,7},{3,7},{1,3,7},{4,7},{2,4,7},{5,7},{1,5,7},{3,5,7},{1,3,5,7},{6,7},{1,6,7},{2,6,7},{3,6,7},{1,3,6,7},{4,6,7},{2,4,6,7},{5,6,7},{1,5,6,7},{3,5,6,7},{1,3,5,6,7},{8},{4,8},{5,8},{7,8},{4,7,8},{5,7,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,2),(1,3),(2,4),(3,5),(4,7),(5,7),(6,7),(7,8)]
               checked := by decide +kernel}

def nerve_0940 : Data Cofaces.Table.row_0940.expanded where
  classifier := Faces.Finite.childFaces_0940
  masks := [1,2,4,5,8,9,12,13,16,18,32,34,48,50,64,66,68,72,76,80,82,96,98,112,114,128,130,132,136,140,144,146,160,162,176,178,192,194,196,200,204,208,210,224,226,240,242,256,264,288,384,392,416]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{2,3},{0,2,3},{4},{1,4},{5},{1,5},{4,5},{1,4,5},{6},{1,6},{2,6},{3,6},{2,3,6},{4,6},{1,4,6},{5,6},{1,5,6},{4,5,6},{1,4,5,6},{7},{1,7},{2,7},{3,7},{2,3,7},{4,7},{1,4,7},{5,7},{1,5,7},{4,5,7},{1,4,5,7},{6,7},{1,6,7},{2,6,7},{3,6,7},{2,3,6,7},{4,6,7},{1,4,6,7},{5,6,7},{1,5,6,7},{4,5,6,7},{1,4,5,6,7},{8},{3,8},{5,8},{7,8},{3,7,8},{5,7,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,2),(1,4),(2,3),(3,7),(4,5),(5,7),(6,7),(7,8)]
               checked := by decide +kernel}

def nerve_0941 : Data Cofaces.Table.row_0941.expanded where
  classifier := Faces.Finite.childFaces_0941
  masks := [1,2,4,5,8,10,16,17,20,21,32,34,40,42,64,66,72,74,96,98,104,106,128,130,132,136,138,144,148,160,162,168,170,192,194,200,202,224,226,232,234,256,258,260,264,266,272,276,288,290,296,298,320,322,328,330,352,354,360,362,384,386,388,392,394,400,404,416,418,424,426,448,450,456,458,480,482,488,490,512,528,576,768,784,832]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{0,4},{2,4},{0,2,4},{5},{1,5},{3,5},{1,3,5},{6},{1,6},{3,6},{1,3,6},{5,6},{1,5,6},{3,5,6},{1,3,5,6},{7},{1,7},{2,7},{3,7},{1,3,7},{4,7},{2,4,7},{5,7},{1,5,7},{3,5,7},{1,3,5,7},{6,7},{1,6,7},{3,6,7},{1,3,6,7},{5,6,7},{1,5,6,7},{3,5,6,7},{1,3,5,6,7},{8},{1,8},{2,8},{3,8},{1,3,8},{4,8},{2,4,8},{5,8},{1,5,8},{3,5,8},{1,3,5,8},{6,8},{1,6,8},{3,6,8},{1,3,6,8},{5,6,8},{1,5,6,8},{3,5,6,8},{1,3,5,6,8},{7,8},{1,7,8},{2,7,8},{3,7,8},{1,3,7,8},{4,7,8},{2,4,7,8},{5,7,8},{1,5,7,8},{3,5,7,8},{1,3,5,7,8},{6,7,8},{1,6,7,8},{3,6,7,8},{1,3,6,7,8},{5,6,7,8},{1,5,6,7,8},{3,5,6,7,8},{1,3,5,6,7,8},{9},{4,9},{6,9},{8,9},{4,8,9},{6,8,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,2),(1,3),(2,4),(3,5),(4,8),(5,6),(6,8),(7,8),(8,9)]
               checked := by decide +kernel}

def nerve_0942 : Data Cofaces.Table.row_0942.expanded where
  classifier := Faces.Finite.childFaces_0942
  masks := [1,2,4,5,6,8,9,10,12,13,14,16,18,24,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{0,3},{1,3},{2,3},{0,2,3},{1,2,3},{4},{1,4},{3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,2),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0943 : Data Cofaces.Table.row_0943.expanded where
  classifier := Faces.Finite.childFaces_0943
  masks := [1,2,4,5,8,9,10,12,13,16,18,24,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3},{4},{1,4},{3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,2),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0944 : Data Cofaces.Table.row_0944.expanded where
  classifier := Faces.Finite.childFaces_0944
  masks := [1,2,4,5,6,8,9,12,13,16,17,18,20,21,22,24,25,28,29,32,34,48,50]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{0,3},{2,3},{0,2,3},{4},{0,4},{1,4},{2,4},{0,2,4},{1,2,4},{3,4},{0,3,4},{2,3,4},{0,2,3,4},{5},{1,5},{4,5},{1,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(1,4),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0945 : Data Cofaces.Table.row_0945.expanded where
  classifier := Faces.Finite.childFaces_0945
  masks := [1,2,3,4,5,8,9,10,11,12,13,16,17,20,21,24,25,28,29]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{4},{0,4},{2,4},{0,2,4},{3,4},{0,3,4},{2,3,4},{0,2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,3),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0946 : Data Cofaces.Table.row_0946.expanded where
  classifier := Faces.Finite.childFaces_0946
  masks := [1,2,4,8,9,10,16,18,20,24,26,32,33,40,41,48,56,64,68,72,80,84,88,96,104,112,120]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{3},{0,3},{1,3},{4},{1,4},{2,4},{3,4},{1,3,4},{5},{0,5},{3,5},{0,3,5},{4,5},{3,4,5},{6},{2,6},{3,6},{4,6},{2,4,6},{3,4,6},{5,6},{3,5,6},{4,5,6},{3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,3),(1,3),(2,4),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0947 : Data Cofaces.Table.row_0947.expanded where
  classifier := Faces.Finite.childFaces_0947
  masks := [1,2,3,4,8,9,10,11,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0948 : Data Cofaces.Table.row_0948.expanded where
  classifier := Faces.Finite.childFaces_0948
  masks := [1,2,3,4,6,8,16,17,18,19,20,22,32,34,36,38,40,48,50,52,54,64,65,80,81,96,112,128,136,144,160,168,176,192,208,224,240]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{4},{0,4},{1,4},{0,1,4},{2,4},{1,2,4},{5},{1,5},{2,5},{1,2,5},{3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{6},{0,6},{4,6},{0,4,6},{5,6},{4,5,6},{7},{3,7},{4,7},{5,7},{3,5,7},{4,5,7},{6,7},{4,6,7},{5,6,7},{4,5,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,4),(1,2),(2,4),(3,5),(4,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0949 : Data Cofaces.Table.row_0949.expanded where
  classifier := Faces.Finite.childFaces_0949
  masks := [1,2,4,5,8,9,10,12,13,16,18,24,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3},{4},{1,4},{3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,2),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0950 : Data Cofaces.Table.row_0950.expanded where
  classifier := Faces.Finite.childFaces_0950
  masks := [1,2,4,5,6,8,9,12,13,16,17,18,20,21,22,24,25,28,29,32,34,48,50]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{0,3},{2,3},{0,2,3},{4},{0,4},{1,4},{2,4},{0,2,4},{1,2,4},{3,4},{0,3,4},{2,3,4},{0,2,3,4},{5},{1,5},{4,5},{1,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(1,4),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0951 : Data Cofaces.Table.row_0951.expanded where
  classifier := Faces.Finite.childFaces_0951
  masks := [1,2,4,5,8,9,16,17,18,20,21,32,33,36,37,40,41,48,49,52,53,64,66,80,82,96,112,128,129,136,137,144,160,161,168,169,176,192,208,224,240]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{4},{0,4},{1,4},{2,4},{0,2,4},{5},{0,5},{2,5},{0,2,5},{3,5},{0,3,5},{4,5},{0,4,5},{2,4,5},{0,2,4,5},{6},{1,6},{4,6},{1,4,6},{5,6},{4,5,6},{7},{0,7},{3,7},{0,3,7},{4,7},{5,7},{0,5,7},{3,5,7},{0,3,5,7},{4,5,7},{6,7},{4,6,7},{5,6,7},{4,5,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,5),(1,4),(2,4),(3,5),(4,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0952 : Data Cofaces.Table.row_0952.expanded where
  classifier := Faces.Finite.childFaces_0952
  masks := [1,2,3,4,5,6,7,8,9,16,17,18,19,20,21,22,23,24,25,32,33,40,41,48,49,56,57]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{5},{0,5},{3,5},{0,3,5},{4,5},{0,4,5},{3,4,5},{0,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,4),(1,2),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0953 : Data Cofaces.Table.row_0953.expanded where
  classifier := Faces.Finite.childFaces_0953
  masks := [1,2,4,5,6,8,9,12,13,16,17,32,33,34,36,37,38,40,41,44,45,64,65,68,69,72,73,76,77,80,81,96,97,100,101,104,105,108,109,128,130,160,162,192,224,256,257,272,273,288,320,321,336,337,352,384,416,448,480]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{0,3},{2,3},{0,2,3},{4},{0,4},{5},{0,5},{1,5},{2,5},{0,2,5},{1,2,5},{3,5},{0,3,5},{2,3,5},{0,2,3,5},{6},{0,6},{2,6},{0,2,6},{3,6},{0,3,6},{2,3,6},{0,2,3,6},{4,6},{0,4,6},{5,6},{0,5,6},{2,5,6},{0,2,5,6},{3,5,6},{0,3,5,6},{2,3,5,6},{0,2,3,5,6},{7},{1,7},{5,7},{1,5,7},{6,7},{5,6,7},{8},{0,8},{4,8},{0,4,8},{5,8},{6,8},{0,6,8},{4,6,8},{0,4,6,8},{5,6,8},{7,8},{5,7,8},{6,7,8},{5,6,7,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,6),(1,5),(2,3),(3,5),(4,6),(5,6),(6,7),(7,8)]
               checked := by decide +kernel}

def nerve_0954 : Data Cofaces.Table.row_0954.expanded where
  classifier := Faces.Finite.childFaces_0954
  masks := [1,2,4,5,6,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0955 : Data Cofaces.Table.row_0955.expanded where
  classifier := Faces.Finite.childFaces_0955
  masks := [1,2,3,4,5,8,9,10,11,12,13,16,17,20,21,24,25,28,29]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{4},{0,4},{2,4},{0,2,4},{3,4},{0,3,4},{2,3,4},{0,2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,3),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0956 : Data Cofaces.Table.row_0956.expanded where
  classifier := Faces.Finite.childFaces_0956
  masks := [1,2,3,4,8,9,10,11,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0957 : Data Cofaces.Table.row_0957.expanded where
  classifier := Faces.Finite.childFaces_0957
  masks := [1,2,3,4,5,6,7,8,9,16,17,18,19,20,21,22,23,24,25,32,33,40,41,48,49,56,57]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{5},{0,5},{3,5},{0,3,5},{4,5},{0,4,5},{3,4,5},{0,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,4),(1,2),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0958 : Data Cofaces.Table.row_0958.expanded where
  classifier := Faces.Finite.childFaces_0958
  masks := [1,2,4,8,9,10,16,17,20,24,25,32,34,40,42,48,56,64,68,72,80,84,88,96,104,112,120]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{3},{0,3},{1,3},{4},{0,4},{2,4},{3,4},{0,3,4},{5},{1,5},{3,5},{1,3,5},{4,5},{3,4,5},{6},{2,6},{3,6},{4,6},{2,4,6},{3,4,6},{5,6},{3,5,6},{4,5,6},{3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,3),(1,3),(2,4),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0959 : Data Cofaces.Table.row_0959.expanded where
  classifier := Faces.Finite.childFaces_0959
  masks := [1,2,3,4,8,9,10,11,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0960 : Data Cofaces.Table.row_0960.expanded where
  classifier := Faces.Finite.childFaces_0960
  masks := [1,2,4,5,6,8,16,17,18,20,21,22,32,33,36,37,40,48,49,52,53,64,66,80,82,96,112,128,136,144,160,168,176,192,208,224,240]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{4},{0,4},{1,4},{2,4},{0,2,4},{1,2,4},{5},{0,5},{2,5},{0,2,5},{3,5},{4,5},{0,4,5},{2,4,5},{0,2,4,5},{6},{1,6},{4,6},{1,4,6},{5,6},{4,5,6},{7},{3,7},{4,7},{5,7},{3,5,7},{4,5,7},{6,7},{4,6,7},{5,6,7},{4,5,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,2),(1,4),(2,4),(3,5),(4,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0961 : Data Cofaces.Table.row_0961.expanded where
  classifier := Faces.Finite.childFaces_0961
  masks := [1,2,3,4,8,9,10,11,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0962 : Data Cofaces.Table.row_0962.expanded where
  classifier := Faces.Finite.childFaces_0962
  masks := [1,2,3,4,8,9,10,11,12,16,17,18,19,20,24,25,26,27,28,32,36,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{5},{2,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,3),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0963 : Data Cofaces.Table.row_0963.expanded where
  classifier := Faces.Finite.childFaces_0963
  masks := [1,2,3,4,8,9,16,17,18,19,20,32,33,34,35,40,41,48,49,50,51,64,68,80,84,96,112,128,129,136,137,144,160,161,168,169,176,192,208,224,240]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{4},{0,4},{1,4},{0,1,4},{2,4},{5},{0,5},{1,5},{0,1,5},{3,5},{0,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{6},{2,6},{4,6},{2,4,6},{5,6},{4,5,6},{7},{0,7},{3,7},{0,3,7},{4,7},{5,7},{0,5,7},{3,5,7},{0,3,5,7},{4,5,7},{6,7},{4,6,7},{5,6,7},{4,5,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,5),(1,4),(2,4),(3,5),(4,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0964 : Data Cofaces.Table.row_0964.expanded where
  classifier := Faces.Finite.childFaces_0964
  masks := [1,2,3,4,5,6,7,8,9,16,17,18,19,20,21,22,23,24,25,32,33,40,41,48,49,56,57]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{5},{0,5},{3,5},{0,3,5},{4,5},{0,4,5},{3,4,5},{0,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,4),(1,2),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0965 : Data Cofaces.Table.row_0965.expanded where
  classifier := Faces.Finite.childFaces_0965
  masks := [1,2,3,4,8,9,10,11,12,16,17,32,33,34,35,36,40,41,42,43,44,64,65,66,67,72,73,74,75,80,81,96,97,98,99,104,105,106,107,128,132,160,164,192,224,256,257,272,273,288,320,321,336,337,352,384,416,448,480]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{0,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{2,3,5},{6},{0,6},{1,6},{0,1,6},{3,6},{0,3,6},{1,3,6},{0,1,3,6},{4,6},{0,4,6},{5,6},{0,5,6},{1,5,6},{0,1,5,6},{3,5,6},{0,3,5,6},{1,3,5,6},{0,1,3,5,6},{7},{2,7},{5,7},{2,5,7},{6,7},{5,6,7},{8},{0,8},{4,8},{0,4,8},{5,8},{6,8},{0,6,8},{4,6,8},{0,4,6,8},{5,6,8},{7,8},{5,7,8},{6,7,8},{5,6,7,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,6),(1,3),(2,5),(3,5),(4,6),(5,6),(6,7),(7,8)]
               checked := by decide +kernel}

def nerve_0966 : Data Cofaces.Table.row_0966.expanded where
  classifier := Faces.Finite.childFaces_0966
  masks := [1,2,4,5,8,16,17,18,20,21,32,33,36,37,40,48,49,52,53,64,66,80,82,96,112,128,136,144,160,168,176,192,208,224,240]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{4},{0,4},{1,4},{2,4},{0,2,4},{5},{0,5},{2,5},{0,2,5},{3,5},{4,5},{0,4,5},{2,4,5},{0,2,4,5},{6},{1,6},{4,6},{1,4,6},{5,6},{4,5,6},{7},{3,7},{4,7},{5,7},{3,5,7},{4,5,7},{6,7},{4,6,7},{5,6,7},{4,5,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,2),(1,4),(2,4),(3,5),(4,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0967 : Data Cofaces.Table.row_0967.expanded where
  classifier := Faces.Finite.childFaces_0967
  masks := [1,2,3,4,5,6,7,8,16,17,18,19,20,21,22,23,24,32,40,48,56]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{5},{3,5},{4,5},{3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0968 : Data Cofaces.Table.row_0968.expanded where
  classifier := Faces.Finite.childFaces_0968
  masks := [1,2,4,5,6,8,9,12,13,16,32,33,34,36,37,38,40,41,44,45,64,65,68,69,72,73,76,77,80,96,97,100,101,104,105,108,109,128,130,160,162,192,224,256,272,288,320,336,352,384,416,448,480]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{0,3},{2,3},{0,2,3},{4},{5},{0,5},{1,5},{2,5},{0,2,5},{1,2,5},{3,5},{0,3,5},{2,3,5},{0,2,3,5},{6},{0,6},{2,6},{0,2,6},{3,6},{0,3,6},{2,3,6},{0,2,3,6},{4,6},{5,6},{0,5,6},{2,5,6},{0,2,5,6},{3,5,6},{0,3,5,6},{2,3,5,6},{0,2,3,5,6},{7},{1,7},{5,7},{1,5,7},{6,7},{5,6,7},{8},{4,8},{5,8},{6,8},{4,6,8},{5,6,8},{7,8},{5,7,8},{6,7,8},{5,6,7,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,2),(1,5),(2,3),(3,5),(4,6),(5,6),(6,7),(7,8)]
               checked := by decide +kernel}

def nerve_0969 : Data Cofaces.Table.row_0969.expanded where
  classifier := Faces.Finite.childFaces_0969
  masks := [1,2,3,4,8,9,10,11,16,17,18,19,20,24,25,26,27,32,36,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{2,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,3),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0970 : Data Cofaces.Table.row_0970.expanded where
  classifier := Faces.Finite.childFaces_0970
  masks := [1,2,3,4,8,9,10,11,12,16,17,18,19,24,25,26,27,32,33,34,35,36,40,41,42,43,44,48,49,50,51,56,57,58,59,64,68,96,100]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{0,4},{1,4},{0,1,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{2,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{3,4,5},{0,3,4,5},{1,3,4,5},{0,1,3,4,5},{6},{2,6},{5,6},{2,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,3),(2,5),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0971 : Data Cofaces.Table.row_0971.expanded where
  classifier := Faces.Finite.childFaces_0971
  masks := [1,2,3,4,8,9,10,11,16,17,32,33,34,35,36,40,41,42,43,64,65,66,67,72,73,74,75,80,81,96,97,98,99,104,105,106,107,128,132,160,164,192,224,256,257,272,273,288,320,321,336,337,352,384,416,448,480]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{6},{0,6},{1,6},{0,1,6},{3,6},{0,3,6},{1,3,6},{0,1,3,6},{4,6},{0,4,6},{5,6},{0,5,6},{1,5,6},{0,1,5,6},{3,5,6},{0,3,5,6},{1,3,5,6},{0,1,3,5,6},{7},{2,7},{5,7},{2,5,7},{6,7},{5,6,7},{8},{0,8},{4,8},{0,4,8},{5,8},{6,8},{0,6,8},{4,6,8},{0,4,6,8},{5,6,8},{7,8},{5,7,8},{6,7,8},{5,6,7,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,6),(1,3),(2,5),(3,5),(4,6),(5,6),(6,7),(7,8)]
               checked := by decide +kernel}

def nerve_0972 : Data Cofaces.Table.row_0972.expanded where
  classifier := Faces.Finite.childFaces_0972
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,64,65,80,81,96,97,112,113]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{2,3,5},{0,2,3,5},{1,2,3,5},{0,1,2,3,5},{4,5},{0,4,5},{6},{0,6},{4,6},{0,4,6},{5,6},{0,5,6},{4,5,6},{0,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,5),(1,2),(2,3),(3,5),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0973 : Data Cofaces.Table.row_0973.expanded where
  classifier := Faces.Finite.childFaces_0973
  masks := [1,2,3,4,8,9,10,11,12,16,17,18,19,24,25,26,27,32,33,64,65,66,67,68,72,73,74,75,76,80,81,82,83,88,89,90,91,128,129,130,131,136,137,138,139,144,145,146,147,152,153,154,155,160,161,192,193,194,195,200,201,202,203,208,209,210,211,216,217,218,219,256,260,320,324,384,448,512,513,544,545,576,640,641,672,673,704,768,832,896,960]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{0,4},{1,4},{0,1,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{0,5},{6},{0,6},{1,6},{0,1,6},{2,6},{3,6},{0,3,6},{1,3,6},{0,1,3,6},{2,3,6},{4,6},{0,4,6},{1,4,6},{0,1,4,6},{3,4,6},{0,3,4,6},{1,3,4,6},{0,1,3,4,6},{7},{0,7},{1,7},{0,1,7},{3,7},{0,3,7},{1,3,7},{0,1,3,7},{4,7},{0,4,7},{1,4,7},{0,1,4,7},{3,4,7},{0,3,4,7},{1,3,4,7},{0,1,3,4,7},{5,7},{0,5,7},{6,7},{0,6,7},{1,6,7},{0,1,6,7},{3,6,7},{0,3,6,7},{1,3,6,7},{0,1,3,6,7},{4,6,7},{0,4,6,7},{1,4,6,7},{0,1,4,6,7},{3,4,6,7},{0,3,4,6,7},{1,3,4,6,7},{0,1,3,4,6,7},{8},{2,8},{6,8},{2,6,8},{7,8},{6,7,8},{9},{0,9},{5,9},{0,5,9},{6,9},{7,9},{0,7,9},{5,7,9},{0,5,7,9},{6,7,9},{8,9},{6,8,9},{7,8,9},{6,7,8,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,7),(1,3),(2,6),(3,4),(4,6),(5,7),(6,7),(7,8),(8,9)]
               checked := by decide +kernel}

def nerve_0974 : Data Cofaces.Table.row_0974.expanded where
  classifier := Faces.Finite.childFaces_0974
  masks := [1,2,3,4,8,10,12,16,20,32,36,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{1,3},{2,3},{4},{2,4},{5},{2,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,3),(3,2),(2,4),(4,5)]
               checked := by decide +kernel}

def nerve_0975 : Data Cofaces.Table.row_0975.expanded where
  classifier := Faces.Finite.childFaces_0975
  masks := [1,2,3,4,8,16,18,24,32,36,40,48,56,64,72,128,136,192,200]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{4},{1,4},{3,4},{5},{2,5},{3,5},{4,5},{3,4,5},{6},{3,6},{7},{3,7},{6,7},{3,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,4),(2,5),(4,3),(5,3),(3,6),(6,7)]
               checked := by decide +kernel}

end RauzyN4.Coloured.Common.Cofaces.Nerves.Table

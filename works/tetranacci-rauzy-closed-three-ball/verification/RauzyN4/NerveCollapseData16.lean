import RauzyN4.OriginalNerveCertificates
import RauzyN4.CofaceChildFaces16

noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.Nerves.Table
open Faces
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def nerve_0976 : Data Cofaces.Table.row_0976.expanded where
  classifier := Faces.Finite.childFaces_0976
  masks := [1,2,3,4,8,12,16,18,20,24,28,32,40,64,72,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{1,4},{2,4},{3,4},{2,3,4},{5},{3,5},{6},{3,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,4),(2,3),(4,3),(3,5),(5,6)]
               checked := by decide +kernel}

def nerve_0977 : Data Cofaces.Table.row_0977.expanded where
  classifier := Faces.Finite.childFaces_0977
  masks := [1,2,4,5,8,9,10,12,13,16,20,32,36,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3},{4},{2,4},{5},{2,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(1,3),(3,2),(2,4),(4,5)]
               checked := by decide +kernel}

def nerve_0978 : Data Cofaces.Table.row_0978.expanded where
  classifier := Faces.Finite.childFaces_0978
  masks := [1,2,3,4,8,16,18,20,32,36,40,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{4},{1,4},{2,4},{5},{2,5},{3,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,4),(2,4),(3,5),(4,5)]
               checked := by decide +kernel}

def nerve_0979 : Data Cofaces.Table.row_0979.expanded where
  classifier := Faces.Finite.childFaces_0979
  masks := [1,2,3,4,8,16,20,32,34,36,48,52,64,68,72,80,84,96,100,112,116,128,144,256,272,384,400]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{4},{2,4},{5},{1,5},{2,5},{4,5},{2,4,5},{6},{2,6},{3,6},{4,6},{2,4,6},{5,6},{2,5,6},{4,5,6},{2,4,5,6},{7},{4,7},{8},{4,8},{7,8},{4,7,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,1),(1,5),(2,4),(3,6),(5,4),(6,4),(4,7),(7,8)]
               checked := by decide +kernel}

def nerve_0980 : Data Cofaces.Table.row_0980.expanded where
  classifier := Faces.Finite.childFaces_0980
  masks := [1,2,3,4,5,6,7,8,12,16,18,20,22,24,28,32,40,64,72,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{2,3,4},{5},{3,5},{6},{3,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,2),(2,3),(4,3),(3,5),(5,6)]
               checked := by decide +kernel}

def nerve_0981 : Data Cofaces.Table.row_0981.expanded where
  classifier := Faces.Finite.childFaces_0981
  masks := [1,2,4,5,8,9,10,12,13,16,20,32,36,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3},{4},{2,4},{5},{2,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(1,3),(3,2),(2,4),(4,5)]
               checked := by decide +kernel}

def nerve_0982 : Data Cofaces.Table.row_0982.expanded where
  classifier := Faces.Finite.childFaces_0982
  masks := [1,2,3,4,5,6,7,8,16,20,32,34,36,38,48,52,64,68,72,80,84,96,100,112,116,128,144,256,272,384,400]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{2,4},{5},{1,5},{2,5},{1,2,5},{4,5},{2,4,5},{6},{2,6},{3,6},{4,6},{2,4,6},{5,6},{2,5,6},{4,5,6},{2,4,5,6},{7},{4,7},{8},{4,8},{7,8},{4,7,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,1),(1,2),(2,4),(3,6),(5,4),(6,4),(4,7),(7,8)]
               checked := by decide +kernel}

def nerve_0983 : Data Cofaces.Table.row_0983.expanded where
  classifier := Faces.Finite.childFaces_0983
  masks := [1,2,3,4,8,9,10,11,12,16,18,20,24,26,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{1,4},{2,4},{3,4},{1,3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0984 : Data Cofaces.Table.row_0984.expanded where
  classifier := Faces.Finite.childFaces_0984
  masks := [1,2,3,4,8,9,10,11,12,16,20,24,28,32,34,36,40,42,44,48,52,56,60,64,80,128,144,192,208]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{2,4},{3,4},{2,3,4},{5},{1,5},{2,5},{3,5},{1,3,5},{2,3,5},{4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{4,6},{7},{4,7},{6,7},{4,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,3),(2,3),(3,4),(5,4),(4,6),(6,7)]
               checked := by decide +kernel}

def nerve_0985 : Data Cofaces.Table.row_0985.expanded where
  classifier := Faces.Finite.childFaces_0985
  masks := [1,2,3,4,8,9,10,11,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_0986 : Data Cofaces.Table.row_0986.expanded where
  classifier := Faces.Finite.childFaces_0986
  masks := [1,2,3,4,8,9,10,11,16,17,18,19,20,24,25,26,27,32,40,64,72,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{3,5},{6},{3,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,3),(2,4),(4,3),(3,5),(5,6)]
               checked := by decide +kernel}

def nerve_0987 : Data Cofaces.Table.row_0987.expanded where
  classifier := Faces.Finite.childFaces_0987
  masks := [1,2,3,4,8,9,10,11,12,16,32,34,36,40,42,44,64,68,72,76,80,96,100,104,108]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{5},{1,5},{2,5},{3,5},{1,3,5},{2,3,5},{6},{2,6},{3,6},{2,3,6},{4,6},{5,6},{2,5,6},{3,5,6},{2,3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,3),(2,3),(3,5),(4,6),(5,6)]
               checked := by decide +kernel}

def nerve_0988 : Data Cofaces.Table.row_0988.expanded where
  classifier := Faces.Finite.childFaces_0988
  masks := [1,2,3,4,8,9,10,11,12,16,32,36,40,44,64,66,68,72,74,76,96,100,104,108,128,132,136,140,144,160,164,168,172,192,196,200,204,224,228,232,236,256,288,512,544,768,800]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{5},{2,5},{3,5},{2,3,5},{6},{1,6},{2,6},{3,6},{1,3,6},{2,3,6},{5,6},{2,5,6},{3,5,6},{2,3,5,6},{7},{2,7},{3,7},{2,3,7},{4,7},{5,7},{2,5,7},{3,5,7},{2,3,5,7},{6,7},{2,6,7},{3,6,7},{2,3,6,7},{5,6,7},{2,5,6,7},{3,5,6,7},{2,3,5,6,7},{8},{5,8},{9},{5,9},{8,9},{5,8,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,1),(1,3),(2,3),(3,5),(4,7),(6,5),(7,5),(5,8),(8,9)]
               checked := by decide +kernel}

def nerve_0989 : Data Cofaces.Table.row_0989.expanded where
  classifier := Faces.Finite.childFaces_0989
  masks := [1,2,4,6,8,9,16,17,20,24,25,32,40,64,72,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{4},{0,4},{2,4},{3,4},{0,3,4},{5},{3,5},{6},{3,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,3),(1,2),(2,4),(4,3),(3,5),(5,6)]
               checked := by decide +kernel}

def nerve_0990 : Data Cofaces.Table.row_0990.expanded where
  classifier := Faces.Finite.childFaces_0990
  masks := [1,2,3,4,5,8,9,10,11,12,13,16,20,32,36,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{4},{2,4},{5},{2,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,3),(1,3),(3,2),(2,4),(4,5)]
               checked := by decide +kernel}

def nerve_0991 : Data Cofaces.Table.row_0991.expanded where
  classifier := Faces.Finite.childFaces_0991
  masks := [1,2,4,6,8,9,16,17,32,33,36,48,49,64,65,72,73,80,81,96,97,112,113,128,144,256,272,384,400]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{4},{0,4},{5},{0,5},{2,5},{4,5},{0,4,5},{6},{0,6},{3,6},{0,3,6},{4,6},{0,4,6},{5,6},{0,5,6},{4,5,6},{0,4,5,6},{7},{4,7},{8},{4,8},{7,8},{4,7,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,6),(1,2),(2,5),(3,6),(5,4),(6,4),(4,7),(7,8)]
               checked := by decide +kernel}

def nerve_0992 : Data Cofaces.Table.row_0992.expanded where
  classifier := Faces.Finite.childFaces_0992
  masks := [1,2,4,6,8,9,16,17,20,24,25]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{4},{0,4},{2,4},{3,4},{0,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,3),(1,2),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_0993 : Data Cofaces.Table.row_0993.expanded where
  classifier := Faces.Finite.childFaces_0993
  masks := [1,2,4,6,8,9,16,17,24,25,32,33,36,40,41,48,49,56,57,64,80,128,144,192,208]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{4},{0,4},{3,4},{0,3,4},{5},{0,5},{2,5},{3,5},{0,3,5},{4,5},{0,4,5},{3,4,5},{0,3,4,5},{6},{4,6},{7},{4,7},{6,7},{4,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,3),(1,2),(2,5),(3,4),(5,4),(4,6),(6,7)]
               checked := by decide +kernel}

def nerve_0994 : Data Cofaces.Table.row_0994.expanded where
  classifier := Faces.Finite.childFaces_0994
  masks := [1,2,3,4,5,8,9,10,11,16,17,18,19,20,21,24,25,26,27,32,40,64,72,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{3,5},{6},{3,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,4),(1,3),(2,4),(4,3),(3,5),(5,6)]
               checked := by decide +kernel}

def nerve_0995 : Data Cofaces.Table.row_0995.expanded where
  classifier := Faces.Finite.childFaces_0995
  masks := [1,2,4,6,8,9,16,17,32,33,36,40,41,64,65,72,73,80,81,96,97,104,105]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{4},{0,4},{5},{0,5},{2,5},{3,5},{0,3,5},{6},{0,6},{3,6},{0,3,6},{4,6},{0,4,6},{5,6},{0,5,6},{3,5,6},{0,3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,6),(1,2),(2,5),(3,5),(4,6),(5,6)]
               checked := by decide +kernel}

def nerve_0996 : Data Cofaces.Table.row_0996.expanded where
  classifier := Faces.Finite.childFaces_0996
  masks := [1,2,4,6,8,9,16,17,32,33,40,41,64,65,68,72,73,96,97,104,105,128,129,136,137,144,145,160,161,168,169,192,193,200,201,224,225,232,233,256,288,512,544,768,800]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{4},{0,4},{5},{0,5},{3,5},{0,3,5},{6},{0,6},{2,6},{3,6},{0,3,6},{5,6},{0,5,6},{3,5,6},{0,3,5,6},{7},{0,7},{3,7},{0,3,7},{4,7},{0,4,7},{5,7},{0,5,7},{3,5,7},{0,3,5,7},{6,7},{0,6,7},{3,6,7},{0,3,6,7},{5,6,7},{0,5,6,7},{3,5,6,7},{0,3,5,6,7},{8},{5,8},{9},{5,9},{8,9},{5,8,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,7),(1,2),(2,6),(3,5),(4,7),(6,5),(7,5),(5,8),(8,9)]
               checked := by decide +kernel}

def nerve_0997 : Data Cofaces.Table.row_0997.expanded where
  classifier := Faces.Finite.childFaces_0997
  masks := [1,2,4,6,8,9,10,12,14,16,17,24,25,32,33,36,40,41,44,48,49,56,57,64,80,128,144,192,208]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{0,4},{3,4},{0,3,4},{5},{0,5},{2,5},{3,5},{0,3,5},{2,3,5},{4,5},{0,4,5},{3,4,5},{0,3,4,5},{6},{4,6},{7},{4,7},{6,7},{4,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,3),(1,2),(2,3),(3,4),(5,4),(4,6),(6,7)]
               checked := by decide +kernel}

def nerve_0998 : Data Cofaces.Table.row_0998.expanded where
  classifier := Faces.Finite.childFaces_0998
  masks := [1,2,3,4,5,8,9,10,11,16,17,18,19,20,21,24,25,26,27,32,40,64,72,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{3,5},{6},{3,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,4),(1,3),(2,4),(4,3),(3,5),(5,6)]
               checked := by decide +kernel}

def nerve_0999 : Data Cofaces.Table.row_0999.expanded where
  classifier := Faces.Finite.childFaces_0999
  masks := [1,2,4,6,8,9,10,12,14,16,17,32,33,40,41,64,65,68,72,73,76,96,97,104,105,128,129,136,137,144,145,160,161,168,169,192,193,200,201,224,225,232,233,256,288,512,544,768,800]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{0,4},{5},{0,5},{3,5},{0,3,5},{6},{0,6},{2,6},{3,6},{0,3,6},{2,3,6},{5,6},{0,5,6},{3,5,6},{0,3,5,6},{7},{0,7},{3,7},{0,3,7},{4,7},{0,4,7},{5,7},{0,5,7},{3,5,7},{0,3,5,7},{6,7},{0,6,7},{3,6,7},{0,3,6,7},{5,6,7},{0,5,6,7},{3,5,6,7},{0,3,5,6,7},{8},{5,8},{9},{5,9},{8,9},{5,8,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,7),(1,2),(2,3),(3,5),(4,7),(6,5),(7,5),(5,8),(8,9)]
               checked := by decide +kernel}

def nerve_1000 : Data Cofaces.Table.row_1000.expanded where
  classifier := Faces.Finite.childFaces_1000
  masks := [1,2,4,6,8,9,16,17,18,20,22,24,25,32,33,36,40,41,48,49,52,56,57]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{4},{0,4},{1,4},{2,4},{1,2,4},{3,4},{0,3,4},{5},{0,5},{2,5},{3,5},{0,3,5},{4,5},{0,4,5},{2,4,5},{3,4,5},{0,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,3),(1,2),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_1001 : Data Cofaces.Table.row_1001.expanded where
  classifier := Faces.Finite.childFaces_1001
  masks := [1,2,4,6,8,9,16,17,18,20,22,24,25,32,33,40,41,48,49,56,57,64,65,68,72,73,80,81,84,88,89,96,97,104,105,112,113,120,121,128,160,256,288,384,416]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{4},{0,4},{1,4},{2,4},{1,2,4},{3,4},{0,3,4},{5},{0,5},{3,5},{0,3,5},{4,5},{0,4,5},{3,4,5},{0,3,4,5},{6},{0,6},{2,6},{3,6},{0,3,6},{4,6},{0,4,6},{2,4,6},{3,4,6},{0,3,4,6},{5,6},{0,5,6},{3,5,6},{0,3,5,6},{4,5,6},{0,4,5,6},{3,4,5,6},{0,3,4,5,6},{7},{5,7},{8},{5,8},{7,8},{5,7,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,3),(1,2),(2,4),(3,4),(4,5),(6,5),(5,7),(7,8)]
               checked := by decide +kernel}

def nerve_1002 : Data Cofaces.Table.row_1002.expanded where
  classifier := Faces.Finite.childFaces_1002
  masks := [1,2,3,4,5,6,7,8,9,16,17,18,19,20,21,22,23,24,25]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,4),(1,2),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_1003 : Data Cofaces.Table.row_1003.expanded where
  classifier := Faces.Finite.childFaces_1003
  masks := [1,2,3,4,5,6,7,8,9,16,17,18,19,20,21,22,23,32,33,34,35,36,37,38,39,40,41,48,49,50,51,52,53,54,55,64,80,128,144,192,208]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{0,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{0,2,4,5},{1,2,4,5},{0,1,2,4,5},{6},{4,6},{7},{4,7},{6,7},{4,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,5),(1,2),(2,4),(3,5),(5,4),(4,6),(6,7)]
               checked := by decide +kernel}

def nerve_1004 : Data Cofaces.Table.row_1004.expanded where
  classifier := Faces.Finite.childFaces_1004
  masks := [1,2,4,6,8,9,16,17,18,20,22,24,25,32,33,64,65,68,72,73,80,81,84,88,89,128,129,136,137,144,145,152,153,160,161,192,193,200,201,208,209,216,217]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{4},{0,4},{1,4},{2,4},{1,2,4},{3,4},{0,3,4},{5},{0,5},{6},{0,6},{2,6},{3,6},{0,3,6},{4,6},{0,4,6},{2,4,6},{3,4,6},{0,3,4,6},{7},{0,7},{3,7},{0,3,7},{4,7},{0,4,7},{3,4,7},{0,3,4,7},{5,7},{0,5,7},{6,7},{0,6,7},{3,6,7},{0,3,6,7},{4,6,7},{0,4,6,7},{3,4,6,7},{0,3,4,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,7),(1,2),(2,4),(3,4),(4,6),(5,7),(6,7)]
               checked := by decide +kernel}

def nerve_1005 : Data Cofaces.Table.row_1005.expanded where
  classifier := Faces.Finite.childFaces_1005
  masks := [1,2,4,6,8,9,16,17,18,20,22,24,25,32,33,64,65,72,73,80,81,88,89,128,129,132,136,137,144,145,148,152,153,192,193,200,201,208,209,216,217,256,257,264,265,272,273,280,281,288,289,320,321,328,329,336,337,344,345,384,385,392,393,400,401,408,409,448,449,456,457,464,465,472,473,512,576,1024,1088,1536,1600]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{4},{0,4},{1,4},{2,4},{1,2,4},{3,4},{0,3,4},{5},{0,5},{6},{0,6},{3,6},{0,3,6},{4,6},{0,4,6},{3,4,6},{0,3,4,6},{7},{0,7},{2,7},{3,7},{0,3,7},{4,7},{0,4,7},{2,4,7},{3,4,7},{0,3,4,7},{6,7},{0,6,7},{3,6,7},{0,3,6,7},{4,6,7},{0,4,6,7},{3,4,6,7},{0,3,4,6,7},{8},{0,8},{3,8},{0,3,8},{4,8},{0,4,8},{3,4,8},{0,3,4,8},{5,8},{0,5,8},{6,8},{0,6,8},{3,6,8},{0,3,6,8},{4,6,8},{0,4,6,8},{3,4,6,8},{0,3,4,6,8},{7,8},{0,7,8},{3,7,8},{0,3,7,8},{4,7,8},{0,4,7,8},{3,4,7,8},{0,3,4,7,8},{6,7,8},{0,6,7,8},{3,6,7,8},{0,3,6,7,8},{4,6,7,8},{0,4,6,7,8},{3,4,6,7,8},{0,3,4,6,7,8},{9},{6,9},{10},{6,10},{9,10},{6,9,10}}
  complex_binding := by decide +kernel
  collapse := {point := 10
               steps := [(0,8),(1,2),(2,4),(3,4),(4,6),(5,8),(7,6),(8,6),(6,9),(9,10)]
               checked := by decide +kernel}

def nerve_1006 : Data Cofaces.Table.row_1006.expanded where
  classifier := Faces.Finite.childFaces_1006
  masks := [1,2,4,5,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,2),(1,2)]
               checked := by decide +kernel}

def nerve_1007 : Data Cofaces.Table.row_1007.expanded where
  classifier := Faces.Finite.childFaces_1007
  masks := [1,2,4,6,8,9,10,12,14,16,17,18,20,22,24,25,26,28,30,32,33,34,36,38,40,42,44,46,48,49,50,52,54,56,58,60,62]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{0,4},{1,4},{2,4},{1,2,4},{3,4},{0,3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{0,5},{1,5},{2,5},{1,2,5},{3,5},{1,3,5},{2,3,5},{1,2,3,5},{4,5},{0,4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{1,3,4,5},{2,3,4,5},{1,2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,4),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_1008 : Data Cofaces.Table.row_1008.expanded where
  classifier := Faces.Finite.childFaces_1008
  masks := [1,2,4,5,8,9,10,12,13,16,17,18,20,21,24,25,26,28,29,32,33,36,37,40,41,44,45,48,49,52,53,56,57,60,61]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3},{4},{0,4},{1,4},{2,4},{0,2,4},{3,4},{0,3,4},{1,3,4},{2,3,4},{0,2,3,4},{5},{0,5},{2,5},{0,2,5},{3,5},{0,3,5},{2,3,5},{0,2,3,5},{4,5},{0,4,5},{2,4,5},{0,2,4,5},{3,4,5},{0,3,4,5},{2,3,4,5},{0,2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(1,3),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_1009 : Data Cofaces.Table.row_1009.expanded where
  classifier := Faces.Finite.childFaces_1009
  masks := [1,2,4,5,8,9,10,12,13]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_1010 : Data Cofaces.Table.row_1010.expanded where
  classifier := Faces.Finite.childFaces_1010
  masks := [1,2,4,5,8,10,16,17,18,20,21,24,26,32,33,34,36,37,40,42,48,49,50,52,53,56,58,64,65,66,72,74,80,82,88,90,96,97,98,104,106,112,114,120,122]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{0,4},{1,4},{2,4},{0,2,4},{3,4},{1,3,4},{5},{0,5},{1,5},{2,5},{0,2,5},{3,5},{1,3,5},{4,5},{0,4,5},{1,4,5},{2,4,5},{0,2,4,5},{3,4,5},{1,3,4,5},{6},{0,6},{1,6},{3,6},{1,3,6},{4,6},{1,4,6},{3,4,6},{1,3,4,6},{5,6},{0,5,6},{1,5,6},{3,5,6},{1,3,5,6},{4,5,6},{1,4,5,6},{3,4,5,6},{1,3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,5),(1,3),(2,4),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_1011 : Data Cofaces.Table.row_1011.expanded where
  classifier := Faces.Finite.childFaces_1011
  masks := [1,2,3,4,5,6,7,8,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_1012 : Data Cofaces.Table.row_1012.expanded where
  classifier := Faces.Finite.childFaces_1012
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_1013 : Data Cofaces.Table.row_1013.expanded where
  classifier := Faces.Finite.childFaces_1013
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_1014 : Data Cofaces.Table.row_1014.expanded where
  classifier := Faces.Finite.childFaces_1014
  masks := [1,2,3,4,5,6,7,8,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_1015 : Data Cofaces.Table.row_1015.expanded where
  classifier := Faces.Finite.childFaces_1015
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,24,32,40,48,56]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{3,4},{5},{3,5},{4,5},{3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_1016 : Data Cofaces.Table.row_1016.expanded where
  classifier := Faces.Finite.childFaces_1016
  masks := [1,2,3,4,8,9,10,11,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_1017 : Data Cofaces.Table.row_1017.expanded where
  classifier := Faces.Finite.childFaces_1017
  masks := [1,2,3,4,8,9,10,11,12,16,18,20,24,26,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{1,4},{2,4},{3,4},{1,3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_1018 : Data Cofaces.Table.row_1018.expanded where
  classifier := Faces.Finite.childFaces_1018
  masks := [1,2,3,4,8,12,16,17,18,19,20,24,28,32,33,34,35,36,40,44,48,49,50,51,52,56,60,64,66,68,72,76,80,84,88,92,96,98,100,104,108,112,116,120,124]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{2,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{2,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{1,6},{2,6},{3,6},{2,3,6},{4,6},{2,4,6},{3,4,6},{2,3,4,6},{5,6},{1,5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{2,4,5,6},{3,4,5,6},{2,3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,5),(2,3),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_1019 : Data Cofaces.Table.row_1019.expanded where
  classifier := Faces.Finite.childFaces_1019
  masks := [1,2,4,5,8,9,10,12,13,16,20,32,36,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3},{4},{2,4},{5},{2,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(1,3),(3,2),(2,4),(4,5)]
               checked := by decide +kernel}

def nerve_1020 : Data Cofaces.Table.row_1020.expanded where
  classifier := Faces.Finite.childFaces_1020
  masks := [1,2,4,6,8,9,16,17,18,20,22,24,25,32,33,34,36,38,40,41,48,49,50,52,54,56,57,64,72,128,129,130,132,134,144,146,148,150,160,161,162,164,166,176,178,180,182,256,264,320,328]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{4},{0,4},{1,4},{2,4},{1,2,4},{3,4},{0,3,4},{5},{0,5},{1,5},{2,5},{1,2,5},{3,5},{0,3,5},{4,5},{0,4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{0,3,4,5},{6},{3,6},{7},{0,7},{1,7},{2,7},{1,2,7},{4,7},{1,4,7},{2,4,7},{1,2,4,7},{5,7},{0,5,7},{1,5,7},{2,5,7},{1,2,5,7},{4,5,7},{1,4,5,7},{2,4,5,7},{1,2,4,5,7},{8},{3,8},{6,8},{3,6,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,5),(1,2),(2,4),(4,5),(6,3),(7,5),(5,3),(3,8)]
               checked := by decide +kernel}

def nerve_1021 : Data Cofaces.Table.row_1021.expanded where
  classifier := Faces.Finite.childFaces_1021
  masks := [1,2,3,4,8,9,10,11,16,17,18,19,20,24,25,26,27,32,40,64,72,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{3,5},{6},{3,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,3),(2,4),(4,3),(3,5),(5,6)]
               checked := by decide +kernel}

def nerve_1022 : Data Cofaces.Table.row_1022.expanded where
  classifier := Faces.Finite.childFaces_1022
  masks := [1,2,3,4,8,9,10,11,16,17,18,19,20,24,25,26,27,32,40,64,66,68,80,82,84,128,136,160,168]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{3,5},{6},{1,6},{2,6},{4,6},{1,4,6},{2,4,6},{7},{3,7},{5,7},{3,5,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,4),(2,4),(5,3),(6,4),(4,3),(3,7)]
               checked := by decide +kernel}

def nerve_1023 : Data Cofaces.Table.row_1023.expanded where
  classifier := Faces.Finite.childFaces_1023
  masks := [1,2,3,4,8,12,16,17,18,19,32,33,34,35,36,40,44,48,49,50,51,64,65,66,67,68,72,76,80,81,82,83,96,97,98,99,100,104,108,112,113,114,115,128,144,256,258,260,264,268,288,292,296,300,320,322,324,328,332,352,356,360,364,512,528,640,656]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{0,4},{1,4},{0,1,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{2,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{6},{0,6},{1,6},{0,1,6},{2,6},{3,6},{2,3,6},{4,6},{0,4,6},{1,4,6},{0,1,4,6},{5,6},{0,5,6},{1,5,6},{0,1,5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{0,4,5,6},{1,4,5,6},{0,1,4,5,6},{7},{4,7},{8},{1,8},{2,8},{3,8},{2,3,8},{5,8},{2,5,8},{3,5,8},{2,3,5,8},{6,8},{1,6,8},{2,6,8},{3,6,8},{2,3,6,8},{5,6,8},{2,5,6,8},{3,5,6,8},{2,3,5,6,8},{9},{4,9},{7,9},{4,7,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,1),(1,6),(2,3),(3,5),(5,6),(7,4),(8,6),(6,4),(4,9)]
               checked := by decide +kernel}

def nerve_1024 : Data Cofaces.Table.row_1024.expanded where
  classifier := Faces.Finite.childFaces_1024
  masks := [1,2,4,5,8,9,10,12,13]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_1025 : Data Cofaces.Table.row_1025.expanded where
  classifier := Faces.Finite.childFaces_1025
  masks := [1,2,3,4,8,9,10,11,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_1026 : Data Cofaces.Table.row_1026.expanded where
  classifier := Faces.Finite.childFaces_1026
  masks := [1,2,4,5,8,10,16,17,18,20,21,24,26,32,33,34,36,37,40,42,48,49,50,52,53,56,58,64,66,72,74,80,82,88,90,96,98,104,106,112,114,120,122]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{0,4},{1,4},{2,4},{0,2,4},{3,4},{1,3,4},{5},{0,5},{1,5},{2,5},{0,2,5},{3,5},{1,3,5},{4,5},{0,4,5},{1,4,5},{2,4,5},{0,2,4,5},{3,4,5},{1,3,4,5},{6},{1,6},{3,6},{1,3,6},{4,6},{1,4,6},{3,4,6},{1,3,4,6},{5,6},{1,5,6},{3,5,6},{1,3,5,6},{4,5,6},{1,4,5,6},{3,4,5,6},{1,3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,2),(1,3),(2,4),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_1027 : Data Cofaces.Table.row_1027.expanded where
  classifier := Faces.Finite.childFaces_1027
  masks := [1,2,3,4,8,9,10,11,16,17,18,19,20,24,25,26,27]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_1028 : Data Cofaces.Table.row_1028.expanded where
  classifier := Faces.Finite.childFaces_1028
  masks := [1,2,3,4,5,6,7,8,16,17,18,19,20,21,22,23,24,32,34,40,48,50,56]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{5},{1,5},{3,5},{4,5},{1,4,5},{3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,4),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_1029 : Data Cofaces.Table.row_1029.expanded where
  classifier := Faces.Finite.childFaces_1029
  masks := [1,2,3,4,8,9,10,11,16,20,32,33,34,35,36,40,41,42,43,48,52,64,65,66,67,68,72,73,74,75,80,84,96,97,98,99,100,104,105,106,107,112,116,128,130,132,144,148,160,164,176,180,192,194,196,208,212,224,228,240,244]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{2,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{4,5},{2,4,5},{6},{0,6},{1,6},{0,1,6},{2,6},{3,6},{0,3,6},{1,3,6},{0,1,3,6},{4,6},{2,4,6},{5,6},{0,5,6},{1,5,6},{0,1,5,6},{2,5,6},{3,5,6},{0,3,5,6},{1,3,5,6},{0,1,3,5,6},{4,5,6},{2,4,5,6},{7},{1,7},{2,7},{4,7},{2,4,7},{5,7},{2,5,7},{4,5,7},{2,4,5,7},{6,7},{1,6,7},{2,6,7},{4,6,7},{2,4,6,7},{5,6,7},{2,5,6,7},{4,5,6,7},{2,4,5,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,6),(2,4),(3,5),(4,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_1030 : Data Cofaces.Table.row_1030.expanded where
  classifier := Faces.Finite.childFaces_1030
  masks := [1,2,4,6,8,9,10,12,14,16,20,32,36,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{2,4},{5},{2,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,3),(1,2),(3,2),(2,4),(4,5)]
               checked := by decide +kernel}

def nerve_1031 : Data Cofaces.Table.row_1031.expanded where
  classifier := Faces.Finite.childFaces_1031
  masks := [1,2,4,5,8,10,16,17,18,20,21,24,26,32,33,34,36,37,40,42,48,49,50,52,53,56,58,64,72,128,129,132,133,144,145,148,149,160,161,164,165,176,177,180,181,256,264,320,328]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{0,4},{1,4},{2,4},{0,2,4},{3,4},{1,3,4},{5},{0,5},{1,5},{2,5},{0,2,5},{3,5},{1,3,5},{4,5},{0,4,5},{1,4,5},{2,4,5},{0,2,4,5},{3,4,5},{1,3,4,5},{6},{3,6},{7},{0,7},{2,7},{0,2,7},{4,7},{0,4,7},{2,4,7},{0,2,4,7},{5,7},{0,5,7},{2,5,7},{0,2,5,7},{4,5,7},{0,4,5,7},{2,4,5,7},{0,2,4,5,7},{8},{3,8},{6,8},{3,6,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,2),(1,3),(2,4),(4,5),(6,3),(7,5),(5,3),(3,8)]
               checked := by decide +kernel}

def nerve_1032 : Data Cofaces.Table.row_1032.expanded where
  classifier := Faces.Finite.childFaces_1032
  masks := [1,2,4,5,8,9,12,13,16,17,18,20,21,24,25,28,29,32,40,64,72,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{2,3},{0,2,3},{4},{0,4},{1,4},{2,4},{0,2,4},{3,4},{0,3,4},{2,3,4},{0,2,3,4},{5},{3,5},{6},{3,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,2),(1,4),(2,3),(4,3),(3,5),(5,6)]
               checked := by decide +kernel}

def nerve_1033 : Data Cofaces.Table.row_1033.expanded where
  classifier := Faces.Finite.childFaces_1033
  masks := [1,2,3,4,8,9,10,11,16,17,18,19,20,24,25,26,27,32,40,64,68,80,84,128,136,160,168]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{3,5},{6},{2,6},{4,6},{2,4,6},{7},{3,7},{5,7},{3,5,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,3),(2,4),(5,3),(6,4),(4,3),(3,7)]
               checked := by decide +kernel}

def nerve_1034 : Data Cofaces.Table.row_1034.expanded where
  classifier := Faces.Finite.childFaces_1034
  masks := [1,2,4,5,8,10,16,17,20,21,32,33,34,36,37,40,42,48,49,52,53,64,65,66,68,69,72,74,80,81,84,85,96,97,98,100,101,104,106,112,113,116,117,128,144,256,258,264,266,288,290,296,298,320,322,328,330,352,354,360,362,512,528,640,656]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{0,4},{2,4},{0,2,4},{5},{0,5},{1,5},{2,5},{0,2,5},{3,5},{1,3,5},{4,5},{0,4,5},{2,4,5},{0,2,4,5},{6},{0,6},{1,6},{2,6},{0,2,6},{3,6},{1,3,6},{4,6},{0,4,6},{2,4,6},{0,2,4,6},{5,6},{0,5,6},{1,5,6},{2,5,6},{0,2,5,6},{3,5,6},{1,3,5,6},{4,5,6},{0,4,5,6},{2,4,5,6},{0,2,4,5,6},{7},{4,7},{8},{1,8},{3,8},{1,3,8},{5,8},{1,5,8},{3,5,8},{1,3,5,8},{6,8},{1,6,8},{3,6,8},{1,3,6,8},{5,6,8},{1,5,6,8},{3,5,6,8},{1,3,5,6,8},{9},{4,9},{7,9},{4,7,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,2),(1,3),(2,4),(3,5),(5,6),(7,4),(8,6),(6,4),(4,9)]
               checked := by decide +kernel}

def nerve_1035 : Data Cofaces.Table.row_1035.expanded where
  classifier := Faces.Finite.childFaces_1035
  masks := [1,2,4,5,8,9,12,13,16,17,18,20,21,24,25,28,29,32,40,64,72,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{2,3},{0,2,3},{4},{0,4},{1,4},{2,4},{0,2,4},{3,4},{0,3,4},{2,3,4},{0,2,3,4},{5},{3,5},{6},{3,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,2),(1,4),(2,3),(4,3),(3,5),(5,6)]
               checked := by decide +kernel}

def nerve_1036 : Data Cofaces.Table.row_1036.expanded where
  classifier := Faces.Finite.childFaces_1036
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

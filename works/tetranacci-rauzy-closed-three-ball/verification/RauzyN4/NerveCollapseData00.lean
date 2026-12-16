import RauzyN4.OriginalNerveCertificates
import RauzyN4.CofaceChildFaces00

noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.Nerves.Table
open Faces
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def nerve_0000 : Data Cofaces.Table.row_0000.expanded where
  classifier := Faces.Finite.childFaces_0000
  masks := [1]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0}}
  complex_binding := by decide +kernel
  collapse := {point := 0
               steps := []
               checked := by decide +kernel}

def nerve_0001 : Data Cofaces.Table.row_0001.expanded where
  classifier := Faces.Finite.childFaces_0001
  masks := [1]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0}}
  complex_binding := by decide +kernel
  collapse := {point := 0
               steps := []
               checked := by decide +kernel}

def nerve_0002 : Data Cofaces.Table.row_0002.expanded where
  classifier := Faces.Finite.childFaces_0002
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0003 : Data Cofaces.Table.row_0003.expanded where
  classifier := Faces.Finite.childFaces_0003
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0004 : Data Cofaces.Table.row_0004.expanded where
  classifier := Faces.Finite.childFaces_0004
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0005 : Data Cofaces.Table.row_0005.expanded where
  classifier := Faces.Finite.childFaces_0005
  masks := [1,2,3,4,5,6,7,8,9,12,13]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{2,3},{0,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0006 : Data Cofaces.Table.row_0006.expanded where
  classifier := Faces.Finite.childFaces_0006
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,24,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{1,4},{0,1,4},{3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0007 : Data Cofaces.Table.row_0007.expanded where
  classifier := Faces.Finite.childFaces_0007
  masks := [1]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0}}
  complex_binding := by decide +kernel
  collapse := {point := 0
               steps := []
               checked := by decide +kernel}

def nerve_0008 : Data Cofaces.Table.row_0008.expanded where
  classifier := Faces.Finite.childFaces_0008
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0009 : Data Cofaces.Table.row_0009.expanded where
  classifier := Faces.Finite.childFaces_0009
  masks := [1,2,3,4,6,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0010 : Data Cofaces.Table.row_0010.expanded where
  classifier := Faces.Finite.childFaces_0010
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0011 : Data Cofaces.Table.row_0011.expanded where
  classifier := Faces.Finite.childFaces_0011
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0012 : Data Cofaces.Table.row_0012.expanded where
  classifier := Faces.Finite.childFaces_0012
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0013 : Data Cofaces.Table.row_0013.expanded where
  classifier := Faces.Finite.childFaces_0013
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0014 : Data Cofaces.Table.row_0014.expanded where
  classifier := Faces.Finite.childFaces_0014
  masks := [1]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0}}
  complex_binding := by decide +kernel
  collapse := {point := 0
               steps := []
               checked := by decide +kernel}

def nerve_0015 : Data Cofaces.Table.row_0015.expanded where
  classifier := Faces.Finite.childFaces_0015
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0016 : Data Cofaces.Table.row_0016.expanded where
  classifier := Faces.Finite.childFaces_0016
  masks := [1]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0}}
  complex_binding := by decide +kernel
  collapse := {point := 0
               steps := []
               checked := by decide +kernel}

def nerve_0017 : Data Cofaces.Table.row_0017.expanded where
  classifier := Faces.Finite.childFaces_0017
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0018 : Data Cofaces.Table.row_0018.expanded where
  classifier := Faces.Finite.childFaces_0018
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0019 : Data Cofaces.Table.row_0019.expanded where
  classifier := Faces.Finite.childFaces_0019
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0020 : Data Cofaces.Table.row_0020.expanded where
  classifier := Faces.Finite.childFaces_0020
  masks := [1]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0}}
  complex_binding := by decide +kernel
  collapse := {point := 0
               steps := []
               checked := by decide +kernel}

def nerve_0021 : Data Cofaces.Table.row_0021.expanded where
  classifier := Faces.Finite.childFaces_0021
  masks := [1]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0}}
  complex_binding := by decide +kernel
  collapse := {point := 0
               steps := []
               checked := by decide +kernel}

def nerve_0022 : Data Cofaces.Table.row_0022.expanded where
  classifier := Faces.Finite.childFaces_0022
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0023 : Data Cofaces.Table.row_0023.expanded where
  classifier := Faces.Finite.childFaces_0023
  masks := [1]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0}}
  complex_binding := by decide +kernel
  collapse := {point := 0
               steps := []
               checked := by decide +kernel}

def nerve_0024 : Data Cofaces.Table.row_0024.expanded where
  classifier := Faces.Finite.childFaces_0024
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0025 : Data Cofaces.Table.row_0025.expanded where
  classifier := Faces.Finite.childFaces_0025
  masks := [1,2,3,4,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0026 : Data Cofaces.Table.row_0026.expanded where
  classifier := Faces.Finite.childFaces_0026
  masks := [1]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0}}
  complex_binding := by decide +kernel
  collapse := {point := 0
               steps := []
               checked := by decide +kernel}

def nerve_0027 : Data Cofaces.Table.row_0027.expanded where
  classifier := Faces.Finite.childFaces_0027
  masks := [1,2,3,4,5,6,7,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0028 : Data Cofaces.Table.row_0028.expanded where
  classifier := Faces.Finite.childFaces_0028
  masks := [1]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0}}
  complex_binding := by decide +kernel
  collapse := {point := 0
               steps := []
               checked := by decide +kernel}

def nerve_0029 : Data Cofaces.Table.row_0029.expanded where
  classifier := Faces.Finite.childFaces_0029
  masks := [1,2,3,4,5,8,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(1,0),(0,2),(2,3)]
               checked := by decide +kernel}

def nerve_0030 : Data Cofaces.Table.row_0030.expanded where
  classifier := Faces.Finite.childFaces_0030
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0031 : Data Cofaces.Table.row_0031.expanded where
  classifier := Faces.Finite.childFaces_0031
  masks := [1,2,3,4,5,8,9,10,11,12,13,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,3),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0032 : Data Cofaces.Table.row_0032.expanded where
  classifier := Faces.Finite.childFaces_0032
  masks := [1]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0}}
  complex_binding := by decide +kernel
  collapse := {point := 0
               steps := []
               checked := by decide +kernel}

def nerve_0033 : Data Cofaces.Table.row_0033.expanded where
  classifier := Faces.Finite.childFaces_0033
  masks := [1,2,3,4,5,8,10]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{1,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(2,0),(0,1),(1,3)]
               checked := by decide +kernel}

def nerve_0034 : Data Cofaces.Table.row_0034.expanded where
  classifier := Faces.Finite.childFaces_0034
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0035 : Data Cofaces.Table.row_0035.expanded where
  classifier := Faces.Finite.childFaces_0035
  masks := [1,2,3,4,5,8,9,10,11,12,13,16,18,24,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{4},{1,4},{3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,3),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0036 : Data Cofaces.Table.row_0036.expanded where
  classifier := Faces.Finite.childFaces_0036
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0037 : Data Cofaces.Table.row_0037.expanded where
  classifier := Faces.Finite.childFaces_0037
  masks := [1,2,3,4,5,8,9,10,11,16,20]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{4},{2,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(1,0),(3,0),(0,2),(2,4)]
               checked := by decide +kernel}

def nerve_0038 : Data Cofaces.Table.row_0038.expanded where
  classifier := Faces.Finite.childFaces_0038
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0039 : Data Cofaces.Table.row_0039.expanded where
  classifier := Faces.Finite.childFaces_0039
  masks := [1,2,3,4,5,8,9,10,11,16,17,18,19,20,21,24,25,26,27,32,36,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{2,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,4),(1,3),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0040 : Data Cofaces.Table.row_0040.expanded where
  classifier := Faces.Finite.childFaces_0040
  masks := [1]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0}}
  complex_binding := by decide +kernel
  collapse := {point := 0
               steps := []
               checked := by decide +kernel}

def nerve_0041 : Data Cofaces.Table.row_0041.expanded where
  classifier := Faces.Finite.childFaces_0041
  masks := [1,2,3,4,6,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0042 : Data Cofaces.Table.row_0042.expanded where
  classifier := Faces.Finite.childFaces_0042
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0043 : Data Cofaces.Table.row_0043.expanded where
  classifier := Faces.Finite.childFaces_0043
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,18,20,22,24,26,28,30]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0044 : Data Cofaces.Table.row_0044.expanded where
  classifier := Faces.Finite.childFaces_0044
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0045 : Data Cofaces.Table.row_0045.expanded where
  classifier := Faces.Finite.childFaces_0045
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0046 : Data Cofaces.Table.row_0046.expanded where
  classifier := Faces.Finite.childFaces_0046
  masks := [1]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0}}
  complex_binding := by decide +kernel
  collapse := {point := 0
               steps := []
               checked := by decide +kernel}

def nerve_0047 : Data Cofaces.Table.row_0047.expanded where
  classifier := Faces.Finite.childFaces_0047
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0048 : Data Cofaces.Table.row_0048.expanded where
  classifier := Faces.Finite.childFaces_0048
  masks := [1,2,3,4,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0049 : Data Cofaces.Table.row_0049.expanded where
  classifier := Faces.Finite.childFaces_0049
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0050 : Data Cofaces.Table.row_0050.expanded where
  classifier := Faces.Finite.childFaces_0050
  masks := [1,2,3,4,6,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0051 : Data Cofaces.Table.row_0051.expanded where
  classifier := Faces.Finite.childFaces_0051
  masks := [1,2,3,4,5,6,7,8,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0052 : Data Cofaces.Table.row_0052.expanded where
  classifier := Faces.Finite.childFaces_0052
  masks := [1,2,3,4,5]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(1,0),(0,2)]
               checked := by decide +kernel}

def nerve_0053 : Data Cofaces.Table.row_0053.expanded where
  classifier := Faces.Finite.childFaces_0053
  masks := [1,2,3,4,5,6,7,8,10]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(2,1),(1,3)]
               checked := by decide +kernel}

def nerve_0054 : Data Cofaces.Table.row_0054.expanded where
  classifier := Faces.Finite.childFaces_0054
  masks := [1,2,3,4,5,6,7,8,10,16,17,18,19,20,21,22,23,24,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,4),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_0055 : Data Cofaces.Table.row_0055.expanded where
  classifier := Faces.Finite.childFaces_0055
  masks := [1,2,3,4,5,6,7,8,9,12,13,16,20,32,33,36,37,40,41,44,45,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{2,3},{0,2,3},{4},{2,4},{5},{0,5},{2,5},{0,2,5},{3,5},{0,3,5},{2,3,5},{0,2,3,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(1,2),(2,5),(3,5),(4,5)]
               checked := by decide +kernel}

def nerve_0056 : Data Cofaces.Table.row_0056.expanded where
  classifier := Faces.Finite.childFaces_0056
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,20,32,34,36,38,40,42,44,46,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{2,4},{5},{1,5},{2,5},{1,2,5},{3,5},{1,3,5},{2,3,5},{1,2,3,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,5),(3,5),(4,5)]
               checked := by decide +kernel}

def nerve_0057 : Data Cofaces.Table.row_0057.expanded where
  classifier := Faces.Finite.childFaces_0057
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,24,26,32,40,64,66,72,74,80,82,88,90,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{1,4},{3,4},{1,3,4},{5},{3,5},{6},{1,6},{3,6},{1,3,6},{4,6},{1,4,6},{3,4,6},{1,3,4,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,3),(2,3),(3,6),(4,6),(5,6)]
               checked := by decide +kernel}

def nerve_0058 : Data Cofaces.Table.row_0058.expanded where
  classifier := Faces.Finite.childFaces_0058
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0059 : Data Cofaces.Table.row_0059.expanded where
  classifier := Faces.Finite.childFaces_0059
  masks := [1,2,3,4,5]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(1,0),(0,2)]
               checked := by decide +kernel}

def nerve_0060 : Data Cofaces.Table.row_0060.expanded where
  classifier := Faces.Finite.childFaces_0060
  masks := [1,2,3,4,5,6,7,8,10]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(2,1),(1,3)]
               checked := by decide +kernel}

end RauzyN4.Coloured.Common.Cofaces.Nerves.Table

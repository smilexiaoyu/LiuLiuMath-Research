import RauzyN4.OriginalNerveCertificates
import RauzyN4.CofaceChildFaces13

noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.Nerves.Table
open Faces
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def nerve_0793 : Data Cofaces.Table.row_0793.expanded where
  classifier := Faces.Finite.childFaces_0793
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,24]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0794 : Data Cofaces.Table.row_0794.expanded where
  classifier := Faces.Finite.childFaces_0794
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,40,64,72,80,88,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{2,4},{3,4},{2,3,4},{5},{3,5},{6},{3,6},{4,6},{3,4,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,2),(2,3),(3,6),(4,6),(5,6)]
               checked := by decide +kernel}

def nerve_0795 : Data Cofaces.Table.row_0795.expanded where
  classifier := Faces.Finite.childFaces_0795
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,40,48,56,64,80,128,144,160,176,192,208]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,3,4},{5},{3,5},{4,5},{3,4,5},{6},{4,6},{7},{4,7},{5,7},{4,5,7},{6,7},{4,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,2),(2,3),(3,4),(4,7),(5,7),(6,7)]
               checked := by decide +kernel}

def nerve_0796 : Data Cofaces.Table.row_0796.expanded where
  classifier := Faces.Finite.childFaces_0796
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,24,32,40,48,56]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{3,4},{5},{3,5},{4,5},{3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0797 : Data Cofaces.Table.row_0797.expanded where
  classifier := Faces.Finite.childFaces_0797
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,24]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0798 : Data Cofaces.Table.row_0798.expanded where
  classifier := Faces.Finite.childFaces_0798
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,40,48,56,64,80,128,144,160,176,192,208]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,3,4},{5},{3,5},{4,5},{3,4,5},{6},{4,6},{7},{4,7},{5,7},{4,5,7},{6,7},{4,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,2),(2,3),(3,4),(4,7),(5,7),(6,7)]
               checked := by decide +kernel}

def nerve_0799 : Data Cofaces.Table.row_0799.expanded where
  classifier := Faces.Finite.childFaces_0799
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,24,32,40,48,56]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{3,4},{5},{3,5},{4,5},{3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0800 : Data Cofaces.Table.row_0800.expanded where
  classifier := Faces.Finite.childFaces_0800
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,48,64,80,96,112]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,3,4},{5},{4,5},{6},{4,6},{5,6},{4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0801 : Data Cofaces.Table.row_0801.expanded where
  classifier := Faces.Finite.childFaces_0801
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,24]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0802 : Data Cofaces.Table.row_0802.expanded where
  classifier := Faces.Finite.childFaces_0802
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,48]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,3,4},{5},{4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0803 : Data Cofaces.Table.row_0803.expanded where
  classifier := Faces.Finite.childFaces_0803
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,40,48,56,64,80,128,144,160,176,192,208]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,3,4},{5},{3,5},{4,5},{3,4,5},{6},{4,6},{7},{4,7},{5,7},{4,5,7},{6,7},{4,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,2),(2,3),(3,4),(4,7),(5,7),(6,7)]
               checked := by decide +kernel}

def nerve_0804 : Data Cofaces.Table.row_0804.expanded where
  classifier := Faces.Finite.childFaces_0804
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,80,96,112,128,160,256,288,320,352,384,416]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{2,3,5},{0,2,3,5},{1,2,3,5},{0,1,2,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{0,2,4,5},{1,2,4,5},{0,1,2,4,5},{3,4,5},{0,3,4,5},{1,3,4,5},{0,1,3,4,5},{2,3,4,5},{0,2,3,4,5},{1,2,3,4,5},{0,1,2,3,4,5},{6},{4,6},{5,6},{4,5,6},{7},{5,7},{8},{5,8},{6,8},{5,6,8},{7,8},{5,7,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5),(5,8),(6,8),(7,8)]
               checked := by decide +kernel}

def nerve_0805 : Data Cofaces.Table.row_0805.expanded where
  classifier := Faces.Finite.childFaces_0805
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0806 : Data Cofaces.Table.row_0806.expanded where
  classifier := Faces.Finite.childFaces_0806
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0807 : Data Cofaces.Table.row_0807.expanded where
  classifier := Faces.Finite.childFaces_0807
  masks := [1,2,4,5,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,2),(1,2)]
               checked := by decide +kernel}

def nerve_0808 : Data Cofaces.Table.row_0808.expanded where
  classifier := Faces.Finite.childFaces_0808
  masks := [1,2,4,5,8,9,10,12,13]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_0809 : Data Cofaces.Table.row_0809.expanded where
  classifier := Faces.Finite.childFaces_0809
  masks := [1,2,3,4,5,8,9,10,11,12,13]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,3),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_0810 : Data Cofaces.Table.row_0810.expanded where
  classifier := Faces.Finite.childFaces_0810
  masks := [1,2,3,4,5,8,9,10,11,16,17,18,19,20,21,24,25,26,27]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,4),(1,3),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_0811 : Data Cofaces.Table.row_0811.expanded where
  classifier := Faces.Finite.childFaces_0811
  masks := [1,2,4,6,8,9,10,12,14,16,17,20,24,25,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{0,4},{2,4},{3,4},{0,3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,3),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0812 : Data Cofaces.Table.row_0812.expanded where
  classifier := Faces.Finite.childFaces_0812
  masks := [1,2,4,5,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,2),(1,2)]
               checked := by decide +kernel}

def nerve_0813 : Data Cofaces.Table.row_0813.expanded where
  classifier := Faces.Finite.childFaces_0813
  masks := [1,2,3,4,5,8,9,10,11,12,13]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,3),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_0814 : Data Cofaces.Table.row_0814.expanded where
  classifier := Faces.Finite.childFaces_0814
  masks := [1,2,3,4,5,6,7,8,16,18,20,22,32,36,40,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{1,4},{2,4},{1,2,4},{5},{2,5},{3,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,4),(3,5),(4,5)]
               checked := by decide +kernel}

def nerve_0815 : Data Cofaces.Table.row_0815.expanded where
  classifier := Faces.Finite.childFaces_0815
  masks := [1,2,4,6,8,9,10,12,14,16,17,32,33,36,40,41,44,64,65,72,73,80,81,96,97,104,105]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{0,4},{5},{0,5},{2,5},{3,5},{0,3,5},{2,3,5},{6},{0,6},{3,6},{0,3,6},{4,6},{0,4,6},{5,6},{0,5,6},{3,5,6},{0,3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,6),(1,2),(2,3),(3,5),(4,6),(5,6)]
               checked := by decide +kernel}

def nerve_0816 : Data Cofaces.Table.row_0816.expanded where
  classifier := Faces.Finite.childFaces_0816
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0817 : Data Cofaces.Table.row_0817.expanded where
  classifier := Faces.Finite.childFaces_0817
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0818 : Data Cofaces.Table.row_0818.expanded where
  classifier := Faces.Finite.childFaces_0818
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0819 : Data Cofaces.Table.row_0819.expanded where
  classifier := Faces.Finite.childFaces_0819
  masks := [1,2,4,6,8,9,16,17,20,24,25]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{4},{0,4},{2,4},{3,4},{0,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,3),(1,2),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_0820 : Data Cofaces.Table.row_0820.expanded where
  classifier := Faces.Finite.childFaces_0820
  masks := [1,2,4,5,8,10,16,17,20,21,32,33,36,37,40,48,49,52,53]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{0,4},{2,4},{0,2,4},{5},{0,5},{2,5},{0,2,5},{3,5},{4,5},{0,4,5},{2,4,5},{0,2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(1,3),(2,4),(3,5),(4,5)]
               checked := by decide +kernel}

def nerve_0821 : Data Cofaces.Table.row_0821.expanded where
  classifier := Faces.Finite.childFaces_0821
  masks := [1,2,4,6,8,9,10,12,14,16,17,24,25,32,33,36,40,41,44,48,49,56,57]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{0,4},{3,4},{0,3,4},{5},{0,5},{2,5},{3,5},{0,3,5},{2,3,5},{4,5},{0,4,5},{3,4,5},{0,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,3),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0822 : Data Cofaces.Table.row_0822.expanded where
  classifier := Faces.Finite.childFaces_0822
  masks := [1,2,4,5,8,10,16,17,18,20,21,24,26,32,33,36,37,40,48,49,52,53,56]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{0,4},{1,4},{2,4},{0,2,4},{3,4},{1,3,4},{5},{0,5},{2,5},{0,2,5},{3,5},{4,5},{0,4,5},{2,4,5},{0,2,4,5},{3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(1,3),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0823 : Data Cofaces.Table.row_0823.expanded where
  classifier := Faces.Finite.childFaces_0823
  masks := [1,2,4,5,8,10,16,17,18,20,21,24,26,32,33,36,37,48,49,52,53,64,65,68,69,72,80,81,84,85,88,96,97,100,101,112,113,116,117]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{0,4},{1,4},{2,4},{0,2,4},{3,4},{1,3,4},{5},{0,5},{2,5},{0,2,5},{4,5},{0,4,5},{2,4,5},{0,2,4,5},{6},{0,6},{2,6},{0,2,6},{3,6},{4,6},{0,4,6},{2,4,6},{0,2,4,6},{3,4,6},{5,6},{0,5,6},{2,5,6},{0,2,5,6},{4,5,6},{0,4,5,6},{2,4,5,6},{0,2,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,2),(1,3),(2,4),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0824 : Data Cofaces.Table.row_0824.expanded where
  classifier := Faces.Finite.childFaces_0824
  masks := [1,2,4,5,8,9,10,12,13]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_0825 : Data Cofaces.Table.row_0825.expanded where
  classifier := Faces.Finite.childFaces_0825
  masks := [1,2,3,4,8,9,10,11,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_0826 : Data Cofaces.Table.row_0826.expanded where
  classifier := Faces.Finite.childFaces_0826
  masks := [1,2,3,4,8,9,10,11,16,17,18,19,20,24,25,26,27]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_0827 : Data Cofaces.Table.row_0827.expanded where
  classifier := Faces.Finite.childFaces_0827
  masks := [1,2,3,4,5,8,9,10,11,16,17,18,19,20,21,24,25,26,27]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,4),(1,3),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_0828 : Data Cofaces.Table.row_0828.expanded where
  classifier := Faces.Finite.childFaces_0828
  masks := [1,2,3,4,5,6,7,8,9,16,17,18,19,20,21,22,23,24,25]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,4),(1,2),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_0829 : Data Cofaces.Table.row_0829.expanded where
  classifier := Faces.Finite.childFaces_0829
  masks := [1,2,3,4,5,6,7,8,9,16,17,18,19,20,21,22,23,32,33,34,35,36,37,38,39,40,41,48,49,50,51,52,53,54,55]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{0,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{0,2,4,5},{1,2,4,5},{0,1,2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,5),(1,2),(2,4),(3,5),(4,5)]
               checked := by decide +kernel}

def nerve_0830 : Data Cofaces.Table.row_0830.expanded where
  classifier := Faces.Finite.childFaces_0830
  masks := [1,2,3,4,8,16,18,24,32,36,40,48,56]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{4},{1,4},{3,4},{5},{2,5},{3,5},{4,5},{3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,4),(2,5),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0831 : Data Cofaces.Table.row_0831.expanded where
  classifier := Faces.Finite.childFaces_0831
  masks := [1,2,4,5,8,16,18,32,34,36,48,50,64,66,72,80,82,96,98,112,114]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{4},{1,4},{5},{1,5},{2,5},{4,5},{1,4,5},{6},{1,6},{3,6},{4,6},{1,4,6},{5,6},{1,5,6},{4,5,6},{1,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,2),(1,4),(2,5),(3,6),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0832 : Data Cofaces.Table.row_0832.expanded where
  classifier := Faces.Finite.childFaces_0832
  masks := [1,2,3,4,5,6,7,8,16,20,32,34,36,38,48,52,64,68,72,80,84,96,100,112,116]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{2,4},{5},{1,5},{2,5},{1,2,5},{4,5},{2,4,5},{6},{2,6},{3,6},{4,6},{2,4,6},{5,6},{2,5,6},{4,5,6},{2,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,2),(2,4),(3,6),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0833 : Data Cofaces.Table.row_0833.expanded where
  classifier := Faces.Finite.childFaces_0833
  masks := [1,2,4,5,8,9,10,12,13,16,32,34,36,40,42,44,64,66,72,74,80,96,98,104,106]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3},{4},{5},{1,5},{2,5},{3,5},{1,3,5},{2,3,5},{6},{1,6},{3,6},{1,3,6},{4,6},{5,6},{1,5,6},{3,5,6},{1,3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,2),(1,3),(2,3),(3,5),(4,6),(5,6)]
               checked := by decide +kernel}

def nerve_0834 : Data Cofaces.Table.row_0834.expanded where
  classifier := Faces.Finite.childFaces_0834
  masks := [1,2,4,5,8,9,10,12,13,16,32,34,40,42,64,66,68,72,74,76,96,98,104,106,128,130,136,138,144,160,162,168,170,192,194,200,202,224,226,232,234]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3},{4},{5},{1,5},{3,5},{1,3,5},{6},{1,6},{2,6},{3,6},{1,3,6},{2,3,6},{5,6},{1,5,6},{3,5,6},{1,3,5,6},{7},{1,7},{3,7},{1,3,7},{4,7},{5,7},{1,5,7},{3,5,7},{1,3,5,7},{6,7},{1,6,7},{3,6,7},{1,3,6,7},{5,6,7},{1,5,6,7},{3,5,6,7},{1,3,5,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,2),(1,3),(2,3),(3,5),(4,7),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0835 : Data Cofaces.Table.row_0835.expanded where
  classifier := Faces.Finite.childFaces_0835
  masks := [1,2,4,6,8,9,16,17,32,33,36,48,49,64,65,72,73,80,81,96,97,112,113]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{4},{0,4},{5},{0,5},{2,5},{4,5},{0,4,5},{6},{0,6},{3,6},{0,3,6},{4,6},{0,4,6},{5,6},{0,5,6},{4,5,6},{0,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,6),(1,2),(2,5),(3,6),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0836 : Data Cofaces.Table.row_0836.expanded where
  classifier := Faces.Finite.childFaces_0836
  masks := [1,2,4,5,8,10,16,17,32,33,36,37,64,65,68,69,72,96,97,100,101,128,129,132,133,144,145,160,161,164,165,192,193,196,197,224,225,228,229]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{0,4},{5},{0,5},{2,5},{0,2,5},{6},{0,6},{2,6},{0,2,6},{3,6},{5,6},{0,5,6},{2,5,6},{0,2,5,6},{7},{0,7},{2,7},{0,2,7},{4,7},{0,4,7},{5,7},{0,5,7},{2,5,7},{0,2,5,7},{6,7},{0,6,7},{2,6,7},{0,2,6,7},{5,6,7},{0,5,6,7},{2,5,6,7},{0,2,5,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,7),(1,3),(2,5),(3,6),(4,7),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0837 : Data Cofaces.Table.row_0837.expanded where
  classifier := Faces.Finite.childFaces_0837
  masks := [1,2,4,6,8,9,10,12,14,16,17,32,33,40,41,64,65,68,72,73,76,96,97,104,105,128,129,136,137,144,145,160,161,168,169,192,193,200,201,224,225,232,233]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{0,4},{5},{0,5},{3,5},{0,3,5},{6},{0,6},{2,6},{3,6},{0,3,6},{2,3,6},{5,6},{0,5,6},{3,5,6},{0,3,5,6},{7},{0,7},{3,7},{0,3,7},{4,7},{0,4,7},{5,7},{0,5,7},{3,5,7},{0,3,5,7},{6,7},{0,6,7},{3,6,7},{0,3,6,7},{5,6,7},{0,5,6,7},{3,5,6,7},{0,3,5,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,7),(1,2),(2,3),(3,5),(4,7),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0838 : Data Cofaces.Table.row_0838.expanded where
  classifier := Faces.Finite.childFaces_0838
  masks := [1,2,4,5,8,10,16,17,18,20,21,24,26,32,33,64,65,68,69,72,80,81,84,85,88,128,129,132,133,144,145,148,149,160,161,192,193,196,197,208,209,212,213]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{0,4},{1,4},{2,4},{0,2,4},{3,4},{1,3,4},{5},{0,5},{6},{0,6},{2,6},{0,2,6},{3,6},{4,6},{0,4,6},{2,4,6},{0,2,4,6},{3,4,6},{7},{0,7},{2,7},{0,2,7},{4,7},{0,4,7},{2,4,7},{0,2,4,7},{5,7},{0,5,7},{6,7},{0,6,7},{2,6,7},{0,2,6,7},{4,6,7},{0,4,6,7},{2,4,6,7},{0,2,4,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,7),(1,3),(2,4),(3,4),(4,6),(5,7),(6,7)]
               checked := by decide +kernel}

def nerve_0839 : Data Cofaces.Table.row_0839.expanded where
  classifier := Faces.Finite.childFaces_0839
  masks := [1,2,4,5,8,10,16,17,18,20,21,24,26,32,33,64,65,68,69,80,81,84,85,128,129,132,133,136,144,145,148,149,152,192,193,196,197,208,209,212,213,256,257,260,261,272,273,276,277,288,289,320,321,324,325,336,337,340,341,384,385,388,389,400,401,404,405,448,449,452,453,464,465,468,469]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{0,4},{1,4},{2,4},{0,2,4},{3,4},{1,3,4},{5},{0,5},{6},{0,6},{2,6},{0,2,6},{4,6},{0,4,6},{2,4,6},{0,2,4,6},{7},{0,7},{2,7},{0,2,7},{3,7},{4,7},{0,4,7},{2,4,7},{0,2,4,7},{3,4,7},{6,7},{0,6,7},{2,6,7},{0,2,6,7},{4,6,7},{0,4,6,7},{2,4,6,7},{0,2,4,6,7},{8},{0,8},{2,8},{0,2,8},{4,8},{0,4,8},{2,4,8},{0,2,4,8},{5,8},{0,5,8},{6,8},{0,6,8},{2,6,8},{0,2,6,8},{4,6,8},{0,4,6,8},{2,4,6,8},{0,2,4,6,8},{7,8},{0,7,8},{2,7,8},{0,2,7,8},{4,7,8},{0,4,7,8},{2,4,7,8},{0,2,4,7,8},{6,7,8},{0,6,7,8},{2,6,7,8},{0,2,6,7,8},{4,6,7,8},{0,4,6,7,8},{2,4,6,7,8},{0,2,4,6,7,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,8),(1,3),(2,4),(3,4),(4,6),(5,8),(6,7),(7,8)]
               checked := by decide +kernel}

def nerve_0840 : Data Cofaces.Table.row_0840.expanded where
  classifier := Faces.Finite.childFaces_0840
  masks := [1,2,4,5,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,2),(1,2)]
               checked := by decide +kernel}

def nerve_0841 : Data Cofaces.Table.row_0841.expanded where
  classifier := Faces.Finite.childFaces_0841
  masks := [1,2,4,6,8,9,10,12,14,16,17,18,20,22,24,25,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{0,4},{1,4},{2,4},{1,2,4},{3,4},{0,3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{1,3,5},{2,3,5},{1,2,3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{1,3,4,5},{2,3,4,5},{1,2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,3),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0842 : Data Cofaces.Table.row_0842.expanded where
  classifier := Faces.Finite.childFaces_0842
  masks := [1,2,3,4,8,9,10,11,16,18,20,24,26,32,33,40,41]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{1,4},{2,4},{3,4},{1,3,4},{5},{0,5},{3,5},{0,3,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,3),(1,3),(2,4),(4,3),(3,5)]
               checked := by decide +kernel}

def nerve_0843 : Data Cofaces.Table.row_0843.expanded where
  classifier := Faces.Finite.childFaces_0843
  masks := [1,2,3,4,8,12,16,17,18,19,32,34,36,40,44,48,50,64,66,68,72,76,80,82,96,98,100,104,108,112,114,128,129,144,145,192,208,256,260,264,268,272,288,292,296,300,320,324,328,332,336,352,356,360,364,384,400,448,464]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{0,4},{1,4},{0,1,4},{5},{1,5},{2,5},{3,5},{2,3,5},{4,5},{1,4,5},{6},{1,6},{2,6},{3,6},{2,3,6},{4,6},{1,4,6},{5,6},{1,5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{1,4,5,6},{7},{0,7},{4,7},{0,4,7},{6,7},{4,6,7},{8},{2,8},{3,8},{2,3,8},{4,8},{5,8},{2,5,8},{3,5,8},{2,3,5,8},{6,8},{2,6,8},{3,6,8},{2,3,6,8},{4,6,8},{5,6,8},{2,5,6,8},{3,5,6,8},{2,3,5,6,8},{7,8},{4,7,8},{6,7,8},{4,6,7,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,4),(1,4),(2,3),(3,5),(4,6),(5,6),(6,7),(7,8)]
               checked := by decide +kernel}

def nerve_0844 : Data Cofaces.Table.row_0844.expanded where
  classifier := Faces.Finite.childFaces_0844
  masks := [1,2,4,5,6,8,9,12,13]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{0,3},{2,3},{0,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0845 : Data Cofaces.Table.row_0845.expanded where
  classifier := Faces.Finite.childFaces_0845
  masks := [1,2,4,6,8,9,10,12,14,16,20,32,33,40,41,64,68,80,84]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{2,4},{5},{0,5},{3,5},{0,3,5},{6},{2,6},{4,6},{2,4,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,3),(1,2),(4,2),(5,3),(3,2),(2,6)]
               checked := by decide +kernel}

def nerve_0846 : Data Cofaces.Table.row_0846.expanded where
  classifier := Faces.Finite.childFaces_0846
  masks := [1,2,4,8,9,10,16,18,20,24,26,32,33,40,41]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{3},{0,3},{1,3},{4},{1,4},{2,4},{3,4},{1,3,4},{5},{0,5},{3,5},{0,3,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,3),(1,3),(2,4),(4,3),(3,5)]
               checked := by decide +kernel}

def nerve_0847 : Data Cofaces.Table.row_0847.expanded where
  classifier := Faces.Finite.childFaces_0847
  masks := [1,2,4,8,9,10,16,18,20,24,26,32,33,40,41,48,56,64,68,72,80,84,88,96,104,112,120]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{3},{0,3},{1,3},{4},{1,4},{2,4},{3,4},{1,3,4},{5},{0,5},{3,5},{0,3,5},{4,5},{3,4,5},{6},{2,6},{3,6},{4,6},{2,4,6},{3,4,6},{5,6},{3,5,6},{4,5,6},{3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,3),(1,3),(2,4),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0848 : Data Cofaces.Table.row_0848.expanded where
  classifier := Faces.Finite.childFaces_0848
  masks := [1,2,4,8,12,16,17,18,32,34,36,40,44,48,50,64,66,68,72,76,80,82,96,98,100,104,108,112,114,128,129,144,145,192,208,256,260,264,268,272,288,292,296,300,320,324,328,332,336,352,356,360,364,384,400,448,464]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{3},{2,3},{4},{0,4},{1,4},{5},{1,5},{2,5},{3,5},{2,3,5},{4,5},{1,4,5},{6},{1,6},{2,6},{3,6},{2,3,6},{4,6},{1,4,6},{5,6},{1,5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{1,4,5,6},{7},{0,7},{4,7},{0,4,7},{6,7},{4,6,7},{8},{2,8},{3,8},{2,3,8},{4,8},{5,8},{2,5,8},{3,5,8},{2,3,5,8},{6,8},{2,6,8},{3,6,8},{2,3,6,8},{4,6,8},{5,6,8},{2,5,6,8},{3,5,6,8},{2,3,5,6,8},{7,8},{4,7,8},{6,7,8},{4,6,7,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,4),(1,4),(2,3),(3,5),(4,6),(5,6),(6,7),(7,8)]
               checked := by decide +kernel}

def nerve_0849 : Data Cofaces.Table.row_0849.expanded where
  classifier := Faces.Finite.childFaces_0849
  masks := [1,2,4,8,9,12,16,18,20,24,28,32,36,64,65,72,73,128,132,160,164]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{3},{0,3},{2,3},{4},{1,4},{2,4},{3,4},{2,3,4},{5},{2,5},{6},{0,6},{3,6},{0,3,6},{7},{2,7},{5,7},{2,5,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,3),(1,4),(4,2),(5,2),(6,3),(3,2),(2,7)]
               checked := by decide +kernel}

def nerve_0850 : Data Cofaces.Table.row_0850.expanded where
  classifier := Faces.Finite.childFaces_0850
  masks := [1,2,4,6,8,16,17,24,32,34,36,38,40,48,56,64,66,68,70,72,80,88,96,98,100,102,104,112,120,128,136,256,257,272,273,320,336,512,514,516,518,528,544,546,548,550,576,578,580,582,592,608,610,612,614,768,784,832,848,1024,1032,1152,1160]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{4},{0,4},{3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{4,5},{3,4,5},{6},{1,6},{2,6},{1,2,6},{3,6},{4,6},{3,4,6},{5,6},{1,5,6},{2,5,6},{1,2,5,6},{3,5,6},{4,5,6},{3,4,5,6},{7},{3,7},{8},{0,8},{4,8},{0,4,8},{6,8},{4,6,8},{9},{1,9},{2,9},{1,2,9},{4,9},{5,9},{1,5,9},{2,5,9},{1,2,5,9},{6,9},{1,6,9},{2,6,9},{1,2,6,9},{4,6,9},{5,6,9},{1,5,6,9},{2,5,6,9},{1,2,5,6,9},{8,9},{4,8,9},{6,8,9},{4,6,8,9},{10},{3,10},{7,10},{3,7,10}}
  complex_binding := by decide +kernel
  collapse := {point := 10
               steps := [(0,4),(1,2),(2,5),(4,6),(5,6),(7,3),(8,6),(9,6),(6,3),(3,10)]
               checked := by decide +kernel}

def nerve_0851 : Data Cofaces.Table.row_0851.expanded where
  classifier := Faces.Finite.childFaces_0851
  masks := [1,2,4,8,10,16,17,18,24,26,32,34,36,40,42,48,50,56,58,64,72,128,129,144,145,256,264,320,328]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{3},{1,3},{4},{0,4},{1,4},{3,4},{1,3,4},{5},{1,5},{2,5},{3,5},{1,3,5},{4,5},{1,4,5},{3,4,5},{1,3,4,5},{6},{3,6},{7},{0,7},{4,7},{0,4,7},{8},{3,8},{6,8},{3,6,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,4),(1,3),(2,5),(5,3),(6,3),(7,4),(4,3),(3,8)]
               checked := by decide +kernel}

def nerve_0852 : Data Cofaces.Table.row_0852.expanded where
  classifier := Faces.Finite.childFaces_0852
  masks := [1,2,4,8,10,16,17,18,24,26,32,34,36,40,42,48,50,56,58,64,72,128,129,144,145,160,176,256,260,272,288,292,304,384,400,416,432,512,520,576,584]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{3},{1,3},{4},{0,4},{1,4},{3,4},{1,3,4},{5},{1,5},{2,5},{3,5},{1,3,5},{4,5},{1,4,5},{3,4,5},{1,3,4,5},{6},{3,6},{7},{0,7},{4,7},{0,4,7},{5,7},{4,5,7},{8},{2,8},{4,8},{5,8},{2,5,8},{4,5,8},{7,8},{4,7,8},{5,7,8},{4,5,7,8},{9},{3,9},{6,9},{3,6,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,4),(1,3),(2,5),(4,5),(6,3),(7,5),(8,5),(5,3),(3,9)]
               checked := by decide +kernel}

def nerve_0853 : Data Cofaces.Table.row_0853.expanded where
  classifier := Faces.Finite.childFaces_0853
  masks := [1,2,4,8,12,16,18,32,33,34,48,50,64,66,68,72,76,80,82,96,98,112,114,128,130,132,136,140,144,146,160,162,176,178,192,194,196,200,204,208,210,224,226,240,242,256,272,512,513,544,545,640,672,1024,1028,1032,1036,1056,1088,1092,1096,1100,1152,1156,1160,1164,1184,1216,1220,1224,1228,1536,1568,1664,1696,2048,2064,2304,2320]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{3},{2,3},{4},{1,4},{5},{0,5},{1,5},{4,5},{1,4,5},{6},{1,6},{2,6},{3,6},{2,3,6},{4,6},{1,4,6},{5,6},{1,5,6},{4,5,6},{1,4,5,6},{7},{1,7},{2,7},{3,7},{2,3,7},{4,7},{1,4,7},{5,7},{1,5,7},{4,5,7},{1,4,5,7},{6,7},{1,6,7},{2,6,7},{3,6,7},{2,3,6,7},{4,6,7},{1,4,6,7},{5,6,7},{1,5,6,7},{4,5,6,7},{1,4,5,6,7},{8},{4,8},{9},{0,9},{5,9},{0,5,9},{7,9},{5,7,9},{10},{2,10},{3,10},{2,3,10},{5,10},{6,10},{2,6,10},{3,6,10},{2,3,6,10},{7,10},{2,7,10},{3,7,10},{2,3,7,10},{5,7,10},{6,7,10},{2,6,7,10},{3,6,7,10},{2,3,6,7,10},{9,10},{5,9,10},{7,9,10},{5,7,9,10},{11},{4,11},{8,11},{4,8,11}}
  complex_binding := by decide +kernel
  collapse := {point := 11
               steps := [(0,5),(1,4),(2,3),(3,6),(5,7),(6,7),(8,4),(9,7),(10,7),(7,4),(4,11)]
               checked := by decide +kernel}

end RauzyN4.Coloured.Common.Cofaces.Nerves.Table

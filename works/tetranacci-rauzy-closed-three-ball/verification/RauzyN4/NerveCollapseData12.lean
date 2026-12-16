import RauzyN4.OriginalNerveCertificates
import RauzyN4.CofaceChildFaces12

noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.Nerves.Table
open Faces
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def nerve_0732 : Data Cofaces.Table.row_0732.expanded where
  classifier := Faces.Finite.childFaces_0732
  masks := [1,2,3,4,5,6,7,8,16,17,18,19,20,21,22,23,24]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_0733 : Data Cofaces.Table.row_0733.expanded where
  classifier := Faces.Finite.childFaces_0733
  masks := [1,2,3,4,8,9,10,11,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_0734 : Data Cofaces.Table.row_0734.expanded where
  classifier := Faces.Finite.childFaces_0734
  masks := [1,2,3,4,8,9,10,11,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_0735 : Data Cofaces.Table.row_0735.expanded where
  classifier := Faces.Finite.childFaces_0735
  masks := [1,2,3,4,5,6,7,8,16,17,18,19,20,21,22,23,24]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_0736 : Data Cofaces.Table.row_0736.expanded where
  classifier := Faces.Finite.childFaces_0736
  masks := [1,2,3,4,5,6,7,8,16,17,18,19,20,21,22,23,24]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_0737 : Data Cofaces.Table.row_0737.expanded where
  classifier := Faces.Finite.childFaces_0737
  masks := [1,2,3,4,5,6,7,8,16,17,18,19,20,21,22,23,24]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_0738 : Data Cofaces.Table.row_0738.expanded where
  classifier := Faces.Finite.childFaces_0738
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{2,3,5},{0,2,3,5},{1,2,3,5},{0,1,2,3,5},{4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,3),(3,5),(4,5)]
               checked := by decide +kernel}

def nerve_0739 : Data Cofaces.Table.row_0739.expanded where
  classifier := Faces.Finite.childFaces_0739
  masks := [1,2,4,5,6,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0740 : Data Cofaces.Table.row_0740.expanded where
  classifier := Faces.Finite.childFaces_0740
  masks := [1,2,3,4,8,9,10,11,12,16,17,20,24,25,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{0,4},{2,4},{3,4},{0,3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,3),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0741 : Data Cofaces.Table.row_0741.expanded where
  classifier := Faces.Finite.childFaces_0741
  masks := [1,2,4,6,8,9,10,12,14,16,17,18,20,22,24,25,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{0,4},{1,4},{2,4},{1,2,4},{3,4},{0,3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{1,3,5},{2,3,5},{1,2,3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{1,3,4,5},{2,3,4,5},{1,2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,3),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0742 : Data Cofaces.Table.row_0742.expanded where
  classifier := Faces.Finite.childFaces_0742
  masks := [1,2,3,4,8,12,16,17,18,19,20,24,28,32,33,34,35,36,40,44,48,49,50,51,52,56,60,64,65,68,72,76,80,84,88,92,96,97,100,104,108,112,116,120,124]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{2,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{2,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{0,6},{2,6},{3,6},{2,3,6},{4,6},{2,4,6},{3,4,6},{2,3,4,6},{5,6},{0,5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{2,4,5,6},{3,4,5,6},{2,3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,5),(1,4),(2,3),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0743 : Data Cofaces.Table.row_0743.expanded where
  classifier := Faces.Finite.childFaces_0743
  masks := [1,2,3,4,8,9,10,11,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0744 : Data Cofaces.Table.row_0744.expanded where
  classifier := Faces.Finite.childFaces_0744
  masks := [1,2,3,4,8,9,10,11,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0745 : Data Cofaces.Table.row_0745.expanded where
  classifier := Faces.Finite.childFaces_0745
  masks := [1,2,3,4,5,6,7,8,16,17,18,19,20,21,22,23,24,32,40,48,56]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{5},{3,5},{4,5},{3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0746 : Data Cofaces.Table.row_0746.expanded where
  classifier := Faces.Finite.childFaces_0746
  masks := [1,2,3,4,8,9,10,11,12,16,17,20,24,25,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{0,4},{2,4},{3,4},{0,3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,3),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0747 : Data Cofaces.Table.row_0747.expanded where
  classifier := Faces.Finite.childFaces_0747
  masks := [1,2,3,4,8,9,10,11,12,16,18,20,24,26,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{1,4},{2,4},{3,4},{1,3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0748 : Data Cofaces.Table.row_0748.expanded where
  classifier := Faces.Finite.childFaces_0748
  masks := [1,2,3,4,5,6,7,8,16,17,18,19,20,21,22,23,24,32,34,40,48,50,56]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{5},{1,5},{3,5},{4,5},{1,4,5},{3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,4),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0749 : Data Cofaces.Table.row_0749.expanded where
  classifier := Faces.Finite.childFaces_0749
  masks := [1,2,3,4,5,6,7,8,16,17,18,19,20,21,22,23,24,32,33,40,48,49,56]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{5},{0,5},{3,5},{4,5},{0,4,5},{3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,4),(1,2),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0750 : Data Cofaces.Table.row_0750.expanded where
  classifier := Faces.Finite.childFaces_0750
  masks := [1,2,3,4,5,6,7,8,16,17,18,19,20,21,22,23,24,32,34,40,48,50,56]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{5},{1,5},{3,5},{4,5},{1,4,5},{3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,4),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0751 : Data Cofaces.Table.row_0751.expanded where
  classifier := Faces.Finite.childFaces_0751
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,64,66,80,96,98,112]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{2,3,5},{0,2,3,5},{1,2,3,5},{0,1,2,3,5},{4,5},{6},{1,6},{4,6},{5,6},{1,5,6},{4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,5),(2,3),(3,5),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0752 : Data Cofaces.Table.row_0752.expanded where
  classifier := Faces.Finite.childFaces_0752
  masks := [1,2,3,4,8,12,16,17,18,19,20,24,28,32,33,34,35,36,40,44,48,49,50,51,52,56,60,64,68,72,76,80,84,88,92,96,100,104,108,112,116,120,124]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{2,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{2,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{2,6},{3,6},{2,3,6},{4,6},{2,4,6},{3,4,6},{2,3,4,6},{5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{2,4,5,6},{3,4,5,6},{2,3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,4),(2,3),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0753 : Data Cofaces.Table.row_0753.expanded where
  classifier := Faces.Finite.childFaces_0753
  masks := [1,2,3,4,8,12,16,17,18,19,20,24,28,32,33,34,35,36,40,44,48,49,50,51,52,56,60,64,68,72,76,80,84,88,92,96,100,104,108,112,116,120,124]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{2,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{2,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{2,6},{3,6},{2,3,6},{4,6},{2,4,6},{3,4,6},{2,3,4,6},{5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{2,4,5,6},{3,4,5,6},{2,3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,4),(2,3),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0754 : Data Cofaces.Table.row_0754.expanded where
  classifier := Faces.Finite.childFaces_0754
  masks := [1,2,3,4,5,6,7,8,16,24,32,33,34,35,36,37,38,39,40,48,56,64,65,66,67,68,69,70,71,72,80,88,96,97,98,99,100,101,102,103,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{4,5},{3,4,5},{6},{0,6},{1,6},{0,1,6},{2,6},{0,2,6},{1,2,6},{0,1,2,6},{3,6},{4,6},{3,4,6},{5,6},{0,5,6},{1,5,6},{0,1,5,6},{2,5,6},{0,2,5,6},{1,2,5,6},{0,1,2,5,6},{3,5,6},{4,5,6},{3,4,5,6},{7},{3,7},{4,7},{3,4,7},{5,7},{3,5,7},{4,5,7},{3,4,5,7},{6,7},{3,6,7},{4,6,7},{3,4,6,7},{5,6,7},{3,5,6,7},{4,5,6,7},{3,4,5,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,2),(2,5),(3,4),(4,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0755 : Data Cofaces.Table.row_0755.expanded where
  classifier := Faces.Finite.childFaces_0755
  masks := [1,2,3,4,8,12,16,17,18,19,20,24,28,32,33,34,35,36,40,44,48,49,50,51,52,56,60,64,65,68,72,76,80,84,88,92,96,97,100,104,108,112,116,120,124]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{2,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{2,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{0,6},{2,6},{3,6},{2,3,6},{4,6},{2,4,6},{3,4,6},{2,3,4,6},{5,6},{0,5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{2,4,5,6},{3,4,5,6},{2,3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,5),(1,4),(2,3),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0756 : Data Cofaces.Table.row_0756.expanded where
  classifier := Faces.Finite.childFaces_0756
  masks := [1,2,3,4,8,12,16,17,18,19,20,24,28,32,33,34,35,36,40,44,48,49,50,51,52,56,60,64,66,68,72,76,80,84,88,92,96,98,100,104,108,112,116,120,124]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{2,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{2,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{1,6},{2,6},{3,6},{2,3,6},{4,6},{2,4,6},{3,4,6},{2,3,4,6},{5,6},{1,5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{2,4,5,6},{3,4,5,6},{2,3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,5),(2,3),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0757 : Data Cofaces.Table.row_0757.expanded where
  classifier := Faces.Finite.childFaces_0757
  masks := [1,2,3,4,5,6,7,8,16,24,32,33,34,35,36,37,38,39,40,48,56,64,65,66,67,68,69,70,71,72,80,88,96,97,98,99,100,101,102,103,104,112,120,128,130,136,144,152,160,168,176,184,192,194,200,208,216,224,232,240,248]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{4,5},{3,4,5},{6},{0,6},{1,6},{0,1,6},{2,6},{0,2,6},{1,2,6},{0,1,2,6},{3,6},{4,6},{3,4,6},{5,6},{0,5,6},{1,5,6},{0,1,5,6},{2,5,6},{0,2,5,6},{1,2,5,6},{0,1,2,5,6},{3,5,6},{4,5,6},{3,4,5,6},{7},{1,7},{3,7},{4,7},{3,4,7},{5,7},{3,5,7},{4,5,7},{3,4,5,7},{6,7},{1,6,7},{3,6,7},{4,6,7},{3,4,6,7},{5,6,7},{3,5,6,7},{4,5,6,7},{3,4,5,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,6),(2,5),(3,4),(4,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0758 : Data Cofaces.Table.row_0758.expanded where
  classifier := Faces.Finite.childFaces_0758
  masks := [1,2,3,4,5,6,7,8,16,24,32,33,34,35,36,37,38,39,40,48,56,64,65,66,67,68,69,70,71,72,80,88,96,97,98,99,100,101,102,103,104,112,120,128,129,136,144,152,160,168,176,184,192,193,200,208,216,224,232,240,248]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{4,5},{3,4,5},{6},{0,6},{1,6},{0,1,6},{2,6},{0,2,6},{1,2,6},{0,1,2,6},{3,6},{4,6},{3,4,6},{5,6},{0,5,6},{1,5,6},{0,1,5,6},{2,5,6},{0,2,5,6},{1,2,5,6},{0,1,2,5,6},{3,5,6},{4,5,6},{3,4,5,6},{7},{0,7},{3,7},{4,7},{3,4,7},{5,7},{3,5,7},{4,5,7},{3,4,5,7},{6,7},{0,6,7},{3,6,7},{4,6,7},{3,4,6,7},{5,6,7},{3,5,6,7},{4,5,6,7},{3,4,5,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,6),(1,2),(2,5),(3,4),(4,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0759 : Data Cofaces.Table.row_0759.expanded where
  classifier := Faces.Finite.childFaces_0759
  masks := [1,2,3,4,5,6,7,8,16,24,32,33,34,35,36,37,38,39,40,48,56,64,65,66,67,68,69,70,71,72,80,88,96,97,98,99,100,101,102,103,104,112,120,128,130,136,144,152,160,168,176,184,192,194,200,208,216,224,232,240,248]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{4,5},{3,4,5},{6},{0,6},{1,6},{0,1,6},{2,6},{0,2,6},{1,2,6},{0,1,2,6},{3,6},{4,6},{3,4,6},{5,6},{0,5,6},{1,5,6},{0,1,5,6},{2,5,6},{0,2,5,6},{1,2,5,6},{0,1,2,5,6},{3,5,6},{4,5,6},{3,4,5,6},{7},{1,7},{3,7},{4,7},{3,4,7},{5,7},{3,5,7},{4,5,7},{3,4,5,7},{6,7},{1,6,7},{3,6,7},{4,6,7},{3,4,6,7},{5,6,7},{3,5,6,7},{4,5,6,7},{3,4,5,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,6),(2,5),(3,4),(4,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0760 : Data Cofaces.Table.row_0760.expanded where
  classifier := Faces.Finite.childFaces_0760
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,32,48,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,96,112,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,160,176,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,224,240,256,258,272,288,304,320,336,352,368,384,386,400,416,432,448,464,480,496]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{5},{4,5},{6},{0,6},{1,6},{0,1,6},{2,6},{0,2,6},{1,2,6},{0,1,2,6},{3,6},{0,3,6},{1,3,6},{0,1,3,6},{2,3,6},{0,2,3,6},{1,2,3,6},{0,1,2,3,6},{4,6},{5,6},{4,5,6},{7},{0,7},{1,7},{0,1,7},{2,7},{0,2,7},{1,2,7},{0,1,2,7},{3,7},{0,3,7},{1,3,7},{0,1,3,7},{2,3,7},{0,2,3,7},{1,2,3,7},{0,1,2,3,7},{4,7},{5,7},{4,5,7},{6,7},{0,6,7},{1,6,7},{0,1,6,7},{2,6,7},{0,2,6,7},{1,2,6,7},{0,1,2,6,7},{3,6,7},{0,3,6,7},{1,3,6,7},{0,1,3,6,7},{2,3,6,7},{0,2,3,6,7},{1,2,3,6,7},{0,1,2,3,6,7},{4,6,7},{5,6,7},{4,5,6,7},{8},{1,8},{4,8},{5,8},{4,5,8},{6,8},{4,6,8},{5,6,8},{4,5,6,8},{7,8},{1,7,8},{4,7,8},{5,7,8},{4,5,7,8},{6,7,8},{4,6,7,8},{5,6,7,8},{4,5,6,7,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,1),(1,7),(2,3),(3,6),(4,5),(5,6),(6,7),(7,8)]
               checked := by decide +kernel}

def nerve_0761 : Data Cofaces.Table.row_0761.expanded where
  classifier := Faces.Finite.childFaces_0761
  masks := [1,2,4,6,8,9,10,12,14,16,17,20,32,33,36,40,41,44,48,49,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{0,4},{2,4},{5},{0,5},{2,5},{3,5},{0,3,5},{2,3,5},{4,5},{0,4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,5),(1,2),(2,5),(3,5),(4,5)]
               checked := by decide +kernel}

def nerve_0762 : Data Cofaces.Table.row_0762.expanded where
  classifier := Faces.Finite.childFaces_0762
  masks := [1,2,3,4,6,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0763 : Data Cofaces.Table.row_0763.expanded where
  classifier := Faces.Finite.childFaces_0763
  masks := [1,2,3,4,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0764 : Data Cofaces.Table.row_0764.expanded where
  classifier := Faces.Finite.childFaces_0764
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,20,32,36,40,44,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{2,4},{5},{2,5},{3,5},{2,3,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,5),(3,5),(4,5)]
               checked := by decide +kernel}

def nerve_0765 : Data Cofaces.Table.row_0765.expanded where
  classifier := Faces.Finite.childFaces_0765
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{1,3,5},{2,3,5},{1,2,3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{1,3,4,5},{2,3,4,5},{1,2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0766 : Data Cofaces.Table.row_0766.expanded where
  classifier := Faces.Finite.childFaces_0766
  masks := [1,2,3,4,5,6,7,8,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0767 : Data Cofaces.Table.row_0767.expanded where
  classifier := Faces.Finite.childFaces_0767
  masks := [1,2,3,4,5,6,7,8,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0768 : Data Cofaces.Table.row_0768.expanded where
  classifier := Faces.Finite.childFaces_0768
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,40,64,72,80,88,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{2,4},{3,4},{2,3,4},{5},{3,5},{6},{3,6},{4,6},{3,4,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,2),(2,3),(3,6),(4,6),(5,6)]
               checked := by decide +kernel}

def nerve_0769 : Data Cofaces.Table.row_0769.expanded where
  classifier := Faces.Finite.childFaces_0769
  masks := [1,2,3,4,6,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0770 : Data Cofaces.Table.row_0770.expanded where
  classifier := Faces.Finite.childFaces_0770
  masks := [1,2,3,4,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0771 : Data Cofaces.Table.row_0771.expanded where
  classifier := Faces.Finite.childFaces_0771
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,20,32,36,40,44,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{2,4},{5},{2,5},{3,5},{2,3,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,5),(3,5),(4,5)]
               checked := by decide +kernel}

def nerve_0772 : Data Cofaces.Table.row_0772.expanded where
  classifier := Faces.Finite.childFaces_0772
  masks := [1,2,3,4,6,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0773 : Data Cofaces.Table.row_0773.expanded where
  classifier := Faces.Finite.childFaces_0773
  masks := [1,2,3,4,5,6,7,8,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0774 : Data Cofaces.Table.row_0774.expanded where
  classifier := Faces.Finite.childFaces_0774
  masks := [1,2,3,4,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0775 : Data Cofaces.Table.row_0775.expanded where
  classifier := Faces.Finite.childFaces_0775
  masks := [1,2,3,4,5,6,7,8,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0776 : Data Cofaces.Table.row_0776.expanded where
  classifier := Faces.Finite.childFaces_0776
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,20,32,36,40,44,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{2,4},{5},{2,5},{3,5},{2,3,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,5),(3,5),(4,5)]
               checked := by decide +kernel}

def nerve_0777 : Data Cofaces.Table.row_0777.expanded where
  classifier := Faces.Finite.childFaces_0777
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,40,64,72,80,88,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{2,4},{3,4},{2,3,4},{5},{3,5},{6},{3,6},{4,6},{3,4,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,2),(2,3),(3,6),(4,6),(5,6)]
               checked := by decide +kernel}

def nerve_0778 : Data Cofaces.Table.row_0778.expanded where
  classifier := Faces.Finite.childFaces_0778
  masks := [1,2,3,4,5,6,7,8,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0779 : Data Cofaces.Table.row_0779.expanded where
  classifier := Faces.Finite.childFaces_0779
  masks := [1,2,3,4,5,6,7,8,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0780 : Data Cofaces.Table.row_0780.expanded where
  classifier := Faces.Finite.childFaces_0780
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,40,64,72,80,88,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{2,4},{3,4},{2,3,4},{5},{3,5},{6},{3,6},{4,6},{3,4,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,2),(2,3),(3,6),(4,6),(5,6)]
               checked := by decide +kernel}

def nerve_0781 : Data Cofaces.Table.row_0781.expanded where
  classifier := Faces.Finite.childFaces_0781
  masks := [1,2,3,4,5,6,7,8,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0782 : Data Cofaces.Table.row_0782.expanded where
  classifier := Faces.Finite.childFaces_0782
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,24,32,40,48,56]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{3,4},{5},{3,5},{4,5},{3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0783 : Data Cofaces.Table.row_0783.expanded where
  classifier := Faces.Finite.childFaces_0783
  masks := [1,2,3,4,5,6,7,8,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0784 : Data Cofaces.Table.row_0784.expanded where
  classifier := Faces.Finite.childFaces_0784
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,24]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0785 : Data Cofaces.Table.row_0785.expanded where
  classifier := Faces.Finite.childFaces_0785
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,40,64,72,80,88,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{2,4},{3,4},{2,3,4},{5},{3,5},{6},{3,6},{4,6},{3,4,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,2),(2,3),(3,6),(4,6),(5,6)]
               checked := by decide +kernel}

def nerve_0786 : Data Cofaces.Table.row_0786.expanded where
  classifier := Faces.Finite.childFaces_0786
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,40,48,56,64,80,128,144,160,176,192,208]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,3,4},{5},{3,5},{4,5},{3,4,5},{6},{4,6},{7},{4,7},{5,7},{4,5,7},{6,7},{4,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,2),(2,3),(3,4),(4,7),(5,7),(6,7)]
               checked := by decide +kernel}

def nerve_0787 : Data Cofaces.Table.row_0787.expanded where
  classifier := Faces.Finite.childFaces_0787
  masks := [1,2,3,4,5,6,7,8,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0788 : Data Cofaces.Table.row_0788.expanded where
  classifier := Faces.Finite.childFaces_0788
  masks := [1,2,3,4,5,6,7,8,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0789 : Data Cofaces.Table.row_0789.expanded where
  classifier := Faces.Finite.childFaces_0789
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,40,64,72,80,88,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{2,4},{3,4},{2,3,4},{5},{3,5},{6},{3,6},{4,6},{3,4,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,2),(2,3),(3,6),(4,6),(5,6)]
               checked := by decide +kernel}

def nerve_0790 : Data Cofaces.Table.row_0790.expanded where
  classifier := Faces.Finite.childFaces_0790
  masks := [1,2,3,4,5,6,7,8,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0791 : Data Cofaces.Table.row_0791.expanded where
  classifier := Faces.Finite.childFaces_0791
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,24,32,40,48,56]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{3,4},{5},{3,5},{4,5},{3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0792 : Data Cofaces.Table.row_0792.expanded where
  classifier := Faces.Finite.childFaces_0792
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

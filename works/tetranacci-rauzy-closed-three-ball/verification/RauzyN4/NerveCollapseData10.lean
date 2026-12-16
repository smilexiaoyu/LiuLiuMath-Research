import RauzyN4.OriginalNerveCertificates
import RauzyN4.CofaceChildFaces10

noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.Nerves.Table
open Faces
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def nerve_0610 : Data Cofaces.Table.row_0610.expanded where
  classifier := Faces.Finite.childFaces_0610
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0611 : Data Cofaces.Table.row_0611.expanded where
  classifier := Faces.Finite.childFaces_0611
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0612 : Data Cofaces.Table.row_0612.expanded where
  classifier := Faces.Finite.childFaces_0612
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0613 : Data Cofaces.Table.row_0613.expanded where
  classifier := Faces.Finite.childFaces_0613
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,18,20,22,24,26,28,30]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0614 : Data Cofaces.Table.row_0614.expanded where
  classifier := Faces.Finite.childFaces_0614
  masks := [1,2,3,4,6,8,10,12,14,16,18,20,22,24,26,28,30]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{1,3},{2,3},{1,2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0615 : Data Cofaces.Table.row_0615.expanded where
  classifier := Faces.Finite.childFaces_0615
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{1,3,5},{2,3,5},{1,2,3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{1,3,4,5},{2,3,4,5},{1,2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0616 : Data Cofaces.Table.row_0616.expanded where
  classifier := Faces.Finite.childFaces_0616
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{1,3,5},{2,3,5},{1,2,3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{1,3,4,5},{2,3,4,5},{1,2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0617 : Data Cofaces.Table.row_0617.expanded where
  classifier := Faces.Finite.childFaces_0617
  masks := [1,2,3,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{1,3},{2,3},{1,2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{1,3,5},{2,3,5},{1,2,3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{1,3,4,5},{2,3,4,5},{1,2,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0618 : Data Cofaces.Table.row_0618.expanded where
  classifier := Faces.Finite.childFaces_0618
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{1,3,5},{2,3,5},{1,2,3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{1,3,4,5},{2,3,4,5},{1,2,3,4,5},{6},{1,6},{2,6},{1,2,6},{3,6},{1,3,6},{2,3,6},{1,2,3,6},{4,6},{1,4,6},{2,4,6},{1,2,4,6},{3,4,6},{1,3,4,6},{2,3,4,6},{1,2,3,4,6},{5,6},{1,5,6},{2,5,6},{1,2,5,6},{3,5,6},{1,3,5,6},{2,3,5,6},{1,2,3,5,6},{4,5,6},{1,4,5,6},{2,4,5,6},{1,2,4,5,6},{3,4,5,6},{1,3,4,5,6},{2,3,4,5,6},{1,2,3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0619 : Data Cofaces.Table.row_0619.expanded where
  classifier := Faces.Finite.childFaces_0619
  masks := [1,2,3,4,8,10,12,16,18,20,24,26,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{1,3},{2,3},{4},{1,4},{2,4},{3,4},{1,3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0620 : Data Cofaces.Table.row_0620.expanded where
  classifier := Faces.Finite.childFaces_0620
  masks := [1,2,4,5,6,8,9,10,16,17,18,20,21,22,24,25,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{0,3},{1,3},{4},{0,4},{1,4},{2,4},{0,2,4},{1,2,4},{3,4},{0,3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,4),(1,4),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_0621 : Data Cofaces.Table.row_0621.expanded where
  classifier := Faces.Finite.childFaces_0621
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0622 : Data Cofaces.Table.row_0622.expanded where
  classifier := Faces.Finite.childFaces_0622
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0623 : Data Cofaces.Table.row_0623.expanded where
  classifier := Faces.Finite.childFaces_0623
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0624 : Data Cofaces.Table.row_0624.expanded where
  classifier := Faces.Finite.childFaces_0624
  masks := [1,2,3,4,8,10,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{1,3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_0625 : Data Cofaces.Table.row_0625.expanded where
  classifier := Faces.Finite.childFaces_0625
  masks := [1,2,3,4,8,12,16,18,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{1,4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,4),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0626 : Data Cofaces.Table.row_0626.expanded where
  classifier := Faces.Finite.childFaces_0626
  masks := [1,2,4,5,6,8,9,12,13]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{0,3},{2,3},{0,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0627 : Data Cofaces.Table.row_0627.expanded where
  classifier := Faces.Finite.childFaces_0627
  masks := [1,2,3,4,5,6,7,8,16,18,20,22,24,32,34,36,38,40,48,50,52,54,56,64,68,96,100]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{1,4},{2,4},{1,2,4},{3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{6},{2,6},{5,6},{2,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,2),(2,5),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0628 : Data Cofaces.Table.row_0628.expanded where
  classifier := Faces.Finite.childFaces_0628
  masks := [1,2,4,6,8,9,10,12,14,16,17,20,24,25,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{1,3},{2,3},{1,2,3},{4},{0,4},{2,4},{3,4},{0,3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,3),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0629 : Data Cofaces.Table.row_0629.expanded where
  classifier := Faces.Finite.childFaces_0629
  masks := [1,2,3,4,5,6,7,8,16,18,20,22,24,32,34,36,38,40,48,50,52,54,56,64,68,72,96,100,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{1,4},{2,4},{1,2,4},{3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{6},{2,6},{3,6},{5,6},{2,5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,2),(2,5),(3,5),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0630 : Data Cofaces.Table.row_0630.expanded where
  classifier := Faces.Finite.childFaces_0630
  masks := [1,2,3,4,5,6,7,8,16,24,32,34,36,38,40,48,56,64,66,68,70,72,80,88,96,98,100,102,104,112,120,128,132,144,192,196,208]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{3,4},{5},{1,5},{2,5},{1,2,5},{3,5},{4,5},{3,4,5},{6},{1,6},{2,6},{1,2,6},{3,6},{4,6},{3,4,6},{5,6},{1,5,6},{2,5,6},{1,2,5,6},{3,5,6},{4,5,6},{3,4,5,6},{7},{2,7},{4,7},{6,7},{2,6,7},{4,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,2),(2,6),(3,4),(4,6),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0631 : Data Cofaces.Table.row_0631.expanded where
  classifier := Faces.Finite.childFaces_0631
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0632 : Data Cofaces.Table.row_0632.expanded where
  classifier := Faces.Finite.childFaces_0632
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0633 : Data Cofaces.Table.row_0633.expanded where
  classifier := Faces.Finite.childFaces_0633
  masks := [1,2,3,4,5,8,10]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{1,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(2,0),(0,1),(1,3)]
               checked := by decide +kernel}

def nerve_0634 : Data Cofaces.Table.row_0634.expanded where
  classifier := Faces.Finite.childFaces_0634
  masks := [1,2,3,4,5,8,10]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{1,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(2,0),(0,1),(1,3)]
               checked := by decide +kernel}

def nerve_0635 : Data Cofaces.Table.row_0635.expanded where
  classifier := Faces.Finite.childFaces_0635
  masks := [1,2,3,4,5,8,9,12,13,16,18]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{2,3},{0,2,3},{4},{1,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(2,0),(3,0),(0,1),(1,4)]
               checked := by decide +kernel}

def nerve_0636 : Data Cofaces.Table.row_0636.expanded where
  classifier := Faces.Finite.childFaces_0636
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0637 : Data Cofaces.Table.row_0637.expanded where
  classifier := Faces.Finite.childFaces_0637
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0638 : Data Cofaces.Table.row_0638.expanded where
  classifier := Faces.Finite.childFaces_0638
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0639 : Data Cofaces.Table.row_0639.expanded where
  classifier := Faces.Finite.childFaces_0639
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0640 : Data Cofaces.Table.row_0640.expanded where
  classifier := Faces.Finite.childFaces_0640
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0641 : Data Cofaces.Table.row_0641.expanded where
  classifier := Faces.Finite.childFaces_0641
  masks := [1,2,3,4,5,8,9,10,11,16,20]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{4},{2,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(1,0),(3,0),(0,2),(2,4)]
               checked := by decide +kernel}

def nerve_0642 : Data Cofaces.Table.row_0642.expanded where
  classifier := Faces.Finite.childFaces_0642
  masks := [1,2,3,4,5,8,9,10,11,16,20]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{4},{2,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(1,0),(3,0),(0,2),(2,4)]
               checked := by decide +kernel}

def nerve_0643 : Data Cofaces.Table.row_0643.expanded where
  classifier := Faces.Finite.childFaces_0643
  masks := [1,2,3,4,5,8,9,10,11,16,17,18,19,24,25,26,27,32,36]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{2,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(1,0),(3,0),(4,0),(0,2),(2,5)]
               checked := by decide +kernel}

def nerve_0644 : Data Cofaces.Table.row_0644.expanded where
  classifier := Faces.Finite.childFaces_0644
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0645 : Data Cofaces.Table.row_0645.expanded where
  classifier := Faces.Finite.childFaces_0645
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0646 : Data Cofaces.Table.row_0646.expanded where
  classifier := Faces.Finite.childFaces_0646
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0647 : Data Cofaces.Table.row_0647.expanded where
  classifier := Faces.Finite.childFaces_0647
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0648 : Data Cofaces.Table.row_0648.expanded where
  classifier := Faces.Finite.childFaces_0648
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0649 : Data Cofaces.Table.row_0649.expanded where
  classifier := Faces.Finite.childFaces_0649
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0650 : Data Cofaces.Table.row_0650.expanded where
  classifier := Faces.Finite.childFaces_0650
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0651 : Data Cofaces.Table.row_0651.expanded where
  classifier := Faces.Finite.childFaces_0651
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0652 : Data Cofaces.Table.row_0652.expanded where
  classifier := Faces.Finite.childFaces_0652
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0653 : Data Cofaces.Table.row_0653.expanded where
  classifier := Faces.Finite.childFaces_0653
  masks := [1,2,3,4,5,6,7,8,9,12,13,16,18,20,22]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{2,3},{0,2,3},{4},{1,4},{2,4},{1,2,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,2),(1,2),(3,2),(2,4)]
               checked := by decide +kernel}

def nerve_0654 : Data Cofaces.Table.row_0654.expanded where
  classifier := Faces.Finite.childFaces_0654
  masks := [1,2,3,4,5,6,7,8,9,12,13,16,18,20,22]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{2,3},{0,2,3},{4},{1,4},{2,4},{1,2,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,2),(1,2),(3,2),(2,4)]
               checked := by decide +kernel}

def nerve_0655 : Data Cofaces.Table.row_0655.expanded where
  classifier := Faces.Finite.childFaces_0655
  masks := [1,2,3,4,5,6,7,8,9,12,13,16,17,20,21,24,25,28,29,32,34,36,38]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{2,3},{0,2,3},{4},{0,4},{2,4},{0,2,4},{3,4},{0,3,4},{2,3,4},{0,2,3,4},{5},{1,5},{2,5},{1,2,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(1,2),(3,2),(4,2),(2,5)]
               checked := by decide +kernel}

def nerve_0656 : Data Cofaces.Table.row_0656.expanded where
  classifier := Faces.Finite.childFaces_0656
  masks := [1,2,3,4,5,8,9,12,13,16,18]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{2,3},{0,2,3},{4},{1,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(2,0),(3,0),(0,1),(1,4)]
               checked := by decide +kernel}

def nerve_0657 : Data Cofaces.Table.row_0657.expanded where
  classifier := Faces.Finite.childFaces_0657
  masks := [1,2,3,4,5,8,9,10,11,12,13,16,17,20,21,24,25,28,29,32,34,40,42]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{4},{0,4},{2,4},{0,2,4},{3,4},{0,3,4},{2,3,4},{0,2,3,4},{5},{1,5},{3,5},{1,3,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,3),(1,3),(2,3),(4,3),(3,5)]
               checked := by decide +kernel}

def nerve_0658 : Data Cofaces.Table.row_0658.expanded where
  classifier := Faces.Finite.childFaces_0658
  masks := [1,2,3,4,5,8,9,12,13,16,18]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{2,3},{0,2,3},{4},{1,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(2,0),(3,0),(0,1),(1,4)]
               checked := by decide +kernel}

def nerve_0659 : Data Cofaces.Table.row_0659.expanded where
  classifier := Faces.Finite.childFaces_0659
  masks := [1,2,3,4,5,8,9,10,11,12,13,16,17,20,21,24,25,28,29,32,34,40,42]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{4},{0,4},{2,4},{0,2,4},{3,4},{0,3,4},{2,3,4},{0,2,3,4},{5},{1,5},{3,5},{1,3,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,3),(1,3),(2,3),(4,3),(3,5)]
               checked := by decide +kernel}

def nerve_0660 : Data Cofaces.Table.row_0660.expanded where
  classifier := Faces.Finite.childFaces_0660
  masks := [1,2,3,4,5,8,9,12,13,16,17,20,21,24,25,28,29,32,34]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{2,3},{0,2,3},{4},{0,4},{2,4},{0,2,4},{3,4},{0,3,4},{2,3,4},{0,2,3,4},{5},{1,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(2,0),(3,0),(4,0),(0,1),(1,5)]
               checked := by decide +kernel}

def nerve_0661 : Data Cofaces.Table.row_0661.expanded where
  classifier := Faces.Finite.childFaces_0661
  masks := [1,2,3,4,5,8,9,10,11,12,13,16,17,20,21,24,25,28,29,32,33,36,37,40,41,44,45,48,49,52,53,56,57,60,61,64,66,72,74]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{4},{0,4},{2,4},{0,2,4},{3,4},{0,3,4},{2,3,4},{0,2,3,4},{5},{0,5},{2,5},{0,2,5},{3,5},{0,3,5},{2,3,5},{0,2,3,5},{4,5},{0,4,5},{2,4,5},{0,2,4,5},{3,4,5},{0,3,4,5},{2,3,4,5},{0,2,3,4,5},{6},{1,6},{3,6},{1,3,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,3),(1,3),(2,3),(4,3),(5,3),(3,6)]
               checked := by decide +kernel}

def nerve_0662 : Data Cofaces.Table.row_0662.expanded where
  classifier := Faces.Finite.childFaces_0662
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0663 : Data Cofaces.Table.row_0663.expanded where
  classifier := Faces.Finite.childFaces_0663
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0664 : Data Cofaces.Table.row_0664.expanded where
  classifier := Faces.Finite.childFaces_0664
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0665 : Data Cofaces.Table.row_0665.expanded where
  classifier := Faces.Finite.childFaces_0665
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0666 : Data Cofaces.Table.row_0666.expanded where
  classifier := Faces.Finite.childFaces_0666
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0667 : Data Cofaces.Table.row_0667.expanded where
  classifier := Faces.Finite.childFaces_0667
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0668 : Data Cofaces.Table.row_0668.expanded where
  classifier := Faces.Finite.childFaces_0668
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0669 : Data Cofaces.Table.row_0669.expanded where
  classifier := Faces.Finite.childFaces_0669
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0670 : Data Cofaces.Table.row_0670.expanded where
  classifier := Faces.Finite.childFaces_0670
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

end RauzyN4.Coloured.Common.Cofaces.Nerves.Table

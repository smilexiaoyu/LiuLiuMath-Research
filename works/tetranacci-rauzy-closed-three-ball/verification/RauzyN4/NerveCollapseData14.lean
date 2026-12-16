import RauzyN4.OriginalNerveCertificates
import RauzyN4.CofaceChildFaces14

noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.Nerves.Table
open Faces
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def nerve_0854 : Data Cofaces.Table.row_0854.expanded where
  classifier := Faces.Finite.childFaces_0854
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0855 : Data Cofaces.Table.row_0855.expanded where
  classifier := Faces.Finite.childFaces_0855
  masks := [1,2,3,4,5,6,7,8,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0856 : Data Cofaces.Table.row_0856.expanded where
  classifier := Faces.Finite.childFaces_0856
  masks := [1,2,3,4,6,8,9,10,11,12,14,16,17,24,25]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{1,2,3},{4},{0,4},{3,4},{0,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,3),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0857 : Data Cofaces.Table.row_0857.expanded where
  classifier := Faces.Finite.childFaces_0857
  masks := [1,2,3,4,6,8,10,12,14,16,17,18,19,20,22,24,26,28,30,32,40,64,65,80,81,128,136,160,168]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{1,3},{2,3},{1,2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{1,2,4},{3,4},{1,3,4},{2,3,4},{1,2,3,4},{5},{3,5},{6},{0,6},{4,6},{0,4,6},{7},{3,7},{5,7},{3,5,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,4),(1,2),(2,3),(5,3),(6,4),(4,3),(3,7)]
               checked := by decide +kernel}

def nerve_0858 : Data Cofaces.Table.row_0858.expanded where
  classifier := Faces.Finite.childFaces_0858
  masks := [1,2,3,4,8,9,10,11,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_0859 : Data Cofaces.Table.row_0859.expanded where
  classifier := Faces.Finite.childFaces_0859
  masks := [1,2,3,4,8,9,10,11,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0860 : Data Cofaces.Table.row_0860.expanded where
  classifier := Faces.Finite.childFaces_0860
  masks := [1,2,3,4,8,12,16,17,18,19,20,24,28,32,33,34,35,36,40,44,48,49,50,51,52,56,60,64,68,72,76,80,84,88,92,96,100,104,108,112,116,120,124]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{2,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{2,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{3,4,5},{2,3,4,5},{6},{2,6},{3,6},{2,3,6},{4,6},{2,4,6},{3,4,6},{2,3,4,6},{5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{2,4,5,6},{3,4,5,6},{2,3,4,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,4),(2,3),(3,4),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0861 : Data Cofaces.Table.row_0861.expanded where
  classifier := Faces.Finite.childFaces_0861
  masks := [1,2,4,5,8,9,10,12,13,16,20,32,36,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3},{4},{2,4},{5},{2,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,2),(1,3),(3,2),(2,4),(4,5)]
               checked := by decide +kernel}

def nerve_0862 : Data Cofaces.Table.row_0862.expanded where
  classifier := Faces.Finite.childFaces_0862
  masks := [1,2,4,6,8,9,16,17,18,20,22,24,25,32,33,34,36,38,40,41,48,49,50,52,54,56,57,64,72,128,130,132,134,144,146,148,150,160,162,164,166,176,178,180,182,256,264,320,328]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{1,2},{3},{0,3},{4},{0,4},{1,4},{2,4},{1,2,4},{3,4},{0,3,4},{5},{0,5},{1,5},{2,5},{1,2,5},{3,5},{0,3,5},{4,5},{0,4,5},{1,4,5},{2,4,5},{1,2,4,5},{3,4,5},{0,3,4,5},{6},{3,6},{7},{1,7},{2,7},{1,2,7},{4,7},{1,4,7},{2,4,7},{1,2,4,7},{5,7},{1,5,7},{2,5,7},{1,2,5,7},{4,5,7},{1,4,5,7},{2,4,5,7},{1,2,4,5,7},{8},{3,8},{6,8},{3,6,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,3),(1,2),(2,4),(4,5),(6,3),(7,5),(5,3),(3,8)]
               checked := by decide +kernel}

def nerve_0863 : Data Cofaces.Table.row_0863.expanded where
  classifier := Faces.Finite.childFaces_0863
  masks := [1,2,3,4,8,9,10,11,16,17,18,19,20,24,25,26,27,32,40,64,72,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{3,5},{6},{3,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,3),(2,4),(4,3),(3,5),(5,6)]
               checked := by decide +kernel}

def nerve_0864 : Data Cofaces.Table.row_0864.expanded where
  classifier := Faces.Finite.childFaces_0864
  masks := [1,2,3,4,8,9,10,11,16,17,18,19,20,24,25,26,27,32,40,64,68,80,84,128,136,160,168]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{3,5},{6},{2,6},{4,6},{2,4,6},{7},{3,7},{5,7},{3,5,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,3),(2,4),(5,3),(6,4),(4,3),(3,7)]
               checked := by decide +kernel}

def nerve_0865 : Data Cofaces.Table.row_0865.expanded where
  classifier := Faces.Finite.childFaces_0865
  masks := [1,2,3,4,8,12,16,17,18,19,32,33,34,35,36,40,44,48,49,50,51,64,65,66,67,68,72,76,80,81,82,83,96,97,98,99,100,104,108,112,113,114,115,128,144,256,260,264,268,288,292,296,300,320,324,328,332,352,356,360,364,512,528,640,656]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{0,4},{1,4},{0,1,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{2,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{6},{0,6},{1,6},{0,1,6},{2,6},{3,6},{2,3,6},{4,6},{0,4,6},{1,4,6},{0,1,4,6},{5,6},{0,5,6},{1,5,6},{0,1,5,6},{2,5,6},{3,5,6},{2,3,5,6},{4,5,6},{0,4,5,6},{1,4,5,6},{0,1,4,5,6},{7},{4,7},{8},{2,8},{3,8},{2,3,8},{5,8},{2,5,8},{3,5,8},{2,3,5,8},{6,8},{2,6,8},{3,6,8},{2,3,6,8},{5,6,8},{2,5,6,8},{3,5,6,8},{2,3,5,6,8},{9},{4,9},{7,9},{4,7,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,1),(1,4),(2,3),(3,5),(5,6),(7,4),(8,6),(6,4),(4,9)]
               checked := by decide +kernel}

def nerve_0866 : Data Cofaces.Table.row_0866.expanded where
  classifier := Faces.Finite.childFaces_0866
  masks := [1,2,3,4,6,8,16,17,18,19,20,22,32,34,36,38,40,48,50,52,54,64,65,80,81]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{4},{0,4},{1,4},{0,1,4},{2,4},{1,2,4},{5},{1,5},{2,5},{1,2,5},{3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{6},{0,6},{4,6},{0,4,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,4),(1,2),(2,4),(3,5),(5,4),(4,6)]
               checked := by decide +kernel}

def nerve_0867 : Data Cofaces.Table.row_0867.expanded where
  classifier := Faces.Finite.childFaces_0867
  masks := [1,2,3,4,6,8,16,17,18,19,20,22,32,34,36,38,40,48,50,52,54,64,65,80,81,96,112,128,136,144,160,168,176,192,208,224,240]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{4},{0,4},{1,4},{0,1,4},{2,4},{1,2,4},{5},{1,5},{2,5},{1,2,5},{3,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{6},{0,6},{4,6},{0,4,6},{5,6},{4,5,6},{7},{3,7},{4,7},{5,7},{3,5,7},{4,5,7},{6,7},{4,6,7},{5,6,7},{4,5,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,4),(1,2),(2,4),(3,5),(4,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0868 : Data Cofaces.Table.row_0868.expanded where
  classifier := Faces.Finite.childFaces_0868
  masks := [1,2,3,4,6,8,16,24,32,33,34,35,36,38,64,66,68,70,72,80,88,96,98,100,102,128,130,132,134,136,144,152,160,162,164,166,192,194,196,198,200,208,216,224,226,228,230,256,257,288,289,384,416,512,520,528,536,544,576,584,592,600,640,648,656,664,672,704,712,720,728,768,800,896,928]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{4},{3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{1,2,5},{6},{1,6},{2,6},{1,2,6},{3,6},{4,6},{3,4,6},{5,6},{1,5,6},{2,5,6},{1,2,5,6},{7},{1,7},{2,7},{1,2,7},{3,7},{4,7},{3,4,7},{5,7},{1,5,7},{2,5,7},{1,2,5,7},{6,7},{1,6,7},{2,6,7},{1,2,6,7},{3,6,7},{4,6,7},{3,4,6,7},{5,6,7},{1,5,6,7},{2,5,6,7},{1,2,5,6,7},{8},{0,8},{5,8},{0,5,8},{7,8},{5,7,8},{9},{3,9},{4,9},{3,4,9},{5,9},{6,9},{3,6,9},{4,6,9},{3,4,6,9},{7,9},{3,7,9},{4,7,9},{3,4,7,9},{5,7,9},{6,7,9},{3,6,7,9},{4,6,7,9},{3,4,6,7,9},{8,9},{5,8,9},{7,8,9},{5,7,8,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,5),(1,2),(2,5),(3,4),(4,6),(5,7),(6,7),(7,8),(8,9)]
               checked := by decide +kernel}

def nerve_0869 : Data Cofaces.Table.row_0869.expanded where
  classifier := Faces.Finite.childFaces_0869
  masks := [1,2,3,4,8,10,16,17,18,19,24,26,32,34,36,40,42,48,50,56,58,64,72,128,129,144,145,256,264,320,328]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{1,3},{4},{0,4},{1,4},{0,1,4},{3,4},{1,3,4},{5},{1,5},{2,5},{3,5},{1,3,5},{4,5},{1,4,5},{3,4,5},{1,3,4,5},{6},{3,6},{7},{0,7},{4,7},{0,4,7},{8},{3,8},{6,8},{3,6,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,4),(1,3),(2,5),(5,3),(6,3),(7,4),(4,3),(3,8)]
               checked := by decide +kernel}

def nerve_0870 : Data Cofaces.Table.row_0870.expanded where
  classifier := Faces.Finite.childFaces_0870
  masks := [1,2,3,4,8,12,16,18,32,33,34,35,48,50,64,66,68,72,76,80,82,96,98,112,114,128,130,132,136,140,144,146,160,162,176,178,192,194,196,200,204,208,210,224,226,240,242,256,272,512,513,544,545,640,672,1024,1028,1032,1036,1056,1088,1092,1096,1100,1152,1156,1160,1164,1184,1216,1220,1224,1228,1536,1568,1664,1696,2048,2064,2304,2320]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{1,4},{5},{0,5},{1,5},{0,1,5},{4,5},{1,4,5},{6},{1,6},{2,6},{3,6},{2,3,6},{4,6},{1,4,6},{5,6},{1,5,6},{4,5,6},{1,4,5,6},{7},{1,7},{2,7},{3,7},{2,3,7},{4,7},{1,4,7},{5,7},{1,5,7},{4,5,7},{1,4,5,7},{6,7},{1,6,7},{2,6,7},{3,6,7},{2,3,6,7},{4,6,7},{1,4,6,7},{5,6,7},{1,5,6,7},{4,5,6,7},{1,4,5,6,7},{8},{4,8},{9},{0,9},{5,9},{0,5,9},{7,9},{5,7,9},{10},{2,10},{3,10},{2,3,10},{5,10},{6,10},{2,6,10},{3,6,10},{2,3,6,10},{7,10},{2,7,10},{3,7,10},{2,3,7,10},{5,7,10},{6,7,10},{2,6,7,10},{3,6,7,10},{2,3,6,7,10},{9,10},{5,9,10},{7,9,10},{5,7,9,10},{11},{4,11},{8,11},{4,8,11}}
  complex_binding := by decide +kernel
  collapse := {point := 11
               steps := [(0,5),(1,4),(2,3),(3,6),(5,7),(6,7),(8,4),(9,7),(10,7),(7,4),(4,11)]
               checked := by decide +kernel}

def nerve_0871 : Data Cofaces.Table.row_0871.expanded where
  classifier := Faces.Finite.childFaces_0871
  masks := [1,2,3,4,6,8,16,18,20,22,32,33,34,35,36,38,48,50,52,54,64,66,68,70,72,80,82,84,86,96,98,100,102,112,114,116,118,128,144,256,257,288,289,512,528,640,656]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{4},{1,4},{2,4},{1,2,4},{5},{0,5},{1,5},{0,1,5},{2,5},{1,2,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{6},{1,6},{2,6},{1,2,6},{3,6},{4,6},{1,4,6},{2,4,6},{1,2,4,6},{5,6},{1,5,6},{2,5,6},{1,2,5,6},{4,5,6},{1,4,5,6},{2,4,5,6},{1,2,4,5,6},{7},{4,7},{8},{0,8},{5,8},{0,5,8},{9},{4,9},{7,9},{4,7,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,5),(1,2),(2,4),(3,6),(6,4),(7,4),(8,5),(5,4),(4,9)]
               checked := by decide +kernel}

def nerve_0872 : Data Cofaces.Table.row_0872.expanded where
  classifier := Faces.Finite.childFaces_0872
  masks := [1,2,3,4,6,8,16,18,20,22,32,33,34,35,36,38,48,50,52,54,64,66,68,70,72,80,82,84,86,96,98,100,102,112,114,116,118,128,144,256,257,288,289,320,352,512,520,544,576,584,608,768,800,832,864,1024,1040,1152,1168]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{4},{1,4},{2,4},{1,2,4},{5},{0,5},{1,5},{0,1,5},{2,5},{1,2,5},{4,5},{1,4,5},{2,4,5},{1,2,4,5},{6},{1,6},{2,6},{1,2,6},{3,6},{4,6},{1,4,6},{2,4,6},{1,2,4,6},{5,6},{1,5,6},{2,5,6},{1,2,5,6},{4,5,6},{1,4,5,6},{2,4,5,6},{1,2,4,5,6},{7},{4,7},{8},{0,8},{5,8},{0,5,8},{6,8},{5,6,8},{9},{3,9},{5,9},{6,9},{3,6,9},{5,6,9},{8,9},{5,8,9},{6,8,9},{5,6,8,9},{10},{4,10},{7,10},{4,7,10}}
  complex_binding := by decide +kernel
  collapse := {point := 10
               steps := [(0,5),(1,2),(2,4),(3,6),(5,6),(7,4),(8,6),(9,6),(6,4),(4,10)]
               checked := by decide +kernel}

def nerve_0873 : Data Cofaces.Table.row_0873.expanded where
  classifier := Faces.Finite.childFaces_0873
  masks := [1,2,3,4,6,8,16,24,32,34,36,38,64,65,66,67,68,70,96,98,100,102,128,130,132,134,136,144,152,160,162,164,166,192,194,196,198,224,226,228,230,256,258,260,262,264,272,280,288,290,292,294,320,322,324,326,352,354,356,358,384,386,388,390,392,400,408,416,418,420,422,448,450,452,454,480,482,484,486,512,544,1024,1025,1088,1089,1280,1344,2048,2056,2064,2072,2112,2176,2184,2192,2200,2304,2312,2320,2328,2368,2432,2440,2448,2456,3072,3136,3328,3392,4096,4128,4608,4640]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{4},{3,4},{5},{1,5},{2,5},{1,2,5},{6},{0,6},{1,6},{0,1,6},{2,6},{1,2,6},{5,6},{1,5,6},{2,5,6},{1,2,5,6},{7},{1,7},{2,7},{1,2,7},{3,7},{4,7},{3,4,7},{5,7},{1,5,7},{2,5,7},{1,2,5,7},{6,7},{1,6,7},{2,6,7},{1,2,6,7},{5,6,7},{1,5,6,7},{2,5,6,7},{1,2,5,6,7},{8},{1,8},{2,8},{1,2,8},{3,8},{4,8},{3,4,8},{5,8},{1,5,8},{2,5,8},{1,2,5,8},{6,8},{1,6,8},{2,6,8},{1,2,6,8},{5,6,8},{1,5,6,8},{2,5,6,8},{1,2,5,6,8},{7,8},{1,7,8},{2,7,8},{1,2,7,8},{3,7,8},{4,7,8},{3,4,7,8},{5,7,8},{1,5,7,8},{2,5,7,8},{1,2,5,7,8},{6,7,8},{1,6,7,8},{2,6,7,8},{1,2,6,7,8},{5,6,7,8},{1,5,6,7,8},{2,5,6,7,8},{1,2,5,6,7,8},{9},{5,9},{10},{0,10},{6,10},{0,6,10},{8,10},{6,8,10},{11},{3,11},{4,11},{3,4,11},{6,11},{7,11},{3,7,11},{4,7,11},{3,4,7,11},{8,11},{3,8,11},{4,8,11},{3,4,8,11},{6,8,11},{7,8,11},{3,7,8,11},{4,7,8,11},{3,4,7,8,11},{10,11},{6,10,11},{8,10,11},{6,8,10,11},{12},{5,12},{9,12},{5,9,12}}
  complex_binding := by decide +kernel
  collapse := {point := 12
               steps := [(0,6),(1,2),(2,5),(3,4),(4,7),(6,8),(7,8),(9,5),(10,8),(11,8),(8,5),(5,12)]
               checked := by decide +kernel}

def nerve_0874 : Data Cofaces.Table.row_0874.expanded where
  classifier := Faces.Finite.childFaces_0874
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0875 : Data Cofaces.Table.row_0875.expanded where
  classifier := Faces.Finite.childFaces_0875
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def nerve_0876 : Data Cofaces.Table.row_0876.expanded where
  classifier := Faces.Finite.childFaces_0876
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0877 : Data Cofaces.Table.row_0877.expanded where
  classifier := Faces.Finite.childFaces_0877
  masks := [1,2,3,4,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def nerve_0878 : Data Cofaces.Table.row_0878.expanded where
  classifier := Faces.Finite.childFaces_0878
  masks := [1,2,3,4,5,6,7,8,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0879 : Data Cofaces.Table.row_0879.expanded where
  classifier := Faces.Finite.childFaces_0879
  masks := [1,2,3,4,5,6,7,8,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0880 : Data Cofaces.Table.row_0880.expanded where
  classifier := Faces.Finite.childFaces_0880
  masks := [1,2,3,4,5,6,7,8,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def nerve_0881 : Data Cofaces.Table.row_0881.expanded where
  classifier := Faces.Finite.childFaces_0881
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,24]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0882 : Data Cofaces.Table.row_0882.expanded where
  classifier := Faces.Finite.childFaces_0882
  masks := [1,2,3,4,5,8,9,10,11,12,13,16,17,18,20,21,24,25,26,28,29]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{4},{0,4},{1,4},{2,4},{0,2,4},{3,4},{0,3,4},{1,3,4},{2,3,4},{0,2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,3),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0883 : Data Cofaces.Table.row_0883.expanded where
  classifier := Faces.Finite.childFaces_0883
  masks := [1,2,3,4,8,9,10,11,12,16,18,20,24,26,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{2,3},{4},{1,4},{2,4},{3,4},{1,3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0884 : Data Cofaces.Table.row_0884.expanded where
  classifier := Faces.Finite.childFaces_0884
  masks := [1,2,3,4,5,6,7,8,9,16,17,18,19,20,21,22,23,24,25,32,33,36,40,41,48,49,52,56,57]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{5},{0,5},{2,5},{3,5},{0,3,5},{4,5},{0,4,5},{2,4,5},{3,4,5},{0,3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,4),(1,2),(2,4),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0885 : Data Cofaces.Table.row_0885.expanded where
  classifier := Faces.Finite.childFaces_0885
  masks := [1,2,3,4,5,8,10,16,17,18,19,20,21,32,33,36,37,48,49,52,53]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{5},{0,5},{2,5},{0,2,5},{4,5},{0,4,5},{2,4,5},{0,2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,4),(2,4),(3,1),(1,4),(4,5)]
               checked := by decide +kernel}

def nerve_0886 : Data Cofaces.Table.row_0886.expanded where
  classifier := Faces.Finite.childFaces_0886
  masks := [1,2,3,4,5,6,7,8,9,16,20,32,33,34,35,36,37,38,39,40,41,64,65,66,72,73,96,97,98,104,105]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{4},{2,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{0,3,5},{6},{0,6},{1,6},{3,6},{0,3,6},{5,6},{0,5,6},{1,5,6},{3,5,6},{0,3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,5),(1,5),(3,5),(4,2),(2,5),(5,6)]
               checked := by decide +kernel}

def nerve_0887 : Data Cofaces.Table.row_0887.expanded where
  classifier := Faces.Finite.childFaces_0887
  masks := [1,2,3,4,8,10,16,17,18,19,20,32,36,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{5},{2,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(2,4),(3,1),(1,4),(4,5)]
               checked := by decide +kernel}

def nerve_0888 : Data Cofaces.Table.row_0888.expanded where
  classifier := Faces.Finite.childFaces_0888
  masks := [1,2,3,4,5,6,7,8,16,20,32,33,34,35,36,37,38,39,40,64,66,72,96,98,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{2,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{6},{1,6},{3,6},{5,6},{1,5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,5),(3,5),(4,2),(2,5),(5,6)]
               checked := by decide +kernel}

def nerve_0889 : Data Cofaces.Table.row_0889.expanded where
  classifier := Faces.Finite.childFaces_0889
  masks := [1,2,3,4,5,6,7,8,9,16,20,32,33,34,35,36,37,38,39,40,41,64,65,72,73,96,97,104,105]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{4},{2,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{0,3,5},{6},{0,6},{3,6},{0,3,6},{5,6},{0,5,6},{3,5,6},{0,3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,5),(1,2),(3,5),(4,2),(2,5),(5,6)]
               checked := by decide +kernel}

def nerve_0890 : Data Cofaces.Table.row_0890.expanded where
  classifier := Faces.Finite.childFaces_0890
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,32,40,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,128,129,132,144,145,192,193,196,208,209]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{5},{3,5},{6},{0,6},{1,6},{0,1,6},{2,6},{0,2,6},{1,2,6},{0,1,2,6},{3,6},{0,3,6},{1,3,6},{0,1,3,6},{2,3,6},{0,2,3,6},{1,2,3,6},{0,1,2,3,6},{4,6},{0,4,6},{7},{0,7},{2,7},{4,7},{0,4,7},{6,7},{0,6,7},{2,6,7},{4,6,7},{0,4,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,6),(1,2),(2,6),(4,6),(5,3),(3,6),(6,7)]
               checked := by decide +kernel}

def nerve_0891 : Data Cofaces.Table.row_0891.expanded where
  classifier := Faces.Finite.childFaces_0891
  masks := [1,2,3,4,5,6,7,8,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0892 : Data Cofaces.Table.row_0892.expanded where
  classifier := Faces.Finite.childFaces_0892
  masks := [1,2,3,4,5,6,7,8,12,16,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{2,3},{4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,2),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0893 : Data Cofaces.Table.row_0893.expanded where
  classifier := Faces.Finite.childFaces_0893
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,24,32,40,48,56]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{3,4},{5},{3,5},{4,5},{3,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,3),(3,4),(4,5)]
               checked := by decide +kernel}

def nerve_0894 : Data Cofaces.Table.row_0894.expanded where
  classifier := Faces.Finite.childFaces_0894
  masks := [1,2,3,4,5,6,7,8,10,12,14,16,20,32,36,40,44,48,52]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{1,3},{2,3},{1,2,3},{4},{2,4},{5},{2,5},{3,5},{2,3,5},{4,5},{2,4,5}}
  complex_binding := by decide +kernel
  collapse := {point := 5
               steps := [(0,1),(1,2),(2,5),(3,5),(4,5)]
               checked := by decide +kernel}

def nerve_0895 : Data Cofaces.Table.row_0895.expanded where
  classifier := Faces.Finite.childFaces_0895
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,40,64,72,80,88,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{2,4},{3,4},{2,3,4},{5},{3,5},{6},{3,6},{4,6},{3,4,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,2),(2,3),(3,6),(4,6),(5,6)]
               checked := by decide +kernel}

def nerve_0896 : Data Cofaces.Table.row_0896.expanded where
  classifier := Faces.Finite.childFaces_0896
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,40,64,72,80,88,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{2,4},{3,4},{2,3,4},{5},{3,5},{6},{3,6},{4,6},{3,4,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,2),(2,3),(3,6),(4,6),(5,6)]
               checked := by decide +kernel}

def nerve_0897 : Data Cofaces.Table.row_0897.expanded where
  classifier := Faces.Finite.childFaces_0897
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,24,28,32,40,64,72,80,88,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{2,4},{3,4},{2,3,4},{5},{3,5},{6},{3,6},{4,6},{3,4,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,2),(2,3),(3,6),(4,6),(5,6)]
               checked := by decide +kernel}

def nerve_0898 : Data Cofaces.Table.row_0898.expanded where
  classifier := Faces.Finite.childFaces_0898
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,40,48,56,64,80,128,144,160,176,192,208]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{2,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,3,4},{5},{3,5},{4,5},{3,4,5},{6},{4,6},{7},{4,7},{5,7},{4,5,7},{6,7},{4,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,2),(2,3),(3,4),(4,7),(5,7),(6,7)]
               checked := by decide +kernel}

def nerve_0899 : Data Cofaces.Table.row_0899.expanded where
  classifier := Faces.Finite.childFaces_0899
  masks := [1,2,3,4,5,8,9,10,11,16,17,18,19,20,21,24,25,26,27,32,40,64,65,66,68,69,80,81,82,84,85,128,136,160,168]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{3,5},{6},{0,6},{1,6},{2,6},{0,2,6},{4,6},{0,4,6},{1,4,6},{2,4,6},{0,2,4,6},{7},{3,7},{5,7},{3,5,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,4),(1,4),(2,4),(5,3),(6,4),(4,3),(3,7)]
               checked := by decide +kernel}

def nerve_0900 : Data Cofaces.Table.row_0900.expanded where
  classifier := Faces.Finite.childFaces_0900
  masks := [1,2,3,4,8,9,10,11,16,17,18,19,20,24,25,26,27,32,40,64,66,68,80,82,84,128,136,160,168]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{0,4},{1,4},{0,1,4},{2,4},{3,4},{0,3,4},{1,3,4},{0,1,3,4},{5},{3,5},{6},{1,6},{2,6},{4,6},{1,4,6},{2,4,6},{7},{3,7},{5,7},{3,5,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,4),(2,4),(5,3),(6,4),(4,3),(3,7)]
               checked := by decide +kernel}

def nerve_0901 : Data Cofaces.Table.row_0901.expanded where
  classifier := Faces.Finite.childFaces_0901
  masks := [1,2,3,4,5,6,7,8,9,16,17,18,19,20,21,22,23,32,33,34,35,36,37,38,39,40,41,48,49,50,51,52,53,54,55,64,80,128,129,132,136,137,160,161,164,168,169,256,272,320,336]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{0,3,5},{4,5},{0,4,5},{1,4,5},{0,1,4,5},{2,4,5},{0,2,4,5},{1,2,4,5},{0,1,2,4,5},{6},{4,6},{7},{0,7},{2,7},{3,7},{0,3,7},{5,7},{0,5,7},{2,5,7},{3,5,7},{0,3,5,7},{8},{4,8},{6,8},{4,6,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,5),(1,2),(2,5),(3,5),(6,4),(7,5),(5,4),(4,8)]
               checked := by decide +kernel}

def nerve_0902 : Data Cofaces.Table.row_0902.expanded where
  classifier := Faces.Finite.childFaces_0902
  masks := [1,2,3,4,5,8,9,10,11,16,18,24,26,32,33,34,35,36,37,40,41,42,43,64,72,128,129,132,133,160,161,164,165,256,264,272,280,320,328]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{3},{0,3},{1,3},{0,1,3},{4},{1,4},{3,4},{1,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{6},{3,6},{7},{0,7},{2,7},{0,2,7},{5,7},{0,5,7},{2,5,7},{0,2,5,7},{8},{3,8},{4,8},{3,4,8},{6,8},{3,6,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,5),(1,3),(2,5),(4,3),(6,3),(7,5),(5,3),(3,8)]
               checked := by decide +kernel}

def nerve_0903 : Data Cofaces.Table.row_0903.expanded where
  classifier := Faces.Finite.childFaces_0903
  masks := [1,2,3,4,5,6,7,8,9,16,17,18,19,20,21,22,23,32,36,48,52,64,65,66,67,68,69,70,71,72,73,80,81,82,83,84,85,86,87,128,144,256,257,258,264,265,320,321,322,328,329,512,528,544,560,640,656]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{5},{2,5},{4,5},{2,4,5},{6},{0,6},{1,6},{0,1,6},{2,6},{0,2,6},{1,2,6},{0,1,2,6},{3,6},{0,3,6},{4,6},{0,4,6},{1,4,6},{0,1,4,6},{2,4,6},{0,2,4,6},{1,2,4,6},{0,1,2,4,6},{7},{4,7},{8},{0,8},{1,8},{3,8},{0,3,8},{6,8},{0,6,8},{1,6,8},{3,6,8},{0,3,6,8},{9},{4,9},{5,9},{4,5,9},{7,9},{4,7,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,6),(1,6),(2,4),(3,6),(5,4),(7,4),(8,6),(6,4),(4,9)]
               checked := by decide +kernel}

def nerve_0904 : Data Cofaces.Table.row_0904.expanded where
  classifier := Faces.Finite.childFaces_0904
  masks := [1,2,3,4,8,9,10,11,16,18,24,26,32,33,34,35,36,40,41,42,43,64,72,128,132,160,164,256,264,272,280,320,328]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{1,4},{3,4},{1,3,4},{5},{0,5},{1,5},{0,1,5},{2,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{6},{3,6},{7},{2,7},{5,7},{2,5,7},{8},{3,8},{4,8},{3,4,8},{6,8},{3,6,8}}
  complex_binding := by decide +kernel
  collapse := {point := 8
               steps := [(0,1),(1,3),(2,5),(4,3),(6,3),(7,5),(5,3),(3,8)]
               checked := by decide +kernel}

def nerve_0905 : Data Cofaces.Table.row_0905.expanded where
  classifier := Faces.Finite.childFaces_0905
  masks := [1,2,3,4,5,6,7,8,16,17,18,19,20,21,22,23,32,36,48,52,64,65,66,67,68,69,70,71,72,80,81,82,83,84,85,86,87,128,144,256,258,264,320,322,328,512,528,544,560,640,656]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{5},{2,5},{4,5},{2,4,5},{6},{0,6},{1,6},{0,1,6},{2,6},{0,2,6},{1,2,6},{0,1,2,6},{3,6},{4,6},{0,4,6},{1,4,6},{0,1,4,6},{2,4,6},{0,2,4,6},{1,2,4,6},{0,1,2,4,6},{7},{4,7},{8},{1,8},{3,8},{6,8},{1,6,8},{3,6,8},{9},{4,9},{5,9},{4,5,9},{7,9},{4,7,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,1),(1,6),(2,4),(3,6),(5,4),(7,4),(8,6),(6,4),(4,9)]
               checked := by decide +kernel}

def nerve_0906 : Data Cofaces.Table.row_0906.expanded where
  classifier := Faces.Finite.childFaces_0906
  masks := [1,2,3,4,5,6,7,8,9,16,17,18,19,20,21,22,23,32,36,48,52,64,65,66,67,68,69,70,71,72,73,80,81,82,83,84,85,86,87,128,144,256,257,264,265,320,321,328,329,512,528,544,560,640,656]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{4},{0,4},{1,4},{0,1,4},{2,4},{0,2,4},{1,2,4},{0,1,2,4},{5},{2,5},{4,5},{2,4,5},{6},{0,6},{1,6},{0,1,6},{2,6},{0,2,6},{1,2,6},{0,1,2,6},{3,6},{0,3,6},{4,6},{0,4,6},{1,4,6},{0,1,4,6},{2,4,6},{0,2,4,6},{1,2,4,6},{0,1,2,4,6},{7},{4,7},{8},{0,8},{3,8},{0,3,8},{6,8},{0,6,8},{3,6,8},{0,3,6,8},{9},{4,9},{5,9},{4,5,9},{7,9},{4,7,9}}
  complex_binding := by decide +kernel
  collapse := {point := 9
               steps := [(0,6),(1,2),(2,4),(3,6),(5,4),(7,4),(8,6),(6,4),(4,9)]
               checked := by decide +kernel}

def nerve_0907 : Data Cofaces.Table.row_0907.expanded where
  classifier := Faces.Finite.childFaces_0907
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,64,72,96,104,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,256,288,512,513,516,528,529,640,641,644,656,657,1024,1056,1088,1120,1280,1312]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{5},{0,5},{1,5},{0,1,5},{2,5},{0,2,5},{1,2,5},{0,1,2,5},{3,5},{0,3,5},{1,3,5},{0,1,3,5},{2,3,5},{0,2,3,5},{1,2,3,5},{0,1,2,3,5},{6},{3,6},{5,6},{3,5,6},{7},{0,7},{1,7},{0,1,7},{2,7},{0,2,7},{1,2,7},{0,1,2,7},{3,7},{0,3,7},{1,3,7},{0,1,3,7},{2,3,7},{0,2,3,7},{1,2,3,7},{0,1,2,3,7},{4,7},{0,4,7},{5,7},{0,5,7},{1,5,7},{0,1,5,7},{2,5,7},{0,2,5,7},{1,2,5,7},{0,1,2,5,7},{3,5,7},{0,3,5,7},{1,3,5,7},{0,1,3,5,7},{2,3,5,7},{0,2,3,5,7},{1,2,3,5,7},{0,1,2,3,5,7},{8},{5,8},{9},{0,9},{2,9},{4,9},{0,4,9},{7,9},{0,7,9},{2,7,9},{4,7,9},{0,4,7,9},{10},{5,10},{6,10},{5,6,10},{8,10},{5,8,10}}
  complex_binding := by decide +kernel
  collapse := {point := 10
               steps := [(0,7),(1,2),(2,7),(3,5),(4,7),(6,5),(8,5),(9,7),(7,5),(5,10)]
               checked := by decide +kernel}

def nerve_0908 : Data Cofaces.Table.row_0908.expanded where
  classifier := Faces.Finite.childFaces_0908
  masks := [1,2,3,4,8,10,12]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{1,3},{2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,3),(2,3)]
               checked := by decide +kernel}

def nerve_0909 : Data Cofaces.Table.row_0909.expanded where
  classifier := Faces.Finite.childFaces_0909
  masks := [1,2,3,4,8,12,16,18,20,24,28]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{2,3},{4},{1,4},{2,4},{3,4},{2,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,4),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0910 : Data Cofaces.Table.row_0910.expanded where
  classifier := Faces.Finite.childFaces_0910
  masks := [1,2,4,5,8,9,10,12,13,16,18,24,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{0,3},{1,3},{2,3},{0,2,3},{4},{1,4},{3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,2),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def nerve_0911 : Data Cofaces.Table.row_0911.expanded where
  classifier := Faces.Finite.childFaces_0911
  masks := [1,2,3,4,8,9,10,11,16,18,20,24,26,32,34,36,40,42,48,50,52,56,58,64,72,96,104]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{1,4},{2,4},{3,4},{1,3,4},{5},{1,5},{2,5},{3,5},{1,3,5},{4,5},{1,4,5},{2,4,5},{3,4,5},{1,3,4,5},{6},{3,6},{5,6},{3,5,6}}
  complex_binding := by decide +kernel
  collapse := {point := 6
               steps := [(0,1),(1,3),(2,4),(3,5),(4,5),(5,6)]
               checked := by decide +kernel}

def nerve_0912 : Data Cofaces.Table.row_0912.expanded where
  classifier := Faces.Finite.childFaces_0912
  masks := [1,2,3,4,8,9,10,11,16,20,32,34,36,40,42,48,52,64,66,68,72,74,80,84,96,98,100,104,106,112,116,128,136,192,200]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{3},{0,3},{1,3},{0,1,3},{4},{2,4},{5},{1,5},{2,5},{3,5},{1,3,5},{4,5},{2,4,5},{6},{1,6},{2,6},{3,6},{1,3,6},{4,6},{2,4,6},{5,6},{1,5,6},{2,5,6},{3,5,6},{1,3,5,6},{4,5,6},{2,4,5,6},{7},{3,7},{6,7},{3,6,7}}
  complex_binding := by decide +kernel
  collapse := {point := 7
               steps := [(0,1),(1,3),(2,4),(3,6),(4,5),(5,6),(6,7)]
               checked := by decide +kernel}

def nerve_0913 : Data Cofaces.Table.row_0913.expanded where
  classifier := Faces.Finite.childFaces_0913
  masks := [1,2,4,5,8,10,16,18,20,24,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{3},{1,3},{4},{1,4},{2,4},{3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,2),(1,3),(2,4),(3,4)]
               checked := by decide +kernel}

def nerve_0914 : Data Cofaces.Table.row_0914.expanded where
  classifier := Faces.Finite.childFaces_0914
  masks := [1,2,4,5,6,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{2},{0,2},{1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,2),(1,2),(2,3)]
               checked := by decide +kernel}

end RauzyN4.Coloured.Common.Cofaces.Nerves.Table

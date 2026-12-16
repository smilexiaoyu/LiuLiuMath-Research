import RauzyN4.OriginalNerveCertificates
import RauzyN4.CofaceRootData

noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.Nerves.Table
open Faces
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def root_nerve_00 : Data Faces.Finite.root_cover_00.members where
  classifier := Faces.Finite.root_faces_00
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def root_nerve_01 : Data Faces.Finite.root_cover_01.members where
  classifier := Faces.Finite.root_faces_01
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def root_nerve_02 : Data Faces.Finite.root_cover_02.members where
  classifier := Faces.Finite.root_faces_02
  masks := [1]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0}}
  complex_binding := by decide +kernel
  collapse := {point := 0
               steps := []
               checked := by decide +kernel}

def root_nerve_03 : Data Faces.Finite.root_cover_03.members where
  classifier := Faces.Finite.root_faces_03
  masks := [1,2,3,4,6,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def root_nerve_04 : Data Faces.Finite.root_cover_04.members where
  classifier := Faces.Finite.root_faces_04
  masks := [1,2,3,4,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def root_nerve_05 : Data Faces.Finite.root_cover_05.members where
  classifier := Faces.Finite.root_faces_05
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,24,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{1,4},{0,1,4},{3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def root_nerve_06 : Data Faces.Finite.root_cover_06.members where
  classifier := Faces.Finite.root_faces_06
  masks := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,24,26]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2},{3},{0,3},{1,3},{0,1,3},{2,3},{0,2,3},{1,2,3},{0,1,2,3},{4},{0,4},{1,4},{0,1,4},{3,4},{1,3,4}}
  complex_binding := by decide +kernel
  collapse := {point := 4
               steps := [(0,1),(1,3),(2,3),(3,4)]
               checked := by decide +kernel}

def root_nerve_07 : Data Faces.Finite.root_cover_07.members where
  classifier := Faces.Finite.root_faces_07
  masks := [1,2,3,4,6]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def root_nerve_08 : Data Faces.Finite.root_cover_08.members where
  classifier := Faces.Finite.root_faces_08
  masks := [1,2,3,4,6,8,10,12,14]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{1,2},{3},{1,3},{2,3},{1,2,3}}
  complex_binding := by decide +kernel
  collapse := {point := 3
               steps := [(0,1),(1,2),(2,3)]
               checked := by decide +kernel}

def root_nerve_09 : Data Faces.Finite.root_cover_09.members where
  classifier := Faces.Finite.root_faces_09
  masks := [1]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0}}
  complex_binding := by decide +kernel
  collapse := {point := 0
               steps := []
               checked := by decide +kernel}

def root_nerve_10 : Data Faces.Finite.root_cover_10.members where
  classifier := Faces.Finite.root_faces_10
  masks := [1,2,3]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1}}
  complex_binding := by decide +kernel
  collapse := {point := 1
               steps := [(0,1)]
               checked := by decide +kernel}

def root_nerve_11 : Data Faces.Finite.root_cover_11.members where
  classifier := Faces.Finite.root_faces_11
  masks := [1,2,3,4,5,6,7]
  mask_binding := rfl
  valid := by decide +kernel
  length_bound := by decide +kernel
  complex := {{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}}
  complex_binding := by decide +kernel
  collapse := {point := 2
               steps := [(0,1),(1,2)]
               checked := by decide +kernel}

def rootData : (r : Fin 12) → Data (Faces.Finite.rootCover r).members
  | ⟨0,_⟩ => root_nerve_00
  | ⟨1,_⟩ => root_nerve_01
  | ⟨2,_⟩ => root_nerve_02
  | ⟨3,_⟩ => root_nerve_03
  | ⟨4,_⟩ => root_nerve_04
  | ⟨5,_⟩ => root_nerve_05
  | ⟨6,_⟩ => root_nerve_06
  | ⟨7,_⟩ => root_nerve_07
  | ⟨8,_⟩ => root_nerve_08
  | ⟨9,_⟩ => root_nerve_09
  | ⟨10,_⟩ => root_nerve_10
  | ⟨11,_⟩ => root_nerve_11
  | ⟨n+12,h⟩ => False.elim (by omega)

theorem all_twelve_original_root_nerves_contractible (r : Fin 12) :
    ContractibleSpace (originalNerve (Faces.Finite.rootCover r).members) :=
  originalNerve_contractible (rootData r)

end RauzyN4.Coloured.Common.Cofaces.Nerves.Table

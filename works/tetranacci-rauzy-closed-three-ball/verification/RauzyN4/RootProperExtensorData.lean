import RauzyN4.OriginalJointExtensors
import RauzyN4.CofaceRootData

noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.RootProperExtensors
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

def data_00 : ProperJoints.Data Faces.Finite.root_cover_00.members where
  classifier := Faces.Finite.root_faces_00
  kinds := [.single,.single,.point,.single,.arc 38,.arc 57,.point]
  checked := by decide +kernel

def data_01 : ProperJoints.Data Faces.Finite.root_cover_01.members where
  classifier := Faces.Finite.root_faces_01
  kinds := [.single,.single,.arc 35]
  checked := by decide +kernel

def data_02 : ProperJoints.Data Faces.Finite.root_cover_02.members where
  classifier := Faces.Finite.root_faces_02
  kinds := [.single]
  checked := by decide +kernel

def data_03 : ProperJoints.Data Faces.Finite.root_cover_03.members where
  classifier := Faces.Finite.root_faces_03
  kinds := [.single,.single,.arc 32,.single,.arc 8,.single,.arc 10,.arc 56,.point]
  checked := by decide +kernel

def data_04 : ProperJoints.Data Faces.Finite.root_cover_04.members where
  classifier := Faces.Finite.root_faces_04
  kinds := [.single,.single,.arc 26,.single,.arc 7]
  checked := by decide +kernel

def data_05 : ProperJoints.Data Faces.Finite.root_cover_05.members where
  classifier := Faces.Finite.root_faces_05
  kinds := [.single,.single,.arc 19,.single,.point,.point,.point,.single,.point,.arc 3,.point,.arc 42,.point,.point,.point,.single,.point,.arc 9,.point,.arc 37,.point]
  checked := by decide +kernel

def data_06 : ProperJoints.Data Faces.Finite.root_cover_06.members where
  classifier := Faces.Finite.root_faces_06
  kinds := [.single,.single,.arc 19,.single,.point,.point,.point,.single,.point,.arc 3,.point,.arc 42,.point,.point,.point,.single,.point,.arc 9,.point,.arc 37,.point]
  checked := by decide +kernel

def data_07 : ProperJoints.Data Faces.Finite.root_cover_07.members where
  classifier := Faces.Finite.root_faces_07
  kinds := [.single,.single,.arc 26,.single,.arc 7]
  checked := by decide +kernel

def data_08 : ProperJoints.Data Faces.Finite.root_cover_08.members where
  classifier := Faces.Finite.root_faces_08
  kinds := [.single,.single,.arc 32,.single,.arc 8,.single,.arc 10,.arc 56,.point]
  checked := by decide +kernel

def data_09 : ProperJoints.Data Faces.Finite.root_cover_09.members where
  classifier := Faces.Finite.root_faces_09
  kinds := [.single]
  checked := by decide +kernel

def data_10 : ProperJoints.Data Faces.Finite.root_cover_10.members where
  classifier := Faces.Finite.root_faces_10
  kinds := [.single,.single,.arc 35]
  checked := by decide +kernel

def data_11 : ProperJoints.Data Faces.Finite.root_cover_11.members where
  classifier := Faces.Finite.root_faces_11
  kinds := [.single,.single,.point,.single,.arc 38,.arc 57,.point]
  checked := by decide +kernel

def evidence : (r : Fin 12) → ProperJoints.Data (Faces.Finite.rootCover r).members
  | ⟨0,_⟩ => data_00
  | ⟨1,_⟩ => data_01
  | ⟨2,_⟩ => data_02
  | ⟨3,_⟩ => data_03
  | ⟨4,_⟩ => data_04
  | ⟨5,_⟩ => data_05
  | ⟨6,_⟩ => data_06
  | ⟨7,_⟩ => data_07
  | ⟨8,_⟩ => data_08
  | ⟨9,_⟩ => data_09
  | ⟨10,_⟩ => data_10
  | ⟨11,_⟩ => data_11
  | ⟨n+12,h⟩ => False.elim (by omega)

end RauzyN4.Coloured.Common.Cofaces.RootProperExtensors

import RauzyN4.CofaceRootGeometry

noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.Faces.Finite
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

def root_cover_00 : RootCover 0 where
  members := [(27,![-1,0,0,1]),(34,![-1,0,0,1]),(37,![-1,0,0,1])]
  covers := by decide +kernel
  no_extra := by decide +kernel

def root_faces_00 : Classifier root_cover_00.members where
  good := [(1,known_0000,![-1,0,0,1]),(2,known_0001,![-1,0,0,1]),(3,known_0002,![-1,0,0,1]),(4,known_0003,![-1,0,0,1]),(5,known_0004,![-1,0,0,1]),(6,known_0005,![-1,0,0,1]),(7,known_0006,![-1,0,0,1])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 254
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def root_cover_01 : RootCover 1 where
  members := [(25,![-1,0,1,0]),(32,![-1,0,1,0])]
  covers := by decide +kernel
  no_extra := by decide +kernel

def root_faces_01 : Classifier root_cover_01.members where
  good := [(1,known_0007,![-1,0,1,0]),(2,known_0008,![-1,0,1,0]),(3,known_0009,![-1,0,1,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def root_cover_02 : RootCover 2 where
  members := [(22,![-1,1,0,0])]
  covers := by decide +kernel
  no_extra := by decide +kernel

def root_faces_02 : Classifier root_cover_02.members where
  good := [(1,known_0010,![-1,1,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 2
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def root_cover_03 : RootCover 3 where
  members := [(13,![0,-1,0,1]),(14,![0,-1,0,1]),(31,![0,-1,0,1]),(36,![0,-1,0,1])]
  covers := by decide +kernel
  no_extra := by decide +kernel

def root_faces_03 : Classifier root_cover_03.members where
  good := [(1,known_0011,![0,-1,0,1]),(2,known_0012,![0,-1,0,1]),(3,known_0013,![0,-1,0,1]),(4,known_0014,![0,-1,0,1]),(6,known_0015,![0,-1,0,1]),(8,known_0016,![0,-1,0,1]),(10,known_0017,![0,-1,0,1]),(12,known_0018,![0,-1,0,1]),(14,known_0019,![0,-1,0,1])]
  bad := [(5,.pair (2,![0,-1,0,1]) (0,![0,0,0,0])),(9,.pair (3,![0,-1,0,1]) (0,![0,0,0,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 21854
  badMasks := [5,9]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def root_cover_04 : RootCover 4 where
  members := [(10,![0,-1,1,0]),(11,![0,-1,1,0]),(30,![0,-1,1,0])]
  covers := by decide +kernel
  no_extra := by decide +kernel

def root_faces_04 : Classifier root_cover_04.members where
  good := [(1,known_0020,![0,-1,1,0]),(2,known_0021,![0,-1,1,0]),(3,known_0022,![0,-1,1,0]),(4,known_0023,![0,-1,1,0]),(6,known_0024,![0,-1,1,0])]
  bad := [(5,.pair (2,![0,-1,1,0]) (0,![0,0,0,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 94
  badMasks := [5]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def root_cover_05 : RootCover 5 where
  members := [(6,![0,0,-1,1]),(7,![0,0,-1,1]),(19,![0,0,-1,1]),(20,![0,0,-1,1]),(35,![0,0,-1,1])]
  covers := by decide +kernel
  no_extra := by decide +kernel

def root_faces_05 : Classifier root_cover_05.members where
  good := [(1,known_0025,![0,0,-1,1]),(2,known_0026,![0,0,-1,1]),(3,known_0027,![0,0,-1,1]),(4,known_0028,![0,0,-1,1]),(5,known_0029,![0,0,-1,1]),(6,known_0030,![0,0,-1,1]),(7,known_0031,![0,0,-1,1]),(8,known_0032,![0,0,-1,1]),(9,known_0033,![0,0,-1,1]),(10,known_0034,![0,0,-1,1]),(11,known_0035,![0,0,-1,1]),(12,known_0036,![0,0,-1,1]),(13,known_0037,![0,0,-1,1]),(14,known_0038,![0,0,-1,1]),(15,known_0039,![0,0,-1,1]),(16,known_0040,![0,0,-1,1]),(17,known_0041,![0,0,-1,1]),(18,known_0042,![0,0,-1,1]),(19,known_0043,![0,0,-1,1]),(24,known_0044,![0,0,-1,1]),(26,known_0045,![0,0,-1,1])]
  bad := [(20,.pair (3,![0,0,-1,1]) (1,![0,0,0,0])),(25,.common 371 ![0,0,-1,1])]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 84934654
  badMasks := [20,25]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def root_cover_06 : RootCover 6 where
  members := [(6,![0,0,0,0]),(7,![0,0,0,0]),(19,![0,0,0,0]),(20,![0,0,0,0]),(35,![0,0,0,0])]
  covers := by decide +kernel
  no_extra := by decide +kernel

def root_faces_06 : Classifier root_cover_06.members where
  good := [(1,known_0025,![0,0,0,0]),(2,known_0026,![0,0,0,0]),(3,known_0027,![0,0,0,0]),(4,known_0028,![0,0,0,0]),(5,known_0029,![0,0,0,0]),(6,known_0030,![0,0,0,0]),(7,known_0031,![0,0,0,0]),(8,known_0032,![0,0,0,0]),(9,known_0033,![0,0,0,0]),(10,known_0034,![0,0,0,0]),(11,known_0035,![0,0,0,0]),(12,known_0036,![0,0,0,0]),(13,known_0037,![0,0,0,0]),(14,known_0038,![0,0,0,0]),(15,known_0039,![0,0,0,0]),(16,known_0040,![0,0,0,0]),(17,known_0041,![0,0,0,0]),(18,known_0042,![0,0,0,0]),(19,known_0043,![0,0,0,0]),(24,known_0044,![0,0,0,0]),(26,known_0045,![0,0,0,0])]
  bad := [(20,.pair (3,![0,0,0,0]) (1,![0,0,1,-1])),(25,.common 371 ![0,0,0,0])]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 84934654
  badMasks := [20,25]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def root_cover_07 : RootCover 7 where
  members := [(10,![0,0,0,0]),(11,![0,0,0,0]),(30,![0,0,0,0])]
  covers := by decide +kernel
  no_extra := by decide +kernel

def root_faces_07 : Classifier root_cover_07.members where
  good := [(1,known_0020,![0,0,0,0]),(2,known_0021,![0,0,0,0]),(3,known_0022,![0,0,0,0]),(4,known_0023,![0,0,0,0]),(6,known_0024,![0,0,0,0])]
  bad := [(5,.pair (2,![0,0,0,0]) (0,![0,1,-1,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 94
  badMasks := [5]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def root_cover_08 : RootCover 8 where
  members := [(13,![0,0,0,0]),(14,![0,0,0,0]),(31,![0,0,0,0]),(36,![0,0,0,0])]
  covers := by decide +kernel
  no_extra := by decide +kernel

def root_faces_08 : Classifier root_cover_08.members where
  good := [(1,known_0011,![0,0,0,0]),(2,known_0012,![0,0,0,0]),(3,known_0013,![0,0,0,0]),(4,known_0014,![0,0,0,0]),(6,known_0015,![0,0,0,0]),(8,known_0016,![0,0,0,0]),(10,known_0017,![0,0,0,0]),(12,known_0018,![0,0,0,0]),(14,known_0019,![0,0,0,0])]
  bad := [(5,.pair (2,![0,0,0,0]) (0,![0,1,0,-1])),(9,.pair (3,![0,0,0,0]) (0,![0,1,0,-1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 21854
  badMasks := [5,9]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def root_cover_09 : RootCover 9 where
  members := [(22,![0,0,0,0])]
  covers := by decide +kernel
  no_extra := by decide +kernel

def root_faces_09 : Classifier root_cover_09.members where
  good := [(1,known_0010,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 2
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def root_cover_10 : RootCover 10 where
  members := [(25,![0,0,0,0]),(32,![0,0,0,0])]
  covers := by decide +kernel
  no_extra := by decide +kernel

def root_faces_10 : Classifier root_cover_10.members where
  good := [(1,known_0007,![0,0,0,0]),(2,known_0008,![0,0,0,0]),(3,known_0009,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def root_cover_11 : RootCover 11 where
  members := [(27,![0,0,0,0]),(34,![0,0,0,0]),(37,![0,0,0,0])]
  covers := by decide +kernel
  no_extra := by decide +kernel

def root_faces_11 : Classifier root_cover_11.members where
  good := [(1,known_0000,![0,0,0,0]),(2,known_0001,![0,0,0,0]),(3,known_0002,![0,0,0,0]),(4,known_0003,![0,0,0,0]),(5,known_0004,![0,0,0,0]),(6,known_0005,![0,0,0,0]),(7,known_0006,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 254
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def rootCover : (r : Fin 12) → RootCover r
  | ⟨0,_⟩ => root_cover_00
  | ⟨1,_⟩ => root_cover_01
  | ⟨2,_⟩ => root_cover_02
  | ⟨3,_⟩ => root_cover_03
  | ⟨4,_⟩ => root_cover_04
  | ⟨5,_⟩ => root_cover_05
  | ⟨6,_⟩ => root_cover_06
  | ⟨7,_⟩ => root_cover_07
  | ⟨8,_⟩ => root_cover_08
  | ⟨9,_⟩ => root_cover_09
  | ⟨10,_⟩ => root_cover_10
  | ⟨11,_⟩ => root_cover_11
  | ⟨n+12,h⟩ => False.elim (by omega)

def rootClassifier : (r : Fin 12) → Classifier (rootCover r).members
  | ⟨0,_⟩ => root_faces_00
  | ⟨1,_⟩ => root_faces_01
  | ⟨2,_⟩ => root_faces_02
  | ⟨3,_⟩ => root_faces_03
  | ⟨4,_⟩ => root_faces_04
  | ⟨5,_⟩ => root_faces_05
  | ⟨6,_⟩ => root_faces_06
  | ⟨7,_⟩ => root_faces_07
  | ⟨8,_⟩ => root_faces_08
  | ⟨9,_⟩ => root_faces_09
  | ⟨10,_⟩ => root_faces_10
  | ⟨11,_⟩ => root_faces_11
  | ⟨n+12,h⟩ => False.elim (by omega)

end RauzyN4.Coloured.Common.Cofaces.Faces.Finite

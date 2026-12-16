import RauzyN4.CofaceChildFaces09

noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.Faces.Finite
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

def childFaces_0610 : Classifier Table.row_0610.expanded where
  good := [(1,known_0070,![0,0,0,0]),(2,known_0010,![0,1,-1,1]),(3,known_0739,![0,0,0,0]),(4,known_0067,![0,1,-1,0]),(5,known_0728,![0,0,0,0]),(6,known_0069,![0,1,-1,0]),(7,known_0741,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 254
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0611 : Classifier Table.row_0611.expanded where
  good := [(1,known_0010,![0,1,-1,1]),(2,known_0067,![0,1,-1,0]),(3,known_0069,![0,1,-1,0]),(4,known_0023,![0,0,0,1]),(5,known_0508,![0,0,0,1]),(6,known_0507,![0,0,0,1]),(7,known_0509,![0,0,0,1])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 254
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0612 : Classifier Table.row_0612.expanded where
  good := [(1,known_0070,![0,0,0,0]),(2,known_0010,![0,1,-1,1]),(3,known_0739,![0,0,0,0]),(4,known_0067,![0,1,-1,0]),(5,known_0728,![0,0,0,0]),(6,known_0069,![0,1,-1,0]),(7,known_0741,![0,0,0,0]),(8,known_0023,![0,0,0,1]),(9,known_0088,![0,0,0,0]),(10,known_0508,![0,0,0,1]),(11,known_0740,![0,0,0,0]),(12,known_0507,![0,0,0,1]),(13,known_0729,![0,0,0,0]),(14,known_0509,![0,0,0,1]),(15,known_0742,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 65534
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0613 : Classifier Table.row_0613.expanded where
  good := [(1,known_0020,![0,0,0,0]),(2,known_0021,![0,0,0,0]),(3,known_0022,![0,0,0,0]),(4,known_0070,![0,0,0,0]),(5,known_0071,![0,0,0,0]),(6,known_0072,![0,0,0,0]),(7,known_0073,![0,0,0,0]),(8,known_0010,![0,1,-1,1]),(10,known_0722,![0,0,0,0]),(12,known_0739,![0,0,0,0]),(14,known_0743,![0,0,0,0]),(16,known_0023,![0,0,0,0]),(18,known_0024,![0,0,0,0]),(20,known_0074,![0,0,0,0]),(22,known_0075,![0,0,0,0]),(24,known_0723,![0,0,0,0]),(26,known_0724,![0,0,0,0]),(28,known_0744,![0,0,0,0]),(30,known_0745,![0,0,0,0])]
  bad := [(9,.pair (0,![0,1,-1,0]) (0,![1,0,-1,1])),(17,.pair (2,![0,0,0,0]) (0,![0,1,-1,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 1431655934
  badMasks := [9,17]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0614 : Classifier Table.row_0614.expanded where
  good := [(1,known_0020,![0,0,0,0]),(2,known_0021,![0,0,0,0]),(3,known_0022,![0,0,0,0]),(4,known_0010,![0,1,-1,1]),(6,known_0722,![0,0,0,0]),(8,known_0023,![0,0,0,0]),(10,known_0024,![0,0,0,0]),(12,known_0723,![0,0,0,0]),(14,known_0724,![0,0,0,0]),(16,known_0023,![0,0,0,1]),(18,known_0085,![0,0,0,0]),(20,known_0508,![0,0,0,1]),(22,known_0746,![0,0,0,0]),(24,known_0086,![0,0,0,0]),(26,known_0087,![0,0,0,0]),(28,known_0747,![0,0,0,0]),(30,known_0748,![0,0,0,0])]
  bad := [(5,.pair (0,![0,1,-1,0]) (0,![1,0,-1,1])),(9,.pair (2,![0,0,0,0]) (0,![0,1,-1,0])),(17,.pair (2,![0,0,0,1]) (0,![0,1,-1,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 1431655774
  badMasks := [5,9,17]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0615 : Classifier Table.row_0615.expanded where
  good := [(1,known_0020,![0,0,0,0]),(2,known_0021,![0,0,0,0]),(3,known_0022,![0,0,0,0]),(4,known_0070,![0,0,0,0]),(5,known_0071,![0,0,0,0]),(6,known_0072,![0,0,0,0]),(7,known_0073,![0,0,0,0]),(8,known_0010,![0,1,-1,1]),(10,known_0722,![0,0,0,0]),(12,known_0739,![0,0,0,0]),(14,known_0743,![0,0,0,0]),(16,known_0023,![0,0,0,0]),(18,known_0024,![0,0,0,0]),(20,known_0074,![0,0,0,0]),(22,known_0075,![0,0,0,0]),(24,known_0723,![0,0,0,0]),(26,known_0724,![0,0,0,0]),(28,known_0744,![0,0,0,0]),(30,known_0745,![0,0,0,0]),(32,known_0023,![0,0,0,1]),(34,known_0085,![0,0,0,0]),(36,known_0088,![0,0,0,0]),(38,known_0089,![0,0,0,0]),(40,known_0508,![0,0,0,1]),(42,known_0746,![0,0,0,0]),(44,known_0740,![0,0,0,0]),(46,known_0749,![0,0,0,0]),(48,known_0086,![0,0,0,0]),(50,known_0087,![0,0,0,0]),(52,known_0090,![0,0,0,0]),(54,known_0091,![0,0,0,0]),(56,known_0747,![0,0,0,0]),(58,known_0748,![0,0,0,0]),(60,known_0750,![0,0,0,0]),(62,known_0751,![0,0,0,0])]
  bad := [(9,.pair (0,![0,1,-1,0]) (0,![1,0,-1,1])),(17,.pair (2,![0,0,0,0]) (0,![0,1,-1,0])),(33,.pair (2,![0,0,0,1]) (0,![0,1,-1,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 6148914691236517374
  badMasks := [9,17,33]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0616 : Classifier Table.row_0616.expanded where
  good := [(1,known_0020,![0,0,0,0]),(2,known_0021,![0,0,0,0]),(3,known_0022,![0,0,0,0]),(4,known_0070,![0,0,0,0]),(5,known_0071,![0,0,0,0]),(6,known_0072,![0,0,0,0]),(7,known_0073,![0,0,0,0]),(8,known_0010,![0,1,-1,1]),(10,known_0722,![0,0,0,0]),(12,known_0739,![0,0,0,0]),(14,known_0743,![0,0,0,0]),(16,known_0067,![0,1,-1,0]),(18,known_0719,![0,0,0,0]),(20,known_0728,![0,0,0,0]),(22,known_0730,![0,0,0,0]),(24,known_0069,![0,1,-1,0]),(26,known_0725,![0,0,0,0]),(28,known_0741,![0,0,0,0]),(30,known_0752,![0,0,0,0]),(32,known_0023,![0,0,0,0]),(34,known_0024,![0,0,0,0]),(36,known_0074,![0,0,0,0]),(38,known_0075,![0,0,0,0]),(40,known_0723,![0,0,0,0]),(42,known_0724,![0,0,0,0]),(44,known_0744,![0,0,0,0]),(46,known_0745,![0,0,0,0]),(48,known_0720,![0,0,0,0]),(50,known_0721,![0,0,0,0]),(52,known_0731,![0,0,0,0]),(54,known_0732,![0,0,0,0]),(56,known_0726,![0,0,0,0]),(58,known_0727,![0,0,0,0]),(60,known_0753,![0,0,0,0]),(62,known_0754,![0,0,0,0])]
  bad := [(9,.pair (0,![0,1,-1,0]) (0,![1,0,-1,1])),(17,.pair (0,![0,1,-1,0]) (0,![1,0,-1,1])),(33,.pair (2,![0,0,0,0]) (0,![0,1,-1,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 6148914691236517374
  badMasks := [9,17,33]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0617 : Classifier Table.row_0617.expanded where
  good := [(1,known_0020,![0,0,0,0]),(2,known_0021,![0,0,0,0]),(3,known_0022,![0,0,0,0]),(4,known_0010,![0,1,-1,1]),(6,known_0722,![0,0,0,0]),(8,known_0067,![0,1,-1,0]),(10,known_0719,![0,0,0,0]),(12,known_0069,![0,1,-1,0]),(14,known_0725,![0,0,0,0]),(16,known_0023,![0,0,0,0]),(18,known_0024,![0,0,0,0]),(20,known_0723,![0,0,0,0]),(22,known_0724,![0,0,0,0]),(24,known_0720,![0,0,0,0]),(26,known_0721,![0,0,0,0]),(28,known_0726,![0,0,0,0]),(30,known_0727,![0,0,0,0]),(32,known_0023,![0,0,0,1]),(34,known_0085,![0,0,0,0]),(36,known_0508,![0,0,0,1]),(38,known_0746,![0,0,0,0]),(40,known_0507,![0,0,0,1]),(42,known_0733,![0,0,0,0]),(44,known_0509,![0,0,0,1]),(46,known_0755,![0,0,0,0]),(48,known_0086,![0,0,0,0]),(50,known_0087,![0,0,0,0]),(52,known_0747,![0,0,0,0]),(54,known_0748,![0,0,0,0]),(56,known_0734,![0,0,0,0]),(58,known_0735,![0,0,0,0]),(60,known_0756,![0,0,0,0]),(62,known_0757,![0,0,0,0])]
  bad := [(5,.pair (0,![0,1,-1,0]) (0,![1,0,-1,1])),(9,.pair (0,![0,1,-1,0]) (0,![1,0,-1,1])),(17,.pair (2,![0,0,0,0]) (0,![0,1,-1,0])),(33,.pair (2,![0,0,0,1]) (0,![0,1,-1,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 6148914691236517214
  badMasks := [5,9,17,33]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0618 : Classifier Table.row_0618.expanded where
  good := [(1,known_0020,![0,0,0,0]),(2,known_0021,![0,0,0,0]),(3,known_0022,![0,0,0,0]),(4,known_0070,![0,0,0,0]),(5,known_0071,![0,0,0,0]),(6,known_0072,![0,0,0,0]),(7,known_0073,![0,0,0,0]),(8,known_0010,![0,1,-1,1]),(10,known_0722,![0,0,0,0]),(12,known_0739,![0,0,0,0]),(14,known_0743,![0,0,0,0]),(16,known_0067,![0,1,-1,0]),(18,known_0719,![0,0,0,0]),(20,known_0728,![0,0,0,0]),(22,known_0730,![0,0,0,0]),(24,known_0069,![0,1,-1,0]),(26,known_0725,![0,0,0,0]),(28,known_0741,![0,0,0,0]),(30,known_0752,![0,0,0,0]),(32,known_0023,![0,0,0,0]),(34,known_0024,![0,0,0,0]),(36,known_0074,![0,0,0,0]),(38,known_0075,![0,0,0,0]),(40,known_0723,![0,0,0,0]),(42,known_0724,![0,0,0,0]),(44,known_0744,![0,0,0,0]),(46,known_0745,![0,0,0,0]),(48,known_0720,![0,0,0,0]),(50,known_0721,![0,0,0,0]),(52,known_0731,![0,0,0,0]),(54,known_0732,![0,0,0,0]),(56,known_0726,![0,0,0,0]),(58,known_0727,![0,0,0,0]),(60,known_0753,![0,0,0,0]),(62,known_0754,![0,0,0,0]),(64,known_0023,![0,0,0,1]),(66,known_0085,![0,0,0,0]),(68,known_0088,![0,0,0,0]),(70,known_0089,![0,0,0,0]),(72,known_0508,![0,0,0,1]),(74,known_0746,![0,0,0,0]),(76,known_0740,![0,0,0,0]),(78,known_0749,![0,0,0,0]),(80,known_0507,![0,0,0,1]),(82,known_0733,![0,0,0,0]),(84,known_0729,![0,0,0,0]),(86,known_0736,![0,0,0,0]),(88,known_0509,![0,0,0,1]),(90,known_0755,![0,0,0,0]),(92,known_0742,![0,0,0,0]),(94,known_0758,![0,0,0,0]),(96,known_0086,![0,0,0,0]),(98,known_0087,![0,0,0,0]),(100,known_0090,![0,0,0,0]),(102,known_0091,![0,0,0,0]),(104,known_0747,![0,0,0,0]),(106,known_0748,![0,0,0,0]),(108,known_0750,![0,0,0,0]),(110,known_0751,![0,0,0,0]),(112,known_0734,![0,0,0,0]),(114,known_0735,![0,0,0,0]),(116,known_0737,![0,0,0,0]),(118,known_0738,![0,0,0,0]),(120,known_0756,![0,0,0,0]),(122,known_0757,![0,0,0,0]),(124,known_0759,![0,0,0,0]),(126,known_0760,![0,0,0,0])]
  bad := [(9,.pair (0,![0,1,-1,0]) (0,![1,0,-1,1])),(17,.pair (0,![0,1,-1,0]) (0,![1,0,-1,1])),(33,.pair (2,![0,0,0,0]) (0,![0,1,-1,0])),(65,.pair (2,![0,0,0,1]) (0,![0,1,-1,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 113427455640312821154458202477256070654
  badMasks := [9,17,33,65]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0619 : Classifier Table.row_0619.expanded where
  good := [(1,known_0020,![0,0,0,0]),(2,known_0021,![0,0,0,0]),(3,known_0022,![0,0,0,0]),(4,known_0010,![0,1,-1,0]),(8,known_0067,![0,1,-1,0]),(10,known_0719,![0,0,0,0]),(12,known_0068,![0,1,-1,0]),(16,known_0023,![0,0,0,0]),(18,known_0024,![0,0,0,0]),(20,known_0508,![0,0,0,0]),(24,known_0720,![0,0,0,0]),(26,known_0721,![0,0,0,0]),(28,known_0761,![0,0,0,0])]
  bad := [(5,.pair (0,![0,0,0,0]) (0,![1,0,-1,0])),(6,.pair (0,![0,0,0,0]) (0,![1,0,-1,0])),(9,.pair (0,![0,1,-1,0]) (0,![1,0,-1,1])),(17,.pair (2,![0,0,0,0]) (0,![0,1,-1,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 353703198
  badMasks := [5,6,9,17]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0620 : Classifier Table.row_0620.expanded where
  good := [(1,known_0012,![0,0,-1,2]),(2,known_0010,![0,1,-1,1]),(4,known_0023,![0,0,0,1]),(5,known_0099,![0,0,-1,2]),(6,known_0508,![0,0,0,1]),(8,known_0014,![0,0,-1,2]),(9,known_0015,![0,0,-1,2]),(10,known_0477,![0,0,-1,2]),(16,known_0016,![0,0,-1,2]),(17,known_0017,![0,0,-1,2]),(18,known_0478,![0,0,-1,2]),(20,known_0103,![0,0,-1,2]),(21,known_0105,![0,0,-1,2]),(22,known_0516,![0,0,-1,2]),(24,known_0018,![0,0,-1,2]),(25,known_0019,![0,0,-1,2]),(26,known_0479,![0,0,-1,2])]
  bad := [(3,.pair (0,![0,0,-1,2]) (0,![1,0,-1,1])),(12,.pair (2,![0,0,-1,2]) (2,![0,0,0,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 125241206
  badMasks := [3,12]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0621 : Classifier Table.row_0621.expanded where
  good := [(1,known_0020,![0,0,0,1]),(2,known_0010,![-1,1,-1,2]),(3,known_0552,![-1,1,-1,2])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0622 : Classifier Table.row_0622.expanded where
  good := [(1,known_0020,![0,0,0,1]),(2,known_0011,![0,0,-1,2]),(3,known_0093,![0,0,-1,2]),(4,known_0010,![-1,1,-1,2]),(5,known_0552,![-1,1,-1,2]),(6,known_0496,![-1,1,-1,2]),(7,known_0553,![-1,1,-1,2])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 254
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0623 : Classifier Table.row_0623.expanded where
  good := [(1,known_0010,![0,0,-1,2]),(2,known_0010,![0,0,0,1]),(3,known_0159,![0,0,-1,2])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0624 : Classifier Table.row_0624.expanded where
  good := [(1,known_0020,![0,-1,0,2]),(2,known_0021,![0,-1,0,2]),(3,known_0022,![0,-1,0,2]),(4,known_0010,![0,0,0,1]),(8,known_0023,![0,-1,0,2]),(10,known_0024,![0,-1,0,2]),(12,known_0518,![0,-1,0,2])]
  bad := [(5,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(6,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(9,.pair (2,![0,-1,0,2]) (0,![0,0,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 5406
  badMasks := [5,6,9]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0625 : Classifier Table.row_0625.expanded where
  good := [(1,known_0020,![0,-1,0,2]),(2,known_0021,![0,-1,0,2]),(3,known_0022,![0,-1,0,2]),(4,known_0010,![0,0,-1,2]),(8,known_0010,![0,0,0,1]),(12,known_0159,![0,0,-1,2]),(16,known_0023,![0,-1,0,2]),(18,known_0024,![0,-1,0,2]),(20,known_0508,![0,-1,0,2]),(24,known_0518,![0,-1,0,2]),(28,known_0529,![0,-1,0,2])]
  bad := [(5,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(6,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(9,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(10,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(17,.pair (2,![0,-1,0,2]) (0,![0,0,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 286593310
  badMasks := [5,6,9,10,17]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0626 : Classifier Table.row_0626.expanded where
  good := [(1,known_0012,![0,-1,0,2]),(2,known_0010,![0,0,-1,2]),(4,known_0014,![0,-1,0,2]),(5,known_0015,![0,-1,0,2]),(6,known_0511,![0,-1,0,2]),(8,known_0016,![0,-1,0,2]),(9,known_0017,![0,-1,0,2]),(12,known_0018,![0,-1,0,2]),(13,known_0019,![0,-1,0,2])]
  bad := [(3,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(10,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 13174
  badMasks := [3,10]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0627 : Classifier Table.row_0627.expanded where
  good := [(1,known_0020,![0,-1,0,2]),(2,known_0021,![0,-1,0,2]),(3,known_0022,![0,-1,0,2]),(4,known_0012,![0,-1,0,2]),(5,known_0113,![0,-1,0,2]),(6,known_0114,![0,-1,0,2]),(7,known_0123,![0,-1,0,2]),(8,known_0010,![0,0,-1,2]),(16,known_0023,![0,-1,0,2]),(18,known_0024,![0,-1,0,2]),(20,known_0115,![0,-1,0,2]),(22,known_0116,![0,-1,0,2]),(24,known_0508,![0,-1,0,2]),(32,known_0014,![0,-1,0,2]),(34,known_0117,![0,-1,0,2]),(36,known_0015,![0,-1,0,2]),(38,known_0118,![0,-1,0,2]),(40,known_0511,![0,-1,0,2]),(48,known_0119,![0,-1,0,2]),(50,known_0120,![0,-1,0,2]),(52,known_0121,![0,-1,0,2]),(54,known_0122,![0,-1,0,2]),(56,known_0514,![0,-1,0,2]),(64,known_0016,![0,-1,0,2]),(68,known_0017,![0,-1,0,2]),(96,known_0018,![0,-1,0,2]),(100,known_0019,![0,-1,0,2])]
  bad := [(9,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(10,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(12,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(17,.pair (2,![0,-1,0,2]) (0,![0,0,-1,2])),(33,.pair (2,![0,-1,0,2]) (0,![0,0,-1,2])),(65,.pair (3,![0,-1,0,2]) (0,![0,0,-1,2])),(66,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2])),(72,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2])),(80,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 1346878763056184372774974063102
  badMasks := [9,10,12,17,33,65,66,72,80]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0628 : Classifier Table.row_0628.expanded where
  good := [(1,known_0012,![0,-1,0,2]),(2,known_0010,![0,0,-1,2]),(4,known_0010,![0,0,0,1]),(6,known_0159,![0,0,-1,2]),(8,known_0014,![0,-1,0,2]),(9,known_0015,![0,-1,0,2]),(10,known_0511,![0,-1,0,2]),(12,known_0477,![0,-1,0,2]),(14,known_0541,![0,-1,0,2]),(16,known_0016,![0,-1,0,2]),(17,known_0017,![0,-1,0,2]),(20,known_0478,![0,-1,0,2]),(24,known_0018,![0,-1,0,2]),(25,known_0019,![0,-1,0,2]),(28,known_0479,![0,-1,0,2])]
  bad := [(3,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(5,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(18,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 320034646
  badMasks := [3,5,18]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0629 : Classifier Table.row_0629.expanded where
  good := [(1,known_0020,![0,-1,0,2]),(2,known_0021,![0,-1,0,2]),(3,known_0022,![0,-1,0,2]),(4,known_0012,![0,-1,0,2]),(5,known_0113,![0,-1,0,2]),(6,known_0114,![0,-1,0,2]),(7,known_0123,![0,-1,0,2]),(8,known_0010,![0,0,0,1]),(16,known_0023,![0,-1,0,2]),(18,known_0024,![0,-1,0,2]),(20,known_0115,![0,-1,0,2]),(22,known_0116,![0,-1,0,2]),(24,known_0518,![0,-1,0,2]),(32,known_0014,![0,-1,0,2]),(34,known_0117,![0,-1,0,2]),(36,known_0015,![0,-1,0,2]),(38,known_0118,![0,-1,0,2]),(40,known_0477,![0,-1,0,2]),(48,known_0119,![0,-1,0,2]),(50,known_0120,![0,-1,0,2]),(52,known_0121,![0,-1,0,2]),(54,known_0122,![0,-1,0,2]),(56,known_0523,![0,-1,0,2]),(64,known_0016,![0,-1,0,2]),(68,known_0017,![0,-1,0,2]),(72,known_0478,![0,-1,0,2]),(96,known_0018,![0,-1,0,2]),(100,known_0019,![0,-1,0,2]),(104,known_0479,![0,-1,0,2])]
  bad := [(9,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(10,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(12,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(17,.pair (2,![0,-1,0,2]) (0,![0,0,-1,2])),(33,.pair (2,![0,-1,0,2]) (0,![0,0,-1,2])),(65,.pair (3,![0,-1,0,2]) (0,![0,0,-1,2])),(66,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2])),(80,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 21629288371430221279591870562814
  badMasks := [9,10,12,17,33,65,66,80]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0630 : Classifier Table.row_0630.expanded where
  good := [(1,known_0020,![0,-1,0,2]),(2,known_0021,![0,-1,0,2]),(3,known_0022,![0,-1,0,2]),(4,known_0012,![0,-1,0,2]),(5,known_0113,![0,-1,0,2]),(6,known_0114,![0,-1,0,2]),(7,known_0123,![0,-1,0,2]),(8,known_0010,![0,0,-1,2]),(16,known_0010,![0,0,0,1]),(24,known_0159,![0,0,-1,2]),(32,known_0023,![0,-1,0,2]),(34,known_0024,![0,-1,0,2]),(36,known_0115,![0,-1,0,2]),(38,known_0116,![0,-1,0,2]),(40,known_0508,![0,-1,0,2]),(48,known_0518,![0,-1,0,2]),(56,known_0529,![0,-1,0,2]),(64,known_0014,![0,-1,0,2]),(66,known_0117,![0,-1,0,2]),(68,known_0015,![0,-1,0,2]),(70,known_0118,![0,-1,0,2]),(72,known_0511,![0,-1,0,2]),(80,known_0477,![0,-1,0,2]),(88,known_0541,![0,-1,0,2]),(96,known_0119,![0,-1,0,2]),(98,known_0120,![0,-1,0,2]),(100,known_0121,![0,-1,0,2]),(102,known_0122,![0,-1,0,2]),(104,known_0514,![0,-1,0,2]),(112,known_0523,![0,-1,0,2]),(120,known_0547,![0,-1,0,2]),(128,known_0016,![0,-1,0,2]),(132,known_0017,![0,-1,0,2]),(144,known_0478,![0,-1,0,2]),(192,known_0018,![0,-1,0,2]),(196,known_0019,![0,-1,0,2]),(208,known_0479,![0,-1,0,2])]
  bad := [(9,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(10,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(12,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(17,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(18,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(20,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(33,.pair (2,![0,-1,0,2]) (0,![0,0,-1,2])),(65,.pair (2,![0,-1,0,2]) (0,![0,0,-1,2])),(129,.pair (3,![0,-1,0,2]) (0,![0,0,-1,2])),(130,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2])),(136,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2])),(160,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 411482850059803084134034035392747745427740592816411877557993982
  badMasks := [9,10,12,17,18,20,33,65,129,130,136,160]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0631 : Classifier Table.row_0631.expanded where
  good := [(1,known_0011,![1,-1,-1,2]),(2,known_0010,![0,0,0,1]),(3,known_0554,![0,0,0,1])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0632 : Classifier Table.row_0632.expanded where
  good := [(1,known_0011,![1,-1,-1,2]),(2,known_0010,![0,0,-1,2]),(3,known_0496,![0,0,-1,2]),(4,known_0010,![0,0,0,1]),(5,known_0554,![0,0,0,1]),(6,known_0159,![0,0,-1,2]),(7,known_0555,![0,0,-1,2])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 254
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0633 : Classifier Table.row_0633.expanded where
  good := [(1,known_0020,![1,-1,0,0]),(2,known_0021,![1,-1,0,0]),(3,known_0022,![1,-1,0,0]),(4,known_0010,![0,0,0,0]),(5,known_0556,![0,0,0,0]),(8,known_0023,![1,-1,0,0]),(10,known_0024,![1,-1,0,0])]
  bad := [(6,.pair (1,![0,0,0,0]) (1,![1,0,-1,0])),(9,.pair (2,![1,-1,0,0]) (0,![1,0,-1,0])),(12,.pair (1,![0,0,0,0]) (2,![1,-1,0,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 1342
  badMasks := [6,9,12]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0634 : Classifier Table.row_0634.expanded where
  good := [(1,known_0020,![1,-1,0,0]),(2,known_0021,![1,-1,0,0]),(3,known_0022,![1,-1,0,0]),(4,known_0067,![0,0,0,0]),(5,known_0568,![0,0,0,0]),(8,known_0023,![1,-1,0,0]),(10,known_0024,![1,-1,0,0])]
  bad := [(6,.pair (1,![0,0,0,0]) (1,![1,0,-1,0])),(9,.pair (2,![1,-1,0,0]) (0,![1,0,-1,0])),(12,.pair (1,![0,0,0,0]) (2,![1,-1,0,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 1342
  badMasks := [6,9,12]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0635 : Classifier Table.row_0635.expanded where
  good := [(1,known_0020,![1,-1,0,0]),(2,known_0021,![1,-1,0,0]),(3,known_0022,![1,-1,0,0]),(4,known_0010,![0,0,0,0]),(5,known_0556,![0,0,0,0]),(8,known_0067,![0,0,0,0]),(9,known_0568,![0,0,0,0]),(12,known_0068,![0,0,0,0]),(13,known_0586,![0,0,0,0]),(16,known_0023,![1,-1,0,0]),(18,known_0024,![1,-1,0,0])]
  bad := [(6,.pair (1,![0,0,0,0]) (1,![1,0,-1,0])),(10,.pair (1,![0,0,0,0]) (1,![1,0,-1,0])),(17,.pair (2,![1,-1,0,0]) (0,![1,0,-1,0])),(20,.pair (1,![0,0,0,0]) (2,![1,-1,0,0])),(24,.pair (1,![0,0,0,0]) (2,![1,-1,0,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 340798
  badMasks := [6,10,17,20,24]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0636 : Classifier Table.row_0636.expanded where
  good := [(1,known_0020,![1,-1,0,1]),(2,known_0010,![0,0,0,0]),(3,known_0762,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0637 : Classifier Table.row_0637.expanded where
  good := [(1,known_0020,![1,-1,0,1]),(2,known_0067,![0,0,0,0]),(3,known_0763,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0638 : Classifier Table.row_0638.expanded where
  good := [(1,known_0020,![1,-1,0,1]),(2,known_0010,![0,0,0,0]),(3,known_0762,![0,0,0,0]),(4,known_0067,![0,0,0,0]),(5,known_0763,![0,0,0,0]),(6,known_0068,![0,0,0,0]),(7,known_0764,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 254
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0639 : Classifier Table.row_0639.expanded where
  good := [(1,known_0020,![1,-1,0,1]),(2,known_0010,![0,0,0,1]),(3,known_0556,![0,0,0,1])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0640 : Classifier Table.row_0640.expanded where
  good := [(1,known_0020,![1,-1,0,1]),(2,known_0010,![0,0,0,1]),(3,known_0556,![0,0,0,1]),(4,known_0067,![0,0,0,0]),(5,known_0763,![0,0,0,0]),(6,known_0069,![0,0,0,0]),(7,known_0765,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 254
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0641 : Classifier Table.row_0641.expanded where
  good := [(1,known_0020,![1,-1,0,0]),(2,known_0020,![1,-1,0,1]),(3,known_0076,![1,-1,0,0]),(4,known_0021,![1,-1,0,0]),(5,known_0022,![1,-1,0,0]),(8,known_0010,![0,0,0,0]),(9,known_0556,![0,0,0,0]),(10,known_0762,![0,0,0,0]),(11,known_0766,![0,0,0,0]),(16,known_0023,![1,-1,0,0]),(20,known_0024,![1,-1,0,0])]
  bad := [(6,.pair (0,![1,-1,0,1]) (1,![1,0,-1,0])),(12,.pair (1,![0,0,0,0]) (1,![1,0,-1,0])),(17,.pair (2,![1,-1,0,0]) (0,![1,0,-1,0])),(18,.pair (2,![1,-1,0,0]) (0,![1,-1,0,1])),(24,.pair (1,![0,0,0,0]) (2,![1,-1,0,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 1118014
  badMasks := [6,12,17,18,24]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0642 : Classifier Table.row_0642.expanded where
  good := [(1,known_0020,![1,-1,0,0]),(2,known_0020,![1,-1,0,1]),(3,known_0076,![1,-1,0,0]),(4,known_0021,![1,-1,0,0]),(5,known_0022,![1,-1,0,0]),(8,known_0067,![0,0,0,0]),(9,known_0568,![0,0,0,0]),(10,known_0763,![0,0,0,0]),(11,known_0767,![0,0,0,0]),(16,known_0023,![1,-1,0,0]),(20,known_0024,![1,-1,0,0])]
  bad := [(6,.pair (0,![1,-1,0,1]) (1,![1,0,-1,0])),(12,.pair (1,![0,0,0,0]) (1,![1,0,-1,0])),(17,.pair (2,![1,-1,0,0]) (0,![1,0,-1,0])),(18,.pair (2,![1,-1,0,0]) (0,![1,-1,0,1])),(24,.pair (1,![0,0,0,0]) (2,![1,-1,0,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 1118014
  badMasks := [6,12,17,18,24]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0643 : Classifier Table.row_0643.expanded where
  good := [(1,known_0020,![1,-1,0,0]),(2,known_0020,![1,-1,0,1]),(3,known_0076,![1,-1,0,0]),(4,known_0021,![1,-1,0,0]),(5,known_0022,![1,-1,0,0]),(8,known_0010,![0,0,0,0]),(9,known_0556,![0,0,0,0]),(10,known_0762,![0,0,0,0]),(11,known_0766,![0,0,0,0]),(16,known_0067,![0,0,0,0]),(17,known_0568,![0,0,0,0]),(18,known_0763,![0,0,0,0]),(19,known_0767,![0,0,0,0]),(24,known_0068,![0,0,0,0]),(25,known_0586,![0,0,0,0]),(26,known_0764,![0,0,0,0]),(27,known_0768,![0,0,0,0]),(32,known_0023,![1,-1,0,0]),(36,known_0024,![1,-1,0,0])]
  bad := [(6,.pair (0,![1,-1,0,1]) (1,![1,0,-1,0])),(12,.pair (1,![0,0,0,0]) (1,![1,0,-1,0])),(20,.pair (1,![0,0,0,0]) (1,![1,0,-1,0])),(33,.pair (2,![1,-1,0,0]) (0,![1,0,-1,0])),(34,.pair (2,![1,-1,0,0]) (0,![1,-1,0,1])),(40,.pair (1,![0,0,0,0]) (2,![1,-1,0,0])),(48,.pair (1,![0,0,0,0]) (2,![1,-1,0,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 73267089214
  badMasks := [6,12,20,33,34,40,48]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0644 : Classifier Table.row_0644.expanded where
  good := [(1,known_0070,![1,-1,0,0]),(2,known_0010,![0,0,0,0]),(3,known_0769,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0645 : Classifier Table.row_0645.expanded where
  good := [(1,known_0070,![1,-1,0,0]),(2,known_0067,![0,0,0,0]),(3,known_0770,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0646 : Classifier Table.row_0646.expanded where
  good := [(1,known_0070,![1,-1,0,0]),(2,known_0010,![0,0,0,0]),(3,known_0769,![0,0,0,0]),(4,known_0067,![0,0,0,0]),(5,known_0770,![0,0,0,0]),(6,known_0068,![0,0,0,0]),(7,known_0771,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 254
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0647 : Classifier Table.row_0647.expanded where
  good := [(1,known_0021,![1,-1,0,1]),(2,known_0010,![0,0,0,0]),(3,known_0772,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0648 : Classifier Table.row_0648.expanded where
  good := [(1,known_0021,![1,-1,0,1]),(2,known_0070,![1,-1,0,0]),(3,known_0080,![1,-1,0,0]),(4,known_0010,![0,0,0,0]),(5,known_0772,![0,0,0,0]),(6,known_0769,![0,0,0,0]),(7,known_0773,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 254
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0649 : Classifier Table.row_0649.expanded where
  good := [(1,known_0021,![1,-1,0,1]),(2,known_0067,![0,0,0,0]),(3,known_0774,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0650 : Classifier Table.row_0650.expanded where
  good := [(1,known_0021,![1,-1,0,1]),(2,known_0070,![1,-1,0,0]),(3,known_0080,![1,-1,0,0]),(4,known_0067,![0,0,0,0]),(5,known_0774,![0,0,0,0]),(6,known_0770,![0,0,0,0]),(7,known_0775,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 254
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0651 : Classifier Table.row_0651.expanded where
  good := [(1,known_0021,![1,-1,0,1]),(2,known_0010,![0,0,0,0]),(3,known_0772,![0,0,0,0]),(4,known_0067,![0,0,0,0]),(5,known_0774,![0,0,0,0]),(6,known_0068,![0,0,0,0]),(7,known_0776,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 254
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0652 : Classifier Table.row_0652.expanded where
  good := [(1,known_0021,![1,-1,0,1]),(2,known_0070,![1,-1,0,0]),(3,known_0080,![1,-1,0,0]),(4,known_0010,![0,0,0,0]),(5,known_0772,![0,0,0,0]),(6,known_0769,![0,0,0,0]),(7,known_0773,![0,0,0,0]),(8,known_0067,![0,0,0,0]),(9,known_0774,![0,0,0,0]),(10,known_0770,![0,0,0,0]),(11,known_0775,![0,0,0,0]),(12,known_0068,![0,0,0,0]),(13,known_0776,![0,0,0,0]),(14,known_0771,![0,0,0,0]),(15,known_0777,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 65534
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0653 : Classifier Table.row_0653.expanded where
  good := [(1,known_0020,![1,-1,0,0]),(2,known_0021,![1,-1,0,0]),(3,known_0022,![1,-1,0,0]),(4,known_0070,![1,-1,0,0]),(5,known_0071,![1,-1,0,0]),(6,known_0072,![1,-1,0,0]),(7,known_0073,![1,-1,0,0]),(8,known_0010,![0,0,0,0]),(9,known_0556,![0,0,0,0]),(12,known_0769,![0,0,0,0]),(13,known_0778,![0,0,0,0]),(16,known_0023,![1,-1,0,0]),(18,known_0024,![1,-1,0,0]),(20,known_0074,![1,-1,0,0]),(22,known_0075,![1,-1,0,0])]
  bad := [(10,.pair (1,![0,0,0,0]) (1,![1,0,-1,0])),(17,.pair (2,![1,-1,0,0]) (0,![1,0,-1,0])),(24,.pair (1,![0,0,0,0]) (2,![1,-1,0,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 5583870
  badMasks := [10,17,24]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0654 : Classifier Table.row_0654.expanded where
  good := [(1,known_0020,![1,-1,0,0]),(2,known_0021,![1,-1,0,0]),(3,known_0022,![1,-1,0,0]),(4,known_0070,![1,-1,0,0]),(5,known_0071,![1,-1,0,0]),(6,known_0072,![1,-1,0,0]),(7,known_0073,![1,-1,0,0]),(8,known_0067,![0,0,0,0]),(9,known_0568,![0,0,0,0]),(12,known_0770,![0,0,0,0]),(13,known_0779,![0,0,0,0]),(16,known_0023,![1,-1,0,0]),(18,known_0024,![1,-1,0,0]),(20,known_0074,![1,-1,0,0]),(22,known_0075,![1,-1,0,0])]
  bad := [(10,.pair (1,![0,0,0,0]) (1,![1,0,-1,0])),(17,.pair (2,![1,-1,0,0]) (0,![1,0,-1,0])),(24,.pair (1,![0,0,0,0]) (2,![1,-1,0,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 5583870
  badMasks := [10,17,24]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0655 : Classifier Table.row_0655.expanded where
  good := [(1,known_0020,![1,-1,0,0]),(2,known_0021,![1,-1,0,0]),(3,known_0022,![1,-1,0,0]),(4,known_0070,![1,-1,0,0]),(5,known_0071,![1,-1,0,0]),(6,known_0072,![1,-1,0,0]),(7,known_0073,![1,-1,0,0]),(8,known_0010,![0,0,0,0]),(9,known_0556,![0,0,0,0]),(12,known_0769,![0,0,0,0]),(13,known_0778,![0,0,0,0]),(16,known_0067,![0,0,0,0]),(17,known_0568,![0,0,0,0]),(20,known_0770,![0,0,0,0]),(21,known_0779,![0,0,0,0]),(24,known_0068,![0,0,0,0]),(25,known_0586,![0,0,0,0]),(28,known_0771,![0,0,0,0]),(29,known_0780,![0,0,0,0]),(32,known_0023,![1,-1,0,0]),(34,known_0024,![1,-1,0,0]),(36,known_0074,![1,-1,0,0]),(38,known_0075,![1,-1,0,0])]
  bad := [(10,.pair (1,![0,0,0,0]) (1,![1,0,-1,0])),(18,.pair (1,![0,0,0,0]) (1,![1,0,-1,0])),(33,.pair (2,![1,-1,0,0]) (0,![1,0,-1,0])),(40,.pair (1,![0,0,0,0]) (2,![1,-1,0,0])),(48,.pair (1,![0,0,0,0]) (2,![1,-1,0,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 365931213822
  badMasks := [10,18,33,40,48]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0656 : Classifier Table.row_0656.expanded where
  good := [(1,known_0020,![1,-1,0,0]),(2,known_0021,![1,-1,0,0]),(3,known_0022,![1,-1,0,0]),(4,known_0021,![1,-1,0,1]),(5,known_0079,![1,-1,0,0]),(8,known_0010,![0,0,0,0]),(9,known_0556,![0,0,0,0]),(12,known_0772,![0,0,0,0]),(13,known_0781,![0,0,0,0]),(16,known_0023,![1,-1,0,0]),(18,known_0024,![1,-1,0,0])]
  bad := [(6,.pair (0,![1,-1,0,1]) (1,![1,0,-1,0])),(10,.pair (1,![0,0,0,0]) (1,![1,0,-1,0])),(17,.pair (2,![1,-1,0,0]) (0,![1,0,-1,0])),(20,.pair (2,![1,-1,0,0]) (0,![1,-1,0,1])),(24,.pair (1,![0,0,0,0]) (2,![1,-1,0,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 340798
  badMasks := [6,10,17,20,24]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0657 : Classifier Table.row_0657.expanded where
  good := [(1,known_0020,![1,-1,0,0]),(2,known_0021,![1,-1,0,0]),(3,known_0022,![1,-1,0,0]),(4,known_0021,![1,-1,0,1]),(5,known_0079,![1,-1,0,0]),(8,known_0070,![1,-1,0,0]),(9,known_0071,![1,-1,0,0]),(10,known_0072,![1,-1,0,0]),(11,known_0073,![1,-1,0,0]),(12,known_0080,![1,-1,0,0]),(13,known_0081,![1,-1,0,0]),(16,known_0010,![0,0,0,0]),(17,known_0556,![0,0,0,0]),(20,known_0772,![0,0,0,0]),(21,known_0781,![0,0,0,0]),(24,known_0769,![0,0,0,0]),(25,known_0778,![0,0,0,0]),(28,known_0773,![0,0,0,0]),(29,known_0782,![0,0,0,0]),(32,known_0023,![1,-1,0,0]),(34,known_0024,![1,-1,0,0]),(40,known_0074,![1,-1,0,0]),(42,known_0075,![1,-1,0,0])]
  bad := [(6,.pair (0,![1,-1,0,1]) (1,![1,0,-1,0])),(18,.pair (1,![0,0,0,0]) (1,![1,0,-1,0])),(33,.pair (2,![1,-1,0,0]) (0,![1,0,-1,0])),(36,.pair (2,![1,-1,0,0]) (0,![1,-1,0,1])),(48,.pair (1,![0,0,0,0]) (2,![1,-1,0,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 5519891971902
  badMasks := [6,18,33,36,48]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0658 : Classifier Table.row_0658.expanded where
  good := [(1,known_0020,![1,-1,0,0]),(2,known_0021,![1,-1,0,0]),(3,known_0022,![1,-1,0,0]),(4,known_0021,![1,-1,0,1]),(5,known_0079,![1,-1,0,0]),(8,known_0067,![0,0,0,0]),(9,known_0568,![0,0,0,0]),(12,known_0774,![0,0,0,0]),(13,known_0783,![0,0,0,0]),(16,known_0023,![1,-1,0,0]),(18,known_0024,![1,-1,0,0])]
  bad := [(6,.pair (0,![1,-1,0,1]) (1,![1,0,-1,0])),(10,.pair (1,![0,0,0,0]) (1,![1,0,-1,0])),(17,.pair (2,![1,-1,0,0]) (0,![1,0,-1,0])),(20,.pair (2,![1,-1,0,0]) (0,![1,-1,0,1])),(24,.pair (1,![0,0,0,0]) (2,![1,-1,0,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 340798
  badMasks := [6,10,17,20,24]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0659 : Classifier Table.row_0659.expanded where
  good := [(1,known_0020,![1,-1,0,0]),(2,known_0021,![1,-1,0,0]),(3,known_0022,![1,-1,0,0]),(4,known_0021,![1,-1,0,1]),(5,known_0079,![1,-1,0,0]),(8,known_0070,![1,-1,0,0]),(9,known_0071,![1,-1,0,0]),(10,known_0072,![1,-1,0,0]),(11,known_0073,![1,-1,0,0]),(12,known_0080,![1,-1,0,0]),(13,known_0081,![1,-1,0,0]),(16,known_0067,![0,0,0,0]),(17,known_0568,![0,0,0,0]),(20,known_0774,![0,0,0,0]),(21,known_0783,![0,0,0,0]),(24,known_0770,![0,0,0,0]),(25,known_0779,![0,0,0,0]),(28,known_0775,![0,0,0,0]),(29,known_0784,![0,0,0,0]),(32,known_0023,![1,-1,0,0]),(34,known_0024,![1,-1,0,0]),(40,known_0074,![1,-1,0,0]),(42,known_0075,![1,-1,0,0])]
  bad := [(6,.pair (0,![1,-1,0,1]) (1,![1,0,-1,0])),(18,.pair (1,![0,0,0,0]) (1,![1,0,-1,0])),(33,.pair (2,![1,-1,0,0]) (0,![1,0,-1,0])),(36,.pair (2,![1,-1,0,0]) (0,![1,-1,0,1])),(48,.pair (1,![0,0,0,0]) (2,![1,-1,0,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 5519891971902
  badMasks := [6,18,33,36,48]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0660 : Classifier Table.row_0660.expanded where
  good := [(1,known_0020,![1,-1,0,0]),(2,known_0021,![1,-1,0,0]),(3,known_0022,![1,-1,0,0]),(4,known_0021,![1,-1,0,1]),(5,known_0079,![1,-1,0,0]),(8,known_0010,![0,0,0,0]),(9,known_0556,![0,0,0,0]),(12,known_0772,![0,0,0,0]),(13,known_0781,![0,0,0,0]),(16,known_0067,![0,0,0,0]),(17,known_0568,![0,0,0,0]),(20,known_0774,![0,0,0,0]),(21,known_0783,![0,0,0,0]),(24,known_0068,![0,0,0,0]),(25,known_0586,![0,0,0,0]),(28,known_0776,![0,0,0,0]),(29,known_0785,![0,0,0,0]),(32,known_0023,![1,-1,0,0]),(34,known_0024,![1,-1,0,0])]
  bad := [(6,.pair (0,![1,-1,0,1]) (1,![1,0,-1,0])),(10,.pair (1,![0,0,0,0]) (1,![1,0,-1,0])),(18,.pair (1,![0,0,0,0]) (1,![1,0,-1,0])),(33,.pair (2,![1,-1,0,0]) (0,![1,0,-1,0])),(36,.pair (2,![1,-1,0,0]) (0,![1,-1,0,1])),(40,.pair (1,![0,0,0,0]) (2,![1,-1,0,0])),(48,.pair (1,![0,0,0,0]) (2,![1,-1,0,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 22333829950
  badMasks := [6,10,18,33,36,40,48]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0661 : Classifier Table.row_0661.expanded where
  good := [(1,known_0020,![1,-1,0,0]),(2,known_0021,![1,-1,0,0]),(3,known_0022,![1,-1,0,0]),(4,known_0021,![1,-1,0,1]),(5,known_0079,![1,-1,0,0]),(8,known_0070,![1,-1,0,0]),(9,known_0071,![1,-1,0,0]),(10,known_0072,![1,-1,0,0]),(11,known_0073,![1,-1,0,0]),(12,known_0080,![1,-1,0,0]),(13,known_0081,![1,-1,0,0]),(16,known_0010,![0,0,0,0]),(17,known_0556,![0,0,0,0]),(20,known_0772,![0,0,0,0]),(21,known_0781,![0,0,0,0]),(24,known_0769,![0,0,0,0]),(25,known_0778,![0,0,0,0]),(28,known_0773,![0,0,0,0]),(29,known_0782,![0,0,0,0]),(32,known_0067,![0,0,0,0]),(33,known_0568,![0,0,0,0]),(36,known_0774,![0,0,0,0]),(37,known_0783,![0,0,0,0]),(40,known_0770,![0,0,0,0]),(41,known_0779,![0,0,0,0]),(44,known_0775,![0,0,0,0]),(45,known_0784,![0,0,0,0]),(48,known_0068,![0,0,0,0]),(49,known_0586,![0,0,0,0]),(52,known_0776,![0,0,0,0]),(53,known_0785,![0,0,0,0]),(56,known_0771,![0,0,0,0]),(57,known_0780,![0,0,0,0]),(60,known_0777,![0,0,0,0]),(61,known_0786,![0,0,0,0]),(64,known_0023,![1,-1,0,0]),(66,known_0024,![1,-1,0,0]),(72,known_0074,![1,-1,0,0]),(74,known_0075,![1,-1,0,0])]
  bad := [(6,.pair (0,![1,-1,0,1]) (1,![1,0,-1,0])),(18,.pair (1,![0,0,0,0]) (1,![1,0,-1,0])),(34,.pair (1,![0,0,0,0]) (1,![1,0,-1,0])),(65,.pair (2,![1,-1,0,0]) (0,![1,0,-1,0])),(68,.pair (2,![1,-1,0,0]) (0,![1,-1,0,1])),(80,.pair (1,![0,0,0,0]) (2,![1,-1,0,0])),(96,.pair (1,![0,0,0,0]) (2,![1,-1,0,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 23707755483531515739966
  badMasks := [6,18,34,65,68,80,96]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0662 : Classifier Table.row_0662.expanded where
  good := [(1,known_0020,![1,-1,0,1]),(2,known_0070,![1,-1,0,0]),(3,known_0077,![1,-1,0,0]),(4,known_0010,![0,0,0,0]),(5,known_0762,![0,0,0,0]),(6,known_0769,![0,0,0,0]),(7,known_0787,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 254
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0663 : Classifier Table.row_0663.expanded where
  good := [(1,known_0020,![1,-1,0,1]),(2,known_0070,![1,-1,0,0]),(3,known_0077,![1,-1,0,0]),(4,known_0067,![0,0,0,0]),(5,known_0763,![0,0,0,0]),(6,known_0770,![0,0,0,0]),(7,known_0788,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 254
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0664 : Classifier Table.row_0664.expanded where
  good := [(1,known_0020,![1,-1,0,1]),(2,known_0070,![1,-1,0,0]),(3,known_0077,![1,-1,0,0]),(4,known_0010,![0,0,0,0]),(5,known_0762,![0,0,0,0]),(6,known_0769,![0,0,0,0]),(7,known_0787,![0,0,0,0]),(8,known_0067,![0,0,0,0]),(9,known_0763,![0,0,0,0]),(10,known_0770,![0,0,0,0]),(11,known_0788,![0,0,0,0]),(12,known_0068,![0,0,0,0]),(13,known_0764,![0,0,0,0]),(14,known_0771,![0,0,0,0]),(15,known_0789,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 65534
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0665 : Classifier Table.row_0665.expanded where
  good := [(1,known_0020,![1,-1,0,1]),(2,known_0021,![1,-1,0,1]),(3,known_0022,![1,-1,0,1]),(4,known_0010,![0,0,0,0]),(5,known_0762,![0,0,0,0]),(6,known_0772,![0,0,0,0]),(7,known_0790,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 254
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0666 : Classifier Table.row_0666.expanded where
  good := [(1,known_0020,![1,-1,0,1]),(2,known_0021,![1,-1,0,1]),(3,known_0022,![1,-1,0,1]),(4,known_0070,![1,-1,0,0]),(5,known_0077,![1,-1,0,0]),(6,known_0080,![1,-1,0,0]),(7,known_0083,![1,-1,0,0]),(8,known_0010,![0,0,0,0]),(9,known_0762,![0,0,0,0]),(10,known_0772,![0,0,0,0]),(11,known_0790,![0,0,0,0]),(12,known_0769,![0,0,0,0]),(13,known_0787,![0,0,0,0]),(14,known_0773,![0,0,0,0]),(15,known_0791,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 65534
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0667 : Classifier Table.row_0667.expanded where
  good := [(1,known_0020,![1,-1,0,1]),(2,known_0021,![1,-1,0,1]),(3,known_0022,![1,-1,0,1]),(4,known_0067,![0,0,0,0]),(5,known_0763,![0,0,0,0]),(6,known_0774,![0,0,0,0]),(7,known_0792,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 254
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0668 : Classifier Table.row_0668.expanded where
  good := [(1,known_0020,![1,-1,0,1]),(2,known_0021,![1,-1,0,1]),(3,known_0022,![1,-1,0,1]),(4,known_0070,![1,-1,0,0]),(5,known_0077,![1,-1,0,0]),(6,known_0080,![1,-1,0,0]),(7,known_0083,![1,-1,0,0]),(8,known_0067,![0,0,0,0]),(9,known_0763,![0,0,0,0]),(10,known_0774,![0,0,0,0]),(11,known_0792,![0,0,0,0]),(12,known_0770,![0,0,0,0]),(13,known_0788,![0,0,0,0]),(14,known_0775,![0,0,0,0]),(15,known_0793,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 65534
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0669 : Classifier Table.row_0669.expanded where
  good := [(1,known_0020,![1,-1,0,1]),(2,known_0021,![1,-1,0,1]),(3,known_0022,![1,-1,0,1]),(4,known_0010,![0,0,0,0]),(5,known_0762,![0,0,0,0]),(6,known_0772,![0,0,0,0]),(7,known_0790,![0,0,0,0]),(8,known_0067,![0,0,0,0]),(9,known_0763,![0,0,0,0]),(10,known_0774,![0,0,0,0]),(11,known_0792,![0,0,0,0]),(12,known_0068,![0,0,0,0]),(13,known_0764,![0,0,0,0]),(14,known_0776,![0,0,0,0]),(15,known_0794,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 65534
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0670 : Classifier Table.row_0670.expanded where
  good := [(1,known_0020,![1,-1,0,1]),(2,known_0021,![1,-1,0,1]),(3,known_0022,![1,-1,0,1]),(4,known_0070,![1,-1,0,0]),(5,known_0077,![1,-1,0,0]),(6,known_0080,![1,-1,0,0]),(7,known_0083,![1,-1,0,0]),(8,known_0010,![0,0,0,0]),(9,known_0762,![0,0,0,0]),(10,known_0772,![0,0,0,0]),(11,known_0790,![0,0,0,0]),(12,known_0769,![0,0,0,0]),(13,known_0787,![0,0,0,0]),(14,known_0773,![0,0,0,0]),(15,known_0791,![0,0,0,0]),(16,known_0067,![0,0,0,0]),(17,known_0763,![0,0,0,0]),(18,known_0774,![0,0,0,0]),(19,known_0792,![0,0,0,0]),(20,known_0770,![0,0,0,0]),(21,known_0788,![0,0,0,0]),(22,known_0775,![0,0,0,0]),(23,known_0793,![0,0,0,0]),(24,known_0068,![0,0,0,0]),(25,known_0764,![0,0,0,0]),(26,known_0776,![0,0,0,0]),(27,known_0794,![0,0,0,0]),(28,known_0771,![0,0,0,0]),(29,known_0789,![0,0,0,0]),(30,known_0777,![0,0,0,0]),(31,known_0795,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 4294967294
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

end RauzyN4.Coloured.Common.Cofaces.Faces.Finite

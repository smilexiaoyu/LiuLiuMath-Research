import RauzyN4.CofaceRowReferences

noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.Faces.Finite
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

def childFaces_0000 : Classifier Table.row_0000.expanded where
  good := [(1,known_0025,![0,0,-1,2])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 2
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0001 : Classifier Table.row_0001.expanded where
  good := [(1,known_0028,![0,0,-1,2])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 2
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0002 : Classifier Table.row_0002.expanded where
  good := [(1,known_0025,![0,0,-1,2]),(2,known_0028,![0,0,-1,2]),(3,known_0029,![0,0,-1,2])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0003 : Classifier Table.row_0003.expanded where
  good := [(1,known_0026,![0,0,-1,2]),(2,known_0032,![0,0,-1,2]),(3,known_0034,![0,0,-1,2]),(4,known_0040,![0,0,-1,2]),(5,known_0042,![0,0,-1,2]),(6,known_0044,![0,0,-1,2]),(7,known_0045,![0,0,-1,2])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 254
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0004 : Classifier Table.row_0004.expanded where
  good := [(1,known_0025,![0,0,-1,2]),(2,known_0026,![0,0,-1,2]),(3,known_0027,![0,0,-1,2]),(4,known_0032,![0,0,-1,2]),(5,known_0033,![0,0,-1,2]),(6,known_0034,![0,0,-1,2]),(7,known_0035,![0,0,-1,2]),(8,known_0040,![0,0,-1,2]),(9,known_0041,![0,0,-1,2]),(10,known_0042,![0,0,-1,2]),(11,known_0043,![0,0,-1,2]),(12,known_0044,![0,0,-1,2]),(14,known_0045,![0,0,-1,2])]
  bad := [(13,.common 371 ![0,0,-1,2])]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 24574
  badMasks := [13]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0005 : Classifier Table.row_0005.expanded where
  good := [(1,known_0026,![0,0,-1,2]),(2,known_0028,![0,0,-1,2]),(3,known_0030,![0,0,-1,2]),(4,known_0032,![0,0,-1,2]),(5,known_0034,![0,0,-1,2]),(6,known_0036,![0,0,-1,2]),(7,known_0038,![0,0,-1,2]),(8,known_0040,![0,0,-1,2]),(9,known_0042,![0,0,-1,2]),(12,known_0044,![0,0,-1,2]),(13,known_0045,![0,0,-1,2])]
  bad := [(10,.pair (3,![0,0,-1,2]) (1,![0,0,0,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 13310
  badMasks := [10]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0006 : Classifier Table.row_0006.expanded where
  good := [(1,known_0025,![0,0,-1,2]),(2,known_0026,![0,0,-1,2]),(3,known_0027,![0,0,-1,2]),(4,known_0028,![0,0,-1,2]),(5,known_0029,![0,0,-1,2]),(6,known_0030,![0,0,-1,2]),(7,known_0031,![0,0,-1,2]),(8,known_0032,![0,0,-1,2]),(9,known_0033,![0,0,-1,2]),(10,known_0034,![0,0,-1,2]),(11,known_0035,![0,0,-1,2]),(12,known_0036,![0,0,-1,2]),(13,known_0037,![0,0,-1,2]),(14,known_0038,![0,0,-1,2]),(15,known_0039,![0,0,-1,2]),(16,known_0040,![0,0,-1,2]),(17,known_0041,![0,0,-1,2]),(18,known_0042,![0,0,-1,2]),(19,known_0043,![0,0,-1,2]),(24,known_0044,![0,0,-1,2]),(26,known_0045,![0,0,-1,2])]
  bad := [(20,.pair (3,![0,0,-1,2]) (1,![0,0,0,1])),(25,.common 371 ![0,0,-1,2])]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 84934654
  badMasks := [20,25]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0007 : Classifier Table.row_0007.expanded where
  good := [(1,known_0011,![0,-1,0,2])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 2
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0008 : Classifier Table.row_0008.expanded where
  good := [(1,known_0012,![0,-1,0,2]),(2,known_0014,![0,-1,0,2]),(3,known_0015,![0,-1,0,2]),(4,known_0016,![0,-1,0,2]),(5,known_0017,![0,-1,0,2]),(6,known_0018,![0,-1,0,2]),(7,known_0019,![0,-1,0,2])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 254
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0009 : Classifier Table.row_0009.expanded where
  good := [(1,known_0011,![0,-1,0,2]),(2,known_0012,![0,-1,0,2]),(3,known_0013,![0,-1,0,2]),(4,known_0014,![0,-1,0,2]),(6,known_0015,![0,-1,0,2]),(8,known_0016,![0,-1,0,2]),(10,known_0017,![0,-1,0,2]),(12,known_0018,![0,-1,0,2]),(14,known_0019,![0,-1,0,2])]
  bad := [(5,.pair (2,![0,-1,0,2]) (0,![0,0,0,1])),(9,.pair (3,![0,-1,0,2]) (0,![0,0,0,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 21854
  badMasks := [5,9]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0010 : Classifier Table.row_0010.expanded where
  good := [(1,known_0000,![-1,0,0,2]),(2,known_0001,![-1,0,0,2]),(3,known_0002,![-1,0,0,2]),(4,known_0003,![-1,0,0,2]),(5,known_0004,![-1,0,0,2]),(6,known_0005,![-1,0,0,2]),(7,known_0006,![-1,0,0,2])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 254
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0011 : Classifier Table.row_0011.expanded where
  good := [(1,known_0007,![0,0,0,0]),(2,known_0008,![0,0,0,0]),(3,known_0009,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0012 : Classifier Table.row_0012.expanded where
  good := [(1,known_0046,![0,0,0,0]),(2,known_0047,![0,0,0,0]),(3,known_0048,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0013 : Classifier Table.row_0013.expanded where
  good := [(1,known_0007,![0,0,0,0]),(2,known_0046,![0,0,0,0]),(3,known_0049,![0,0,0,0]),(4,known_0008,![0,0,0,0]),(5,known_0009,![0,0,0,0]),(6,known_0050,![0,0,0,0]),(7,known_0051,![0,0,0,0]),(8,known_0047,![0,0,0,0]),(9,known_0052,![0,0,0,0]),(10,known_0048,![0,0,0,0]),(11,known_0053,![0,0,0,0]),(12,known_0054,![0,0,0,0]),(13,known_0055,![0,0,0,0]),(14,known_0056,![0,0,0,0]),(15,known_0057,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 65534
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0014 : Classifier Table.row_0014.expanded where
  good := [(1,known_0007,![0,0,0,1])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 2
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0015 : Classifier Table.row_0015.expanded where
  good := [(1,known_0007,![0,0,0,1]),(2,known_0046,![0,0,0,0]),(3,known_0058,![0,0,0,0]),(4,known_0047,![0,0,0,0]),(5,known_0059,![0,0,0,0]),(6,known_0048,![0,0,0,0]),(7,known_0060,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 254
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0016 : Classifier Table.row_0016.expanded where
  good := [(1,known_0008,![0,0,0,1])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 2
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0017 : Classifier Table.row_0017.expanded where
  good := [(1,known_0046,![0,0,0,0]),(2,known_0008,![0,0,0,1]),(3,known_0061,![0,0,0,0]),(4,known_0047,![0,0,0,0]),(5,known_0048,![0,0,0,0]),(6,known_0062,![0,0,0,0]),(7,known_0063,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 254
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0018 : Classifier Table.row_0018.expanded where
  good := [(1,known_0007,![0,0,0,1]),(2,known_0008,![0,0,0,1]),(3,known_0009,![0,0,0,1])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0019 : Classifier Table.row_0019.expanded where
  good := [(1,known_0007,![0,0,0,1]),(2,known_0046,![0,0,0,0]),(3,known_0058,![0,0,0,0]),(4,known_0008,![0,0,0,1]),(5,known_0009,![0,0,0,1]),(6,known_0061,![0,0,0,0]),(7,known_0064,![0,0,0,0]),(8,known_0047,![0,0,0,0]),(9,known_0059,![0,0,0,0]),(10,known_0048,![0,0,0,0]),(11,known_0060,![0,0,0,0]),(12,known_0062,![0,0,0,0]),(13,known_0065,![0,0,0,0]),(14,known_0063,![0,0,0,0]),(15,known_0066,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 65534
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0020 : Classifier Table.row_0020.expanded where
  good := [(1,known_0010,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 2
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0021 : Classifier Table.row_0021.expanded where
  good := [(1,known_0067,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 2
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0022 : Classifier Table.row_0022.expanded where
  good := [(1,known_0010,![0,0,0,0]),(2,known_0067,![0,0,0,0]),(3,known_0068,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0023 : Classifier Table.row_0023.expanded where
  good := [(1,known_0010,![0,0,0,1])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 2
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0024 : Classifier Table.row_0024.expanded where
  good := [(1,known_0010,![0,0,0,1]),(2,known_0067,![0,0,0,0]),(3,known_0069,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0025 : Classifier Table.row_0025.expanded where
  good := [(1,known_0020,![0,0,0,0]),(2,known_0021,![0,0,0,0]),(3,known_0022,![0,0,0,0]),(4,known_0023,![0,0,0,0]),(6,known_0024,![0,0,0,0])]
  bad := [(5,.pair (2,![0,0,0,0]) (0,![0,1,-1,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 94
  badMasks := [5]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0026 : Classifier Table.row_0026.expanded where
  good := [(1,known_0070,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 2
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0027 : Classifier Table.row_0027.expanded where
  good := [(1,known_0020,![0,0,0,0]),(2,known_0021,![0,0,0,0]),(3,known_0022,![0,0,0,0]),(4,known_0070,![0,0,0,0]),(5,known_0071,![0,0,0,0]),(6,known_0072,![0,0,0,0]),(7,known_0073,![0,0,0,0]),(8,known_0023,![0,0,0,0]),(10,known_0024,![0,0,0,0]),(12,known_0074,![0,0,0,0]),(14,known_0075,![0,0,0,0])]
  bad := [(9,.pair (2,![0,0,0,0]) (0,![0,1,-1,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 22014
  badMasks := [9]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0028 : Classifier Table.row_0028.expanded where
  good := [(1,known_0020,![0,0,0,1])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 2
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0029 : Classifier Table.row_0029.expanded where
  good := [(1,known_0020,![0,0,0,0]),(2,known_0020,![0,0,0,1]),(3,known_0076,![0,0,0,0]),(4,known_0021,![0,0,0,0]),(5,known_0022,![0,0,0,0]),(8,known_0023,![0,0,0,0]),(12,known_0024,![0,0,0,0])]
  bad := [(6,.pair (0,![0,0,0,1]) (1,![0,1,-1,0])),(9,.pair (2,![0,0,0,0]) (0,![0,1,-1,0])),(10,.pair (2,![0,0,0,0]) (0,![0,0,0,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 4414
  badMasks := [6,9,10]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0030 : Classifier Table.row_0030.expanded where
  good := [(1,known_0020,![0,0,0,1]),(2,known_0070,![0,0,0,0]),(3,known_0077,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0031 : Classifier Table.row_0031.expanded where
  good := [(1,known_0020,![0,0,0,0]),(2,known_0020,![0,0,0,1]),(3,known_0076,![0,0,0,0]),(4,known_0021,![0,0,0,0]),(5,known_0022,![0,0,0,0]),(8,known_0070,![0,0,0,0]),(9,known_0071,![0,0,0,0]),(10,known_0077,![0,0,0,0]),(11,known_0078,![0,0,0,0]),(12,known_0072,![0,0,0,0]),(13,known_0073,![0,0,0,0]),(16,known_0023,![0,0,0,0]),(20,known_0024,![0,0,0,0]),(24,known_0074,![0,0,0,0]),(28,known_0075,![0,0,0,0])]
  bad := [(6,.pair (0,![0,0,0,1]) (1,![0,1,-1,0])),(17,.pair (2,![0,0,0,0]) (0,![0,1,-1,0])),(18,.pair (2,![0,0,0,0]) (0,![0,0,0,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 286342974
  badMasks := [6,17,18]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0032 : Classifier Table.row_0032.expanded where
  good := [(1,known_0021,![0,0,0,1])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 2
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0033 : Classifier Table.row_0033.expanded where
  good := [(1,known_0020,![0,0,0,0]),(2,known_0021,![0,0,0,0]),(3,known_0022,![0,0,0,0]),(4,known_0021,![0,0,0,1]),(5,known_0079,![0,0,0,0]),(8,known_0023,![0,0,0,0]),(10,known_0024,![0,0,0,0])]
  bad := [(6,.pair (0,![0,0,0,1]) (1,![0,1,-1,0])),(9,.pair (2,![0,0,0,0]) (0,![0,1,-1,0])),(12,.pair (2,![0,0,0,0]) (0,![0,0,0,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 1342
  badMasks := [6,9,12]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0034 : Classifier Table.row_0034.expanded where
  good := [(1,known_0021,![0,0,0,1]),(2,known_0070,![0,0,0,0]),(3,known_0080,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0035 : Classifier Table.row_0035.expanded where
  good := [(1,known_0020,![0,0,0,0]),(2,known_0021,![0,0,0,0]),(3,known_0022,![0,0,0,0]),(4,known_0021,![0,0,0,1]),(5,known_0079,![0,0,0,0]),(8,known_0070,![0,0,0,0]),(9,known_0071,![0,0,0,0]),(10,known_0072,![0,0,0,0]),(11,known_0073,![0,0,0,0]),(12,known_0080,![0,0,0,0]),(13,known_0081,![0,0,0,0]),(16,known_0023,![0,0,0,0]),(18,known_0024,![0,0,0,0]),(24,known_0074,![0,0,0,0]),(26,known_0075,![0,0,0,0])]
  bad := [(6,.pair (0,![0,0,0,1]) (1,![0,1,-1,0])),(17,.pair (2,![0,0,0,0]) (0,![0,1,-1,0])),(20,.pair (2,![0,0,0,0]) (0,![0,0,0,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 84229950
  badMasks := [6,17,20]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0036 : Classifier Table.row_0036.expanded where
  good := [(1,known_0020,![0,0,0,1]),(2,known_0021,![0,0,0,1]),(3,known_0022,![0,0,0,1])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0037 : Classifier Table.row_0037.expanded where
  good := [(1,known_0020,![0,0,0,0]),(2,known_0020,![0,0,0,1]),(3,known_0076,![0,0,0,0]),(4,known_0021,![0,0,0,0]),(5,known_0022,![0,0,0,0]),(8,known_0021,![0,0,0,1]),(9,known_0079,![0,0,0,0]),(10,known_0022,![0,0,0,1]),(11,known_0082,![0,0,0,0]),(16,known_0023,![0,0,0,0]),(20,known_0024,![0,0,0,0])]
  bad := [(6,.pair (0,![0,0,0,1]) (1,![0,1,-1,0])),(12,.pair (0,![0,0,0,1]) (1,![0,1,-1,0])),(17,.pair (2,![0,0,0,0]) (0,![0,1,-1,0])),(18,.pair (2,![0,0,0,0]) (0,![0,0,0,1])),(24,.pair (2,![0,0,0,0]) (0,![0,0,0,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 1118014
  badMasks := [6,12,17,18,24]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0038 : Classifier Table.row_0038.expanded where
  good := [(1,known_0020,![0,0,0,1]),(2,known_0021,![0,0,0,1]),(3,known_0022,![0,0,0,1]),(4,known_0070,![0,0,0,0]),(5,known_0077,![0,0,0,0]),(6,known_0080,![0,0,0,0]),(7,known_0083,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 254
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0039 : Classifier Table.row_0039.expanded where
  good := [(1,known_0020,![0,0,0,0]),(2,known_0020,![0,0,0,1]),(3,known_0076,![0,0,0,0]),(4,known_0021,![0,0,0,0]),(5,known_0022,![0,0,0,0]),(8,known_0021,![0,0,0,1]),(9,known_0079,![0,0,0,0]),(10,known_0022,![0,0,0,1]),(11,known_0082,![0,0,0,0]),(16,known_0070,![0,0,0,0]),(17,known_0071,![0,0,0,0]),(18,known_0077,![0,0,0,0]),(19,known_0078,![0,0,0,0]),(20,known_0072,![0,0,0,0]),(21,known_0073,![0,0,0,0]),(24,known_0080,![0,0,0,0]),(25,known_0081,![0,0,0,0]),(26,known_0083,![0,0,0,0]),(27,known_0084,![0,0,0,0]),(32,known_0023,![0,0,0,0]),(36,known_0024,![0,0,0,0]),(48,known_0074,![0,0,0,0]),(52,known_0075,![0,0,0,0])]
  bad := [(6,.pair (0,![0,0,0,1]) (1,![0,1,-1,0])),(12,.pair (0,![0,0,0,1]) (1,![0,1,-1,0])),(33,.pair (2,![0,0,0,0]) (0,![0,1,-1,0])),(34,.pair (2,![0,0,0,0]) (0,![0,0,0,1])),(40,.pair (2,![0,0,0,0]) (0,![0,0,0,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 4785147874316094
  badMasks := [6,12,33,34,40]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0040 : Classifier Table.row_0040.expanded where
  good := [(1,known_0023,![0,0,0,1])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 2
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0041 : Classifier Table.row_0041.expanded where
  good := [(1,known_0020,![0,0,0,0]),(2,known_0021,![0,0,0,0]),(3,known_0022,![0,0,0,0]),(4,known_0023,![0,0,0,0]),(6,known_0024,![0,0,0,0]),(8,known_0023,![0,0,0,1]),(10,known_0085,![0,0,0,0]),(12,known_0086,![0,0,0,0]),(14,known_0087,![0,0,0,0])]
  bad := [(5,.pair (2,![0,0,0,0]) (0,![0,1,-1,0])),(9,.pair (2,![0,0,0,1]) (0,![0,1,-1,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 21854
  badMasks := [5,9]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0042 : Classifier Table.row_0042.expanded where
  good := [(1,known_0070,![0,0,0,0]),(2,known_0023,![0,0,0,1]),(3,known_0088,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0043 : Classifier Table.row_0043.expanded where
  good := [(1,known_0020,![0,0,0,0]),(2,known_0021,![0,0,0,0]),(3,known_0022,![0,0,0,0]),(4,known_0070,![0,0,0,0]),(5,known_0071,![0,0,0,0]),(6,known_0072,![0,0,0,0]),(7,known_0073,![0,0,0,0]),(8,known_0023,![0,0,0,0]),(10,known_0024,![0,0,0,0]),(12,known_0074,![0,0,0,0]),(14,known_0075,![0,0,0,0]),(16,known_0023,![0,0,0,1]),(18,known_0085,![0,0,0,0]),(20,known_0088,![0,0,0,0]),(22,known_0089,![0,0,0,0]),(24,known_0086,![0,0,0,0]),(26,known_0087,![0,0,0,0]),(28,known_0090,![0,0,0,0]),(30,known_0091,![0,0,0,0])]
  bad := [(9,.pair (2,![0,0,0,0]) (0,![0,1,-1,0])),(17,.pair (2,![0,0,0,1]) (0,![0,1,-1,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 1431655934
  badMasks := [9,17]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0044 : Classifier Table.row_0044.expanded where
  good := [(1,known_0021,![0,0,0,1]),(2,known_0023,![0,0,0,1]),(3,known_0024,![0,0,0,1])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0045 : Classifier Table.row_0045.expanded where
  good := [(1,known_0021,![0,0,0,1]),(2,known_0070,![0,0,0,0]),(3,known_0080,![0,0,0,0]),(4,known_0023,![0,0,0,1]),(5,known_0024,![0,0,0,1]),(6,known_0088,![0,0,0,0]),(7,known_0092,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 254
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0046 : Classifier Table.row_0046.expanded where
  good := [(1,known_0020,![0,-1,1,1])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 2
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0047 : Classifier Table.row_0047.expanded where
  good := [(1,known_0021,![0,-1,1,1]),(2,known_0023,![0,-1,1,1]),(3,known_0024,![0,-1,1,1])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0048 : Classifier Table.row_0048.expanded where
  good := [(1,known_0020,![0,-1,1,1]),(2,known_0021,![0,-1,1,1]),(3,known_0022,![0,-1,1,1]),(4,known_0023,![0,-1,1,1]),(6,known_0024,![0,-1,1,1])]
  bad := [(5,.pair (2,![0,-1,1,1]) (0,![0,0,0,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 94
  badMasks := [5]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0049 : Classifier Table.row_0049.expanded where
  good := [(1,known_0020,![0,-1,1,1]),(2,known_0011,![0,-1,0,2]),(3,known_0093,![0,-1,0,2])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0050 : Classifier Table.row_0050.expanded where
  good := [(1,known_0020,![0,-1,1,1]),(2,known_0012,![0,-1,0,2]),(3,known_0094,![0,-1,0,2]),(4,known_0014,![0,-1,0,2]),(6,known_0015,![0,-1,0,2]),(8,known_0016,![0,-1,0,2]),(10,known_0017,![0,-1,0,2]),(12,known_0018,![0,-1,0,2]),(14,known_0019,![0,-1,0,2])]
  bad := [(5,.pair (2,![0,-1,0,2]) (0,![0,-1,1,1])),(9,.pair (3,![0,-1,0,2]) (0,![0,0,0,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 21854
  badMasks := [5,9]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0051 : Classifier Table.row_0051.expanded where
  good := [(1,known_0020,![0,-1,1,1]),(2,known_0011,![0,-1,0,2]),(3,known_0093,![0,-1,0,2]),(4,known_0012,![0,-1,0,2]),(5,known_0094,![0,-1,0,2]),(6,known_0013,![0,-1,0,2]),(7,known_0095,![0,-1,0,2]),(8,known_0014,![0,-1,0,2]),(12,known_0015,![0,-1,0,2]),(16,known_0016,![0,-1,0,2]),(20,known_0017,![0,-1,0,2]),(24,known_0018,![0,-1,0,2]),(28,known_0019,![0,-1,0,2])]
  bad := [(9,.pair (2,![0,-1,0,2]) (0,![0,-1,1,1])),(10,.pair (2,![0,-1,0,2]) (0,![0,0,0,1])),(17,.pair (3,![0,-1,0,2]) (0,![0,0,0,1])),(18,.pair (3,![0,-1,0,2]) (0,![0,0,0,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 286331390
  badMasks := [9,10,17,18]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0052 : Classifier Table.row_0052.expanded where
  good := [(1,known_0021,![0,-1,1,1]),(2,known_0011,![0,-1,0,2]),(3,known_0096,![0,-1,0,2]),(4,known_0023,![0,-1,1,1]),(5,known_0024,![0,-1,1,1])]
  bad := [(6,.pair (2,![0,-1,1,1]) (0,![0,0,0,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 62
  badMasks := [6]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0053 : Classifier Table.row_0053.expanded where
  good := [(1,known_0020,![0,-1,1,1]),(2,known_0021,![0,-1,1,1]),(3,known_0022,![0,-1,1,1]),(4,known_0011,![0,-1,0,2]),(5,known_0093,![0,-1,0,2]),(6,known_0096,![0,-1,0,2]),(7,known_0097,![0,-1,0,2]),(8,known_0023,![0,-1,1,1]),(10,known_0024,![0,-1,1,1])]
  bad := [(9,.pair (2,![0,-1,1,1]) (0,![0,0,0,1])),(12,.pair (2,![0,-1,1,1]) (0,![0,0,0,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 1534
  badMasks := [9,12]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0054 : Classifier Table.row_0054.expanded where
  good := [(1,known_0021,![0,-1,1,1]),(2,known_0012,![0,-1,0,2]),(3,known_0098,![0,-1,0,2]),(4,known_0023,![0,-1,1,1]),(5,known_0024,![0,-1,1,1]),(6,known_0099,![0,-1,0,2]),(7,known_0100,![0,-1,0,2]),(8,known_0014,![0,-1,0,2]),(10,known_0015,![0,-1,0,2]),(16,known_0016,![0,-1,0,2]),(17,known_0101,![0,-1,0,2]),(18,known_0017,![0,-1,0,2]),(19,known_0102,![0,-1,0,2]),(20,known_0103,![0,-1,0,2]),(21,known_0104,![0,-1,0,2]),(22,known_0105,![0,-1,0,2]),(23,known_0106,![0,-1,0,2]),(24,known_0018,![0,-1,0,2]),(26,known_0019,![0,-1,0,2])]
  bad := [(9,.pair (2,![0,-1,0,2]) (0,![0,-1,1,1])),(12,.pair (2,![0,-1,0,2]) (2,![0,-1,1,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 100599294
  badMasks := [9,12]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0055 : Classifier Table.row_0055.expanded where
  good := [(1,known_0021,![0,-1,1,1]),(2,known_0011,![0,-1,0,2]),(3,known_0096,![0,-1,0,2]),(4,known_0012,![0,-1,0,2]),(5,known_0098,![0,-1,0,2]),(6,known_0013,![0,-1,0,2]),(7,known_0107,![0,-1,0,2]),(8,known_0023,![0,-1,1,1]),(9,known_0024,![0,-1,1,1]),(12,known_0099,![0,-1,0,2]),(13,known_0100,![0,-1,0,2]),(16,known_0014,![0,-1,0,2]),(20,known_0015,![0,-1,0,2]),(32,known_0016,![0,-1,0,2]),(33,known_0101,![0,-1,0,2]),(36,known_0017,![0,-1,0,2]),(37,known_0102,![0,-1,0,2]),(40,known_0103,![0,-1,0,2]),(41,known_0104,![0,-1,0,2]),(44,known_0105,![0,-1,0,2]),(45,known_0106,![0,-1,0,2]),(48,known_0018,![0,-1,0,2]),(52,known_0019,![0,-1,0,2])]
  bad := [(10,.pair (2,![0,-1,1,1]) (0,![0,0,0,1])),(17,.pair (2,![0,-1,0,2]) (0,![0,-1,1,1])),(18,.pair (2,![0,-1,0,2]) (0,![0,0,0,1])),(24,.pair (2,![0,-1,0,2]) (2,![0,-1,1,1])),(34,.pair (3,![0,-1,0,2]) (0,![0,0,0,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 4841368741557246
  badMasks := [10,17,18,24,34]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0056 : Classifier Table.row_0056.expanded where
  good := [(1,known_0020,![0,-1,1,1]),(2,known_0021,![0,-1,1,1]),(3,known_0022,![0,-1,1,1]),(4,known_0012,![0,-1,0,2]),(5,known_0094,![0,-1,0,2]),(6,known_0098,![0,-1,0,2]),(7,known_0108,![0,-1,0,2]),(8,known_0023,![0,-1,1,1]),(10,known_0024,![0,-1,1,1]),(12,known_0099,![0,-1,0,2]),(14,known_0100,![0,-1,0,2]),(16,known_0014,![0,-1,0,2]),(20,known_0015,![0,-1,0,2]),(32,known_0016,![0,-1,0,2]),(34,known_0101,![0,-1,0,2]),(36,known_0017,![0,-1,0,2]),(38,known_0102,![0,-1,0,2]),(40,known_0103,![0,-1,0,2]),(42,known_0104,![0,-1,0,2]),(44,known_0105,![0,-1,0,2]),(46,known_0106,![0,-1,0,2]),(48,known_0018,![0,-1,0,2]),(52,known_0019,![0,-1,0,2])]
  bad := [(9,.pair (2,![0,-1,1,1]) (0,![0,0,0,1])),(17,.pair (2,![0,-1,0,2]) (0,![0,-1,1,1])),(18,.pair (2,![0,-1,0,2]) (0,![0,-1,1,1])),(24,.pair (2,![0,-1,0,2]) (2,![0,-1,1,1])),(33,.pair (3,![0,-1,0,2]) (0,![0,0,0,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 4878898165798398
  badMasks := [9,17,18,24,33]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0057 : Classifier Table.row_0057.expanded where
  good := [(1,known_0020,![0,-1,1,1]),(2,known_0021,![0,-1,1,1]),(3,known_0022,![0,-1,1,1]),(4,known_0011,![0,-1,0,2]),(5,known_0093,![0,-1,0,2]),(6,known_0096,![0,-1,0,2]),(7,known_0097,![0,-1,0,2]),(8,known_0012,![0,-1,0,2]),(9,known_0094,![0,-1,0,2]),(10,known_0098,![0,-1,0,2]),(11,known_0108,![0,-1,0,2]),(12,known_0013,![0,-1,0,2]),(13,known_0095,![0,-1,0,2]),(14,known_0107,![0,-1,0,2]),(15,known_0109,![0,-1,0,2]),(16,known_0023,![0,-1,1,1]),(18,known_0024,![0,-1,1,1]),(24,known_0099,![0,-1,0,2]),(26,known_0100,![0,-1,0,2]),(32,known_0014,![0,-1,0,2]),(40,known_0015,![0,-1,0,2]),(64,known_0016,![0,-1,0,2]),(66,known_0101,![0,-1,0,2]),(72,known_0017,![0,-1,0,2]),(74,known_0102,![0,-1,0,2]),(80,known_0103,![0,-1,0,2]),(82,known_0104,![0,-1,0,2]),(88,known_0105,![0,-1,0,2]),(90,known_0106,![0,-1,0,2]),(96,known_0018,![0,-1,0,2]),(104,known_0019,![0,-1,0,2])]
  bad := [(17,.pair (2,![0,-1,1,1]) (0,![0,0,0,1])),(20,.pair (2,![0,-1,1,1]) (0,![0,0,0,1])),(33,.pair (2,![0,-1,0,2]) (0,![0,-1,1,1])),(34,.pair (2,![0,-1,0,2]) (0,![0,-1,1,1])),(36,.pair (2,![0,-1,0,2]) (0,![0,0,0,1])),(48,.pair (2,![0,-1,0,2]) (2,![0,-1,1,1])),(65,.pair (3,![0,-1,0,2]) (0,![0,0,0,1])),(68,.pair (3,![0,-1,0,2]) (0,![0,0,0,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 20363191259548205695850957373438
  badMasks := [17,20,33,34,36,48,65,68]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0058 : Classifier Table.row_0058.expanded where
  good := [(1,known_0020,![0,-1,1,1]),(2,known_0011,![0,-1,1,1]),(3,known_0110,![0,-1,1,1])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0059 : Classifier Table.row_0059.expanded where
  good := [(1,known_0021,![0,-1,1,1]),(2,known_0011,![0,-1,1,1]),(3,known_0111,![0,-1,1,1]),(4,known_0023,![0,-1,1,1]),(5,known_0024,![0,-1,1,1])]
  bad := [(6,.pair (2,![0,-1,1,1]) (0,![0,0,1,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 62
  badMasks := [6]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0060 : Classifier Table.row_0060.expanded where
  good := [(1,known_0020,![0,-1,1,1]),(2,known_0021,![0,-1,1,1]),(3,known_0022,![0,-1,1,1]),(4,known_0011,![0,-1,1,1]),(5,known_0110,![0,-1,1,1]),(6,known_0111,![0,-1,1,1]),(7,known_0112,![0,-1,1,1]),(8,known_0023,![0,-1,1,1]),(10,known_0024,![0,-1,1,1])]
  bad := [(9,.pair (2,![0,-1,1,1]) (0,![0,0,0,1])),(12,.pair (2,![0,-1,1,1]) (0,![0,0,1,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 1534
  badMasks := [9,12]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

end RauzyN4.Coloured.Common.Cofaces.Faces.Finite

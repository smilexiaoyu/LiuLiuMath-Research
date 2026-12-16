import RauzyN4.CofaceChildFaces02

noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.Faces.Finite
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

def childFaces_0183 : Classifier Table.row_0183.expanded where
  good := [(1,known_0012,![0,-1,0,2]),(2,known_0007,![0,-1,0,2]),(4,known_0014,![0,-1,0,2]),(5,known_0015,![0,-1,0,2]),(8,known_0008,![0,-1,0,2]),(10,known_0009,![0,-1,0,2]),(12,known_0314,![0,-1,0,2]),(16,known_0016,![0,-1,0,2]),(17,known_0017,![0,-1,0,2]),(20,known_0018,![0,-1,0,2]),(21,known_0019,![0,-1,0,2])]
  bad := [(3,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(6,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(9,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(18,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(24,.common 340 ![0,-1,0,2])]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 3347766
  badMasks := [3,6,9,18,24]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0184 : Classifier Table.row_0184.expanded where
  good := [(1,known_0021,![0,-1,1,1]),(2,known_0012,![0,-1,1,1]),(3,known_0114,![0,-1,1,1]),(4,known_0007,![0,-1,1,1]),(8,known_0023,![0,-1,1,1]),(9,known_0024,![0,-1,1,1]),(10,known_0115,![0,-1,1,1]),(11,known_0116,![0,-1,1,1]),(16,known_0014,![0,-1,1,1]),(17,known_0117,![0,-1,1,1]),(18,known_0015,![0,-1,1,1]),(19,known_0118,![0,-1,1,1]),(24,known_0119,![0,-1,1,1]),(25,known_0120,![0,-1,1,1]),(26,known_0121,![0,-1,1,1]),(27,known_0122,![0,-1,1,1]),(32,known_0008,![0,-1,1,1]),(36,known_0009,![0,-1,1,1]),(40,known_0311,![0,-1,1,1]),(48,known_0314,![0,-1,1,1]),(56,known_0315,![0,-1,1,1]),(64,known_0016,![0,-1,1,1]),(66,known_0017,![0,-1,1,1]),(80,known_0018,![0,-1,1,1]),(82,known_0019,![0,-1,1,1])]
  bad := [(5,.pair (0,![0,-1,1,1]) (0,![1,-1,0,1])),(6,.pair (0,![0,-1,1,1]) (0,![1,-1,0,1])),(12,.pair (1,![0,-1,1,1]) (1,![0,0,0,1])),(20,.pair (1,![0,-1,1,1]) (1,![0,0,1,0])),(33,.pair (0,![0,-1,1,1]) (0,![1,-1,0,1])),(34,.pair (0,![0,-1,1,1]) (0,![1,-1,0,1])),(65,.pair (3,![0,-1,1,1]) (1,![0,0,0,1])),(68,.pair (1,![0,-1,1,1]) (1,![0,0,1,0])),(72,.pair (3,![0,-1,1,1]) (1,![0,0,0,1])),(96,.common 340 ![0,-1,1,1])]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 6044721404133756214644510
  badMasks := [5,6,12,20,33,34,65,68,72,96]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0185 : Classifier Table.row_0185.expanded where
  good := [(1,known_0012,![0,-1,0,2]),(2,known_0007,![0,-1,0,2]),(4,known_0000,![0,-1,0,2]),(6,known_0132,![0,-1,0,2]),(8,known_0014,![0,-1,0,2]),(9,known_0015,![0,-1,0,2]),(16,known_0008,![0,-1,0,2]),(18,known_0009,![0,-1,0,2]),(20,known_0133,![0,-1,0,2]),(22,known_0134,![0,-1,0,2]),(24,known_0314,![0,-1,0,2]),(32,known_0001,![0,-1,0,2]),(34,known_0135,![0,-1,0,2]),(36,known_0002,![0,-1,0,2]),(38,known_0136,![0,-1,0,2]),(40,known_0298,![0,-1,0,2]),(48,known_0137,![0,-1,0,2]),(50,known_0138,![0,-1,0,2]),(52,known_0139,![0,-1,0,2]),(54,known_0140,![0,-1,0,2]),(56,known_0316,![0,-1,0,2]),(64,known_0016,![0,-1,0,2]),(65,known_0017,![0,-1,0,2]),(72,known_0018,![0,-1,0,2]),(73,known_0019,![0,-1,0,2]),(96,known_0299,![0,-1,0,2]),(104,known_0300,![0,-1,0,2]),(128,known_0003,![0,-1,0,2]),(130,known_0141,![0,-1,0,2]),(132,known_0004,![0,-1,0,2]),(134,known_0142,![0,-1,0,2]),(136,known_0301,![0,-1,0,2]),(144,known_0143,![0,-1,0,2]),(146,known_0144,![0,-1,0,2]),(148,known_0145,![0,-1,0,2]),(150,known_0146,![0,-1,0,2]),(160,known_0005,![0,-1,0,2]),(162,known_0147,![0,-1,0,2]),(164,known_0006,![0,-1,0,2]),(166,known_0148,![0,-1,0,2]),(168,known_0302,![0,-1,0,2]),(176,known_0149,![0,-1,0,2]),(178,known_0150,![0,-1,0,2]),(180,known_0151,![0,-1,0,2]),(182,known_0152,![0,-1,0,2]),(192,known_0303,![0,-1,0,2]),(200,known_0304,![0,-1,0,2]),(224,known_0305,![0,-1,0,2]),(232,known_0306,![0,-1,0,2])]
  bad := [(3,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(5,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(10,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(12,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(17,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(33,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(66,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(68,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(80,.common 340 ![0,-1,0,2]),(129,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(152,.common 419 ![0,-1,0,2])]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 6928706295070937715104734637713619050958523333862475347796907793908566
  badMasks := [3,5,10,12,17,33,66,68,80,129,152]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0186 : Classifier Table.row_0186.expanded where
  good := [(1,known_0021,![0,-1,1,1]),(2,known_0012,![0,-1,1,1]),(3,known_0114,![0,-1,1,1]),(4,known_0000,![0,-1,1,1]),(8,known_0023,![0,-1,1,1]),(9,known_0024,![0,-1,1,1]),(10,known_0115,![0,-1,1,1]),(11,known_0116,![0,-1,1,1]),(16,known_0014,![0,-1,1,1]),(17,known_0117,![0,-1,1,1]),(18,known_0015,![0,-1,1,1]),(19,known_0118,![0,-1,1,1]),(24,known_0119,![0,-1,1,1]),(25,known_0120,![0,-1,1,1]),(26,known_0121,![0,-1,1,1]),(27,known_0122,![0,-1,1,1]),(32,known_0001,![0,-1,1,1]),(36,known_0002,![0,-1,1,1]),(40,known_0312,![0,-1,1,1]),(48,known_0298,![0,-1,1,1]),(56,known_0317,![0,-1,1,1]),(64,known_0016,![0,-1,1,1]),(66,known_0017,![0,-1,1,1]),(80,known_0018,![0,-1,1,1]),(82,known_0019,![0,-1,1,1]),(96,known_0299,![0,-1,1,1]),(112,known_0300,![0,-1,1,1]),(128,known_0003,![0,-1,1,1]),(132,known_0004,![0,-1,1,1]),(144,known_0301,![0,-1,1,1]),(160,known_0005,![0,-1,1,1]),(164,known_0006,![0,-1,1,1]),(176,known_0302,![0,-1,1,1]),(192,known_0303,![0,-1,1,1]),(208,known_0304,![0,-1,1,1]),(224,known_0305,![0,-1,1,1]),(240,known_0306,![0,-1,1,1])]
  bad := [(5,.pair (0,![0,-1,1,1]) (0,![1,-1,1,0])),(6,.pair (0,![0,-1,1,1]) (0,![1,-1,1,0])),(12,.pair (1,![0,-1,1,1]) (1,![0,0,0,1])),(20,.pair (1,![0,-1,1,1]) (1,![0,0,1,0])),(33,.pair (0,![0,-1,1,1]) (0,![1,-1,1,0])),(34,.pair (0,![0,-1,1,1]) (0,![1,-1,1,0])),(65,.pair (3,![0,-1,1,1]) (1,![0,0,0,1])),(68,.pair (1,![0,-1,1,1]) (1,![0,0,1,0])),(72,.pair (3,![0,-1,1,1]) (1,![0,0,0,1])),(129,.pair (0,![0,-1,1,1]) (0,![1,-1,1,0])),(130,.pair (0,![0,-1,1,1]) (0,![1,-1,1,0])),(136,.pair (3,![0,-1,1,1]) (1,![0,0,0,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 1766874025136433896750934881831770875887885174959348727183408628417629982
  badMasks := [5,6,12,20,33,34,65,68,72,129,130,136]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0187 : Classifier Table.row_0187.expanded where
  good := [(1,known_0021,![0,-1,1,1]),(2,known_0012,![0,-1,1,1]),(3,known_0114,![0,-1,1,1]),(4,known_0007,![0,-1,1,1]),(8,known_0000,![0,-1,1,1]),(12,known_0132,![0,-1,1,1]),(16,known_0023,![0,-1,1,1]),(17,known_0024,![0,-1,1,1]),(18,known_0115,![0,-1,1,1]),(19,known_0116,![0,-1,1,1]),(32,known_0014,![0,-1,1,1]),(33,known_0117,![0,-1,1,1]),(34,known_0015,![0,-1,1,1]),(35,known_0118,![0,-1,1,1]),(48,known_0119,![0,-1,1,1]),(49,known_0120,![0,-1,1,1]),(50,known_0121,![0,-1,1,1]),(51,known_0122,![0,-1,1,1]),(64,known_0008,![0,-1,1,1]),(68,known_0009,![0,-1,1,1]),(72,known_0133,![0,-1,1,1]),(76,known_0134,![0,-1,1,1]),(80,known_0311,![0,-1,1,1]),(96,known_0314,![0,-1,1,1]),(112,known_0315,![0,-1,1,1]),(128,known_0001,![0,-1,1,1]),(132,known_0135,![0,-1,1,1]),(136,known_0002,![0,-1,1,1]),(140,known_0136,![0,-1,1,1]),(144,known_0312,![0,-1,1,1]),(160,known_0298,![0,-1,1,1]),(176,known_0317,![0,-1,1,1]),(192,known_0137,![0,-1,1,1]),(196,known_0138,![0,-1,1,1]),(200,known_0139,![0,-1,1,1]),(204,known_0140,![0,-1,1,1]),(208,known_0313,![0,-1,1,1]),(224,known_0316,![0,-1,1,1]),(240,known_0318,![0,-1,1,1]),(256,known_0016,![0,-1,1,1]),(258,known_0017,![0,-1,1,1]),(288,known_0018,![0,-1,1,1]),(290,known_0019,![0,-1,1,1]),(384,known_0299,![0,-1,1,1]),(416,known_0300,![0,-1,1,1]),(512,known_0003,![0,-1,1,1]),(516,known_0141,![0,-1,1,1]),(520,known_0004,![0,-1,1,1]),(524,known_0142,![0,-1,1,1]),(544,known_0301,![0,-1,1,1]),(576,known_0143,![0,-1,1,1]),(580,known_0144,![0,-1,1,1]),(584,known_0145,![0,-1,1,1]),(588,known_0146,![0,-1,1,1]),(640,known_0005,![0,-1,1,1]),(644,known_0147,![0,-1,1,1]),(648,known_0006,![0,-1,1,1]),(652,known_0148,![0,-1,1,1]),(672,known_0302,![0,-1,1,1]),(704,known_0149,![0,-1,1,1]),(708,known_0150,![0,-1,1,1]),(712,known_0151,![0,-1,1,1]),(716,known_0152,![0,-1,1,1]),(768,known_0303,![0,-1,1,1]),(800,known_0304,![0,-1,1,1]),(896,known_0305,![0,-1,1,1]),(928,known_0306,![0,-1,1,1])]
  bad := [(5,.pair (0,![0,-1,1,1]) (0,![1,-1,0,1])),(6,.pair (0,![0,-1,1,1]) (0,![1,-1,0,1])),(9,.pair (0,![0,-1,1,1]) (0,![1,-1,1,0])),(10,.pair (0,![0,-1,1,1]) (0,![1,-1,1,0])),(20,.pair (1,![0,-1,1,1]) (1,![0,0,0,1])),(24,.pair (1,![0,-1,1,1]) (1,![0,0,0,1])),(36,.pair (1,![0,-1,1,1]) (1,![0,0,1,0])),(40,.pair (1,![0,-1,1,1]) (1,![0,0,1,0])),(65,.pair (0,![0,-1,1,1]) (0,![1,-1,0,1])),(66,.pair (0,![0,-1,1,1]) (0,![1,-1,0,1])),(129,.pair (0,![0,-1,1,1]) (0,![1,-1,1,0])),(130,.pair (0,![0,-1,1,1]) (0,![1,-1,1,0])),(257,.pair (3,![0,-1,1,1]) (1,![0,0,0,1])),(260,.pair (1,![0,-1,1,1]) (1,![0,0,1,0])),(264,.pair (1,![0,-1,1,1]) (1,![0,0,1,0])),(272,.pair (3,![0,-1,1,1]) (1,![0,0,0,1])),(320,.common 340 ![0,-1,1,1]),(513,.pair (0,![0,-1,1,1]) (0,![1,-1,1,0])),(514,.pair (0,![0,-1,1,1]) (0,![1,-1,1,0])),(528,.pair (3,![0,-1,1,1]) (1,![0,0,0,1])),(608,.common 419 ![0,-1,1,1])]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 2269007734411630503422747915648452700162534293895470950623833655664071889511962316950465605548472958927074321639453444707550621806079230933508037937875128310586210446695464379486364723644094884728955264680105925698466740028281972504946837540357229769922840049382920913674212151582
  badMasks := [5,6,9,10,20,24,36,40,65,66,129,130,257,260,264,272,320,513,514,528,608]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0188 : Classifier Table.row_0188.expanded where
  good := [(1,known_0021,![0,-1,1,1]),(2,known_0012,![0,-1,0,2]),(3,known_0098,![0,-1,0,2]),(4,known_0007,![0,-1,1,1]),(8,known_0023,![0,-1,1,1]),(9,known_0024,![0,-1,1,1]),(10,known_0099,![0,-1,0,2]),(11,known_0100,![0,-1,0,2]),(16,known_0014,![0,-1,0,2]),(18,known_0015,![0,-1,0,2]),(32,known_0008,![0,-1,1,1]),(36,known_0009,![0,-1,1,1]),(40,known_0311,![0,-1,1,1]),(64,known_0016,![0,-1,0,2]),(65,known_0101,![0,-1,0,2]),(66,known_0017,![0,-1,0,2]),(67,known_0102,![0,-1,0,2]),(72,known_0103,![0,-1,0,2]),(73,known_0104,![0,-1,0,2]),(74,known_0105,![0,-1,0,2]),(75,known_0106,![0,-1,0,2]),(80,known_0018,![0,-1,0,2]),(82,known_0019,![0,-1,0,2]),(96,known_0309,![0,-1,0,2]),(104,known_0319,![0,-1,0,2])]
  bad := [(5,.pair (0,![0,-1,1,1]) (0,![1,-1,0,1])),(6,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(12,.pair (1,![0,-1,1,1]) (1,![0,0,0,1])),(17,.pair (2,![0,-1,0,2]) (0,![0,-1,1,1])),(20,.pair (2,![0,-1,0,2]) (1,![0,-1,1,1])),(24,.pair (2,![0,-1,0,2]) (2,![0,-1,1,1])),(33,.pair (0,![0,-1,1,1]) (0,![1,-1,0,1])),(34,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(48,.pair (2,![0,-1,0,2]) (2,![0,-1,1,1])),(68,.pair (3,![0,-1,0,2]) (1,![0,-1,1,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 20361643881907231240009516650270
  badMasks := [5,6,12,17,20,24,33,34,48,68]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0189 : Classifier Table.row_0189.expanded where
  good := [(1,known_0021,![0,-1,1,1]),(2,known_0007,![0,-1,1,1]),(4,known_0000,![0,-1,0,2]),(6,known_0127,![0,-1,0,2]),(8,known_0023,![0,-1,1,1]),(9,known_0024,![0,-1,1,1]),(16,known_0008,![0,-1,1,1]),(18,known_0009,![0,-1,1,1]),(20,known_0128,![0,-1,0,2]),(22,known_0129,![0,-1,0,2]),(24,known_0311,![0,-1,1,1]),(32,known_0001,![0,-1,0,2]),(36,known_0002,![0,-1,0,2]),(64,known_0003,![0,-1,0,2]),(68,known_0004,![0,-1,0,2]),(72,known_0307,![0,-1,0,2]),(80,known_0130,![0,-1,0,2]),(84,known_0131,![0,-1,0,2]),(88,known_0320,![0,-1,0,2]),(96,known_0005,![0,-1,0,2]),(100,known_0006,![0,-1,0,2])]
  bad := [(3,.pair (0,![0,-1,1,1]) (0,![1,-1,0,1])),(5,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(10,.pair (1,![0,-1,1,1]) (1,![0,0,0,1])),(12,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(17,.pair (0,![0,-1,1,1]) (0,![1,-1,0,1])),(33,.pair (2,![0,-1,0,2]) (0,![0,-1,1,1])),(34,.pair (2,![0,-1,0,2]) (1,![0,-1,1,1])),(40,.pair (2,![0,-1,0,2]) (2,![0,-1,1,1])),(48,.pair (2,![0,-1,0,2]) (2,![0,-1,1,1])),(65,.pair (0,![0,-1,1,1]) (0,![1,-1,0,1])),(66,.pair (3,![0,-1,0,2]) (1,![0,-1,1,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 1347208804527209665050686325590
  badMasks := [3,5,10,12,17,33,34,40,48,65,66]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0190 : Classifier Table.row_0190.expanded where
  good := [(1,known_0021,![0,-1,1,1]),(2,known_0012,![0,-1,0,2]),(3,known_0098,![0,-1,0,2]),(4,known_0007,![0,-1,1,1]),(8,known_0000,![0,-1,0,2]),(12,known_0127,![0,-1,0,2]),(16,known_0023,![0,-1,1,1]),(17,known_0024,![0,-1,1,1]),(18,known_0099,![0,-1,0,2]),(19,known_0100,![0,-1,0,2]),(32,known_0014,![0,-1,0,2]),(34,known_0015,![0,-1,0,2]),(64,known_0008,![0,-1,1,1]),(68,known_0009,![0,-1,1,1]),(72,known_0128,![0,-1,0,2]),(76,known_0129,![0,-1,0,2]),(80,known_0311,![0,-1,1,1]),(128,known_0001,![0,-1,0,2]),(136,known_0002,![0,-1,0,2]),(160,known_0298,![0,-1,0,2]),(256,known_0016,![0,-1,0,2]),(257,known_0101,![0,-1,0,2]),(258,known_0017,![0,-1,0,2]),(259,known_0102,![0,-1,0,2]),(272,known_0103,![0,-1,0,2]),(273,known_0104,![0,-1,0,2]),(274,known_0105,![0,-1,0,2]),(275,known_0106,![0,-1,0,2]),(288,known_0018,![0,-1,0,2]),(290,known_0019,![0,-1,0,2]),(320,known_0309,![0,-1,0,2]),(336,known_0319,![0,-1,0,2]),(384,known_0299,![0,-1,0,2]),(416,known_0300,![0,-1,0,2]),(512,known_0003,![0,-1,0,2]),(520,known_0004,![0,-1,0,2]),(528,known_0307,![0,-1,0,2]),(544,known_0301,![0,-1,0,2]),(576,known_0130,![0,-1,0,2]),(584,known_0131,![0,-1,0,2]),(592,known_0320,![0,-1,0,2]),(640,known_0005,![0,-1,0,2]),(648,known_0006,![0,-1,0,2]),(672,known_0302,![0,-1,0,2]),(768,known_0303,![0,-1,0,2]),(784,known_0308,![0,-1,0,2]),(800,known_0304,![0,-1,0,2]),(832,known_0310,![0,-1,0,2]),(848,known_0321,![0,-1,0,2]),(896,known_0305,![0,-1,0,2]),(928,known_0306,![0,-1,0,2])]
  bad := [(5,.pair (0,![0,-1,1,1]) (0,![1,-1,0,1])),(6,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(9,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(10,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(20,.pair (1,![0,-1,1,1]) (1,![0,0,0,1])),(24,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(33,.pair (2,![0,-1,0,2]) (0,![0,-1,1,1])),(36,.pair (2,![0,-1,0,2]) (1,![0,-1,1,1])),(40,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(48,.pair (2,![0,-1,0,2]) (2,![0,-1,1,1])),(65,.pair (0,![0,-1,1,1]) (0,![1,-1,0,1])),(66,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(96,.pair (2,![0,-1,0,2]) (2,![0,-1,1,1])),(129,.pair (2,![0,-1,0,2]) (0,![0,-1,1,1])),(130,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(132,.pair (2,![0,-1,0,2]) (1,![0,-1,1,1])),(144,.pair (2,![0,-1,0,2]) (2,![0,-1,1,1])),(192,.pair (2,![0,-1,0,2]) (2,![0,-1,1,1])),(260,.pair (3,![0,-1,0,2]) (1,![0,-1,1,1])),(264,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(513,.pair (0,![0,-1,1,1]) (0,![1,-1,0,1])),(514,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(516,.pair (3,![0,-1,0,2]) (1,![0,-1,1,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 2269007734411630503422749792556298805256066849635139308890984595650507231876747098601101851075988804388777148087516838809243169075937659749705636892833177621991190119152661227330427377359515096131171218627988697517813242931137962533856165573301476133396190915540758457026152960286
  badMasks := [5,6,9,10,20,24,33,36,40,48,65,66,96,129,130,132,144,192,260,264,513,514,516]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0191 : Classifier Table.row_0191.expanded where
  good := [(1,known_0011,![0,-1,0,2]),(2,known_0000,![-1,0,0,2]),(3,known_0322,![-1,0,0,2]),(4,known_0001,![-1,0,0,2]),(6,known_0002,![-1,0,0,2]),(8,known_0003,![-1,0,0,2]),(10,known_0004,![-1,0,0,2]),(12,known_0005,![-1,0,0,2]),(14,known_0006,![-1,0,0,2])]
  bad := [(5,.pair (2,![-1,0,0,2]) (0,![0,-1,0,2])),(9,.pair (3,![-1,0,0,2]) (0,![0,-1,0,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 21854
  badMasks := [5,9]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0192 : Classifier Table.row_0192.expanded where
  good := [(1,known_0011,![0,-1,0,2]),(2,known_0007,![-1,0,1,1]),(3,known_0323,![-1,0,1,1]),(4,known_0008,![-1,0,1,1]),(6,known_0009,![-1,0,1,1])]
  bad := [(5,.pair (2,![-1,0,1,1]) (0,![0,-1,0,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 94
  badMasks := [5]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0193 : Classifier Table.row_0193.expanded where
  good := [(1,known_0011,![0,-1,0,2]),(2,known_0007,![-1,0,1,1]),(3,known_0323,![-1,0,1,1]),(4,known_0000,![-1,0,0,2]),(5,known_0322,![-1,0,0,2]),(6,known_0127,![-1,0,0,2]),(7,known_0324,![-1,0,0,2]),(8,known_0008,![-1,0,1,1]),(10,known_0009,![-1,0,1,1]),(12,known_0128,![-1,0,0,2]),(14,known_0129,![-1,0,0,2]),(16,known_0001,![-1,0,0,2]),(20,known_0002,![-1,0,0,2]),(32,known_0003,![-1,0,0,2]),(36,known_0004,![-1,0,0,2]),(40,known_0130,![-1,0,0,2]),(44,known_0131,![-1,0,0,2]),(48,known_0005,![-1,0,0,2]),(52,known_0006,![-1,0,0,2])]
  bad := [(9,.pair (2,![-1,0,1,1]) (0,![0,-1,0,2])),(17,.pair (2,![-1,0,0,2]) (0,![0,-1,0,2])),(18,.pair (2,![-1,0,0,2]) (1,![-1,0,1,1])),(24,.pair (2,![-1,0,0,2]) (2,![-1,0,1,1])),(33,.pair (3,![-1,0,0,2]) (0,![0,-1,0,2])),(34,.pair (3,![-1,0,0,2]) (1,![-1,0,1,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 4803839317333502
  badMasks := [9,17,18,24,33,34]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0194 : Classifier Table.row_0194.expanded where
  good := [(1,known_0020,![0,-1,1,1]),(2,known_0000,![-1,0,0,2]),(3,known_0325,![-1,0,0,2]),(4,known_0001,![-1,0,0,2]),(6,known_0002,![-1,0,0,2]),(8,known_0003,![-1,0,0,2]),(10,known_0004,![-1,0,0,2]),(12,known_0005,![-1,0,0,2]),(14,known_0006,![-1,0,0,2])]
  bad := [(5,.pair (2,![-1,0,0,2]) (0,![0,-1,1,1])),(9,.pair (3,![-1,0,0,2]) (0,![0,-1,1,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 21854
  badMasks := [5,9]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0195 : Classifier Table.row_0195.expanded where
  good := [(1,known_0020,![0,-1,1,1]),(2,known_0007,![-1,0,1,1]),(3,known_0326,![-1,0,1,1]),(4,known_0008,![-1,0,1,1]),(6,known_0009,![-1,0,1,1])]
  bad := [(5,.pair (2,![-1,0,1,1]) (0,![0,-1,1,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 94
  badMasks := [5]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0196 : Classifier Table.row_0196.expanded where
  good := [(1,known_0020,![0,-1,1,1]),(2,known_0000,![-1,0,1,1]),(3,known_0327,![-1,0,1,1]),(4,known_0001,![-1,0,1,1]),(6,known_0002,![-1,0,1,1]),(8,known_0003,![-1,0,1,1]),(10,known_0004,![-1,0,1,1]),(12,known_0005,![-1,0,1,1]),(14,known_0006,![-1,0,1,1])]
  bad := [(5,.pair (2,![-1,0,1,1]) (0,![0,-1,1,1])),(9,.pair (3,![-1,0,1,1]) (0,![0,-1,1,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 21854
  badMasks := [5,9]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0197 : Classifier Table.row_0197.expanded where
  good := [(1,known_0020,![0,-1,1,1]),(2,known_0007,![-1,0,1,1]),(3,known_0326,![-1,0,1,1]),(4,known_0000,![-1,0,1,1]),(5,known_0327,![-1,0,1,1]),(6,known_0132,![-1,0,1,1]),(7,known_0328,![-1,0,1,1]),(8,known_0008,![-1,0,1,1]),(10,known_0009,![-1,0,1,1]),(12,known_0133,![-1,0,1,1]),(14,known_0134,![-1,0,1,1]),(16,known_0001,![-1,0,1,1]),(18,known_0135,![-1,0,1,1]),(20,known_0002,![-1,0,1,1]),(22,known_0136,![-1,0,1,1]),(24,known_0137,![-1,0,1,1]),(26,known_0138,![-1,0,1,1]),(28,known_0139,![-1,0,1,1]),(30,known_0140,![-1,0,1,1]),(32,known_0003,![-1,0,1,1]),(34,known_0141,![-1,0,1,1]),(36,known_0004,![-1,0,1,1]),(38,known_0142,![-1,0,1,1]),(40,known_0143,![-1,0,1,1]),(42,known_0144,![-1,0,1,1]),(44,known_0145,![-1,0,1,1]),(46,known_0146,![-1,0,1,1]),(48,known_0005,![-1,0,1,1]),(50,known_0147,![-1,0,1,1]),(52,known_0006,![-1,0,1,1]),(54,known_0148,![-1,0,1,1]),(56,known_0149,![-1,0,1,1]),(58,known_0150,![-1,0,1,1]),(60,known_0151,![-1,0,1,1]),(62,known_0152,![-1,0,1,1])]
  bad := [(9,.pair (2,![-1,0,1,1]) (0,![0,-1,1,1])),(17,.pair (2,![-1,0,1,1]) (0,![0,-1,1,1])),(33,.pair (3,![-1,0,1,1]) (0,![0,-1,1,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 6148914691236517374
  badMasks := [9,17,33]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0198 : Classifier Table.row_0198.expanded where
  good := [(1,known_0011,![0,-1,1,1]),(2,known_0007,![-1,0,1,1]),(3,known_0329,![-1,0,1,1]),(4,known_0008,![-1,0,1,1]),(6,known_0009,![-1,0,1,1])]
  bad := [(5,.pair (2,![-1,0,1,1]) (0,![0,-1,1,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 94
  badMasks := [5]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0199 : Classifier Table.row_0199.expanded where
  good := [(1,known_0020,![0,-1,1,1]),(2,known_0011,![0,-1,1,1]),(3,known_0110,![0,-1,1,1]),(4,known_0007,![-1,0,1,1]),(5,known_0326,![-1,0,1,1]),(6,known_0329,![-1,0,1,1]),(7,known_0330,![-1,0,1,1]),(8,known_0008,![-1,0,1,1]),(12,known_0009,![-1,0,1,1])]
  bad := [(9,.pair (2,![-1,0,1,1]) (0,![0,-1,1,1])),(10,.pair (2,![-1,0,1,1]) (0,![0,-1,1,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 4606
  badMasks := [9,10]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0200 : Classifier Table.row_0200.expanded where
  good := [(1,known_0011,![0,-1,1,1]),(2,known_0007,![-1,0,1,1]),(3,known_0329,![-1,0,1,1]),(4,known_0000,![-1,0,1,1]),(5,known_0322,![-1,0,1,1]),(6,known_0132,![-1,0,1,1]),(7,known_0331,![-1,0,1,1]),(8,known_0008,![-1,0,1,1]),(10,known_0009,![-1,0,1,1]),(12,known_0133,![-1,0,1,1]),(14,known_0134,![-1,0,1,1]),(16,known_0001,![-1,0,1,1]),(18,known_0135,![-1,0,1,1]),(20,known_0002,![-1,0,1,1]),(22,known_0136,![-1,0,1,1]),(24,known_0137,![-1,0,1,1]),(26,known_0138,![-1,0,1,1]),(28,known_0139,![-1,0,1,1]),(30,known_0140,![-1,0,1,1]),(32,known_0003,![-1,0,1,1]),(34,known_0141,![-1,0,1,1]),(36,known_0004,![-1,0,1,1]),(38,known_0142,![-1,0,1,1]),(40,known_0143,![-1,0,1,1]),(42,known_0144,![-1,0,1,1]),(44,known_0145,![-1,0,1,1]),(46,known_0146,![-1,0,1,1]),(48,known_0005,![-1,0,1,1]),(50,known_0147,![-1,0,1,1]),(52,known_0006,![-1,0,1,1]),(54,known_0148,![-1,0,1,1]),(56,known_0149,![-1,0,1,1]),(58,known_0150,![-1,0,1,1]),(60,known_0151,![-1,0,1,1]),(62,known_0152,![-1,0,1,1])]
  bad := [(9,.pair (2,![-1,0,1,1]) (0,![0,-1,1,1])),(17,.pair (2,![-1,0,1,1]) (0,![0,-1,1,1])),(33,.pair (3,![-1,0,1,1]) (0,![0,-1,1,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 6148914691236517374
  badMasks := [9,17,33]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0201 : Classifier Table.row_0201.expanded where
  good := [(1,known_0020,![0,-1,1,1]),(2,known_0011,![0,-1,1,1]),(3,known_0110,![0,-1,1,1]),(4,known_0000,![-1,0,1,1]),(5,known_0327,![-1,0,1,1]),(6,known_0322,![-1,0,1,1]),(7,known_0332,![-1,0,1,1]),(8,known_0001,![-1,0,1,1]),(12,known_0002,![-1,0,1,1]),(16,known_0003,![-1,0,1,1]),(20,known_0004,![-1,0,1,1]),(24,known_0005,![-1,0,1,1]),(28,known_0006,![-1,0,1,1])]
  bad := [(9,.pair (2,![-1,0,1,1]) (0,![0,-1,1,1])),(10,.pair (2,![-1,0,1,1]) (0,![0,-1,1,1])),(17,.pair (3,![-1,0,1,1]) (0,![0,-1,1,1])),(18,.pair (3,![-1,0,1,1]) (0,![0,-1,1,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 286331390
  badMasks := [9,10,17,18]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0202 : Classifier Table.row_0202.expanded where
  good := [(1,known_0020,![0,-1,1,1]),(2,known_0011,![0,-1,1,1]),(3,known_0110,![0,-1,1,1]),(4,known_0007,![-1,0,1,1]),(5,known_0326,![-1,0,1,1]),(6,known_0329,![-1,0,1,1]),(7,known_0330,![-1,0,1,1]),(8,known_0000,![-1,0,1,1]),(9,known_0327,![-1,0,1,1]),(10,known_0322,![-1,0,1,1]),(11,known_0332,![-1,0,1,1]),(12,known_0132,![-1,0,1,1]),(13,known_0328,![-1,0,1,1]),(14,known_0331,![-1,0,1,1]),(15,known_0333,![-1,0,1,1]),(16,known_0008,![-1,0,1,1]),(20,known_0009,![-1,0,1,1]),(24,known_0133,![-1,0,1,1]),(28,known_0134,![-1,0,1,1]),(32,known_0001,![-1,0,1,1]),(36,known_0135,![-1,0,1,1]),(40,known_0002,![-1,0,1,1]),(44,known_0136,![-1,0,1,1]),(48,known_0137,![-1,0,1,1]),(52,known_0138,![-1,0,1,1]),(56,known_0139,![-1,0,1,1]),(60,known_0140,![-1,0,1,1]),(64,known_0003,![-1,0,1,1]),(68,known_0141,![-1,0,1,1]),(72,known_0004,![-1,0,1,1]),(76,known_0142,![-1,0,1,1]),(80,known_0143,![-1,0,1,1]),(84,known_0144,![-1,0,1,1]),(88,known_0145,![-1,0,1,1]),(92,known_0146,![-1,0,1,1]),(96,known_0005,![-1,0,1,1]),(100,known_0147,![-1,0,1,1]),(104,known_0006,![-1,0,1,1]),(108,known_0148,![-1,0,1,1]),(112,known_0149,![-1,0,1,1]),(116,known_0150,![-1,0,1,1]),(120,known_0151,![-1,0,1,1]),(124,known_0152,![-1,0,1,1])]
  bad := [(17,.pair (2,![-1,0,1,1]) (0,![0,-1,1,1])),(18,.pair (2,![-1,0,1,1]) (0,![0,-1,1,1])),(33,.pair (2,![-1,0,1,1]) (0,![0,-1,1,1])),(34,.pair (2,![-1,0,1,1]) (0,![0,-1,1,1])),(65,.pair (3,![-1,0,1,1]) (0,![0,-1,1,1])),(66,.pair (3,![-1,0,1,1]) (0,![0,-1,1,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 22685491128062564230891640495451275262
  badMasks := [17,18,33,34,65,66]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0203 : Classifier Table.row_0203.expanded where
  good := [(1,known_0020,![0,-1,1,1]),(2,known_0007,![-1,0,1,1]),(3,known_0326,![-1,0,1,1]),(4,known_0000,![-1,0,0,2]),(5,known_0325,![-1,0,0,2]),(6,known_0127,![-1,0,0,2]),(7,known_0334,![-1,0,0,2]),(8,known_0008,![-1,0,1,1]),(10,known_0009,![-1,0,1,1]),(12,known_0128,![-1,0,0,2]),(14,known_0129,![-1,0,0,2]),(16,known_0001,![-1,0,0,2]),(20,known_0002,![-1,0,0,2]),(32,known_0003,![-1,0,0,2]),(36,known_0004,![-1,0,0,2]),(40,known_0130,![-1,0,0,2]),(44,known_0131,![-1,0,0,2]),(48,known_0005,![-1,0,0,2]),(52,known_0006,![-1,0,0,2])]
  bad := [(9,.pair (2,![-1,0,1,1]) (0,![0,-1,1,1])),(17,.pair (2,![-1,0,0,2]) (0,![0,-1,1,1])),(18,.pair (2,![-1,0,0,2]) (1,![-1,0,1,1])),(24,.pair (2,![-1,0,0,2]) (2,![-1,0,1,1])),(33,.pair (3,![-1,0,0,2]) (0,![0,-1,1,1])),(34,.pair (3,![-1,0,0,2]) (1,![-1,0,1,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 4803839317333502
  badMasks := [9,17,18,24,33,34]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0204 : Classifier Table.row_0204.expanded where
  good := [(1,known_0020,![0,-1,1,1]),(2,known_0011,![0,-1,0,2]),(3,known_0093,![0,-1,0,2]),(4,known_0000,![-1,0,0,2]),(5,known_0325,![-1,0,0,2]),(6,known_0322,![-1,0,0,2]),(7,known_0335,![-1,0,0,2]),(8,known_0001,![-1,0,0,2]),(12,known_0002,![-1,0,0,2]),(16,known_0003,![-1,0,0,2]),(20,known_0004,![-1,0,0,2]),(24,known_0005,![-1,0,0,2]),(28,known_0006,![-1,0,0,2])]
  bad := [(9,.pair (2,![-1,0,0,2]) (0,![0,-1,1,1])),(10,.pair (2,![-1,0,0,2]) (0,![0,-1,0,2])),(17,.pair (3,![-1,0,0,2]) (0,![0,-1,1,1])),(18,.pair (3,![-1,0,0,2]) (0,![0,-1,0,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 286331390
  badMasks := [9,10,17,18]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0205 : Classifier Table.row_0205.expanded where
  good := [(1,known_0020,![0,-1,1,1]),(2,known_0011,![0,-1,0,2]),(3,known_0093,![0,-1,0,2]),(4,known_0007,![-1,0,1,1]),(5,known_0326,![-1,0,1,1]),(6,known_0323,![-1,0,1,1]),(7,known_0336,![-1,0,1,1]),(8,known_0008,![-1,0,1,1]),(12,known_0009,![-1,0,1,1])]
  bad := [(9,.pair (2,![-1,0,1,1]) (0,![0,-1,1,1])),(10,.pair (2,![-1,0,1,1]) (0,![0,-1,0,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 4606
  badMasks := [9,10]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0206 : Classifier Table.row_0206.expanded where
  good := [(1,known_0020,![0,-1,1,1]),(2,known_0011,![0,-1,0,2]),(3,known_0093,![0,-1,0,2]),(4,known_0007,![-1,0,1,1]),(5,known_0326,![-1,0,1,1]),(6,known_0323,![-1,0,1,1]),(7,known_0336,![-1,0,1,1]),(8,known_0000,![-1,0,0,2]),(9,known_0325,![-1,0,0,2]),(10,known_0322,![-1,0,0,2]),(11,known_0335,![-1,0,0,2]),(12,known_0127,![-1,0,0,2]),(13,known_0334,![-1,0,0,2]),(14,known_0324,![-1,0,0,2]),(15,known_0337,![-1,0,0,2]),(16,known_0008,![-1,0,1,1]),(20,known_0009,![-1,0,1,1]),(24,known_0128,![-1,0,0,2]),(28,known_0129,![-1,0,0,2]),(32,known_0001,![-1,0,0,2]),(40,known_0002,![-1,0,0,2]),(64,known_0003,![-1,0,0,2]),(72,known_0004,![-1,0,0,2]),(80,known_0130,![-1,0,0,2]),(88,known_0131,![-1,0,0,2]),(96,known_0005,![-1,0,0,2]),(104,known_0006,![-1,0,0,2])]
  bad := [(17,.pair (2,![-1,0,1,1]) (0,![0,-1,1,1])),(18,.pair (2,![-1,0,1,1]) (0,![0,-1,0,2])),(33,.pair (2,![-1,0,0,2]) (0,![0,-1,1,1])),(34,.pair (2,![-1,0,0,2]) (0,![0,-1,0,2])),(36,.pair (2,![-1,0,0,2]) (1,![-1,0,1,1])),(48,.pair (2,![-1,0,0,2]) (2,![-1,0,1,1])),(65,.pair (3,![-1,0,0,2]) (0,![0,-1,1,1])),(66,.pair (3,![-1,0,0,2]) (0,![0,-1,0,2])),(68,.pair (3,![-1,0,0,2]) (1,![-1,0,1,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 20361948464842388949286142476286
  badMasks := [17,18,33,34,36,48,65,66,68]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0207 : Classifier Table.row_0207.expanded where
  good := [(1,known_0020,![0,0,0,0]),(2,known_0021,![0,0,0,0]),(3,known_0022,![0,0,0,0]),(4,known_0007,![0,0,0,0]),(8,known_0023,![0,0,0,0]),(10,known_0024,![0,0,0,0]),(16,known_0008,![0,0,0,0]),(20,known_0009,![0,0,0,0]),(24,known_0311,![0,0,0,0])]
  bad := [(5,.pair (0,![0,0,0,0]) (0,![1,0,-1,0])),(6,.pair (0,![0,0,0,0]) (0,![1,0,-1,0])),(9,.pair (2,![0,0,0,0]) (0,![0,1,-1,0])),(12,.pair (1,![0,0,0,0]) (1,![0,1,-1,0])),(17,.pair (0,![0,0,0,0]) (0,![1,0,-1,0])),(18,.pair (0,![0,0,0,0]) (0,![1,0,-1,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 17892638
  badMasks := [5,6,9,12,17,18]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0208 : Classifier Table.row_0208.expanded where
  good := [(1,known_0020,![0,0,0,0]),(2,known_0021,![0,0,0,0]),(3,known_0022,![0,0,0,0]),(4,known_0046,![0,0,0,0]),(8,known_0023,![0,0,0,0]),(10,known_0024,![0,0,0,0]),(16,known_0047,![0,0,0,0]),(18,known_0338,![0,0,0,0]),(20,known_0048,![0,0,0,0]),(24,known_0339,![0,0,0,0]),(26,known_0340,![0,0,0,0])]
  bad := [(5,.pair (1,![0,0,0,0]) (0,![0,1,-1,0])),(6,.pair (1,![0,0,0,0]) (1,![0,1,-1,0])),(9,.pair (2,![0,0,0,0]) (0,![0,1,-1,0])),(12,.pair (1,![0,0,0,0]) (1,![0,1,-1,0])),(17,.pair (2,![0,0,0,0]) (0,![0,1,-1,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 85263646
  badMasks := [5,6,9,12,17]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0209 : Classifier Table.row_0209.expanded where
  good := [(1,known_0020,![0,0,0,0]),(2,known_0021,![0,0,0,0]),(3,known_0022,![0,0,0,0]),(4,known_0023,![0,0,0,0]),(6,known_0024,![0,0,0,0]),(8,known_0008,![0,0,0,1]),(10,known_0341,![0,0,0,0]),(12,known_0342,![0,0,0,0]),(14,known_0343,![0,0,0,0])]
  bad := [(5,.pair (2,![0,0,0,0]) (0,![0,1,-1,0])),(9,.pair (2,![0,0,0,1]) (0,![0,1,-1,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 21854
  badMasks := [5,9]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0210 : Classifier Table.row_0210.expanded where
  good := [(1,known_0020,![0,0,0,0]),(2,known_0021,![0,0,0,0]),(3,known_0022,![0,0,0,0]),(4,known_0046,![0,0,0,0]),(8,known_0023,![0,0,0,0]),(10,known_0024,![0,0,0,0]),(16,known_0008,![0,0,0,1]),(18,known_0341,![0,0,0,0]),(20,known_0061,![0,0,0,0]),(24,known_0342,![0,0,0,0]),(26,known_0343,![0,0,0,0]),(32,known_0047,![0,0,0,0]),(34,known_0338,![0,0,0,0]),(36,known_0048,![0,0,0,0]),(40,known_0339,![0,0,0,0]),(42,known_0340,![0,0,0,0]),(48,known_0062,![0,0,0,0]),(50,known_0344,![0,0,0,0]),(52,known_0063,![0,0,0,0]),(56,known_0345,![0,0,0,0]),(58,known_0346,![0,0,0,0])]
  bad := [(5,.pair (1,![0,0,0,0]) (0,![0,1,-1,0])),(6,.pair (1,![0,0,0,0]) (1,![0,1,-1,0])),(9,.pair (2,![0,0,0,0]) (0,![0,1,-1,0])),(12,.pair (1,![0,0,0,0]) (1,![0,1,-1,0])),(17,.pair (2,![0,0,0,1]) (0,![0,1,-1,0])),(33,.pair (2,![0,0,0,0]) (0,![0,1,-1,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 366204532538279198
  badMasks := [5,6,9,12,17,33]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0211 : Classifier Table.row_0211.expanded where
  good := [(1,known_0020,![0,0,0,0]),(2,known_0021,![0,0,0,0]),(3,known_0022,![0,0,0,0]),(4,known_0007,![0,0,0,0]),(8,known_0046,![0,0,0,0]),(12,known_0049,![0,0,0,0]),(16,known_0023,![0,0,0,0]),(18,known_0024,![0,0,0,0]),(32,known_0008,![0,0,0,0]),(36,known_0009,![0,0,0,0]),(40,known_0050,![0,0,0,0]),(44,known_0051,![0,0,0,0]),(48,known_0311,![0,0,0,0]),(64,known_0047,![0,0,0,0]),(66,known_0338,![0,0,0,0]),(68,known_0052,![0,0,0,0]),(72,known_0048,![0,0,0,0]),(76,known_0053,![0,0,0,0]),(80,known_0339,![0,0,0,0]),(82,known_0340,![0,0,0,0]),(96,known_0054,![0,0,0,0]),(100,known_0055,![0,0,0,0]),(104,known_0056,![0,0,0,0]),(108,known_0057,![0,0,0,0]),(112,known_0347,![0,0,0,0])]
  bad := [(5,.pair (0,![0,0,0,0]) (0,![1,0,-1,0])),(6,.pair (0,![0,0,0,0]) (0,![1,0,-1,0])),(9,.pair (1,![0,0,0,0]) (0,![0,1,-1,0])),(10,.pair (1,![0,0,0,0]) (1,![0,1,-1,0])),(17,.pair (2,![0,0,0,0]) (0,![0,1,-1,0])),(20,.pair (1,![0,0,0,0]) (1,![0,1,-1,0])),(24,.pair (1,![0,0,0,0]) (1,![0,1,-1,0])),(33,.pair (0,![0,0,0,0]) (0,![1,0,-1,0])),(34,.pair (0,![0,0,0,0]) (0,![1,0,-1,0])),(65,.pair (2,![0,0,0,0]) (0,![0,1,-1,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 5538444706684945229684407280144670
  badMasks := [5,6,9,10,17,20,24,33,34,65]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0212 : Classifier Table.row_0212.expanded where
  good := [(1,known_0070,![0,0,0,0]),(2,known_0046,![0,0,0,0]),(4,known_0047,![0,0,0,0]),(5,known_0348,![0,0,0,0]),(6,known_0048,![0,0,0,0])]
  bad := [(3,.pair (1,![0,0,0,0]) (1,![0,1,-1,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 118
  badMasks := [3]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0213 : Classifier Table.row_0213.expanded where
  good := [(1,known_0046,![0,0,0,0]),(2,known_0023,![0,0,0,1]),(4,known_0047,![0,0,0,0]),(5,known_0048,![0,0,0,0]),(6,known_0349,![0,0,0,0])]
  bad := [(3,.pair (1,![0,0,0,0]) (1,![0,1,-1,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 118
  badMasks := [3]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0214 : Classifier Table.row_0214.expanded where
  good := [(1,known_0070,![0,0,0,0]),(2,known_0046,![0,0,0,0]),(4,known_0023,![0,0,0,1]),(5,known_0088,![0,0,0,0]),(8,known_0047,![0,0,0,0]),(9,known_0348,![0,0,0,0]),(10,known_0048,![0,0,0,0]),(12,known_0349,![0,0,0,0]),(13,known_0350,![0,0,0,0])]
  bad := [(3,.pair (1,![0,0,0,0]) (1,![0,1,-1,1])),(6,.pair (1,![0,0,0,0]) (1,![0,1,-1,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14134
  badMasks := [3,6]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0215 : Classifier Table.row_0215.expanded where
  good := [(1,known_0070,![0,0,0,0]),(2,known_0008,![0,0,0,1]),(3,known_0351,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0216 : Classifier Table.row_0216.expanded where
  good := [(1,known_0070,![0,0,0,0]),(2,known_0046,![0,0,0,0]),(4,known_0008,![0,0,0,1]),(5,known_0351,![0,0,0,0]),(6,known_0061,![0,0,0,0]),(8,known_0047,![0,0,0,0]),(9,known_0348,![0,0,0,0]),(10,known_0048,![0,0,0,0]),(12,known_0062,![0,0,0,0]),(13,known_0352,![0,0,0,0]),(14,known_0063,![0,0,0,0])]
  bad := [(3,.pair (1,![0,0,0,0]) (1,![0,1,-1,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 30582
  badMasks := [3]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0217 : Classifier Table.row_0217.expanded where
  good := [(1,known_0023,![0,0,0,1]),(2,known_0008,![0,0,0,1]),(3,known_0311,![0,0,0,1])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0218 : Classifier Table.row_0218.expanded where
  good := [(1,known_0070,![0,0,0,0]),(2,known_0023,![0,0,0,1]),(3,known_0088,![0,0,0,0]),(4,known_0008,![0,0,0,1]),(5,known_0351,![0,0,0,0]),(6,known_0311,![0,0,0,1]),(7,known_0353,![0,0,0,0])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 254
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0219 : Classifier Table.row_0219.expanded where
  good := [(1,known_0046,![0,0,0,0]),(2,known_0023,![0,0,0,1]),(4,known_0008,![0,0,0,1]),(5,known_0061,![0,0,0,0]),(6,known_0311,![0,0,0,1]),(8,known_0047,![0,0,0,0]),(9,known_0048,![0,0,0,0]),(10,known_0349,![0,0,0,0]),(12,known_0062,![0,0,0,0]),(13,known_0063,![0,0,0,0]),(14,known_0354,![0,0,0,0])]
  bad := [(3,.pair (1,![0,0,0,0]) (1,![0,1,-1,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 30582
  badMasks := [3]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0220 : Classifier Table.row_0220.expanded where
  good := [(1,known_0070,![0,0,0,0]),(2,known_0046,![0,0,0,0]),(4,known_0023,![0,0,0,1]),(5,known_0088,![0,0,0,0]),(8,known_0008,![0,0,0,1]),(9,known_0351,![0,0,0,0]),(10,known_0061,![0,0,0,0]),(12,known_0311,![0,0,0,1]),(13,known_0353,![0,0,0,0]),(16,known_0047,![0,0,0,0]),(17,known_0348,![0,0,0,0]),(18,known_0048,![0,0,0,0]),(20,known_0349,![0,0,0,0]),(21,known_0350,![0,0,0,0]),(24,known_0062,![0,0,0,0]),(25,known_0352,![0,0,0,0]),(26,known_0063,![0,0,0,0]),(28,known_0354,![0,0,0,0]),(29,known_0355,![0,0,0,0])]
  bad := [(3,.pair (1,![0,0,0,0]) (1,![0,1,-1,1])),(6,.pair (1,![0,0,0,0]) (1,![0,1,-1,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 926365494
  badMasks := [3,6]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0221 : Classifier Table.row_0221.expanded where
  good := [(1,known_0020,![0,0,0,0]),(2,known_0021,![0,0,0,0]),(3,known_0022,![0,0,0,0]),(4,known_0070,![0,0,0,0]),(5,known_0071,![0,0,0,0]),(6,known_0072,![0,0,0,0]),(7,known_0073,![0,0,0,0]),(8,known_0046,![0,0,0,0]),(16,known_0023,![0,0,0,0]),(18,known_0024,![0,0,0,0]),(20,known_0074,![0,0,0,0]),(22,known_0075,![0,0,0,0]),(32,known_0047,![0,0,0,0]),(34,known_0338,![0,0,0,0]),(36,known_0348,![0,0,0,0]),(38,known_0356,![0,0,0,0]),(40,known_0048,![0,0,0,0]),(48,known_0339,![0,0,0,0]),(50,known_0340,![0,0,0,0]),(52,known_0357,![0,0,0,0]),(54,known_0358,![0,0,0,0])]
  bad := [(9,.pair (1,![0,0,0,0]) (0,![0,1,-1,0])),(10,.pair (1,![0,0,0,0]) (1,![0,1,-1,0])),(12,.pair (1,![0,0,0,0]) (1,![0,1,-1,1])),(17,.pair (2,![0,0,0,0]) (0,![0,1,-1,0])),(24,.pair (1,![0,0,0,0]) (1,![0,1,-1,0])),(33,.pair (2,![0,0,0,0]) (0,![0,1,-1,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 23926837609824766
  badMasks := [9,10,12,17,24,33]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0222 : Classifier Table.row_0222.expanded where
  good := [(1,known_0020,![0,0,0,0]),(2,known_0021,![0,0,0,0]),(3,known_0022,![0,0,0,0]),(4,known_0046,![0,0,0,0]),(8,known_0023,![0,0,0,0]),(10,known_0024,![0,0,0,0]),(16,known_0023,![0,0,0,1]),(18,known_0085,![0,0,0,0]),(24,known_0086,![0,0,0,0]),(26,known_0087,![0,0,0,0]),(32,known_0047,![0,0,0,0]),(34,known_0338,![0,0,0,0]),(36,known_0048,![0,0,0,0]),(40,known_0339,![0,0,0,0]),(42,known_0340,![0,0,0,0]),(48,known_0349,![0,0,0,0]),(50,known_0359,![0,0,0,0]),(56,known_0360,![0,0,0,0]),(58,known_0361,![0,0,0,0])]
  bad := [(5,.pair (1,![0,0,0,0]) (0,![0,1,-1,0])),(6,.pair (1,![0,0,0,0]) (1,![0,1,-1,0])),(9,.pair (2,![0,0,0,0]) (0,![0,1,-1,0])),(12,.pair (1,![0,0,0,0]) (1,![0,1,-1,0])),(17,.pair (2,![0,0,0,1]) (0,![0,1,-1,0])),(20,.pair (1,![0,0,0,0]) (1,![0,1,-1,1])),(33,.pair (2,![0,0,0,0]) (0,![0,1,-1,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 361700932909860126
  badMasks := [5,6,9,12,17,20,33]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0223 : Classifier Table.row_0223.expanded where
  good := [(1,known_0020,![0,0,0,0]),(2,known_0021,![0,0,0,0]),(3,known_0022,![0,0,0,0]),(4,known_0070,![0,0,0,0]),(5,known_0071,![0,0,0,0]),(6,known_0072,![0,0,0,0]),(7,known_0073,![0,0,0,0]),(8,known_0046,![0,0,0,0]),(16,known_0023,![0,0,0,0]),(18,known_0024,![0,0,0,0]),(20,known_0074,![0,0,0,0]),(22,known_0075,![0,0,0,0]),(32,known_0023,![0,0,0,1]),(34,known_0085,![0,0,0,0]),(36,known_0088,![0,0,0,0]),(38,known_0089,![0,0,0,0]),(48,known_0086,![0,0,0,0]),(50,known_0087,![0,0,0,0]),(52,known_0090,![0,0,0,0]),(54,known_0091,![0,0,0,0]),(64,known_0047,![0,0,0,0]),(66,known_0338,![0,0,0,0]),(68,known_0348,![0,0,0,0]),(70,known_0356,![0,0,0,0]),(72,known_0048,![0,0,0,0]),(80,known_0339,![0,0,0,0]),(82,known_0340,![0,0,0,0]),(84,known_0357,![0,0,0,0]),(86,known_0358,![0,0,0,0]),(96,known_0349,![0,0,0,0]),(98,known_0359,![0,0,0,0]),(100,known_0350,![0,0,0,0]),(102,known_0362,![0,0,0,0]),(112,known_0360,![0,0,0,0]),(114,known_0361,![0,0,0,0]),(116,known_0363,![0,0,0,0]),(118,known_0364,![0,0,0,0])]
  bad := [(9,.pair (1,![0,0,0,0]) (0,![0,1,-1,0])),(10,.pair (1,![0,0,0,0]) (1,![0,1,-1,0])),(12,.pair (1,![0,0,0,0]) (1,![0,1,-1,1])),(17,.pair (2,![0,0,0,0]) (0,![0,1,-1,0])),(24,.pair (1,![0,0,0,0]) (1,![0,1,-1,0])),(33,.pair (2,![0,0,0,1]) (0,![0,1,-1,0])),(40,.pair (1,![0,0,0,0]) (1,![0,1,-1,1])),(65,.pair (2,![0,0,0,0]) (0,![0,1,-1,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 441351967472039045924685992124809726
  badMasks := [9,10,12,17,24,33,40,65]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0224 : Classifier Table.row_0224.expanded where
  good := [(1,known_0020,![0,0,0,0]),(2,known_0021,![0,0,0,0]),(3,known_0022,![0,0,0,0]),(4,known_0070,![0,0,0,0]),(5,known_0071,![0,0,0,0]),(6,known_0072,![0,0,0,0]),(7,known_0073,![0,0,0,0]),(8,known_0023,![0,0,0,0]),(10,known_0024,![0,0,0,0]),(12,known_0074,![0,0,0,0]),(14,known_0075,![0,0,0,0]),(16,known_0008,![0,0,0,1]),(18,known_0341,![0,0,0,0]),(20,known_0351,![0,0,0,0]),(22,known_0365,![0,0,0,0]),(24,known_0342,![0,0,0,0]),(26,known_0343,![0,0,0,0]),(28,known_0366,![0,0,0,0]),(30,known_0367,![0,0,0,0])]
  bad := [(9,.pair (2,![0,0,0,0]) (0,![0,1,-1,0])),(17,.pair (2,![0,0,0,1]) (0,![0,1,-1,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 1431655934
  badMasks := [9,17]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0225 : Classifier Table.row_0225.expanded where
  good := [(1,known_0020,![0,0,0,0]),(2,known_0021,![0,0,0,0]),(3,known_0022,![0,0,0,0]),(4,known_0070,![0,0,0,0]),(5,known_0071,![0,0,0,0]),(6,known_0072,![0,0,0,0]),(7,known_0073,![0,0,0,0]),(8,known_0046,![0,0,0,0]),(16,known_0023,![0,0,0,0]),(18,known_0024,![0,0,0,0]),(20,known_0074,![0,0,0,0]),(22,known_0075,![0,0,0,0]),(32,known_0008,![0,0,0,1]),(34,known_0341,![0,0,0,0]),(36,known_0351,![0,0,0,0]),(38,known_0365,![0,0,0,0]),(40,known_0061,![0,0,0,0]),(48,known_0342,![0,0,0,0]),(50,known_0343,![0,0,0,0]),(52,known_0366,![0,0,0,0]),(54,known_0367,![0,0,0,0]),(64,known_0047,![0,0,0,0]),(66,known_0338,![0,0,0,0]),(68,known_0348,![0,0,0,0]),(70,known_0356,![0,0,0,0]),(72,known_0048,![0,0,0,0]),(80,known_0339,![0,0,0,0]),(82,known_0340,![0,0,0,0]),(84,known_0357,![0,0,0,0]),(86,known_0358,![0,0,0,0]),(96,known_0062,![0,0,0,0]),(98,known_0344,![0,0,0,0]),(100,known_0352,![0,0,0,0]),(102,known_0368,![0,0,0,0]),(104,known_0063,![0,0,0,0]),(112,known_0345,![0,0,0,0]),(114,known_0346,![0,0,0,0]),(116,known_0369,![0,0,0,0]),(118,known_0370,![0,0,0,0])]
  bad := [(9,.pair (1,![0,0,0,0]) (0,![0,1,-1,0])),(10,.pair (1,![0,0,0,0]) (1,![0,1,-1,0])),(12,.pair (1,![0,0,0,0]) (1,![0,1,-1,1])),(17,.pair (2,![0,0,0,0]) (0,![0,1,-1,0])),(24,.pair (1,![0,0,0,0]) (1,![0,1,-1,0])),(33,.pair (2,![0,0,0,1]) (0,![0,1,-1,0])),(65,.pair (2,![0,0,0,0]) (0,![0,1,-1,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 441372249881642697595111038887723518
  badMasks := [9,10,12,17,24,33,65]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0226 : Classifier Table.row_0226.expanded where
  good := [(1,known_0020,![0,0,0,0]),(2,known_0021,![0,0,0,0]),(3,known_0022,![0,0,0,0]),(4,known_0023,![0,0,0,0]),(6,known_0024,![0,0,0,0]),(8,known_0023,![0,0,0,1]),(10,known_0085,![0,0,0,0]),(12,known_0086,![0,0,0,0]),(14,known_0087,![0,0,0,0]),(16,known_0008,![0,0,0,1]),(18,known_0341,![0,0,0,0]),(20,known_0342,![0,0,0,0]),(22,known_0343,![0,0,0,0]),(24,known_0311,![0,0,0,1]),(26,known_0371,![0,0,0,0]),(28,known_0372,![0,0,0,0]),(30,known_0373,![0,0,0,0])]
  bad := [(5,.pair (2,![0,0,0,0]) (0,![0,1,-1,0])),(9,.pair (2,![0,0,0,1]) (0,![0,1,-1,0])),(17,.pair (2,![0,0,0,1]) (0,![0,1,-1,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 1431655774
  badMasks := [5,9,17]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0227 : Classifier Table.row_0227.expanded where
  good := [(1,known_0020,![0,0,0,0]),(2,known_0021,![0,0,0,0]),(3,known_0022,![0,0,0,0]),(4,known_0070,![0,0,0,0]),(5,known_0071,![0,0,0,0]),(6,known_0072,![0,0,0,0]),(7,known_0073,![0,0,0,0]),(8,known_0023,![0,0,0,0]),(10,known_0024,![0,0,0,0]),(12,known_0074,![0,0,0,0]),(14,known_0075,![0,0,0,0]),(16,known_0023,![0,0,0,1]),(18,known_0085,![0,0,0,0]),(20,known_0088,![0,0,0,0]),(22,known_0089,![0,0,0,0]),(24,known_0086,![0,0,0,0]),(26,known_0087,![0,0,0,0]),(28,known_0090,![0,0,0,0]),(30,known_0091,![0,0,0,0]),(32,known_0008,![0,0,0,1]),(34,known_0341,![0,0,0,0]),(36,known_0351,![0,0,0,0]),(38,known_0365,![0,0,0,0]),(40,known_0342,![0,0,0,0]),(42,known_0343,![0,0,0,0]),(44,known_0366,![0,0,0,0]),(46,known_0367,![0,0,0,0]),(48,known_0311,![0,0,0,1]),(50,known_0371,![0,0,0,0]),(52,known_0353,![0,0,0,0]),(54,known_0374,![0,0,0,0]),(56,known_0372,![0,0,0,0]),(58,known_0373,![0,0,0,0]),(60,known_0375,![0,0,0,0]),(62,known_0376,![0,0,0,0])]
  bad := [(9,.pair (2,![0,0,0,0]) (0,![0,1,-1,0])),(17,.pair (2,![0,0,0,1]) (0,![0,1,-1,0])),(33,.pair (2,![0,0,0,1]) (0,![0,1,-1,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 6148914691236517374
  badMasks := [9,17,33]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0228 : Classifier Table.row_0228.expanded where
  good := [(1,known_0020,![0,0,0,0]),(2,known_0021,![0,0,0,0]),(3,known_0022,![0,0,0,0]),(4,known_0046,![0,0,0,0]),(8,known_0023,![0,0,0,0]),(10,known_0024,![0,0,0,0]),(16,known_0023,![0,0,0,1]),(18,known_0085,![0,0,0,0]),(24,known_0086,![0,0,0,0]),(26,known_0087,![0,0,0,0]),(32,known_0008,![0,0,0,1]),(34,known_0341,![0,0,0,0]),(36,known_0061,![0,0,0,0]),(40,known_0342,![0,0,0,0]),(42,known_0343,![0,0,0,0]),(48,known_0311,![0,0,0,1]),(50,known_0371,![0,0,0,0]),(56,known_0372,![0,0,0,0]),(58,known_0373,![0,0,0,0]),(64,known_0047,![0,0,0,0]),(66,known_0338,![0,0,0,0]),(68,known_0048,![0,0,0,0]),(72,known_0339,![0,0,0,0]),(74,known_0340,![0,0,0,0]),(80,known_0349,![0,0,0,0]),(82,known_0359,![0,0,0,0]),(88,known_0360,![0,0,0,0]),(90,known_0361,![0,0,0,0]),(96,known_0062,![0,0,0,0]),(98,known_0344,![0,0,0,0]),(100,known_0063,![0,0,0,0]),(104,known_0345,![0,0,0,0]),(106,known_0346,![0,0,0,0]),(112,known_0354,![0,0,0,0]),(114,known_0377,![0,0,0,0]),(120,known_0378,![0,0,0,0]),(122,known_0379,![0,0,0,0])]
  bad := [(5,.pair (1,![0,0,0,0]) (0,![0,1,-1,0])),(6,.pair (1,![0,0,0,0]) (1,![0,1,-1,0])),(9,.pair (2,![0,0,0,0]) (0,![0,1,-1,0])),(12,.pair (1,![0,0,0,0]) (1,![0,1,-1,0])),(17,.pair (2,![0,0,0,1]) (0,![0,1,-1,0])),(20,.pair (1,![0,0,0,0]) (1,![0,1,-1,1])),(33,.pair (2,![0,0,0,1]) (0,![0,1,-1,0])),(65,.pair (2,![0,0,0,0]) (0,![0,1,-1,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 6672204540610178238345436302261159198
  badMasks := [5,6,9,12,17,20,33,65]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0229 : Classifier Table.row_0229.expanded where
  good := [(1,known_0020,![0,0,0,0]),(2,known_0021,![0,0,0,0]),(3,known_0022,![0,0,0,0]),(4,known_0070,![0,0,0,0]),(5,known_0071,![0,0,0,0]),(6,known_0072,![0,0,0,0]),(7,known_0073,![0,0,0,0]),(8,known_0046,![0,0,0,0]),(16,known_0023,![0,0,0,0]),(18,known_0024,![0,0,0,0]),(20,known_0074,![0,0,0,0]),(22,known_0075,![0,0,0,0]),(32,known_0023,![0,0,0,1]),(34,known_0085,![0,0,0,0]),(36,known_0088,![0,0,0,0]),(38,known_0089,![0,0,0,0]),(48,known_0086,![0,0,0,0]),(50,known_0087,![0,0,0,0]),(52,known_0090,![0,0,0,0]),(54,known_0091,![0,0,0,0]),(64,known_0008,![0,0,0,1]),(66,known_0341,![0,0,0,0]),(68,known_0351,![0,0,0,0]),(70,known_0365,![0,0,0,0]),(72,known_0061,![0,0,0,0]),(80,known_0342,![0,0,0,0]),(82,known_0343,![0,0,0,0]),(84,known_0366,![0,0,0,0]),(86,known_0367,![0,0,0,0]),(96,known_0311,![0,0,0,1]),(98,known_0371,![0,0,0,0]),(100,known_0353,![0,0,0,0]),(102,known_0374,![0,0,0,0]),(112,known_0372,![0,0,0,0]),(114,known_0373,![0,0,0,0]),(116,known_0375,![0,0,0,0]),(118,known_0376,![0,0,0,0]),(128,known_0047,![0,0,0,0]),(130,known_0338,![0,0,0,0]),(132,known_0348,![0,0,0,0]),(134,known_0356,![0,0,0,0]),(136,known_0048,![0,0,0,0]),(144,known_0339,![0,0,0,0]),(146,known_0340,![0,0,0,0]),(148,known_0357,![0,0,0,0]),(150,known_0358,![0,0,0,0]),(160,known_0349,![0,0,0,0]),(162,known_0359,![0,0,0,0]),(164,known_0350,![0,0,0,0]),(166,known_0362,![0,0,0,0]),(176,known_0360,![0,0,0,0]),(178,known_0361,![0,0,0,0]),(180,known_0363,![0,0,0,0]),(182,known_0364,![0,0,0,0]),(192,known_0062,![0,0,0,0]),(194,known_0344,![0,0,0,0]),(196,known_0352,![0,0,0,0]),(198,known_0368,![0,0,0,0]),(200,known_0063,![0,0,0,0]),(208,known_0345,![0,0,0,0]),(210,known_0346,![0,0,0,0]),(212,known_0369,![0,0,0,0]),(214,known_0370,![0,0,0,0]),(224,known_0354,![0,0,0,0]),(226,known_0377,![0,0,0,0]),(228,known_0355,![0,0,0,0]),(230,known_0380,![0,0,0,0]),(240,known_0378,![0,0,0,0]),(242,known_0379,![0,0,0,0]),(244,known_0381,![0,0,0,0]),(246,known_0382,![0,0,0,0])]
  bad := [(9,.pair (1,![0,0,0,0]) (0,![0,1,-1,0])),(10,.pair (1,![0,0,0,0]) (1,![0,1,-1,0])),(12,.pair (1,![0,0,0,0]) (1,![0,1,-1,1])),(17,.pair (2,![0,0,0,0]) (0,![0,1,-1,0])),(24,.pair (1,![0,0,0,0]) (1,![0,1,-1,0])),(33,.pair (2,![0,0,0,1]) (0,![0,1,-1,0])),(40,.pair (1,![0,0,0,0]) (1,![0,1,-1,1])),(65,.pair (2,![0,0,0,1]) (0,![0,1,-1,0])),(129,.pair (2,![0,0,0,0]) (0,![0,1,-1,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 150184292136598488161871736303748920712860743306299969968789708542630494718
  badMasks := [9,10,12,17,24,33,40,65,129]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0230 : Classifier Table.row_0230.expanded where
  good := [(1,known_0020,![1,-1,0,0]),(2,known_0021,![1,-1,0,0]),(3,known_0022,![1,-1,0,0]),(4,known_0007,![0,0,0,0]),(5,known_0326,![0,0,0,0]),(8,known_0023,![1,-1,0,0]),(10,known_0024,![1,-1,0,0]),(16,known_0008,![0,0,0,0]),(20,known_0009,![0,0,0,0])]
  bad := [(6,.pair (1,![0,0,0,0]) (1,![1,0,-1,0])),(9,.pair (2,![1,-1,0,0]) (0,![1,0,-1,0])),(12,.pair (1,![0,0,0,0]) (2,![1,-1,0,0])),(17,.pair (2,![0,0,0,0]) (0,![1,-1,0,0])),(18,.pair (2,![0,0,0,0]) (0,![1,-1,0,0])),(24,.pair (2,![0,0,0,0]) (2,![1,-1,0,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 1115454
  badMasks := [6,9,12,17,18,24]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0231 : Classifier Table.row_0231.expanded where
  good := [(1,known_0020,![1,-1,0,0]),(2,known_0021,![1,-1,0,0]),(3,known_0022,![1,-1,0,0]),(4,known_0046,![0,0,0,0]),(5,known_0383,![0,0,0,0]),(8,known_0023,![1,-1,0,0]),(10,known_0024,![1,-1,0,0]),(16,known_0047,![0,0,0,0]),(20,known_0048,![0,0,0,0])]
  bad := [(6,.pair (1,![0,0,0,0]) (1,![1,0,-1,0])),(9,.pair (2,![1,-1,0,0]) (0,![1,0,-1,0])),(12,.pair (1,![0,0,0,0]) (2,![1,-1,0,0])),(17,.pair (2,![0,0,0,0]) (0,![1,-1,0,0])),(18,.pair (2,![0,0,0,0]) (0,![1,-1,0,0])),(24,.pair (2,![0,0,0,0]) (2,![1,-1,0,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 1115454
  badMasks := [6,9,12,17,18,24]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0232 : Classifier Table.row_0232.expanded where
  good := [(1,known_0020,![1,-1,0,0]),(2,known_0021,![1,-1,0,0]),(3,known_0022,![1,-1,0,0]),(4,known_0007,![0,0,0,0]),(5,known_0326,![0,0,0,0]),(8,known_0046,![0,0,0,0]),(9,known_0383,![0,0,0,0]),(12,known_0049,![0,0,0,0]),(13,known_0384,![0,0,0,0]),(16,known_0023,![1,-1,0,0]),(18,known_0024,![1,-1,0,0]),(32,known_0008,![0,0,0,0]),(36,known_0009,![0,0,0,0]),(40,known_0050,![0,0,0,0]),(44,known_0051,![0,0,0,0]),(64,known_0047,![0,0,0,0]),(68,known_0052,![0,0,0,0]),(72,known_0048,![0,0,0,0]),(76,known_0053,![0,0,0,0]),(96,known_0054,![0,0,0,0]),(100,known_0055,![0,0,0,0]),(104,known_0056,![0,0,0,0]),(108,known_0057,![0,0,0,0])]
  bad := [(6,.pair (1,![0,0,0,0]) (1,![1,0,-1,0])),(10,.pair (1,![0,0,0,0]) (1,![1,0,-1,0])),(17,.pair (2,![1,-1,0,0]) (0,![1,0,-1,0])),(20,.pair (1,![0,0,0,0]) (2,![1,-1,0,0])),(24,.pair (1,![0,0,0,0]) (2,![1,-1,0,0])),(33,.pair (2,![0,0,0,0]) (0,![1,-1,0,0])),(34,.pair (2,![0,0,0,0]) (0,![1,-1,0,0])),(48,.pair (2,![0,0,0,0]) (2,![1,-1,0,0])),(65,.pair (2,![0,0,0,0]) (0,![1,-1,0,0])),(66,.pair (2,![0,0,0,0]) (0,![1,-1,0,0])),(80,.pair (2,![0,0,0,0]) (2,![1,-1,0,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 346147842105414715822995262485310
  badMasks := [6,10,17,20,24,33,34,48,65,66,80]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0233 : Classifier Table.row_0233.expanded where
  good := [(1,known_0020,![1,-1,0,1]),(2,known_0007,![0,0,0,0]),(3,known_0385,![0,0,0,0]),(4,known_0008,![0,0,0,0]),(6,known_0009,![0,0,0,0])]
  bad := [(5,.pair (2,![0,0,0,0]) (0,![1,-1,0,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 94
  badMasks := [5]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0234 : Classifier Table.row_0234.expanded where
  good := [(1,known_0020,![1,-1,0,0]),(2,known_0020,![1,-1,0,1]),(3,known_0076,![1,-1,0,0]),(4,known_0021,![1,-1,0,0]),(5,known_0022,![1,-1,0,0]),(8,known_0007,![0,0,0,0]),(9,known_0326,![0,0,0,0]),(10,known_0385,![0,0,0,0]),(11,known_0386,![0,0,0,0]),(16,known_0023,![1,-1,0,0]),(20,known_0024,![1,-1,0,0]),(32,known_0008,![0,0,0,0]),(40,known_0009,![0,0,0,0])]
  bad := [(6,.pair (0,![1,-1,0,1]) (1,![1,0,-1,0])),(12,.pair (1,![0,0,0,0]) (1,![1,0,-1,0])),(17,.pair (2,![1,-1,0,0]) (0,![1,0,-1,0])),(18,.pair (2,![1,-1,0,0]) (0,![1,-1,0,1])),(24,.pair (1,![0,0,0,0]) (2,![1,-1,0,0])),(33,.pair (2,![0,0,0,0]) (0,![1,-1,0,0])),(34,.pair (2,![0,0,0,0]) (0,![1,-1,0,1])),(36,.pair (2,![0,0,0,0]) (0,![1,-1,0,0])),(48,.pair (2,![0,0,0,0]) (2,![1,-1,0,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 1103807713086
  badMasks := [6,12,17,18,24,33,34,36,48]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0235 : Classifier Table.row_0235.expanded where
  good := [(1,known_0020,![1,-1,0,1]),(2,known_0046,![0,0,0,0]),(3,known_0387,![0,0,0,0]),(4,known_0047,![0,0,0,0]),(6,known_0048,![0,0,0,0])]
  bad := [(5,.pair (2,![0,0,0,0]) (0,![1,-1,0,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 94
  badMasks := [5]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0236 : Classifier Table.row_0236.expanded where
  good := [(1,known_0020,![1,-1,0,1]),(2,known_0007,![0,0,0,1]),(3,known_0326,![0,0,0,1])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0237 : Classifier Table.row_0237.expanded where
  good := [(1,known_0020,![1,-1,0,1]),(2,known_0007,![0,0,0,1]),(3,known_0326,![0,0,0,1]),(4,known_0046,![0,0,0,0]),(5,known_0387,![0,0,0,0]),(6,known_0058,![0,0,0,0]),(7,known_0388,![0,0,0,0]),(8,known_0047,![0,0,0,0]),(10,known_0059,![0,0,0,0]),(12,known_0048,![0,0,0,0]),(14,known_0060,![0,0,0,0])]
  bad := [(9,.pair (2,![0,0,0,0]) (0,![1,-1,0,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 22014
  badMasks := [9]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0238 : Classifier Table.row_0238.expanded where
  good := [(1,known_0020,![1,-1,0,1]),(2,known_0007,![0,0,0,0]),(3,known_0385,![0,0,0,0]),(4,known_0046,![0,0,0,0]),(5,known_0387,![0,0,0,0]),(6,known_0049,![0,0,0,0]),(7,known_0389,![0,0,0,0]),(8,known_0008,![0,0,0,0]),(10,known_0009,![0,0,0,0]),(12,known_0050,![0,0,0,0]),(14,known_0051,![0,0,0,0]),(16,known_0047,![0,0,0,0]),(18,known_0052,![0,0,0,0]),(20,known_0048,![0,0,0,0]),(22,known_0053,![0,0,0,0]),(24,known_0054,![0,0,0,0]),(26,known_0055,![0,0,0,0]),(28,known_0056,![0,0,0,0]),(30,known_0057,![0,0,0,0])]
  bad := [(9,.pair (2,![0,0,0,0]) (0,![1,-1,0,1])),(17,.pair (2,![0,0,0,0]) (0,![1,-1,0,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 1431655934
  badMasks := [9,17]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0239 : Classifier Table.row_0239.expanded where
  good := [(1,known_0020,![1,-1,0,0]),(2,known_0020,![1,-1,0,1]),(3,known_0076,![1,-1,0,0]),(4,known_0021,![1,-1,0,0]),(5,known_0022,![1,-1,0,0]),(8,known_0046,![0,0,0,0]),(9,known_0383,![0,0,0,0]),(10,known_0387,![0,0,0,0]),(11,known_0390,![0,0,0,0]),(16,known_0023,![1,-1,0,0]),(20,known_0024,![1,-1,0,0]),(32,known_0047,![0,0,0,0]),(40,known_0048,![0,0,0,0])]
  bad := [(6,.pair (0,![1,-1,0,1]) (1,![1,0,-1,0])),(12,.pair (1,![0,0,0,0]) (1,![1,0,-1,0])),(17,.pair (2,![1,-1,0,0]) (0,![1,0,-1,0])),(18,.pair (2,![1,-1,0,0]) (0,![1,-1,0,1])),(24,.pair (1,![0,0,0,0]) (2,![1,-1,0,0])),(33,.pair (2,![0,0,0,0]) (0,![1,-1,0,0])),(34,.pair (2,![0,0,0,0]) (0,![1,-1,0,1])),(36,.pair (2,![0,0,0,0]) (0,![1,-1,0,0])),(48,.pair (2,![0,0,0,0]) (2,![1,-1,0,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 1103807713086
  badMasks := [6,12,17,18,24,33,34,36,48]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0240 : Classifier Table.row_0240.expanded where
  good := [(1,known_0020,![1,-1,0,0]),(2,known_0020,![1,-1,0,1]),(3,known_0076,![1,-1,0,0]),(4,known_0021,![1,-1,0,0]),(5,known_0022,![1,-1,0,0]),(8,known_0007,![0,0,0,0]),(9,known_0326,![0,0,0,0]),(10,known_0385,![0,0,0,0]),(11,known_0386,![0,0,0,0]),(16,known_0046,![0,0,0,0]),(17,known_0383,![0,0,0,0]),(18,known_0387,![0,0,0,0]),(19,known_0390,![0,0,0,0]),(24,known_0049,![0,0,0,0]),(25,known_0384,![0,0,0,0]),(26,known_0389,![0,0,0,0]),(27,known_0391,![0,0,0,0]),(32,known_0023,![1,-1,0,0]),(36,known_0024,![1,-1,0,0]),(64,known_0008,![0,0,0,0]),(72,known_0009,![0,0,0,0]),(80,known_0050,![0,0,0,0]),(88,known_0051,![0,0,0,0]),(128,known_0047,![0,0,0,0]),(136,known_0052,![0,0,0,0]),(144,known_0048,![0,0,0,0]),(152,known_0053,![0,0,0,0]),(192,known_0054,![0,0,0,0]),(200,known_0055,![0,0,0,0]),(208,known_0056,![0,0,0,0]),(216,known_0057,![0,0,0,0])]
  bad := [(6,.pair (0,![1,-1,0,1]) (1,![1,0,-1,0])),(12,.pair (1,![0,0,0,0]) (1,![1,0,-1,0])),(20,.pair (1,![0,0,0,0]) (1,![1,0,-1,0])),(33,.pair (2,![1,-1,0,0]) (0,![1,0,-1,0])),(34,.pair (2,![1,-1,0,0]) (0,![1,-1,0,1])),(40,.pair (1,![0,0,0,0]) (2,![1,-1,0,0])),(48,.pair (1,![0,0,0,0]) (2,![1,-1,0,0])),(65,.pair (2,![0,0,0,0]) (0,![1,-1,0,0])),(66,.pair (2,![0,0,0,0]) (0,![1,-1,0,1])),(68,.pair (2,![0,0,0,0]) (0,![1,-1,0,0])),(96,.pair (2,![0,0,0,0]) (2,![1,-1,0,0])),(129,.pair (2,![0,0,0,0]) (0,![1,-1,0,0])),(130,.pair (2,![0,0,0,0]) (0,![1,-1,0,1])),(132,.pair (2,![0,0,0,0]) (0,![1,-1,0,0])),(160,.pair (2,![0,0,0,0]) (2,![1,-1,0,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 105725281023033482591144454745782203144280206032105659063006596926
  badMasks := [6,12,20,33,34,40,48,65,66,68,96,129,130,132,160]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0241 : Classifier Table.row_0241.expanded where
  good := [(1,known_0070,![1,-1,0,0]),(2,known_0007,![0,0,0,0]),(3,known_0392,![0,0,0,0]),(4,known_0008,![0,0,0,0]),(6,known_0009,![0,0,0,0])]
  bad := [(5,.pair (2,![0,0,0,0]) (0,![1,-1,0,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 94
  badMasks := [5]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0242 : Classifier Table.row_0242.expanded where
  good := [(1,known_0021,![1,-1,0,1]),(2,known_0007,![0,0,0,0]),(3,known_0393,![0,0,0,0]),(4,known_0008,![0,0,0,0]),(6,known_0009,![0,0,0,0])]
  bad := [(5,.pair (2,![0,0,0,0]) (0,![1,-1,0,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 94
  badMasks := [5]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0243 : Classifier Table.row_0243.expanded where
  good := [(1,known_0021,![1,-1,0,1]),(2,known_0070,![1,-1,0,0]),(3,known_0080,![1,-1,0,0]),(4,known_0007,![0,0,0,0]),(5,known_0393,![0,0,0,0]),(6,known_0392,![0,0,0,0]),(7,known_0394,![0,0,0,0]),(8,known_0008,![0,0,0,0]),(12,known_0009,![0,0,0,0])]
  bad := [(9,.pair (2,![0,0,0,0]) (0,![1,-1,0,1])),(10,.pair (2,![0,0,0,0]) (0,![1,-1,0,0]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 4606
  badMasks := [9,10]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

end RauzyN4.Coloured.Common.Cofaces.Faces.Finite

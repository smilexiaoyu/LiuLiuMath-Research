import RauzyN4.CofaceChildFaces12

noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.Faces.Finite
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

def childFaces_0793 : Classifier Table.row_0793.expanded where
  good := [(1,known_0010,![-1,0,1,1]),(2,known_0067,![-1,0,1,1]),(3,known_0068,![-1,0,1,1]),(4,known_0153,![-1,0,0,2]),(5,known_0160,![-1,0,0,2]),(6,known_0163,![-1,0,0,2]),(7,known_0166,![-1,0,0,2]),(8,known_0007,![-1,0,1,1]),(9,known_0191,![-1,0,1,1]),(10,known_0192,![-1,0,1,1]),(11,known_0193,![-1,0,1,1]),(12,known_0875,![-1,0,0,2]),(13,known_0892,![-1,0,0,2]),(14,known_0879,![-1,0,0,2]),(15,known_0896,![-1,0,0,2]),(16,known_0008,![-1,0,1,1]),(24,known_0009,![-1,0,1,1])]
  bad := [(17,.pair (2,![-1,0,1,1]) (0,![0,-1,1,1])),(18,.pair (2,![-1,0,1,1]) (0,![0,-1,1,2])),(20,.pair (2,![-1,0,1,1]) (0,![0,-1,1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 16908286
  badMasks := [17,18,20]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0794 : Classifier Table.row_0794.expanded where
  good := [(1,known_0010,![-1,0,1,1]),(2,known_0067,![-1,0,1,1]),(3,known_0068,![-1,0,1,1]),(4,known_0007,![-1,0,1,1]),(5,known_0191,![-1,0,1,1]),(6,known_0192,![-1,0,1,1]),(7,known_0193,![-1,0,1,1]),(8,known_0000,![-1,0,0,2]),(9,known_0284,![-1,0,0,2]),(10,known_0877,![-1,0,0,2]),(11,known_0894,![-1,0,0,2]),(12,known_0127,![-1,0,0,2]),(13,known_0289,![-1,0,0,2]),(14,known_0880,![-1,0,0,2]),(15,known_0897,![-1,0,0,2]),(16,known_0008,![-1,0,1,1]),(20,known_0009,![-1,0,1,1]),(24,known_0128,![-1,0,0,2]),(28,known_0129,![-1,0,0,2]),(32,known_0001,![-1,0,0,2]),(40,known_0002,![-1,0,0,2]),(64,known_0003,![-1,0,0,2]),(72,known_0004,![-1,0,0,2]),(80,known_0130,![-1,0,0,2]),(88,known_0131,![-1,0,0,2]),(96,known_0005,![-1,0,0,2]),(104,known_0006,![-1,0,0,2])]
  bad := [(17,.pair (2,![-1,0,1,1]) (0,![0,-1,1,1])),(18,.pair (2,![-1,0,1,1]) (0,![0,-1,1,2])),(33,.pair (2,![-1,0,0,2]) (1,![-1,0,1,1])),(34,.pair (2,![-1,0,0,2]) (1,![-1,0,1,1])),(36,.pair (2,![-1,0,0,2]) (1,![-1,0,1,1])),(48,.pair (2,![-1,0,0,2]) (2,![-1,0,1,1])),(65,.pair (3,![-1,0,0,2]) (1,![-1,0,1,1])),(66,.pair (3,![-1,0,0,2]) (1,![-1,0,1,1])),(68,.pair (3,![-1,0,0,2]) (1,![-1,0,1,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 20361948464842388949286142476286
  badMasks := [17,18,33,34,36,48,65,66,68]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0795 : Classifier Table.row_0795.expanded where
  good := [(1,known_0010,![-1,0,1,1]),(2,known_0067,![-1,0,1,1]),(3,known_0068,![-1,0,1,1]),(4,known_0153,![-1,0,0,2]),(5,known_0160,![-1,0,0,2]),(6,known_0163,![-1,0,0,2]),(7,known_0166,![-1,0,0,2]),(8,known_0007,![-1,0,1,1]),(9,known_0191,![-1,0,1,1]),(10,known_0192,![-1,0,1,1]),(11,known_0193,![-1,0,1,1]),(12,known_0875,![-1,0,0,2]),(13,known_0892,![-1,0,0,2]),(14,known_0879,![-1,0,0,2]),(15,known_0896,![-1,0,0,2]),(16,known_0000,![-1,0,0,2]),(17,known_0284,![-1,0,0,2]),(18,known_0877,![-1,0,0,2]),(19,known_0894,![-1,0,0,2]),(20,known_0874,![-1,0,0,2]),(21,known_0891,![-1,0,0,2]),(22,known_0878,![-1,0,0,2]),(23,known_0895,![-1,0,0,2]),(24,known_0127,![-1,0,0,2]),(25,known_0289,![-1,0,0,2]),(26,known_0880,![-1,0,0,2]),(27,known_0897,![-1,0,0,2]),(28,known_0876,![-1,0,0,2]),(29,known_0893,![-1,0,0,2]),(30,known_0881,![-1,0,0,2]),(31,known_0898,![-1,0,0,2]),(32,known_0008,![-1,0,1,1]),(40,known_0009,![-1,0,1,1]),(48,known_0128,![-1,0,0,2]),(56,known_0129,![-1,0,0,2]),(64,known_0001,![-1,0,0,2]),(80,known_0002,![-1,0,0,2]),(128,known_0003,![-1,0,0,2]),(144,known_0004,![-1,0,0,2]),(160,known_0130,![-1,0,0,2]),(176,known_0131,![-1,0,0,2]),(192,known_0005,![-1,0,0,2]),(208,known_0006,![-1,0,0,2])]
  bad := [(33,.pair (2,![-1,0,1,1]) (0,![0,-1,1,1])),(34,.pair (2,![-1,0,1,1]) (0,![0,-1,1,2])),(36,.pair (2,![-1,0,1,1]) (0,![0,-1,1,2])),(65,.pair (2,![-1,0,0,2]) (1,![-1,0,1,1])),(66,.pair (2,![-1,0,0,2]) (1,![-1,0,1,1])),(68,.pair (2,![-1,0,0,2]) (0,![0,-1,1,2])),(72,.pair (2,![-1,0,0,2]) (1,![-1,0,1,1])),(96,.pair (2,![-1,0,0,2]) (2,![-1,0,1,1])),(129,.pair (3,![-1,0,0,2]) (1,![-1,0,1,1])),(130,.pair (3,![-1,0,0,2]) (1,![-1,0,1,1])),(132,.pair (3,![-1,0,0,2]) (0,![0,-1,1,2])),(136,.pair (3,![-1,0,0,2]) (1,![-1,0,1,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 411382416527819330047562601459973270875035235008984954215333886
  badMasks := [33,34,36,65,66,68,72,96,129,130,132,136]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0796 : Classifier Table.row_0796.expanded where
  good := [(1,known_0010,![-1,0,0,2]),(2,known_0010,![-1,0,1,1]),(3,known_0159,![-1,0,0,2]),(4,known_0153,![-1,0,0,2]),(5,known_0154,![-1,0,0,2]),(6,known_0160,![-1,0,0,2]),(7,known_0161,![-1,0,0,2]),(8,known_0000,![-1,0,0,2]),(9,known_0293,![-1,0,0,2]),(10,known_0284,![-1,0,0,2]),(11,known_0690,![-1,0,0,2]),(12,known_0874,![-1,0,0,2]),(13,known_0882,![-1,0,0,2]),(14,known_0891,![-1,0,0,2]),(15,known_0899,![-1,0,0,2]),(16,known_0001,![-1,0,0,2]),(24,known_0002,![-1,0,0,2]),(32,known_0003,![-1,0,0,2]),(40,known_0004,![-1,0,0,2]),(48,known_0005,![-1,0,0,2]),(56,known_0006,![-1,0,0,2])]
  bad := [(17,.pair (2,![-1,0,0,2]) (0,![0,-1,0,2])),(18,.pair (2,![-1,0,0,2]) (1,![-1,0,1,1])),(20,.pair (2,![-1,0,0,2]) (0,![0,-1,1,2])),(33,.pair (3,![-1,0,0,2]) (0,![0,-1,0,2])),(34,.pair (3,![-1,0,0,2]) (1,![-1,0,1,1])),(36,.pair (3,![-1,0,0,2]) (0,![0,-1,1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 72340172838141950
  badMasks := [17,18,20,33,34,36]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0797 : Classifier Table.row_0797.expanded where
  good := [(1,known_0010,![-1,0,0,2]),(2,known_0010,![-1,0,1,1]),(3,known_0159,![-1,0,0,2]),(4,known_0153,![-1,0,0,2]),(5,known_0154,![-1,0,0,2]),(6,known_0160,![-1,0,0,2]),(7,known_0161,![-1,0,0,2]),(8,known_0007,![-1,0,1,1]),(9,known_0691,![-1,0,0,2]),(10,known_0191,![-1,0,1,1]),(11,known_0692,![-1,0,0,2]),(12,known_0875,![-1,0,0,2]),(13,known_0883,![-1,0,0,2]),(14,known_0892,![-1,0,0,2]),(15,known_0900,![-1,0,0,2]),(16,known_0008,![-1,0,1,1]),(24,known_0009,![-1,0,1,1])]
  bad := [(17,.pair (2,![-1,0,1,1]) (0,![0,-1,0,2])),(18,.pair (2,![-1,0,1,1]) (0,![0,-1,1,1])),(20,.pair (2,![-1,0,1,1]) (0,![0,-1,1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 16908286
  badMasks := [17,18,20]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0798 : Classifier Table.row_0798.expanded where
  good := [(1,known_0010,![-1,0,0,2]),(2,known_0010,![-1,0,1,1]),(3,known_0159,![-1,0,0,2]),(4,known_0153,![-1,0,0,2]),(5,known_0154,![-1,0,0,2]),(6,known_0160,![-1,0,0,2]),(7,known_0161,![-1,0,0,2]),(8,known_0007,![-1,0,1,1]),(9,known_0691,![-1,0,0,2]),(10,known_0191,![-1,0,1,1]),(11,known_0692,![-1,0,0,2]),(12,known_0875,![-1,0,0,2]),(13,known_0883,![-1,0,0,2]),(14,known_0892,![-1,0,0,2]),(15,known_0900,![-1,0,0,2]),(16,known_0000,![-1,0,0,2]),(17,known_0293,![-1,0,0,2]),(18,known_0284,![-1,0,0,2]),(19,known_0690,![-1,0,0,2]),(20,known_0874,![-1,0,0,2]),(21,known_0882,![-1,0,0,2]),(22,known_0891,![-1,0,0,2]),(23,known_0899,![-1,0,0,2]),(24,known_0127,![-1,0,0,2]),(25,known_0693,![-1,0,0,2]),(26,known_0289,![-1,0,0,2]),(27,known_0694,![-1,0,0,2]),(28,known_0876,![-1,0,0,2]),(29,known_0884,![-1,0,0,2]),(30,known_0893,![-1,0,0,2]),(31,known_0901,![-1,0,0,2]),(32,known_0008,![-1,0,1,1]),(40,known_0009,![-1,0,1,1]),(48,known_0128,![-1,0,0,2]),(56,known_0129,![-1,0,0,2]),(64,known_0001,![-1,0,0,2]),(80,known_0002,![-1,0,0,2]),(128,known_0003,![-1,0,0,2]),(144,known_0004,![-1,0,0,2]),(160,known_0130,![-1,0,0,2]),(176,known_0131,![-1,0,0,2]),(192,known_0005,![-1,0,0,2]),(208,known_0006,![-1,0,0,2])]
  bad := [(33,.pair (2,![-1,0,1,1]) (0,![0,-1,0,2])),(34,.pair (2,![-1,0,1,1]) (0,![0,-1,1,1])),(36,.pair (2,![-1,0,1,1]) (0,![0,-1,1,2])),(65,.pair (2,![-1,0,0,2]) (0,![0,-1,0,2])),(66,.pair (2,![-1,0,0,2]) (1,![-1,0,1,1])),(68,.pair (2,![-1,0,0,2]) (0,![0,-1,1,2])),(72,.pair (2,![-1,0,0,2]) (1,![-1,0,1,1])),(96,.pair (2,![-1,0,0,2]) (2,![-1,0,1,1])),(129,.pair (3,![-1,0,0,2]) (0,![0,-1,0,2])),(130,.pair (3,![-1,0,0,2]) (1,![-1,0,1,1])),(132,.pair (3,![-1,0,0,2]) (0,![0,-1,1,2])),(136,.pair (3,![-1,0,0,2]) (1,![-1,0,1,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 411382416527819330047562601459973270875035235008984954215333886
  badMasks := [33,34,36,65,66,68,72,96,129,130,132,136]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0799 : Classifier Table.row_0799.expanded where
  good := [(1,known_0010,![-1,0,0,2]),(2,known_0010,![-1,0,1,1]),(3,known_0159,![-1,0,0,2]),(4,known_0067,![-1,0,1,1]),(5,known_0162,![-1,0,0,2]),(6,known_0068,![-1,0,1,1]),(7,known_0165,![-1,0,0,2]),(8,known_0000,![-1,0,0,2]),(9,known_0293,![-1,0,0,2]),(10,known_0284,![-1,0,0,2]),(11,known_0690,![-1,0,0,2]),(12,known_0877,![-1,0,0,2]),(13,known_0885,![-1,0,0,2]),(14,known_0894,![-1,0,0,2]),(15,known_0902,![-1,0,0,2]),(16,known_0001,![-1,0,0,2]),(24,known_0002,![-1,0,0,2]),(32,known_0003,![-1,0,0,2]),(40,known_0004,![-1,0,0,2]),(48,known_0005,![-1,0,0,2]),(56,known_0006,![-1,0,0,2])]
  bad := [(17,.pair (2,![-1,0,0,2]) (0,![0,-1,0,2])),(18,.pair (2,![-1,0,0,2]) (1,![-1,0,1,1])),(20,.pair (2,![-1,0,0,2]) (1,![-1,0,1,1])),(33,.pair (3,![-1,0,0,2]) (0,![0,-1,0,2])),(34,.pair (3,![-1,0,0,2]) (1,![-1,0,1,1])),(36,.pair (3,![-1,0,0,2]) (1,![-1,0,1,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 72340172838141950
  badMasks := [17,18,20,33,34,36]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0800 : Classifier Table.row_0800.expanded where
  good := [(1,known_0010,![-1,0,0,2]),(2,known_0010,![-1,0,1,1]),(3,known_0159,![-1,0,0,2]),(4,known_0067,![-1,0,1,1]),(5,known_0162,![-1,0,0,2]),(6,known_0068,![-1,0,1,1]),(7,known_0165,![-1,0,0,2]),(8,known_0153,![-1,0,0,2]),(9,known_0154,![-1,0,0,2]),(10,known_0160,![-1,0,0,2]),(11,known_0161,![-1,0,0,2]),(12,known_0163,![-1,0,0,2]),(13,known_0164,![-1,0,0,2]),(14,known_0166,![-1,0,0,2]),(15,known_0167,![-1,0,0,2]),(16,known_0000,![-1,0,0,2]),(17,known_0293,![-1,0,0,2]),(18,known_0284,![-1,0,0,2]),(19,known_0690,![-1,0,0,2]),(20,known_0877,![-1,0,0,2]),(21,known_0885,![-1,0,0,2]),(22,known_0894,![-1,0,0,2]),(23,known_0902,![-1,0,0,2]),(24,known_0874,![-1,0,0,2]),(25,known_0882,![-1,0,0,2]),(26,known_0891,![-1,0,0,2]),(27,known_0899,![-1,0,0,2]),(28,known_0878,![-1,0,0,2]),(29,known_0886,![-1,0,0,2]),(30,known_0895,![-1,0,0,2]),(31,known_0903,![-1,0,0,2]),(32,known_0001,![-1,0,0,2]),(48,known_0002,![-1,0,0,2]),(64,known_0003,![-1,0,0,2]),(80,known_0004,![-1,0,0,2]),(96,known_0005,![-1,0,0,2]),(112,known_0006,![-1,0,0,2])]
  bad := [(33,.pair (2,![-1,0,0,2]) (0,![0,-1,0,2])),(34,.pair (2,![-1,0,0,2]) (1,![-1,0,1,1])),(36,.pair (2,![-1,0,0,2]) (1,![-1,0,1,1])),(40,.pair (2,![-1,0,0,2]) (0,![0,-1,1,2])),(65,.pair (3,![-1,0,0,2]) (0,![0,-1,0,2])),(66,.pair (3,![-1,0,0,2]) (1,![-1,0,1,1])),(68,.pair (3,![-1,0,0,2]) (1,![-1,0,1,1])),(72,.pair (3,![-1,0,0,2]) (0,![0,-1,1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 5192376087906286159508276324073470
  badMasks := [33,34,36,40,65,66,68,72]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0801 : Classifier Table.row_0801.expanded where
  good := [(1,known_0010,![-1,0,0,2]),(2,known_0010,![-1,0,1,1]),(3,known_0159,![-1,0,0,2]),(4,known_0067,![-1,0,1,1]),(5,known_0162,![-1,0,0,2]),(6,known_0068,![-1,0,1,1]),(7,known_0165,![-1,0,0,2]),(8,known_0007,![-1,0,1,1]),(9,known_0691,![-1,0,0,2]),(10,known_0191,![-1,0,1,1]),(11,known_0692,![-1,0,0,2]),(12,known_0192,![-1,0,1,1]),(13,known_0887,![-1,0,0,2]),(14,known_0193,![-1,0,1,1]),(15,known_0904,![-1,0,0,2]),(16,known_0008,![-1,0,1,1]),(24,known_0009,![-1,0,1,1])]
  bad := [(17,.pair (2,![-1,0,1,1]) (0,![0,-1,0,2])),(18,.pair (2,![-1,0,1,1]) (0,![0,-1,1,1])),(20,.pair (2,![-1,0,1,1]) (0,![0,-1,1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 16908286
  badMasks := [17,18,20]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0802 : Classifier Table.row_0802.expanded where
  good := [(1,known_0010,![-1,0,0,2]),(2,known_0010,![-1,0,1,1]),(3,known_0159,![-1,0,0,2]),(4,known_0067,![-1,0,1,1]),(5,known_0162,![-1,0,0,2]),(6,known_0068,![-1,0,1,1]),(7,known_0165,![-1,0,0,2]),(8,known_0153,![-1,0,0,2]),(9,known_0154,![-1,0,0,2]),(10,known_0160,![-1,0,0,2]),(11,known_0161,![-1,0,0,2]),(12,known_0163,![-1,0,0,2]),(13,known_0164,![-1,0,0,2]),(14,known_0166,![-1,0,0,2]),(15,known_0167,![-1,0,0,2]),(16,known_0007,![-1,0,1,1]),(17,known_0691,![-1,0,0,2]),(18,known_0191,![-1,0,1,1]),(19,known_0692,![-1,0,0,2]),(20,known_0192,![-1,0,1,1]),(21,known_0887,![-1,0,0,2]),(22,known_0193,![-1,0,1,1]),(23,known_0904,![-1,0,0,2]),(24,known_0875,![-1,0,0,2]),(25,known_0883,![-1,0,0,2]),(26,known_0892,![-1,0,0,2]),(27,known_0900,![-1,0,0,2]),(28,known_0879,![-1,0,0,2]),(29,known_0888,![-1,0,0,2]),(30,known_0896,![-1,0,0,2]),(31,known_0905,![-1,0,0,2]),(32,known_0008,![-1,0,1,1]),(48,known_0009,![-1,0,1,1])]
  bad := [(33,.pair (2,![-1,0,1,1]) (0,![0,-1,0,2])),(34,.pair (2,![-1,0,1,1]) (0,![0,-1,1,1])),(36,.pair (2,![-1,0,1,1]) (0,![0,-1,1,2])),(40,.pair (2,![-1,0,1,1]) (0,![0,-1,1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 281483566645246
  badMasks := [33,34,36,40]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0803 : Classifier Table.row_0803.expanded where
  good := [(1,known_0010,![-1,0,0,2]),(2,known_0010,![-1,0,1,1]),(3,known_0159,![-1,0,0,2]),(4,known_0067,![-1,0,1,1]),(5,known_0162,![-1,0,0,2]),(6,known_0068,![-1,0,1,1]),(7,known_0165,![-1,0,0,2]),(8,known_0007,![-1,0,1,1]),(9,known_0691,![-1,0,0,2]),(10,known_0191,![-1,0,1,1]),(11,known_0692,![-1,0,0,2]),(12,known_0192,![-1,0,1,1]),(13,known_0887,![-1,0,0,2]),(14,known_0193,![-1,0,1,1]),(15,known_0904,![-1,0,0,2]),(16,known_0000,![-1,0,0,2]),(17,known_0293,![-1,0,0,2]),(18,known_0284,![-1,0,0,2]),(19,known_0690,![-1,0,0,2]),(20,known_0877,![-1,0,0,2]),(21,known_0885,![-1,0,0,2]),(22,known_0894,![-1,0,0,2]),(23,known_0902,![-1,0,0,2]),(24,known_0127,![-1,0,0,2]),(25,known_0693,![-1,0,0,2]),(26,known_0289,![-1,0,0,2]),(27,known_0694,![-1,0,0,2]),(28,known_0880,![-1,0,0,2]),(29,known_0889,![-1,0,0,2]),(30,known_0897,![-1,0,0,2]),(31,known_0906,![-1,0,0,2]),(32,known_0008,![-1,0,1,1]),(40,known_0009,![-1,0,1,1]),(48,known_0128,![-1,0,0,2]),(56,known_0129,![-1,0,0,2]),(64,known_0001,![-1,0,0,2]),(80,known_0002,![-1,0,0,2]),(128,known_0003,![-1,0,0,2]),(144,known_0004,![-1,0,0,2]),(160,known_0130,![-1,0,0,2]),(176,known_0131,![-1,0,0,2]),(192,known_0005,![-1,0,0,2]),(208,known_0006,![-1,0,0,2])]
  bad := [(33,.pair (2,![-1,0,1,1]) (0,![0,-1,0,2])),(34,.pair (2,![-1,0,1,1]) (0,![0,-1,1,1])),(36,.pair (2,![-1,0,1,1]) (0,![0,-1,1,2])),(65,.pair (2,![-1,0,0,2]) (0,![0,-1,0,2])),(66,.pair (2,![-1,0,0,2]) (1,![-1,0,1,1])),(68,.pair (2,![-1,0,0,2]) (1,![-1,0,1,1])),(72,.pair (2,![-1,0,0,2]) (1,![-1,0,1,1])),(96,.pair (2,![-1,0,0,2]) (2,![-1,0,1,1])),(129,.pair (3,![-1,0,0,2]) (0,![0,-1,0,2])),(130,.pair (3,![-1,0,0,2]) (1,![-1,0,1,1])),(132,.pair (3,![-1,0,0,2]) (1,![-1,0,1,1])),(136,.pair (3,![-1,0,0,2]) (1,![-1,0,1,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 411382416527819330047562601459973270875035235008984954215333886
  badMasks := [33,34,36,65,66,68,72,96,129,130,132,136]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0804 : Classifier Table.row_0804.expanded where
  good := [(1,known_0010,![-1,0,0,2]),(2,known_0010,![-1,0,1,1]),(3,known_0159,![-1,0,0,2]),(4,known_0067,![-1,0,1,1]),(5,known_0162,![-1,0,0,2]),(6,known_0068,![-1,0,1,1]),(7,known_0165,![-1,0,0,2]),(8,known_0153,![-1,0,0,2]),(9,known_0154,![-1,0,0,2]),(10,known_0160,![-1,0,0,2]),(11,known_0161,![-1,0,0,2]),(12,known_0163,![-1,0,0,2]),(13,known_0164,![-1,0,0,2]),(14,known_0166,![-1,0,0,2]),(15,known_0167,![-1,0,0,2]),(16,known_0007,![-1,0,1,1]),(17,known_0691,![-1,0,0,2]),(18,known_0191,![-1,0,1,1]),(19,known_0692,![-1,0,0,2]),(20,known_0192,![-1,0,1,1]),(21,known_0887,![-1,0,0,2]),(22,known_0193,![-1,0,1,1]),(23,known_0904,![-1,0,0,2]),(24,known_0875,![-1,0,0,2]),(25,known_0883,![-1,0,0,2]),(26,known_0892,![-1,0,0,2]),(27,known_0900,![-1,0,0,2]),(28,known_0879,![-1,0,0,2]),(29,known_0888,![-1,0,0,2]),(30,known_0896,![-1,0,0,2]),(31,known_0905,![-1,0,0,2]),(32,known_0000,![-1,0,0,2]),(33,known_0293,![-1,0,0,2]),(34,known_0284,![-1,0,0,2]),(35,known_0690,![-1,0,0,2]),(36,known_0877,![-1,0,0,2]),(37,known_0885,![-1,0,0,2]),(38,known_0894,![-1,0,0,2]),(39,known_0902,![-1,0,0,2]),(40,known_0874,![-1,0,0,2]),(41,known_0882,![-1,0,0,2]),(42,known_0891,![-1,0,0,2]),(43,known_0899,![-1,0,0,2]),(44,known_0878,![-1,0,0,2]),(45,known_0886,![-1,0,0,2]),(46,known_0895,![-1,0,0,2]),(47,known_0903,![-1,0,0,2]),(48,known_0127,![-1,0,0,2]),(49,known_0693,![-1,0,0,2]),(50,known_0289,![-1,0,0,2]),(51,known_0694,![-1,0,0,2]),(52,known_0880,![-1,0,0,2]),(53,known_0889,![-1,0,0,2]),(54,known_0897,![-1,0,0,2]),(55,known_0906,![-1,0,0,2]),(56,known_0876,![-1,0,0,2]),(57,known_0884,![-1,0,0,2]),(58,known_0893,![-1,0,0,2]),(59,known_0901,![-1,0,0,2]),(60,known_0881,![-1,0,0,2]),(61,known_0890,![-1,0,0,2]),(62,known_0898,![-1,0,0,2]),(63,known_0907,![-1,0,0,2]),(64,known_0008,![-1,0,1,1]),(80,known_0009,![-1,0,1,1]),(96,known_0128,![-1,0,0,2]),(112,known_0129,![-1,0,0,2]),(128,known_0001,![-1,0,0,2]),(160,known_0002,![-1,0,0,2]),(256,known_0003,![-1,0,0,2]),(288,known_0004,![-1,0,0,2]),(320,known_0130,![-1,0,0,2]),(352,known_0131,![-1,0,0,2]),(384,known_0005,![-1,0,0,2]),(416,known_0006,![-1,0,0,2])]
  bad := [(65,.pair (2,![-1,0,1,1]) (0,![0,-1,0,2])),(66,.pair (2,![-1,0,1,1]) (0,![0,-1,1,1])),(68,.pair (2,![-1,0,1,1]) (0,![0,-1,1,2])),(72,.pair (2,![-1,0,1,1]) (0,![0,-1,1,2])),(129,.pair (2,![-1,0,0,2]) (0,![0,-1,0,2])),(130,.pair (2,![-1,0,0,2]) (1,![-1,0,1,1])),(132,.pair (2,![-1,0,0,2]) (1,![-1,0,1,1])),(136,.pair (2,![-1,0,0,2]) (0,![0,-1,1,2])),(144,.pair (2,![-1,0,0,2]) (1,![-1,0,1,1])),(192,.pair (2,![-1,0,0,2]) (2,![-1,0,1,1])),(257,.pair (3,![-1,0,0,2]) (0,![0,-1,0,2])),(258,.pair (3,![-1,0,0,2]) (1,![-1,0,1,1])),(260,.pair (3,![-1,0,0,2]) (1,![-1,0,1,1])),(264,.pair (3,![-1,0,0,2]) (0,![0,-1,1,2])),(272,.pair (3,![-1,0,0,2]) (1,![-1,0,1,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 169230328049705647537258792534764699379076729544064679608084048773042396803159039990528670488741143386064082026294473222258686
  badMasks := [65,66,68,72,129,130,132,136,144,192,257,258,260,264,272]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0805 : Classifier Table.row_0805.expanded where
  good := [(1,known_0025,![1,-1,-1,2]),(2,known_0007,![0,0,0,1]),(3,known_0908,![0,0,0,1])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0806 : Classifier Table.row_0806.expanded where
  good := [(1,known_0025,![1,-1,-1,2]),(2,known_0020,![1,-1,0,1]),(3,known_0597,![1,-1,-1,2]),(4,known_0007,![0,0,0,1]),(5,known_0908,![0,0,0,1]),(6,known_0326,![0,0,0,1]),(7,known_0909,![0,0,0,1])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 254
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0807 : Classifier Table.row_0807.expanded where
  good := [(1,known_0007,![0,-1,0,2]),(2,known_0007,![0,0,0,1]),(4,known_0008,![0,-1,0,2]),(5,known_0009,![0,-1,0,2]),(6,known_0686,![0,-1,0,2])]
  bad := [(3,.pair (1,![0,-1,0,2]) (1,![0,0,0,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 118
  badMasks := [3]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0808 : Classifier Table.row_0808.expanded where
  good := [(1,known_0020,![1,-1,0,1]),(2,known_0007,![0,-1,0,2]),(4,known_0007,![0,0,0,1]),(5,known_0326,![0,0,0,1]),(8,known_0008,![0,-1,0,2]),(9,known_0626,![0,-1,0,2]),(10,known_0009,![0,-1,0,2]),(12,known_0686,![0,-1,0,2]),(13,known_0910,![0,-1,0,2])]
  bad := [(3,.pair (1,![0,-1,0,2]) (0,![1,0,-1,1])),(6,.pair (1,![0,-1,0,2]) (1,![0,0,0,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14134
  badMasks := [3,6]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0809 : Classifier Table.row_0809.expanded where
  good := [(1,known_0025,![1,-1,-1,2]),(2,known_0007,![0,-1,0,2]),(3,known_0490,![0,-1,0,2]),(4,known_0007,![0,0,0,1]),(5,known_0908,![0,0,0,1]),(8,known_0008,![0,-1,0,2]),(9,known_0491,![0,-1,0,2]),(10,known_0009,![0,-1,0,2]),(11,known_0492,![0,-1,0,2]),(12,known_0686,![0,-1,0,2]),(13,known_0911,![0,-1,0,2])]
  bad := [(6,.pair (1,![0,-1,0,2]) (1,![0,0,0,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 16190
  badMasks := [6]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0810 : Classifier Table.row_0810.expanded where
  good := [(1,known_0025,![1,-1,-1,2]),(2,known_0020,![1,-1,0,1]),(3,known_0597,![1,-1,-1,2]),(4,known_0007,![0,-1,0,2]),(5,known_0490,![0,-1,0,2]),(8,known_0007,![0,0,0,1]),(9,known_0908,![0,0,0,1]),(10,known_0326,![0,0,0,1]),(11,known_0909,![0,0,0,1]),(16,known_0008,![0,-1,0,2]),(17,known_0491,![0,-1,0,2]),(18,known_0626,![0,-1,0,2]),(19,known_0627,![0,-1,0,2]),(20,known_0009,![0,-1,0,2]),(21,known_0492,![0,-1,0,2]),(24,known_0686,![0,-1,0,2]),(25,known_0911,![0,-1,0,2]),(26,known_0910,![0,-1,0,2]),(27,known_0912,![0,-1,0,2])]
  bad := [(6,.pair (1,![0,-1,0,2]) (0,![1,0,-1,1])),(12,.pair (1,![0,-1,0,2]) (1,![0,0,0,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 255790910
  badMasks := [6,12]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0811 : Classifier Table.row_0811.expanded where
  good := [(1,known_0025,![1,-1,-1,2]),(2,known_0020,![0,-1,0,2]),(4,known_0021,![0,-1,0,2]),(6,known_0022,![0,-1,0,2]),(8,known_0028,![0,0,-1,2]),(9,known_0442,![0,0,-1,2]),(10,known_0636,![0,-1,0,2]),(12,known_0637,![0,-1,0,2]),(14,known_0638,![0,-1,0,2]),(16,known_0023,![0,-1,0,2]),(17,known_0624,![0,-1,0,2]),(20,known_0024,![0,-1,0,2]),(24,known_0639,![0,-1,0,2]),(25,known_0913,![0,-1,0,2]),(28,known_0640,![0,-1,0,2])]
  bad := [(3,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(5,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(18,.pair (2,![0,-1,0,2]) (0,![0,0,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 320034646
  badMasks := [3,5,18]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0812 : Classifier Table.row_0812.expanded where
  good := [(1,known_0028,![0,0,-1,2]),(2,known_0007,![0,-1,0,2]),(4,known_0008,![0,-1,0,2]),(5,known_0914,![0,-1,0,2]),(6,known_0009,![0,-1,0,2])]
  bad := [(3,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 118
  badMasks := [3]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0813 : Classifier Table.row_0813.expanded where
  good := [(1,known_0025,![1,-1,-1,2]),(2,known_0028,![0,0,-1,2]),(3,known_0442,![0,0,-1,2]),(4,known_0007,![0,-1,0,2]),(5,known_0490,![0,-1,0,2]),(8,known_0008,![0,-1,0,2]),(9,known_0491,![0,-1,0,2]),(10,known_0914,![0,-1,0,2]),(11,known_0915,![0,-1,0,2]),(12,known_0009,![0,-1,0,2]),(13,known_0492,![0,-1,0,2])]
  bad := [(6,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 16190
  badMasks := [6]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0814 : Classifier Table.row_0814.expanded where
  good := [(1,known_0020,![0,-1,0,2]),(2,known_0021,![0,-1,0,2]),(3,known_0022,![0,-1,0,2]),(4,known_0028,![0,0,-1,2]),(5,known_0636,![0,-1,0,2]),(6,known_0637,![0,-1,0,2]),(7,known_0638,![0,-1,0,2]),(8,known_0007,![0,-1,0,2]),(16,known_0023,![0,-1,0,2]),(18,known_0024,![0,-1,0,2]),(20,known_0639,![0,-1,0,2]),(22,known_0640,![0,-1,0,2]),(32,known_0008,![0,-1,0,2]),(36,known_0914,![0,-1,0,2]),(40,known_0009,![0,-1,0,2]),(48,known_0311,![0,-1,0,2]),(52,known_0916,![0,-1,0,2])]
  bad := [(9,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(10,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(12,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(17,.pair (2,![0,-1,0,2]) (0,![0,0,-1,2])),(24,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(33,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(34,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 4786247135724030
  badMasks := [9,10,12,17,24,33,34]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0815 : Classifier Table.row_0815.expanded where
  good := [(1,known_0025,![1,-1,-1,2]),(2,known_0020,![0,-1,0,2]),(4,known_0021,![0,-1,0,2]),(6,known_0022,![0,-1,0,2]),(8,known_0028,![0,0,-1,2]),(9,known_0442,![0,0,-1,2]),(10,known_0636,![0,-1,0,2]),(12,known_0637,![0,-1,0,2]),(14,known_0638,![0,-1,0,2]),(16,known_0007,![0,-1,0,2]),(17,known_0490,![0,-1,0,2]),(32,known_0023,![0,-1,0,2]),(33,known_0624,![0,-1,0,2]),(36,known_0024,![0,-1,0,2]),(40,known_0639,![0,-1,0,2]),(41,known_0913,![0,-1,0,2]),(44,known_0640,![0,-1,0,2]),(64,known_0008,![0,-1,0,2]),(65,known_0491,![0,-1,0,2]),(72,known_0914,![0,-1,0,2]),(73,known_0915,![0,-1,0,2]),(80,known_0009,![0,-1,0,2]),(81,known_0492,![0,-1,0,2]),(96,known_0311,![0,-1,0,2]),(97,known_0629,![0,-1,0,2]),(104,known_0916,![0,-1,0,2]),(105,known_0917,![0,-1,0,2])]
  bad := [(3,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(5,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(18,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(20,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(24,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(34,.pair (2,![0,-1,0,2]) (0,![0,0,-1,2])),(48,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(66,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(68,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 61084916939497702830312299648854
  badMasks := [3,5,18,20,24,34,48,66,68]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0816 : Classifier Table.row_0816.expanded where
  good := [(1,known_0025,![1,-1,-1,2]),(2,known_0028,![0,0,-1,2]),(3,known_0442,![0,0,-1,2]),(4,known_0007,![0,0,0,1]),(5,known_0908,![0,0,0,1]),(6,known_0463,![0,0,-1,2]),(7,known_0918,![0,0,-1,2])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 254
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0817 : Classifier Table.row_0817.expanded where
  good := [(1,known_0025,![1,-1,-1,2]),(2,known_0020,![1,-1,0,1]),(3,known_0597,![1,-1,-1,2]),(4,known_0028,![0,0,-1,2]),(5,known_0442,![0,0,-1,2]),(6,known_0621,![0,0,-1,2]),(7,known_0919,![0,0,-1,2])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 254
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0818 : Classifier Table.row_0818.expanded where
  good := [(1,known_0025,![1,-1,-1,2]),(2,known_0020,![1,-1,0,1]),(3,known_0597,![1,-1,-1,2]),(4,known_0028,![0,0,-1,2]),(5,known_0442,![0,0,-1,2]),(6,known_0621,![0,0,-1,2]),(7,known_0919,![0,0,-1,2]),(8,known_0007,![0,0,0,1]),(9,known_0908,![0,0,0,1]),(10,known_0326,![0,0,0,1]),(11,known_0909,![0,0,0,1]),(12,known_0463,![0,0,-1,2]),(13,known_0918,![0,0,-1,2]),(14,known_0622,![0,0,-1,2]),(15,known_0920,![0,0,-1,2])]
  bad := []
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 65534
  badMasks := []
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0819 : Classifier Table.row_0819.expanded where
  good := [(1,known_0025,![1,-1,-1,2]),(2,known_0020,![0,-1,0,2]),(4,known_0021,![0,-1,0,2]),(6,known_0022,![0,-1,0,2]),(8,known_0007,![0,0,0,1]),(9,known_0908,![0,0,0,1]),(16,known_0023,![0,-1,0,2]),(17,known_0624,![0,-1,0,2]),(20,known_0024,![0,-1,0,2]),(24,known_0631,![0,-1,0,2]),(25,known_0921,![0,-1,0,2])]
  bad := [(3,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(5,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(10,.pair (0,![0,-1,0,2]) (0,![1,0,-1,1])),(12,.pair (0,![0,-1,0,2]) (0,![1,0,-1,1])),(18,.pair (2,![0,-1,0,2]) (0,![0,0,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 51577686
  badMasks := [3,5,10,12,18]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0820 : Classifier Table.row_0820.expanded where
  good := [(1,known_0025,![1,-1,-1,2]),(2,known_0020,![0,-1,0,2]),(4,known_0020,![1,-1,0,1]),(5,known_0597,![1,-1,-1,2]),(8,known_0021,![0,-1,0,2]),(10,known_0022,![0,-1,0,2]),(16,known_0007,![0,0,0,1]),(17,known_0908,![0,0,0,1]),(20,known_0326,![0,0,0,1]),(21,known_0909,![0,0,0,1]),(32,known_0023,![0,-1,0,2]),(33,known_0624,![0,-1,0,2]),(36,known_0623,![0,-1,0,2]),(37,known_0625,![0,-1,0,2]),(40,known_0024,![0,-1,0,2]),(48,known_0631,![0,-1,0,2]),(49,known_0921,![0,-1,0,2]),(52,known_0632,![0,-1,0,2]),(53,known_0922,![0,-1,0,2])]
  bad := [(3,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(6,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(9,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(12,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(18,.pair (0,![0,-1,0,2]) (0,![1,0,-1,1])),(24,.pair (0,![0,-1,0,2]) (0,![1,0,-1,1])),(34,.pair (2,![0,-1,0,2]) (0,![0,0,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14356542370546998
  badMasks := [3,6,9,12,18,24,34]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0821 : Classifier Table.row_0821.expanded where
  good := [(1,known_0025,![1,-1,-1,2]),(2,known_0020,![0,-1,0,2]),(4,known_0021,![0,-1,0,2]),(6,known_0022,![0,-1,0,2]),(8,known_0028,![0,0,-1,2]),(9,known_0442,![0,0,-1,2]),(10,known_0636,![0,-1,0,2]),(12,known_0637,![0,-1,0,2]),(14,known_0638,![0,-1,0,2]),(16,known_0007,![0,0,0,1]),(17,known_0908,![0,0,0,1]),(24,known_0463,![0,0,-1,2]),(25,known_0918,![0,0,-1,2]),(32,known_0023,![0,-1,0,2]),(33,known_0624,![0,-1,0,2]),(36,known_0024,![0,-1,0,2]),(40,known_0639,![0,-1,0,2]),(41,known_0913,![0,-1,0,2]),(44,known_0640,![0,-1,0,2]),(48,known_0631,![0,-1,0,2]),(49,known_0921,![0,-1,0,2]),(56,known_0680,![0,-1,0,2]),(57,known_0923,![0,-1,0,2])]
  bad := [(3,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(5,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(18,.pair (0,![0,-1,0,2]) (0,![1,0,-1,1])),(20,.pair (0,![0,-1,0,2]) (0,![1,0,-1,1])),(34,.pair (2,![0,-1,0,2]) (0,![0,0,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 217038179419772758
  badMasks := [3,5,18,20,34]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0822 : Classifier Table.row_0822.expanded where
  good := [(1,known_0025,![1,-1,-1,2]),(2,known_0020,![0,-1,0,2]),(4,known_0020,![1,-1,0,1]),(5,known_0597,![1,-1,-1,2]),(8,known_0021,![0,-1,0,2]),(10,known_0022,![0,-1,0,2]),(16,known_0028,![0,0,-1,2]),(17,known_0442,![0,0,-1,2]),(18,known_0636,![0,-1,0,2]),(20,known_0621,![0,0,-1,2]),(21,known_0919,![0,0,-1,2]),(24,known_0637,![0,-1,0,2]),(26,known_0638,![0,-1,0,2]),(32,known_0023,![0,-1,0,2]),(33,known_0624,![0,-1,0,2]),(36,known_0623,![0,-1,0,2]),(37,known_0625,![0,-1,0,2]),(40,known_0024,![0,-1,0,2]),(48,known_0639,![0,-1,0,2]),(49,known_0913,![0,-1,0,2]),(52,known_0681,![0,-1,0,2]),(53,known_0924,![0,-1,0,2]),(56,known_0640,![0,-1,0,2])]
  bad := [(3,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(6,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(9,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(12,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(34,.pair (2,![0,-1,0,2]) (0,![0,0,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 86414136492623158
  badMasks := [3,6,9,12,34]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0823 : Classifier Table.row_0823.expanded where
  good := [(1,known_0025,![1,-1,-1,2]),(2,known_0020,![0,-1,0,2]),(4,known_0020,![1,-1,0,1]),(5,known_0597,![1,-1,-1,2]),(8,known_0021,![0,-1,0,2]),(10,known_0022,![0,-1,0,2]),(16,known_0028,![0,0,-1,2]),(17,known_0442,![0,0,-1,2]),(18,known_0636,![0,-1,0,2]),(20,known_0621,![0,0,-1,2]),(21,known_0919,![0,0,-1,2]),(24,known_0637,![0,-1,0,2]),(26,known_0638,![0,-1,0,2]),(32,known_0007,![0,0,0,1]),(33,known_0908,![0,0,0,1]),(36,known_0326,![0,0,0,1]),(37,known_0909,![0,0,0,1]),(48,known_0463,![0,0,-1,2]),(49,known_0918,![0,0,-1,2]),(52,known_0622,![0,0,-1,2]),(53,known_0920,![0,0,-1,2]),(64,known_0023,![0,-1,0,2]),(65,known_0624,![0,-1,0,2]),(68,known_0623,![0,-1,0,2]),(69,known_0625,![0,-1,0,2]),(72,known_0024,![0,-1,0,2]),(80,known_0639,![0,-1,0,2]),(81,known_0913,![0,-1,0,2]),(84,known_0681,![0,-1,0,2]),(85,known_0924,![0,-1,0,2]),(88,known_0640,![0,-1,0,2]),(96,known_0631,![0,-1,0,2]),(97,known_0921,![0,-1,0,2]),(100,known_0632,![0,-1,0,2]),(101,known_0922,![0,-1,0,2]),(112,known_0680,![0,-1,0,2]),(113,known_0923,![0,-1,0,2]),(116,known_0682,![0,-1,0,2]),(117,known_0925,![0,-1,0,2])]
  bad := [(3,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(6,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(9,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(12,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(34,.pair (0,![0,-1,0,2]) (0,![1,0,-1,1])),(40,.pair (0,![0,-1,0,2]) (0,![1,0,-1,1])),(66,.pair (2,![0,-1,0,2]) (0,![0,0,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 264811180792710326322749811941901622
  badMasks := [3,6,9,12,34,40,66]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0824 : Classifier Table.row_0824.expanded where
  good := [(1,known_0028,![0,0,-1,2]),(2,known_0007,![0,-1,0,2]),(4,known_0007,![0,0,0,1]),(5,known_0463,![0,0,-1,2]),(8,known_0008,![0,-1,0,2]),(9,known_0914,![0,-1,0,2]),(10,known_0009,![0,-1,0,2]),(12,known_0686,![0,-1,0,2]),(13,known_0926,![0,-1,0,2])]
  bad := [(3,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(6,.pair (1,![0,-1,0,2]) (1,![0,0,0,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 14134
  badMasks := [3,6]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0825 : Classifier Table.row_0825.expanded where
  good := [(1,known_0020,![1,-1,0,1]),(2,known_0028,![0,0,-1,2]),(3,known_0621,![0,0,-1,2]),(4,known_0007,![0,-1,0,2]),(8,known_0008,![0,-1,0,2]),(9,known_0626,![0,-1,0,2]),(10,known_0914,![0,-1,0,2]),(11,known_0927,![0,-1,0,2]),(12,known_0009,![0,-1,0,2])]
  bad := [(5,.pair (1,![0,-1,0,2]) (0,![1,0,-1,1])),(6,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 7966
  badMasks := [5,6]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0826 : Classifier Table.row_0826.expanded where
  good := [(1,known_0020,![1,-1,0,1]),(2,known_0028,![0,0,-1,2]),(3,known_0621,![0,0,-1,2]),(4,known_0007,![0,-1,0,2]),(8,known_0007,![0,0,0,1]),(9,known_0326,![0,0,0,1]),(10,known_0463,![0,0,-1,2]),(11,known_0622,![0,0,-1,2]),(16,known_0008,![0,-1,0,2]),(17,known_0626,![0,-1,0,2]),(18,known_0914,![0,-1,0,2]),(19,known_0927,![0,-1,0,2]),(20,known_0009,![0,-1,0,2]),(24,known_0686,![0,-1,0,2]),(25,known_0910,![0,-1,0,2]),(26,known_0926,![0,-1,0,2]),(27,known_0928,![0,-1,0,2])]
  bad := [(5,.pair (1,![0,-1,0,2]) (0,![1,0,-1,1])),(6,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(12,.pair (1,![0,-1,0,2]) (1,![0,0,0,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 253693726
  badMasks := [5,6,12]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0827 : Classifier Table.row_0827.expanded where
  good := [(1,known_0025,![1,-1,-1,2]),(2,known_0028,![0,0,-1,2]),(3,known_0442,![0,0,-1,2]),(4,known_0007,![0,-1,0,2]),(5,known_0490,![0,-1,0,2]),(8,known_0007,![0,0,0,1]),(9,known_0908,![0,0,0,1]),(10,known_0463,![0,0,-1,2]),(11,known_0918,![0,0,-1,2]),(16,known_0008,![0,-1,0,2]),(17,known_0491,![0,-1,0,2]),(18,known_0914,![0,-1,0,2]),(19,known_0915,![0,-1,0,2]),(20,known_0009,![0,-1,0,2]),(21,known_0492,![0,-1,0,2]),(24,known_0686,![0,-1,0,2]),(25,known_0911,![0,-1,0,2]),(26,known_0926,![0,-1,0,2]),(27,known_0929,![0,-1,0,2])]
  bad := [(6,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(12,.pair (1,![0,-1,0,2]) (1,![0,0,0,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 255790910
  badMasks := [6,12]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0828 : Classifier Table.row_0828.expanded where
  good := [(1,known_0025,![1,-1,-1,2]),(2,known_0020,![1,-1,0,1]),(3,known_0597,![1,-1,-1,2]),(4,known_0028,![0,0,-1,2]),(5,known_0442,![0,0,-1,2]),(6,known_0621,![0,0,-1,2]),(7,known_0919,![0,0,-1,2]),(8,known_0007,![0,-1,0,2]),(9,known_0490,![0,-1,0,2]),(16,known_0008,![0,-1,0,2]),(17,known_0491,![0,-1,0,2]),(18,known_0626,![0,-1,0,2]),(19,known_0627,![0,-1,0,2]),(20,known_0914,![0,-1,0,2]),(21,known_0915,![0,-1,0,2]),(22,known_0927,![0,-1,0,2]),(23,known_0930,![0,-1,0,2]),(24,known_0009,![0,-1,0,2]),(25,known_0492,![0,-1,0,2])]
  bad := [(10,.pair (1,![0,-1,0,2]) (0,![1,0,-1,1])),(12,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 67044350
  badMasks := [10,12]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0829 : Classifier Table.row_0829.expanded where
  good := [(1,known_0025,![1,-1,-1,2]),(2,known_0020,![1,-1,0,1]),(3,known_0597,![1,-1,-1,2]),(4,known_0028,![0,0,-1,2]),(5,known_0442,![0,0,-1,2]),(6,known_0621,![0,0,-1,2]),(7,known_0919,![0,0,-1,2]),(8,known_0007,![0,-1,0,2]),(9,known_0490,![0,-1,0,2]),(16,known_0007,![0,0,0,1]),(17,known_0908,![0,0,0,1]),(18,known_0326,![0,0,0,1]),(19,known_0909,![0,0,0,1]),(20,known_0463,![0,0,-1,2]),(21,known_0918,![0,0,-1,2]),(22,known_0622,![0,0,-1,2]),(23,known_0920,![0,0,-1,2]),(32,known_0008,![0,-1,0,2]),(33,known_0491,![0,-1,0,2]),(34,known_0626,![0,-1,0,2]),(35,known_0627,![0,-1,0,2]),(36,known_0914,![0,-1,0,2]),(37,known_0915,![0,-1,0,2]),(38,known_0927,![0,-1,0,2]),(39,known_0930,![0,-1,0,2]),(40,known_0009,![0,-1,0,2]),(41,known_0492,![0,-1,0,2]),(48,known_0686,![0,-1,0,2]),(49,known_0911,![0,-1,0,2]),(50,known_0910,![0,-1,0,2]),(51,known_0912,![0,-1,0,2]),(52,known_0926,![0,-1,0,2]),(53,known_0929,![0,-1,0,2]),(54,known_0928,![0,-1,0,2]),(55,known_0931,![0,-1,0,2])]
  bad := [(10,.pair (1,![0,-1,0,2]) (0,![1,0,-1,1])),(12,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(24,.pair (1,![0,-1,0,2]) (1,![0,0,0,1]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 71780512829473790
  badMasks := [10,12,24]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0830 : Classifier Table.row_0830.expanded where
  good := [(1,known_0020,![0,-1,0,2]),(2,known_0021,![0,-1,0,2]),(3,known_0022,![0,-1,0,2]),(4,known_0007,![0,-1,0,2]),(8,known_0007,![0,0,0,1]),(16,known_0023,![0,-1,0,2]),(18,known_0024,![0,-1,0,2]),(24,known_0631,![0,-1,0,2]),(32,known_0008,![0,-1,0,2]),(36,known_0009,![0,-1,0,2]),(40,known_0686,![0,-1,0,2]),(48,known_0311,![0,-1,0,2]),(56,known_0932,![0,-1,0,2])]
  bad := [(5,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(6,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(9,.pair (0,![0,-1,0,2]) (0,![1,0,-1,1])),(10,.pair (0,![0,-1,0,2]) (0,![1,0,-1,1])),(12,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(17,.pair (2,![0,-1,0,2]) (0,![0,0,-1,2])),(20,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(33,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(34,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 72340241557815582
  badMasks := [5,6,9,10,12,17,20,33,34]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0831 : Classifier Table.row_0831.expanded where
  good := [(1,known_0020,![0,-1,0,2]),(2,known_0020,![1,-1,0,1]),(4,known_0021,![0,-1,0,2]),(5,known_0022,![0,-1,0,2]),(8,known_0007,![0,-1,0,2]),(16,known_0007,![0,0,0,1]),(18,known_0326,![0,0,0,1]),(32,known_0023,![0,-1,0,2]),(34,known_0623,![0,-1,0,2]),(36,known_0024,![0,-1,0,2]),(48,known_0631,![0,-1,0,2]),(50,known_0632,![0,-1,0,2]),(64,known_0008,![0,-1,0,2]),(66,known_0626,![0,-1,0,2]),(72,known_0009,![0,-1,0,2]),(80,known_0686,![0,-1,0,2]),(82,known_0910,![0,-1,0,2]),(96,known_0311,![0,-1,0,2]),(98,known_0628,![0,-1,0,2]),(112,known_0932,![0,-1,0,2]),(114,known_0933,![0,-1,0,2])]
  bad := [(3,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(6,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(9,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(10,.pair (1,![0,-1,0,2]) (0,![1,0,-1,1])),(12,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(17,.pair (0,![0,-1,0,2]) (0,![1,0,-1,1])),(20,.pair (0,![0,-1,0,2]) (0,![1,0,-1,1])),(24,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(33,.pair (2,![0,-1,0,2]) (0,![0,0,-1,2])),(40,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(65,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(68,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 25961880439536153164024298510549302
  badMasks := [3,6,9,10,12,17,20,24,33,40,65,68]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0832 : Classifier Table.row_0832.expanded where
  good := [(1,known_0020,![0,-1,0,2]),(2,known_0021,![0,-1,0,2]),(3,known_0022,![0,-1,0,2]),(4,known_0028,![0,0,-1,2]),(5,known_0636,![0,-1,0,2]),(6,known_0637,![0,-1,0,2]),(7,known_0638,![0,-1,0,2]),(8,known_0007,![0,-1,0,2]),(16,known_0007,![0,0,0,1]),(20,known_0463,![0,0,-1,2]),(32,known_0023,![0,-1,0,2]),(34,known_0024,![0,-1,0,2]),(36,known_0639,![0,-1,0,2]),(38,known_0640,![0,-1,0,2]),(48,known_0631,![0,-1,0,2]),(52,known_0680,![0,-1,0,2]),(64,known_0008,![0,-1,0,2]),(68,known_0914,![0,-1,0,2]),(72,known_0009,![0,-1,0,2]),(80,known_0686,![0,-1,0,2]),(84,known_0926,![0,-1,0,2]),(96,known_0311,![0,-1,0,2]),(100,known_0916,![0,-1,0,2]),(112,known_0932,![0,-1,0,2]),(116,known_0934,![0,-1,0,2])]
  bad := [(9,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(10,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(12,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(17,.pair (0,![0,-1,0,2]) (0,![1,0,-1,1])),(18,.pair (0,![0,-1,0,2]) (0,![1,0,-1,1])),(24,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(33,.pair (2,![0,-1,0,2]) (0,![0,0,-1,2])),(40,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(65,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(66,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 88270393494411587078123786198909438
  badMasks := [9,10,12,17,18,24,33,40,65,66]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0833 : Classifier Table.row_0833.expanded where
  good := [(1,known_0020,![0,-1,0,2]),(2,known_0020,![1,-1,0,1]),(4,known_0021,![0,-1,0,2]),(5,known_0022,![0,-1,0,2]),(8,known_0028,![0,0,-1,2]),(9,known_0636,![0,-1,0,2]),(10,known_0621,![0,0,-1,2]),(12,known_0637,![0,-1,0,2]),(13,known_0638,![0,-1,0,2]),(16,known_0007,![0,-1,0,2]),(32,known_0023,![0,-1,0,2]),(34,known_0623,![0,-1,0,2]),(36,known_0024,![0,-1,0,2]),(40,known_0639,![0,-1,0,2]),(42,known_0681,![0,-1,0,2]),(44,known_0640,![0,-1,0,2]),(64,known_0008,![0,-1,0,2]),(66,known_0626,![0,-1,0,2]),(72,known_0914,![0,-1,0,2]),(74,known_0927,![0,-1,0,2]),(80,known_0009,![0,-1,0,2]),(96,known_0311,![0,-1,0,2]),(98,known_0628,![0,-1,0,2]),(104,known_0916,![0,-1,0,2]),(106,known_0935,![0,-1,0,2])]
  bad := [(3,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(6,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(17,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(18,.pair (1,![0,-1,0,2]) (0,![1,0,-1,1])),(20,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(24,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(33,.pair (2,![0,-1,0,2]) (0,![0,0,-1,2])),(48,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(65,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(68,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 101808190063459559580229863290678
  badMasks := [3,6,17,18,20,24,33,48,65,68]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0834 : Classifier Table.row_0834.expanded where
  good := [(1,known_0020,![0,-1,0,2]),(2,known_0020,![1,-1,0,1]),(4,known_0021,![0,-1,0,2]),(5,known_0022,![0,-1,0,2]),(8,known_0028,![0,0,-1,2]),(9,known_0636,![0,-1,0,2]),(10,known_0621,![0,0,-1,2]),(12,known_0637,![0,-1,0,2]),(13,known_0638,![0,-1,0,2]),(16,known_0007,![0,-1,0,2]),(32,known_0007,![0,0,0,1]),(34,known_0326,![0,0,0,1]),(40,known_0463,![0,0,-1,2]),(42,known_0622,![0,0,-1,2]),(64,known_0023,![0,-1,0,2]),(66,known_0623,![0,-1,0,2]),(68,known_0024,![0,-1,0,2]),(72,known_0639,![0,-1,0,2]),(74,known_0681,![0,-1,0,2]),(76,known_0640,![0,-1,0,2]),(96,known_0631,![0,-1,0,2]),(98,known_0632,![0,-1,0,2]),(104,known_0680,![0,-1,0,2]),(106,known_0682,![0,-1,0,2]),(128,known_0008,![0,-1,0,2]),(130,known_0626,![0,-1,0,2]),(136,known_0914,![0,-1,0,2]),(138,known_0927,![0,-1,0,2]),(144,known_0009,![0,-1,0,2]),(160,known_0686,![0,-1,0,2]),(162,known_0910,![0,-1,0,2]),(168,known_0926,![0,-1,0,2]),(170,known_0928,![0,-1,0,2]),(192,known_0311,![0,-1,0,2]),(194,known_0628,![0,-1,0,2]),(200,known_0916,![0,-1,0,2]),(202,known_0935,![0,-1,0,2]),(224,known_0932,![0,-1,0,2]),(226,known_0933,![0,-1,0,2]),(232,known_0934,![0,-1,0,2]),(234,known_0936,![0,-1,0,2])]
  bad := [(3,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(6,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(17,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(18,.pair (1,![0,-1,0,2]) (0,![1,0,-1,1])),(20,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(24,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(33,.pair (0,![0,-1,0,2]) (0,![1,0,-1,1])),(36,.pair (0,![0,-1,0,2]) (0,![1,0,-1,1])),(48,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(65,.pair (2,![0,-1,0,2]) (0,![0,0,-1,2])),(80,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(129,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(132,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 34643531475354647867997028795057433114463154193713127459389513954047798
  badMasks := [3,6,17,18,20,24,33,36,48,65,80,129,132]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0835 : Classifier Table.row_0835.expanded where
  good := [(1,known_0025,![1,-1,-1,2]),(2,known_0020,![0,-1,0,2]),(4,known_0021,![0,-1,0,2]),(6,known_0022,![0,-1,0,2]),(8,known_0007,![0,-1,0,2]),(9,known_0490,![0,-1,0,2]),(16,known_0007,![0,0,0,1]),(17,known_0908,![0,0,0,1]),(32,known_0023,![0,-1,0,2]),(33,known_0624,![0,-1,0,2]),(36,known_0024,![0,-1,0,2]),(48,known_0631,![0,-1,0,2]),(49,known_0921,![0,-1,0,2]),(64,known_0008,![0,-1,0,2]),(65,known_0491,![0,-1,0,2]),(72,known_0009,![0,-1,0,2]),(73,known_0492,![0,-1,0,2]),(80,known_0686,![0,-1,0,2]),(81,known_0911,![0,-1,0,2]),(96,known_0311,![0,-1,0,2]),(97,known_0629,![0,-1,0,2]),(112,known_0932,![0,-1,0,2]),(113,known_0937,![0,-1,0,2])]
  bad := [(3,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(5,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(10,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(12,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(18,.pair (0,![0,-1,0,2]) (0,![1,0,-1,1])),(20,.pair (0,![0,-1,0,2]) (0,![1,0,-1,1])),(24,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(34,.pair (2,![0,-1,0,2]) (0,![0,0,-1,2])),(40,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(66,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(68,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 15577128263733025577973493742633814
  badMasks := [3,5,10,12,18,20,24,34,40,66,68]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0836 : Classifier Table.row_0836.expanded where
  good := [(1,known_0025,![1,-1,-1,2]),(2,known_0020,![0,-1,0,2]),(4,known_0020,![1,-1,0,1]),(5,known_0597,![1,-1,-1,2]),(8,known_0021,![0,-1,0,2]),(10,known_0022,![0,-1,0,2]),(16,known_0007,![0,-1,0,2]),(17,known_0490,![0,-1,0,2]),(32,known_0007,![0,0,0,1]),(33,known_0908,![0,0,0,1]),(36,known_0326,![0,0,0,1]),(37,known_0909,![0,0,0,1]),(64,known_0023,![0,-1,0,2]),(65,known_0624,![0,-1,0,2]),(68,known_0623,![0,-1,0,2]),(69,known_0625,![0,-1,0,2]),(72,known_0024,![0,-1,0,2]),(96,known_0631,![0,-1,0,2]),(97,known_0921,![0,-1,0,2]),(100,known_0632,![0,-1,0,2]),(101,known_0922,![0,-1,0,2]),(128,known_0008,![0,-1,0,2]),(129,known_0491,![0,-1,0,2]),(132,known_0626,![0,-1,0,2]),(133,known_0627,![0,-1,0,2]),(144,known_0009,![0,-1,0,2]),(145,known_0492,![0,-1,0,2]),(160,known_0686,![0,-1,0,2]),(161,known_0911,![0,-1,0,2]),(164,known_0910,![0,-1,0,2]),(165,known_0912,![0,-1,0,2]),(192,known_0311,![0,-1,0,2]),(193,known_0629,![0,-1,0,2]),(196,known_0628,![0,-1,0,2]),(197,known_0630,![0,-1,0,2]),(224,known_0932,![0,-1,0,2]),(225,known_0937,![0,-1,0,2]),(228,known_0933,![0,-1,0,2]),(229,known_0938,![0,-1,0,2])]
  bad := [(3,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(6,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(9,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(12,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(18,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(20,.pair (1,![0,-1,0,2]) (0,![1,0,-1,1])),(24,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(34,.pair (0,![0,-1,0,2]) (0,![1,0,-1,1])),(40,.pair (0,![0,-1,0,2]) (0,![1,0,-1,1])),(48,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(66,.pair (2,![0,-1,0,2]) (0,![0,0,-1,2])),(80,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(130,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(136,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 1374957280344814818107275138817092470076351201776997312778625756628278
  badMasks := [3,6,9,12,18,20,24,34,40,48,66,80,130,136]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0837 : Classifier Table.row_0837.expanded where
  good := [(1,known_0025,![1,-1,-1,2]),(2,known_0020,![0,-1,0,2]),(4,known_0021,![0,-1,0,2]),(6,known_0022,![0,-1,0,2]),(8,known_0028,![0,0,-1,2]),(9,known_0442,![0,0,-1,2]),(10,known_0636,![0,-1,0,2]),(12,known_0637,![0,-1,0,2]),(14,known_0638,![0,-1,0,2]),(16,known_0007,![0,-1,0,2]),(17,known_0490,![0,-1,0,2]),(32,known_0007,![0,0,0,1]),(33,known_0908,![0,0,0,1]),(40,known_0463,![0,0,-1,2]),(41,known_0918,![0,0,-1,2]),(64,known_0023,![0,-1,0,2]),(65,known_0624,![0,-1,0,2]),(68,known_0024,![0,-1,0,2]),(72,known_0639,![0,-1,0,2]),(73,known_0913,![0,-1,0,2]),(76,known_0640,![0,-1,0,2]),(96,known_0631,![0,-1,0,2]),(97,known_0921,![0,-1,0,2]),(104,known_0680,![0,-1,0,2]),(105,known_0923,![0,-1,0,2]),(128,known_0008,![0,-1,0,2]),(129,known_0491,![0,-1,0,2]),(136,known_0914,![0,-1,0,2]),(137,known_0915,![0,-1,0,2]),(144,known_0009,![0,-1,0,2]),(145,known_0492,![0,-1,0,2]),(160,known_0686,![0,-1,0,2]),(161,known_0911,![0,-1,0,2]),(168,known_0926,![0,-1,0,2]),(169,known_0929,![0,-1,0,2]),(192,known_0311,![0,-1,0,2]),(193,known_0629,![0,-1,0,2]),(200,known_0916,![0,-1,0,2]),(201,known_0917,![0,-1,0,2]),(224,known_0932,![0,-1,0,2]),(225,known_0937,![0,-1,0,2]),(232,known_0934,![0,-1,0,2]),(233,known_0939,![0,-1,0,2])]
  bad := [(3,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(5,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(18,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(20,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(24,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(34,.pair (0,![0,-1,0,2]) (0,![1,0,-1,1])),(36,.pair (0,![0,-1,0,2]) (0,![1,0,-1,1])),(48,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(66,.pair (2,![0,-1,0,2]) (0,![0,0,-1,2])),(80,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(130,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(132,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 20786118885212788720798217330556248345151388055943941534642213457450838
  badMasks := [3,5,18,20,24,34,36,48,66,80,130,132]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0838 : Classifier Table.row_0838.expanded where
  good := [(1,known_0025,![1,-1,-1,2]),(2,known_0020,![0,-1,0,2]),(4,known_0020,![1,-1,0,1]),(5,known_0597,![1,-1,-1,2]),(8,known_0021,![0,-1,0,2]),(10,known_0022,![0,-1,0,2]),(16,known_0028,![0,0,-1,2]),(17,known_0442,![0,0,-1,2]),(18,known_0636,![0,-1,0,2]),(20,known_0621,![0,0,-1,2]),(21,known_0919,![0,0,-1,2]),(24,known_0637,![0,-1,0,2]),(26,known_0638,![0,-1,0,2]),(32,known_0007,![0,-1,0,2]),(33,known_0490,![0,-1,0,2]),(64,known_0023,![0,-1,0,2]),(65,known_0624,![0,-1,0,2]),(68,known_0623,![0,-1,0,2]),(69,known_0625,![0,-1,0,2]),(72,known_0024,![0,-1,0,2]),(80,known_0639,![0,-1,0,2]),(81,known_0913,![0,-1,0,2]),(84,known_0681,![0,-1,0,2]),(85,known_0924,![0,-1,0,2]),(88,known_0640,![0,-1,0,2]),(128,known_0008,![0,-1,0,2]),(129,known_0491,![0,-1,0,2]),(132,known_0626,![0,-1,0,2]),(133,known_0627,![0,-1,0,2]),(144,known_0914,![0,-1,0,2]),(145,known_0915,![0,-1,0,2]),(148,known_0927,![0,-1,0,2]),(149,known_0930,![0,-1,0,2]),(160,known_0009,![0,-1,0,2]),(161,known_0492,![0,-1,0,2]),(192,known_0311,![0,-1,0,2]),(193,known_0629,![0,-1,0,2]),(196,known_0628,![0,-1,0,2]),(197,known_0630,![0,-1,0,2]),(208,known_0916,![0,-1,0,2]),(209,known_0917,![0,-1,0,2]),(212,known_0935,![0,-1,0,2]),(213,known_0940,![0,-1,0,2])]
  bad := [(3,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(6,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(9,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(12,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(34,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(36,.pair (1,![0,-1,0,2]) (0,![1,0,-1,1])),(40,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(48,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(66,.pair (2,![0,-1,0,2]) (0,![0,0,-1,2])),(96,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(130,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(136,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 20980503238033886143837080055101331889022705809587037146675873078
  badMasks := [3,6,9,12,34,36,40,48,66,96,130,136]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0839 : Classifier Table.row_0839.expanded where
  good := [(1,known_0025,![1,-1,-1,2]),(2,known_0020,![0,-1,0,2]),(4,known_0020,![1,-1,0,1]),(5,known_0597,![1,-1,-1,2]),(8,known_0021,![0,-1,0,2]),(10,known_0022,![0,-1,0,2]),(16,known_0028,![0,0,-1,2]),(17,known_0442,![0,0,-1,2]),(18,known_0636,![0,-1,0,2]),(20,known_0621,![0,0,-1,2]),(21,known_0919,![0,0,-1,2]),(24,known_0637,![0,-1,0,2]),(26,known_0638,![0,-1,0,2]),(32,known_0007,![0,-1,0,2]),(33,known_0490,![0,-1,0,2]),(64,known_0007,![0,0,0,1]),(65,known_0908,![0,0,0,1]),(68,known_0326,![0,0,0,1]),(69,known_0909,![0,0,0,1]),(80,known_0463,![0,0,-1,2]),(81,known_0918,![0,0,-1,2]),(84,known_0622,![0,0,-1,2]),(85,known_0920,![0,0,-1,2]),(128,known_0023,![0,-1,0,2]),(129,known_0624,![0,-1,0,2]),(132,known_0623,![0,-1,0,2]),(133,known_0625,![0,-1,0,2]),(136,known_0024,![0,-1,0,2]),(144,known_0639,![0,-1,0,2]),(145,known_0913,![0,-1,0,2]),(148,known_0681,![0,-1,0,2]),(149,known_0924,![0,-1,0,2]),(152,known_0640,![0,-1,0,2]),(192,known_0631,![0,-1,0,2]),(193,known_0921,![0,-1,0,2]),(196,known_0632,![0,-1,0,2]),(197,known_0922,![0,-1,0,2]),(208,known_0680,![0,-1,0,2]),(209,known_0923,![0,-1,0,2]),(212,known_0682,![0,-1,0,2]),(213,known_0925,![0,-1,0,2]),(256,known_0008,![0,-1,0,2]),(257,known_0491,![0,-1,0,2]),(260,known_0626,![0,-1,0,2]),(261,known_0627,![0,-1,0,2]),(272,known_0914,![0,-1,0,2]),(273,known_0915,![0,-1,0,2]),(276,known_0927,![0,-1,0,2]),(277,known_0930,![0,-1,0,2]),(288,known_0009,![0,-1,0,2]),(289,known_0492,![0,-1,0,2]),(320,known_0686,![0,-1,0,2]),(321,known_0911,![0,-1,0,2]),(324,known_0910,![0,-1,0,2]),(325,known_0912,![0,-1,0,2]),(336,known_0926,![0,-1,0,2]),(337,known_0929,![0,-1,0,2]),(340,known_0928,![0,-1,0,2]),(341,known_0931,![0,-1,0,2]),(384,known_0311,![0,-1,0,2]),(385,known_0629,![0,-1,0,2]),(388,known_0628,![0,-1,0,2]),(389,known_0630,![0,-1,0,2]),(400,known_0916,![0,-1,0,2]),(401,known_0917,![0,-1,0,2]),(404,known_0935,![0,-1,0,2]),(405,known_0940,![0,-1,0,2]),(448,known_0932,![0,-1,0,2]),(449,known_0937,![0,-1,0,2]),(452,known_0933,![0,-1,0,2]),(453,known_0938,![0,-1,0,2]),(464,known_0934,![0,-1,0,2]),(465,known_0939,![0,-1,0,2]),(468,known_0936,![0,-1,0,2]),(469,known_0941,![0,-1,0,2])]
  bad := [(3,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(6,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(9,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(12,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(34,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(36,.pair (1,![0,-1,0,2]) (0,![1,0,-1,1])),(40,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(48,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(66,.pair (0,![0,-1,0,2]) (0,![1,0,-1,1])),(72,.pair (0,![0,-1,0,2]) (0,![1,0,-1,1])),(96,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(130,.pair (2,![0,-1,0,2]) (0,![0,0,-1,2])),(160,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(258,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(264,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 2429376303182220628214179507560112165762695285927832246845111017488321103987930955156931245791877753588462834009334217728479453035724428215606
  badMasks := [3,6,9,12,34,36,40,48,66,72,96,130,160,258,264]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0840 : Classifier Table.row_0840.expanded where
  good := [(1,known_0028,![0,0,-1,2]),(2,known_0007,![0,-1,0,2]),(4,known_0008,![0,-1,0,2]),(5,known_0914,![0,-1,0,2]),(6,known_0009,![0,-1,0,2])]
  bad := [(3,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 118
  badMasks := [3]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0841 : Classifier Table.row_0841.expanded where
  good := [(1,known_0028,![0,0,-1,2]),(2,known_0007,![0,-1,0,2]),(4,known_0000,![0,-1,0,2]),(6,known_0132,![0,-1,0,2]),(8,known_0008,![0,-1,0,2]),(9,known_0914,![0,-1,0,2]),(10,known_0009,![0,-1,0,2]),(12,known_0133,![0,-1,0,2]),(14,known_0134,![0,-1,0,2]),(16,known_0001,![0,-1,0,2]),(17,known_0440,![0,-1,0,2]),(18,known_0135,![0,-1,0,2]),(20,known_0002,![0,-1,0,2]),(22,known_0136,![0,-1,0,2]),(24,known_0137,![0,-1,0,2]),(25,known_0942,![0,-1,0,2]),(26,known_0138,![0,-1,0,2]),(28,known_0139,![0,-1,0,2]),(30,known_0140,![0,-1,0,2]),(32,known_0003,![0,-1,0,2]),(34,known_0141,![0,-1,0,2]),(36,known_0004,![0,-1,0,2]),(38,known_0142,![0,-1,0,2]),(40,known_0143,![0,-1,0,2]),(42,known_0144,![0,-1,0,2]),(44,known_0145,![0,-1,0,2]),(46,known_0146,![0,-1,0,2]),(48,known_0005,![0,-1,0,2]),(50,known_0147,![0,-1,0,2]),(52,known_0006,![0,-1,0,2]),(54,known_0148,![0,-1,0,2]),(56,known_0149,![0,-1,0,2]),(58,known_0150,![0,-1,0,2]),(60,known_0151,![0,-1,0,2]),(62,known_0152,![0,-1,0,2])]
  bad := [(3,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(5,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(33,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 6148914691270203222
  badMasks := [3,5,33]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0842 : Classifier Table.row_0842.expanded where
  good := [(1,known_0012,![0,-1,0,2]),(2,known_0028,![0,0,-1,2]),(3,known_0235,![0,-1,0,2]),(4,known_0007,![0,-1,0,2]),(8,known_0014,![0,-1,0,2]),(9,known_0015,![0,-1,0,2]),(10,known_0236,![0,-1,0,2]),(11,known_0237,![0,-1,0,2]),(16,known_0008,![0,-1,0,2]),(18,known_0914,![0,-1,0,2]),(20,known_0009,![0,-1,0,2]),(24,known_0314,![0,-1,0,2]),(26,known_0943,![0,-1,0,2]),(32,known_0016,![0,-1,0,2]),(33,known_0017,![0,-1,0,2]),(40,known_0018,![0,-1,0,2]),(41,known_0019,![0,-1,0,2])]
  bad := [(5,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(6,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(12,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(17,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(34,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2])),(36,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(48,.common 340 ![0,-1,0,2])]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 3311505051422
  badMasks := [5,6,12,17,34,36,48]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0843 : Classifier Table.row_0843.expanded where
  good := [(1,known_0012,![0,-1,0,2]),(2,known_0028,![0,0,-1,2]),(3,known_0235,![0,-1,0,2]),(4,known_0007,![0,-1,0,2]),(8,known_0000,![0,-1,0,2]),(12,known_0132,![0,-1,0,2]),(16,known_0014,![0,-1,0,2]),(17,known_0015,![0,-1,0,2]),(18,known_0236,![0,-1,0,2]),(19,known_0237,![0,-1,0,2]),(32,known_0008,![0,-1,0,2]),(34,known_0914,![0,-1,0,2]),(36,known_0009,![0,-1,0,2]),(40,known_0133,![0,-1,0,2]),(44,known_0134,![0,-1,0,2]),(48,known_0314,![0,-1,0,2]),(50,known_0943,![0,-1,0,2]),(64,known_0001,![0,-1,0,2]),(66,known_0440,![0,-1,0,2]),(68,known_0135,![0,-1,0,2]),(72,known_0002,![0,-1,0,2]),(76,known_0136,![0,-1,0,2]),(80,known_0298,![0,-1,0,2]),(82,known_0441,![0,-1,0,2]),(96,known_0137,![0,-1,0,2]),(98,known_0942,![0,-1,0,2]),(100,known_0138,![0,-1,0,2]),(104,known_0139,![0,-1,0,2]),(108,known_0140,![0,-1,0,2]),(112,known_0316,![0,-1,0,2]),(114,known_0944,![0,-1,0,2]),(128,known_0016,![0,-1,0,2]),(129,known_0017,![0,-1,0,2]),(144,known_0018,![0,-1,0,2]),(145,known_0019,![0,-1,0,2]),(192,known_0299,![0,-1,0,2]),(208,known_0300,![0,-1,0,2]),(256,known_0003,![0,-1,0,2]),(260,known_0141,![0,-1,0,2]),(264,known_0004,![0,-1,0,2]),(268,known_0142,![0,-1,0,2]),(272,known_0301,![0,-1,0,2]),(288,known_0143,![0,-1,0,2]),(292,known_0144,![0,-1,0,2]),(296,known_0145,![0,-1,0,2]),(300,known_0146,![0,-1,0,2]),(320,known_0005,![0,-1,0,2]),(324,known_0147,![0,-1,0,2]),(328,known_0006,![0,-1,0,2]),(332,known_0148,![0,-1,0,2]),(336,known_0302,![0,-1,0,2]),(352,known_0149,![0,-1,0,2]),(356,known_0150,![0,-1,0,2]),(360,known_0151,![0,-1,0,2]),(364,known_0152,![0,-1,0,2]),(384,known_0303,![0,-1,0,2]),(400,known_0304,![0,-1,0,2]),(448,known_0305,![0,-1,0,2]),(464,known_0306,![0,-1,0,2])]
  bad := [(5,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(6,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(9,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(10,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(20,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(24,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(33,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(65,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(130,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2])),(132,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(136,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(160,.common 340 ![0,-1,0,2]),(257,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(258,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2])),(304,.common 419 ![0,-1,0,2])]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 47634829474161188788513323677689339334032083969893010465115626123854905767370743518790277930825412155616731528652216609644137701859524546846
  badMasks := [5,6,9,10,20,24,33,65,130,132,136,160,257,258,304]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0844 : Classifier Table.row_0844.expanded where
  good := [(1,known_0012,![0,-1,0,2]),(2,known_0010,![0,0,-1,2]),(4,known_0014,![0,-1,0,2]),(5,known_0015,![0,-1,0,2]),(6,known_0511,![0,-1,0,2]),(8,known_0016,![0,-1,0,2]),(9,known_0017,![0,-1,0,2]),(12,known_0018,![0,-1,0,2]),(13,known_0019,![0,-1,0,2])]
  bad := [(3,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(10,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 13174
  badMasks := [3,10]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0845 : Classifier Table.row_0845.expanded where
  good := [(1,known_0012,![0,-1,0,2]),(2,known_0010,![0,0,-1,2]),(4,known_0000,![0,0,-1,2]),(6,known_0293,![0,0,-1,2]),(8,known_0014,![0,-1,0,2]),(9,known_0015,![0,-1,0,2]),(10,known_0511,![0,-1,0,2]),(12,known_0805,![0,-1,0,2]),(14,known_0945,![0,-1,0,2]),(16,known_0001,![0,0,-1,2]),(20,known_0002,![0,0,-1,2]),(32,known_0016,![0,-1,0,2]),(33,known_0017,![0,-1,0,2]),(40,known_0018,![0,-1,0,2]),(41,known_0019,![0,-1,0,2]),(64,known_0003,![0,0,-1,2]),(68,known_0004,![0,0,-1,2]),(80,known_0005,![0,0,-1,2]),(84,known_0006,![0,0,-1,2])]
  bad := [(3,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(5,.pair (0,![0,-1,0,2]) (0,![1,0,-1,1])),(17,.pair (0,![0,-1,0,2]) (2,![0,0,-1,2])),(18,.pair (2,![0,0,-1,2]) (0,![1,-1,-1,2])),(24,.pair (2,![0,-1,0,2]) (2,![0,0,-1,2])),(34,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2])),(36,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2])),(48,.pair (3,![0,-1,0,2]) (2,![0,0,-1,2])),(65,.pair (0,![0,-1,0,2]) (3,![0,0,-1,2])),(66,.pair (3,![0,0,-1,2]) (0,![1,-1,-1,2])),(72,.pair (2,![0,-1,0,2]) (3,![0,0,-1,2])),(96,.pair (3,![0,-1,0,2]) (3,![0,0,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 20552052528101260453304150
  badMasks := [3,5,17,18,24,34,36,48,65,66,72,96]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0846 : Classifier Table.row_0846.expanded where
  good := [(1,known_0012,![0,-1,0,2]),(2,known_0010,![0,0,-1,2]),(4,known_0007,![0,-1,0,2]),(8,known_0014,![0,-1,0,2]),(9,known_0015,![0,-1,0,2]),(10,known_0511,![0,-1,0,2]),(16,known_0008,![0,-1,0,2]),(18,known_0175,![0,-1,0,2]),(20,known_0009,![0,-1,0,2]),(24,known_0314,![0,-1,0,2]),(26,known_0946,![0,-1,0,2]),(32,known_0016,![0,-1,0,2]),(33,known_0017,![0,-1,0,2]),(40,known_0018,![0,-1,0,2]),(41,known_0019,![0,-1,0,2])]
  bad := [(3,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(5,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(6,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(12,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(17,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(34,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2])),(36,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(48,.common 340 ![0,-1,0,2])]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 3311505049366
  badMasks := [3,5,6,12,17,34,36,48]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0847 : Classifier Table.row_0847.expanded where
  good := [(1,known_0012,![0,-1,0,2]),(2,known_0010,![0,0,-1,2]),(4,known_0000,![0,-1,0,2]),(8,known_0014,![0,-1,0,2]),(9,known_0015,![0,-1,0,2]),(10,known_0511,![0,-1,0,2]),(16,known_0001,![0,-1,0,2]),(18,known_0281,![0,-1,0,2]),(20,known_0002,![0,-1,0,2]),(24,known_0298,![0,-1,0,2]),(26,known_0947,![0,-1,0,2]),(32,known_0016,![0,-1,0,2]),(33,known_0017,![0,-1,0,2]),(40,known_0018,![0,-1,0,2]),(41,known_0019,![0,-1,0,2]),(48,known_0299,![0,-1,0,2]),(56,known_0300,![0,-1,0,2]),(64,known_0003,![0,-1,0,2]),(68,known_0004,![0,-1,0,2]),(72,known_0301,![0,-1,0,2]),(80,known_0005,![0,-1,0,2]),(84,known_0006,![0,-1,0,2]),(88,known_0302,![0,-1,0,2]),(96,known_0303,![0,-1,0,2]),(104,known_0304,![0,-1,0,2]),(112,known_0305,![0,-1,0,2]),(120,known_0306,![0,-1,0,2])]
  bad := [(3,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(5,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(6,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(12,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(17,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(34,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2])),(36,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(65,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(66,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 1334440654611258651255367365326866198
  badMasks := [3,5,6,12,17,34,36,65,66]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0848 : Classifier Table.row_0848.expanded where
  good := [(1,known_0012,![0,-1,0,2]),(2,known_0010,![0,0,-1,2]),(4,known_0007,![0,-1,0,2]),(8,known_0000,![0,-1,0,2]),(12,known_0132,![0,-1,0,2]),(16,known_0014,![0,-1,0,2]),(17,known_0015,![0,-1,0,2]),(18,known_0511,![0,-1,0,2]),(32,known_0008,![0,-1,0,2]),(34,known_0175,![0,-1,0,2]),(36,known_0009,![0,-1,0,2]),(40,known_0133,![0,-1,0,2]),(44,known_0134,![0,-1,0,2]),(48,known_0314,![0,-1,0,2]),(50,known_0946,![0,-1,0,2]),(64,known_0001,![0,-1,0,2]),(66,known_0281,![0,-1,0,2]),(68,known_0135,![0,-1,0,2]),(72,known_0002,![0,-1,0,2]),(76,known_0136,![0,-1,0,2]),(80,known_0298,![0,-1,0,2]),(82,known_0947,![0,-1,0,2]),(96,known_0137,![0,-1,0,2]),(98,known_0282,![0,-1,0,2]),(100,known_0138,![0,-1,0,2]),(104,known_0139,![0,-1,0,2]),(108,known_0140,![0,-1,0,2]),(112,known_0316,![0,-1,0,2]),(114,known_0948,![0,-1,0,2]),(128,known_0016,![0,-1,0,2]),(129,known_0017,![0,-1,0,2]),(144,known_0018,![0,-1,0,2]),(145,known_0019,![0,-1,0,2]),(192,known_0299,![0,-1,0,2]),(208,known_0300,![0,-1,0,2]),(256,known_0003,![0,-1,0,2]),(260,known_0141,![0,-1,0,2]),(264,known_0004,![0,-1,0,2]),(268,known_0142,![0,-1,0,2]),(272,known_0301,![0,-1,0,2]),(288,known_0143,![0,-1,0,2]),(292,known_0144,![0,-1,0,2]),(296,known_0145,![0,-1,0,2]),(300,known_0146,![0,-1,0,2]),(320,known_0005,![0,-1,0,2]),(324,known_0147,![0,-1,0,2]),(328,known_0006,![0,-1,0,2]),(332,known_0148,![0,-1,0,2]),(336,known_0302,![0,-1,0,2]),(352,known_0149,![0,-1,0,2]),(356,known_0150,![0,-1,0,2]),(360,known_0151,![0,-1,0,2]),(364,known_0152,![0,-1,0,2]),(384,known_0303,![0,-1,0,2]),(400,known_0304,![0,-1,0,2]),(448,known_0305,![0,-1,0,2]),(464,known_0306,![0,-1,0,2])]
  bad := [(3,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(5,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(6,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(9,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(10,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(20,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(24,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(33,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(65,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(130,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2])),(132,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(136,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(160,.common 340 ![0,-1,0,2]),(257,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(258,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2])),(304,.common 419 ![0,-1,0,2])]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 47634829474161188788513323677689339334032083969893010465115626123854905767370743518790277930825412155616731528652216609644137701859524022550
  badMasks := [3,5,6,9,10,20,24,33,65,130,132,136,160,257,258,304]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0849 : Classifier Table.row_0849.expanded where
  good := [(1,known_0012,![0,-1,0,2]),(2,known_0007,![0,-1,0,2]),(4,known_0000,![0,0,-1,2]),(8,known_0014,![0,-1,0,2]),(9,known_0015,![0,-1,0,2]),(12,known_0805,![0,-1,0,2]),(16,known_0008,![0,-1,0,2]),(18,known_0009,![0,-1,0,2]),(20,known_0291,![0,-1,0,2]),(24,known_0314,![0,-1,0,2]),(28,known_0949,![0,-1,0,2]),(32,known_0001,![0,0,-1,2]),(36,known_0002,![0,0,-1,2]),(64,known_0016,![0,-1,0,2]),(65,known_0017,![0,-1,0,2]),(72,known_0018,![0,-1,0,2]),(73,known_0019,![0,-1,0,2]),(128,known_0003,![0,0,-1,2]),(132,known_0004,![0,0,-1,2]),(160,known_0005,![0,0,-1,2]),(164,known_0006,![0,0,-1,2])]
  bad := [(3,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(5,.pair (0,![0,-1,0,2]) (0,![1,0,-1,1])),(6,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(10,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(17,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(33,.pair (0,![0,-1,0,2]) (2,![0,0,-1,2])),(34,.pair (1,![0,-1,0,2]) (2,![0,0,-1,2])),(40,.pair (2,![0,-1,0,2]) (2,![0,0,-1,2])),(48,.pair (2,![0,-1,0,2]) (2,![0,0,-1,2])),(66,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(68,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2])),(80,.common 340 ![0,-1,0,2]),(96,.pair (3,![0,-1,0,2]) (2,![0,0,-1,2])),(129,.pair (0,![0,-1,0,2]) (3,![0,0,-1,2])),(130,.pair (1,![0,-1,0,2]) (3,![0,0,-1,2])),(136,.pair (2,![0,-1,0,2]) (3,![0,0,-1,2])),(144,.pair (2,![0,-1,0,2]) (3,![0,0,-1,2])),(192,.pair (3,![0,-1,0,2]) (3,![0,0,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 24845527840410149847118596049276619341394278159126
  badMasks := [3,5,6,10,17,33,34,40,48,66,68,80,96,129,130,136,144,192]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0850 : Classifier Table.row_0850.expanded where
  good := [(1,known_0012,![0,-1,0,2]),(2,known_0007,![0,-1,0,2]),(4,known_0000,![0,-1,0,2]),(6,known_0132,![0,-1,0,2]),(8,known_0000,![0,0,-1,2]),(16,known_0014,![0,-1,0,2]),(17,known_0015,![0,-1,0,2]),(24,known_0805,![0,-1,0,2]),(32,known_0008,![0,-1,0,2]),(34,known_0009,![0,-1,0,2]),(36,known_0133,![0,-1,0,2]),(38,known_0134,![0,-1,0,2]),(40,known_0291,![0,-1,0,2]),(48,known_0314,![0,-1,0,2]),(56,known_0949,![0,-1,0,2]),(64,known_0001,![0,-1,0,2]),(66,known_0135,![0,-1,0,2]),(68,known_0002,![0,-1,0,2]),(70,known_0136,![0,-1,0,2]),(72,known_0283,![0,-1,0,2]),(80,known_0298,![0,-1,0,2]),(88,known_0816,![0,-1,0,2]),(96,known_0137,![0,-1,0,2]),(98,known_0138,![0,-1,0,2]),(100,known_0139,![0,-1,0,2]),(102,known_0140,![0,-1,0,2]),(104,known_0292,![0,-1,0,2]),(112,known_0316,![0,-1,0,2]),(120,known_0950,![0,-1,0,2]),(128,known_0001,![0,0,-1,2]),(136,known_0002,![0,0,-1,2]),(256,known_0016,![0,-1,0,2]),(257,known_0017,![0,-1,0,2]),(272,known_0018,![0,-1,0,2]),(273,known_0019,![0,-1,0,2]),(320,known_0299,![0,-1,0,2]),(336,known_0300,![0,-1,0,2]),(512,known_0003,![0,-1,0,2]),(514,known_0141,![0,-1,0,2]),(516,known_0004,![0,-1,0,2]),(518,known_0142,![0,-1,0,2]),(528,known_0301,![0,-1,0,2]),(544,known_0143,![0,-1,0,2]),(546,known_0144,![0,-1,0,2]),(548,known_0145,![0,-1,0,2]),(550,known_0146,![0,-1,0,2]),(576,known_0005,![0,-1,0,2]),(578,known_0147,![0,-1,0,2]),(580,known_0006,![0,-1,0,2]),(582,known_0148,![0,-1,0,2]),(592,known_0302,![0,-1,0,2]),(608,known_0149,![0,-1,0,2]),(610,known_0150,![0,-1,0,2]),(612,known_0151,![0,-1,0,2]),(614,known_0152,![0,-1,0,2]),(768,known_0303,![0,-1,0,2]),(784,known_0304,![0,-1,0,2]),(832,known_0305,![0,-1,0,2]),(848,known_0306,![0,-1,0,2]),(1024,known_0003,![0,0,-1,2]),(1032,known_0004,![0,0,-1,2]),(1152,known_0005,![0,0,-1,2]),(1160,known_0006,![0,0,-1,2])]
  bad := [(3,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(5,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(9,.pair (0,![0,-1,0,2]) (0,![1,0,-1,1])),(10,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(12,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(18,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(20,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(33,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(65,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(129,.pair (0,![0,-1,0,2]) (2,![0,0,-1,2])),(130,.pair (1,![0,-1,0,2]) (2,![0,0,-1,2])),(132,.pair (1,![0,-1,0,2]) (2,![0,0,-1,2])),(144,.pair (2,![0,-1,0,2]) (2,![0,0,-1,2])),(160,.pair (2,![0,-1,0,2]) (2,![0,0,-1,2])),(192,.pair (2,![0,-1,0,2]) (2,![0,0,-1,2])),(258,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(260,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(264,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2])),(288,.common 340 ![0,-1,0,2]),(384,.pair (3,![0,-1,0,2]) (2,![0,0,-1,2])),(513,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(520,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2])),(560,.common 419 ![0,-1,0,2]),(640,.pair (3,![0,-1,0,2]) (2,![0,0,-1,2])),(1025,.pair (0,![0,-1,0,2]) (3,![0,0,-1,2])),(1026,.pair (1,![0,-1,0,2]) (3,![0,0,-1,2])),(1028,.pair (1,![0,-1,0,2]) (3,![0,0,-1,2])),(1040,.pair (2,![0,-1,0,2]) (3,![0,0,-1,2])),(1056,.pair (2,![0,-1,0,2]) (3,![0,0,-1,2])),(1088,.pair (2,![0,-1,0,2]) (3,![0,0,-1,2])),(1280,.pair (3,![0,-1,0,2]) (3,![0,0,-1,2])),(1536,.pair (3,![0,-1,0,2]) (3,![0,0,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 15721288165661696854312325185835871789994104845630246874728860319129640269249615297058041311027747189328814429481061313707908403270752316763425523892696953722281015762072333281855683116240444668957724945325846271031741785116596394595973603056650006923864237641423742784484913920349844672407868160359869661587784620071716053899624019949682172604121430
  badMasks := [3,5,9,10,12,18,20,33,65,129,130,132,144,160,192,258,260,264,288,384,513,520,560,640,1025,1026,1028,1040,1056,1088,1280,1536]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0851 : Classifier Table.row_0851.expanded where
  good := [(1,known_0012,![0,-1,0,2]),(2,known_0010,![0,0,-1,2]),(4,known_0007,![0,-1,0,2]),(8,known_0000,![0,0,-1,2]),(10,known_0293,![0,0,-1,2]),(16,known_0014,![0,-1,0,2]),(17,known_0015,![0,-1,0,2]),(18,known_0511,![0,-1,0,2]),(24,known_0805,![0,-1,0,2]),(26,known_0945,![0,-1,0,2]),(32,known_0008,![0,-1,0,2]),(34,known_0175,![0,-1,0,2]),(36,known_0009,![0,-1,0,2]),(40,known_0291,![0,-1,0,2]),(42,known_0294,![0,-1,0,2]),(48,known_0314,![0,-1,0,2]),(50,known_0946,![0,-1,0,2]),(56,known_0949,![0,-1,0,2]),(58,known_0951,![0,-1,0,2]),(64,known_0001,![0,0,-1,2]),(72,known_0002,![0,0,-1,2]),(128,known_0016,![0,-1,0,2]),(129,known_0017,![0,-1,0,2]),(144,known_0018,![0,-1,0,2]),(145,known_0019,![0,-1,0,2]),(256,known_0003,![0,0,-1,2]),(264,known_0004,![0,0,-1,2]),(320,known_0005,![0,0,-1,2]),(328,known_0006,![0,0,-1,2])]
  bad := [(3,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(5,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(6,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(9,.pair (0,![0,-1,0,2]) (0,![1,0,-1,1])),(12,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(20,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(33,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(65,.pair (0,![0,-1,0,2]) (2,![0,0,-1,2])),(66,.pair (2,![0,0,-1,2]) (0,![1,-1,-1,2])),(68,.pair (1,![0,-1,0,2]) (2,![0,0,-1,2])),(80,.pair (2,![0,-1,0,2]) (2,![0,0,-1,2])),(96,.pair (2,![0,-1,0,2]) (2,![0,0,-1,2])),(130,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2])),(132,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(136,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2])),(160,.common 340 ![0,-1,0,2]),(192,.pair (3,![0,-1,0,2]) (2,![0,0,-1,2])),(257,.pair (0,![0,-1,0,2]) (3,![0,0,-1,2])),(258,.pair (3,![0,0,-1,2]) (0,![1,-1,-1,2])),(260,.pair (1,![0,-1,0,2]) (3,![0,0,-1,2])),(272,.pair (2,![0,-1,0,2]) (3,![0,0,-1,2])),(288,.pair (2,![0,-1,0,2]) (3,![0,0,-1,2])),(384,.pair (3,![0,-1,0,2]) (3,![0,0,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 548948668231673891205279145419565155676752805392892554261583335712072726723767506562630186747495702
  badMasks := [3,5,6,9,12,20,33,65,66,68,80,96,130,132,136,160,192,257,258,260,272,288,384]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0852 : Classifier Table.row_0852.expanded where
  good := [(1,known_0012,![0,-1,0,2]),(2,known_0010,![0,0,-1,2]),(4,known_0000,![0,-1,0,2]),(8,known_0000,![0,0,-1,2]),(10,known_0293,![0,0,-1,2]),(16,known_0014,![0,-1,0,2]),(17,known_0015,![0,-1,0,2]),(18,known_0511,![0,-1,0,2]),(24,known_0805,![0,-1,0,2]),(26,known_0945,![0,-1,0,2]),(32,known_0001,![0,-1,0,2]),(34,known_0281,![0,-1,0,2]),(36,known_0002,![0,-1,0,2]),(40,known_0283,![0,-1,0,2]),(42,known_0295,![0,-1,0,2]),(48,known_0298,![0,-1,0,2]),(50,known_0947,![0,-1,0,2]),(56,known_0816,![0,-1,0,2]),(58,known_0952,![0,-1,0,2]),(64,known_0001,![0,0,-1,2]),(72,known_0002,![0,0,-1,2]),(128,known_0016,![0,-1,0,2]),(129,known_0017,![0,-1,0,2]),(144,known_0018,![0,-1,0,2]),(145,known_0019,![0,-1,0,2]),(160,known_0299,![0,-1,0,2]),(176,known_0300,![0,-1,0,2]),(256,known_0003,![0,-1,0,2]),(260,known_0004,![0,-1,0,2]),(272,known_0301,![0,-1,0,2]),(288,known_0005,![0,-1,0,2]),(292,known_0006,![0,-1,0,2]),(304,known_0302,![0,-1,0,2]),(384,known_0303,![0,-1,0,2]),(400,known_0304,![0,-1,0,2]),(416,known_0305,![0,-1,0,2]),(432,known_0306,![0,-1,0,2]),(512,known_0003,![0,0,-1,2]),(520,known_0004,![0,0,-1,2]),(576,known_0005,![0,0,-1,2]),(584,known_0006,![0,0,-1,2])]
  bad := [(3,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(5,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(6,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(9,.pair (0,![0,-1,0,2]) (0,![1,0,-1,1])),(12,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(20,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(33,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(65,.pair (0,![0,-1,0,2]) (2,![0,0,-1,2])),(66,.pair (2,![0,0,-1,2]) (0,![1,-1,-1,2])),(68,.pair (1,![0,-1,0,2]) (2,![0,0,-1,2])),(80,.pair (2,![0,-1,0,2]) (2,![0,0,-1,2])),(96,.pair (2,![0,-1,0,2]) (2,![0,0,-1,2])),(130,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2])),(132,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(136,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2])),(192,.pair (3,![0,-1,0,2]) (2,![0,0,-1,2])),(257,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(258,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2])),(264,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2])),(320,.pair (3,![0,-1,0,2]) (2,![0,0,-1,2])),(513,.pair (0,![0,-1,0,2]) (3,![0,0,-1,2])),(514,.pair (3,![0,0,-1,2]) (0,![1,-1,-1,2])),(516,.pair (1,![0,-1,0,2]) (3,![0,0,-1,2])),(528,.pair (2,![0,-1,0,2]) (3,![0,0,-1,2])),(544,.pair (2,![0,-1,0,2]) (3,![0,0,-1,2])),(640,.pair (3,![0,-1,0,2]) (3,![0,0,-1,2])),(768,.pair (3,![0,-1,0,2]) (3,![0,0,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 63563913178587865256994954540044575293619281154641193322069961453814925361479967808015465849637941427186217983013814670380225359883400141592916235289612933016747275993901106454
  badMasks := [3,5,6,9,12,20,33,65,66,68,80,96,130,132,136,192,257,258,264,320,513,514,516,528,544,640,768]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

def childFaces_0853 : Classifier Table.row_0853.expanded where
  good := [(1,known_0012,![0,-1,0,2]),(2,known_0010,![0,0,-1,2]),(4,known_0007,![0,-1,0,2]),(8,known_0000,![0,-1,0,2]),(12,known_0132,![0,-1,0,2]),(16,known_0000,![0,0,-1,2]),(18,known_0293,![0,0,-1,2]),(32,known_0014,![0,-1,0,2]),(33,known_0015,![0,-1,0,2]),(34,known_0511,![0,-1,0,2]),(48,known_0805,![0,-1,0,2]),(50,known_0945,![0,-1,0,2]),(64,known_0008,![0,-1,0,2]),(66,known_0175,![0,-1,0,2]),(68,known_0009,![0,-1,0,2]),(72,known_0133,![0,-1,0,2]),(76,known_0134,![0,-1,0,2]),(80,known_0291,![0,-1,0,2]),(82,known_0294,![0,-1,0,2]),(96,known_0314,![0,-1,0,2]),(98,known_0946,![0,-1,0,2]),(112,known_0949,![0,-1,0,2]),(114,known_0951,![0,-1,0,2]),(128,known_0001,![0,-1,0,2]),(130,known_0281,![0,-1,0,2]),(132,known_0135,![0,-1,0,2]),(136,known_0002,![0,-1,0,2]),(140,known_0136,![0,-1,0,2]),(144,known_0283,![0,-1,0,2]),(146,known_0295,![0,-1,0,2]),(160,known_0298,![0,-1,0,2]),(162,known_0947,![0,-1,0,2]),(176,known_0816,![0,-1,0,2]),(178,known_0952,![0,-1,0,2]),(192,known_0137,![0,-1,0,2]),(194,known_0282,![0,-1,0,2]),(196,known_0138,![0,-1,0,2]),(200,known_0139,![0,-1,0,2]),(204,known_0140,![0,-1,0,2]),(208,known_0292,![0,-1,0,2]),(210,known_0296,![0,-1,0,2]),(224,known_0316,![0,-1,0,2]),(226,known_0948,![0,-1,0,2]),(240,known_0950,![0,-1,0,2]),(242,known_0953,![0,-1,0,2]),(256,known_0001,![0,0,-1,2]),(272,known_0002,![0,0,-1,2]),(512,known_0016,![0,-1,0,2]),(513,known_0017,![0,-1,0,2]),(544,known_0018,![0,-1,0,2]),(545,known_0019,![0,-1,0,2]),(640,known_0299,![0,-1,0,2]),(672,known_0300,![0,-1,0,2]),(1024,known_0003,![0,-1,0,2]),(1028,known_0141,![0,-1,0,2]),(1032,known_0004,![0,-1,0,2]),(1036,known_0142,![0,-1,0,2]),(1056,known_0301,![0,-1,0,2]),(1088,known_0143,![0,-1,0,2]),(1092,known_0144,![0,-1,0,2]),(1096,known_0145,![0,-1,0,2]),(1100,known_0146,![0,-1,0,2]),(1152,known_0005,![0,-1,0,2]),(1156,known_0147,![0,-1,0,2]),(1160,known_0006,![0,-1,0,2]),(1164,known_0148,![0,-1,0,2]),(1184,known_0302,![0,-1,0,2]),(1216,known_0149,![0,-1,0,2]),(1220,known_0150,![0,-1,0,2]),(1224,known_0151,![0,-1,0,2]),(1228,known_0152,![0,-1,0,2]),(1536,known_0303,![0,-1,0,2]),(1568,known_0304,![0,-1,0,2]),(1664,known_0305,![0,-1,0,2]),(1696,known_0306,![0,-1,0,2]),(2048,known_0003,![0,0,-1,2]),(2064,known_0004,![0,0,-1,2]),(2304,known_0005,![0,0,-1,2]),(2320,known_0006,![0,0,-1,2])]
  bad := [(3,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(5,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(6,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(9,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(10,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(17,.pair (0,![0,-1,0,2]) (0,![1,0,-1,1])),(20,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(24,.pair (1,![0,-1,0,2]) (1,![0,0,-1,2])),(36,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(40,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(65,.pair (0,![0,-1,0,2]) (0,![1,-1,-1,2])),(129,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(257,.pair (0,![0,-1,0,2]) (2,![0,0,-1,2])),(258,.pair (2,![0,0,-1,2]) (0,![1,-1,-1,2])),(260,.pair (1,![0,-1,0,2]) (2,![0,0,-1,2])),(264,.pair (1,![0,-1,0,2]) (2,![0,0,-1,2])),(288,.pair (2,![0,-1,0,2]) (2,![0,0,-1,2])),(320,.pair (2,![0,-1,0,2]) (2,![0,0,-1,2])),(384,.pair (2,![0,-1,0,2]) (2,![0,0,-1,2])),(514,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2])),(516,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(520,.pair (1,![0,-1,0,2]) (1,![0,0,0,1])),(528,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2])),(576,.common 340 ![0,-1,0,2]),(768,.pair (3,![0,-1,0,2]) (2,![0,0,-1,2])),(1025,.pair (0,![0,-1,0,2]) (0,![1,-1,0,1])),(1026,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2])),(1040,.pair (3,![0,-1,0,2]) (1,![0,0,-1,2])),(1120,.common 419 ![0,-1,0,2]),(1280,.pair (3,![0,-1,0,2]) (2,![0,0,-1,2])),(2049,.pair (0,![0,-1,0,2]) (3,![0,0,-1,2])),(2050,.pair (3,![0,0,-1,2]) (0,![1,-1,-1,2])),(2052,.pair (1,![0,-1,0,2]) (3,![0,0,-1,2])),(2056,.pair (1,![0,-1,0,2]) (3,![0,0,-1,2])),(2080,.pair (2,![0,-1,0,2]) (3,![0,0,-1,2])),(2112,.pair (2,![0,-1,0,2]) (3,![0,0,-1,2])),(2176,.pair (2,![0,-1,0,2]) (3,![0,0,-1,2])),(2560,.pair (3,![0,-1,0,2]) (3,![0,0,-1,2])),(3072,.pair (3,![0,-1,0,2]) (3,![0,0,-1,2]))]
  good_correct := by decide +kernel
  bad_correct := by decide +kernel
  goodBits := 245242970118517748757101601158381039010289697307526739749411276625735291389801526983898260198568142766079420298647948541682202001085548536900486606400860665235023173773654553919253931062269175415469411043690166510216715541672918488481444173956322452885475582130742582317392814605680188510752614922677152537581023744950062063407432422630936361597432962420817238954257442312795215710026193884968318267500390140224606343066033834075622766651606227775145130220844215286853799328223816922696758940632379321293450178087928644323968897043228946624780931617944778245948432326727620676501484733998562792865981422507530419753545656402909117245847717814958736937408023556746386595953295953455030326076020953366
  badMasks := [3,5,6,9,10,17,20,24,36,40,65,129,257,258,260,264,288,320,384,514,516,520,528,576,768,1025,1026,1040,1120,1280,2049,2050,2052,2056,2080,2112,2176,2560,3072]
  goodBits_ok := by decide +kernel
  badMasks_ok := by decide +kernel
  complete := by decide +kernel

end RauzyN4.Coloured.Common.Cofaces.Faces.Finite

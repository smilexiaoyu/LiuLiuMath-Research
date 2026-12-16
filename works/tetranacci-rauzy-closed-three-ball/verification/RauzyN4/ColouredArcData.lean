import RauzyN4.BranchIntersections
import RauzyN4.CommonPointFiniteLists

/-! Finite arc constraints, all interpreted by later original-set proofs. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.ArcData
open Data FiniteData
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
abbrev ArcId := Fin 68
def arcId : ArcId → StateId := ![54,55,56,60,61,63,65,66,68,71,72,73,74,75,79,80,81,83,86,89,90,91,92,93,99,101,106,108,109,112,113,115,122,124,126,129,130,133,135,137,138,140,145,146,149,150,152,154,159,161,162,165,166,168,173,175,177,179,184,190,191,192,197,199,200,205,206,208]
def lastIndex : ArcId → Fin 3 := ![0,0,0,0,0,0,1,0,0,0,0,0,1,2,0,2,0,0,0,1,2,0,0,0,0,1,0,0,0,0,0,0,1,1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,2,1,0,1,0,0,0,0,0,0,1,0,1,0,0,1,1,0,0,1]
def arcRow : ArcId → Fin 3 → RowId := ![![92,92,92],![93,93,93],![94,94,94],![98,98,98],![99,99,99],![101,101,101],![105,106,106],![107,107,107],![110,110,110],![116,116,116],![120,120,120],![121,121,121],![122,126,126],![132,129,128],![136,136,136],![139,138,137],![140,140,140],![142,142,142],![145,145,145],![149,150,150],![158,156,152],![159,159,159],![160,160,160],![162,162,162],![169,169,169],![173,172,172],![178,178,178],![180,180,180],![181,181,181],![184,184,184],![185,185,185],![187,187,187],![195,194,194],![198,197,197],![201,201,201],![204,204,204],![205,205,205],![208,208,208],![210,210,210],![214,214,214],![216,215,215],![219,219,219],![224,224,224],![225,225,225],![228,228,228],![229,229,229],![231,231,231],![234,234,234],![241,240,239],![244,243,243],![245,245,245],![249,248,248],![251,251,251],![253,253,253],![258,258,258],![260,260,260],![263,263,263],![266,266,266],![271,272,272],![279,279,279],![281,280,280],![282,282,282],![287,287,287],![289,292,292],![294,295,295],![301,301,301],![303,303,303],![304,305,305]]
def target : ArcId → Fin 3 → ArcId := ![![11,11,11],![12,12,12],![13,13,13],![14,14,14],![15,15,15],![16,16,16],![17,39,39],![40,40,40],![41,41,41],![18,18,18],![58,58,58],![20,20,20],![21,43,43],![65,23,22],![44,44,44],![66,46,45],![24,24,24],![25,25,25],![47,47,47],![27,30,30],![59,31,28],![29,29,29],![60,60,60],![61,61,61],![33,33,33],![67,62,62],![48,48,48],![49,49,49],![50,50,50],![51,51,51],![52,52,52],![53,53,53],![63,54,54],![64,55,55],![0,0,0],![32,32,32],![26,26,26],![7,7,7],![19,19,19],![22,22,22],![64,55,55],![28,28,28],![26,26,26],![28,28,28],![50,50,50],![22,22,22],![23,23,23],![51,51,51],![66,46,45],![67,62,62],![51,51,51],![64,55,55],![60,60,60],![50,50,50],![22,22,22],![28,28,28],![35,35,35],![42,42,42],![31,59,59],![50,50,50],![67,62,62],![60,60,60],![45,45,45],![23,65,65],![31,59,59],![60,60,60],![65,65,65],![46,66,66]]
def reverse : ArcId → Fin 3 → Bool := ![![false,true,false],![false,true,false],![false,true,false],![false,true,false],![false,true,false],![false,true,false],![true,false,true],![false,true,false],![false,true,false],![false,true,false],![false,true,false],![false,true,false],![true,false,true],![false,true,false],![false,true,false],![false,true,false],![false,true,false],![false,true,false],![false,true,false],![true,false,true],![false,true,false],![false,true,false],![false,true,false],![false,true,false],![false,true,false],![true,false,true],![false,true,false],![false,true,false],![false,true,false],![false,true,false],![false,true,false],![false,true,false],![true,false,true],![true,false,true],![false,true,false],![false,true,false],![false,true,false],![false,true,false],![false,true,false],![false,true,false],![true,false,true],![false,true,false],![false,true,false],![false,true,false],![false,true,false],![false,true,false],![false,true,false],![false,true,false],![false,true,false],![true,false,true],![false,true,false],![true,false,true],![false,true,false],![false,true,false],![false,true,false],![false,true,false],![false,true,false],![false,true,false],![false,true,false],![false,true,false],![true,false,true],![false,true,false],![false,true,false],![false,true,false],![false,true,false],![false,true,false],![false,true,false],![false,true,false]]
def endpoint : ArcId → Fin 2 → Z4 := ![![![-2,-2,-2,1],![-1,-1,-1,-1]],![![-1,-1,-1,-1],![5,2,2,-1]],![![-3,-3,0,0],![-2,-2,-2,1]],![![-2,-2,1,-2],![5,2,2,-1]],![![-3,-3,0,0],![-2,-2,1,-2]],![![-5,-2,-2,-2],![-1,-1,-1,-1]],![![-2,-2,-2,1],![1,1,-2,1]],![![1,1,-2,1],![2,2,-1,-1]],![![-5,-2,-2,-2],![2,2,-1,-1]],![![1,1,1,-2],![5,2,2,-1]],![![-5,-2,-2,-2],![1,1,1,-2]],![![-2,-2,1,1],![-1,-1,-1,2]],![![-1,-1,-1,2],![2,2,-1,2]],![![-3,0,0,0],![-2,-2,1,1]],![![-2,1,-2,1],![2,2,-1,2]],![![-3,0,0,0],![-2,1,-2,1]],![![-2,-2,-2,1],![-1,-1,-1,2]],![![-3,-3,0,0],![-2,-2,1,1]],![![1,1,-2,1],![2,2,-1,2]],![![-2,-2,1,-2],![1,1,1,-2]],![![-2,1,1,-2],![-1,-1,2,-1]],![![-2,-2,1,-2],![-1,-1,2,-1]],![![-3,0,0,-3],![-2,1,1,-2]],![![-3,0,0,-3],![1,1,1,-2]],![![-2,-2,1,1],![-1,-1,2,-1]],![![-3,0,0,0],![-2,1,1,-2]],![![-3,0,-3,0],![-2,1,-2,-2]],![![-3,0,-3,0],![-2,1,-2,1]],![![-2,1,-2,-2],![-1,2,-1,-1]],![![-2,1,-2,1],![-1,2,-1,-1]],![![-3,0,-3,0],![1,1,-2,1]],![![-2,1,-2,-2],![2,2,-1,-1]],![![-3,0,0,-3],![-2,1,-2,-2]],![![-2,1,1,-2],![-1,2,-1,-1]],![![-2,-2,-2,-2],![-1,-1,-1,-1]],![![-3,-3,-3,0],![-2,-2,-2,-2]],![![-3,-3,-3,0],![-2,-2,-2,1]],![![4,1,1,-2],![5,2,2,-1]],![![-2,-2,-2,-2],![4,1,1,-2]],![![-3,-3,0,0],![1,-2,1,1]],![![1,-2,1,1],![2,-1,-1,2]],![![-2,-2,-2,1],![2,-1,-1,2]],![![-3,-3,0,-3],![-2,-2,1,-2]],![![-2,-2,1,-2],![2,-1,2,-1]],![![1,-2,1,-2],![2,-1,2,-1]],![![-3,-3,0,-3],![1,-2,1,-2]],![![-3,-3,0,-3],![4,1,1,-2]],![![1,-2,1,1],![2,-1,2,-1]],![![0,-3,0,0],![1,-2,-2,1]],![![0,-3,0,0],![1,-2,1,-2]],![![1,-2,-2,1],![2,-1,-1,-1]],![![1,-2,1,-2],![2,-1,-1,-1]],![![0,-3,0,0],![1,-2,1,1]],![![1,-2,-2,1],![2,-1,-1,2]],![![-3,-3,-3,0],![1,-2,-2,1]],![![-2,-2,-2,-2],![2,-1,-1,-1]],![![-6,-3,-3,-3],![-5,-2,-2,-2]],![![-6,-3,-3,-3],![-2,-2,-2,-2]],![![-2,-2,-2,1],![1,1,-2,1]],![![1,1,-2,-2],![2,2,-1,-1]],![![0,0,-3,0],![1,1,-2,-2]],![![0,0,-3,0],![1,1,-2,1]],![![-6,-3,-3,-3],![1,1,-2,-2]],![![-3,-3,-3,0],![0,0,-3,0]],![![-2,-2,-2,-2],![1,1,-2,-2]],![![0,0,0,-3],![1,1,1,-2]],![![0,0,0,-3],![4,1,1,-2]],![![-6,-3,-3,-3],![0,0,0,-3]]]
def weight : ArcId → ℕ := ![8,9,9,6,9,7,10,9,6,7,9,9,10,10,7,10,8,9,8,10,10,8,9,8,9,10,9,9,8,9,8,7,10,10,7,9,8,8,9,8,10,7,8,7,8,8,7,9,10,10,9,10,9,8,8,7,8,7,10,8,10,9,7,10,10,9,8,10]
def overlapId : ArcId → Fin 3 → Fin 3 → StateId := ![![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,217,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,374,0],![0,0,0],![0,0,0]],![![0,382,0],![0,0,263],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,298,0],![0,0,309],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,273,0],![0,0,0],![0,0,0]],![![0,233,0],![0,0,395],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,341,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,295,0],![0,0,0],![0,0,0]],![![0,296,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,296,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,298,0],![0,0,309],![0,0,0]],![![0,341,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,296,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,233,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,341,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,382,0],![0,0,0],![0,0,0]],![![0,233,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,0,0],![0,0,0],![0,0,0]],![![0,298,0],![0,0,0],![0,0,0]]]
def overlapShift : ArcId → Fin 3 → Fin 3 → Z4 := ![![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![-1,0,1,1],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![-1,0,0,2],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![-1,0,0,2]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![-1,0,0,2],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![-1,0,0,2],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,-1,1,1],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,-1,0,2],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,-1,0,2],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,-1,0,2],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]],![![![0,0,0,0],![0,0,-1,2],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,0,0,0],![0,0,0,0]]]]
def slotEnd (s : ArcId) (j : Fin 3) (k : Fin 2) : Fin 2 := if reverse s j then 1-k else k
def label (s : ArcId) (j : Fin 3) : Z4 := integerM (rowShift (arcRow s j))

def liveProp (s : ArcId) : Prop := rank (arcId s)=0
instance (s : ArcId) : Decidable (liveProp s) := by unfold liveProp; infer_instance
private theorem live_00 : liveProp 0 := by decide
private theorem live_01 : liveProp 1 := by decide
private theorem live_02 : liveProp 2 := by decide
private theorem live_03 : liveProp 3 := by decide
private theorem live_04 : liveProp 4 := by decide
private theorem live_05 : liveProp 5 := by decide
private theorem live_06 : liveProp 6 := by decide
private theorem live_07 : liveProp 7 := by decide
private theorem live_08 : liveProp 8 := by decide
private theorem live_09 : liveProp 9 := by decide
private theorem live_10 : liveProp 10 := by decide
private theorem live_11 : liveProp 11 := by decide
private theorem live_12 : liveProp 12 := by decide
private theorem live_13 : liveProp 13 := by decide
private theorem live_14 : liveProp 14 := by decide
private theorem live_15 : liveProp 15 := by decide
private theorem live_16 : liveProp 16 := by decide
private theorem live_17 : liveProp 17 := by decide
private theorem live_18 : liveProp 18 := by decide
private theorem live_19 : liveProp 19 := by decide
private theorem live_20 : liveProp 20 := by decide
private theorem live_21 : liveProp 21 := by decide
private theorem live_22 : liveProp 22 := by decide
private theorem live_23 : liveProp 23 := by decide
private theorem live_24 : liveProp 24 := by decide
private theorem live_25 : liveProp 25 := by decide
private theorem live_26 : liveProp 26 := by decide
private theorem live_27 : liveProp 27 := by decide
private theorem live_28 : liveProp 28 := by decide
private theorem live_29 : liveProp 29 := by decide
private theorem live_30 : liveProp 30 := by decide
private theorem live_31 : liveProp 31 := by decide
private theorem live_32 : liveProp 32 := by decide
private theorem live_33 : liveProp 33 := by decide
private theorem live_34 : liveProp 34 := by decide
private theorem live_35 : liveProp 35 := by decide
private theorem live_36 : liveProp 36 := by decide
private theorem live_37 : liveProp 37 := by decide
private theorem live_38 : liveProp 38 := by decide
private theorem live_39 : liveProp 39 := by decide
private theorem live_40 : liveProp 40 := by decide
private theorem live_41 : liveProp 41 := by decide
private theorem live_42 : liveProp 42 := by decide
private theorem live_43 : liveProp 43 := by decide
private theorem live_44 : liveProp 44 := by decide
private theorem live_45 : liveProp 45 := by decide
private theorem live_46 : liveProp 46 := by decide
private theorem live_47 : liveProp 47 := by decide
private theorem live_48 : liveProp 48 := by decide
private theorem live_49 : liveProp 49 := by decide
private theorem live_50 : liveProp 50 := by decide
private theorem live_51 : liveProp 51 := by decide
private theorem live_52 : liveProp 52 := by decide
private theorem live_53 : liveProp 53 := by decide
private theorem live_54 : liveProp 54 := by decide
private theorem live_55 : liveProp 55 := by decide
private theorem live_56 : liveProp 56 := by decide
private theorem live_57 : liveProp 57 := by decide
private theorem live_58 : liveProp 58 := by decide
private theorem live_59 : liveProp 59 := by decide
private theorem live_60 : liveProp 60 := by decide
private theorem live_61 : liveProp 61 := by decide
private theorem live_62 : liveProp 62 := by decide
private theorem live_63 : liveProp 63 := by decide
private theorem live_64 : liveProp 64 := by decide
private theorem live_65 : liveProp 65 := by decide
private theorem live_66 : liveProp 66 := by decide
private theorem live_67 : liveProp 67 := by decide
theorem live_checked (s : ArcId) : liveProp s := by
  fin_cases s
  · exact live_00
  · exact live_01
  · exact live_02
  · exact live_03
  · exact live_04
  · exact live_05
  · exact live_06
  · exact live_07
  · exact live_08
  · exact live_09
  · exact live_10
  · exact live_11
  · exact live_12
  · exact live_13
  · exact live_14
  · exact live_15
  · exact live_16
  · exact live_17
  · exact live_18
  · exact live_19
  · exact live_20
  · exact live_21
  · exact live_22
  · exact live_23
  · exact live_24
  · exact live_25
  · exact live_26
  · exact live_27
  · exact live_28
  · exact live_29
  · exact live_30
  · exact live_31
  · exact live_32
  · exact live_33
  · exact live_34
  · exact live_35
  · exact live_36
  · exact live_37
  · exact live_38
  · exact live_39
  · exact live_40
  · exact live_41
  · exact live_42
  · exact live_43
  · exact live_44
  · exact live_45
  · exact live_46
  · exact live_47
  · exact live_48
  · exact live_49
  · exact live_50
  · exact live_51
  · exact live_52
  · exact live_53
  · exact live_54
  · exact live_55
  · exact live_56
  · exact live_57
  · exact live_58
  · exact live_59
  · exact live_60
  · exact live_61
  · exact live_62
  · exact live_63
  · exact live_64
  · exact live_65
  · exact live_66
  · exact live_67
def end_neProp (s : ArcId) : Prop := endpoint s 0 ≠ endpoint s 1
instance (s : ArcId) : Decidable (end_neProp s) := by unfold end_neProp; infer_instance
private theorem end_ne_00 : end_neProp 0 := by decide
private theorem end_ne_01 : end_neProp 1 := by decide
private theorem end_ne_02 : end_neProp 2 := by decide
private theorem end_ne_03 : end_neProp 3 := by decide
private theorem end_ne_04 : end_neProp 4 := by decide
private theorem end_ne_05 : end_neProp 5 := by decide
private theorem end_ne_06 : end_neProp 6 := by decide
private theorem end_ne_07 : end_neProp 7 := by decide
private theorem end_ne_08 : end_neProp 8 := by decide
private theorem end_ne_09 : end_neProp 9 := by decide
private theorem end_ne_10 : end_neProp 10 := by decide
private theorem end_ne_11 : end_neProp 11 := by decide
private theorem end_ne_12 : end_neProp 12 := by decide
private theorem end_ne_13 : end_neProp 13 := by decide
private theorem end_ne_14 : end_neProp 14 := by decide
private theorem end_ne_15 : end_neProp 15 := by decide
private theorem end_ne_16 : end_neProp 16 := by decide
private theorem end_ne_17 : end_neProp 17 := by decide
private theorem end_ne_18 : end_neProp 18 := by decide
private theorem end_ne_19 : end_neProp 19 := by decide
private theorem end_ne_20 : end_neProp 20 := by decide
private theorem end_ne_21 : end_neProp 21 := by decide
private theorem end_ne_22 : end_neProp 22 := by decide
private theorem end_ne_23 : end_neProp 23 := by decide
private theorem end_ne_24 : end_neProp 24 := by decide
private theorem end_ne_25 : end_neProp 25 := by decide
private theorem end_ne_26 : end_neProp 26 := by decide
private theorem end_ne_27 : end_neProp 27 := by decide
private theorem end_ne_28 : end_neProp 28 := by decide
private theorem end_ne_29 : end_neProp 29 := by decide
private theorem end_ne_30 : end_neProp 30 := by decide
private theorem end_ne_31 : end_neProp 31 := by decide
private theorem end_ne_32 : end_neProp 32 := by decide
private theorem end_ne_33 : end_neProp 33 := by decide
private theorem end_ne_34 : end_neProp 34 := by decide
private theorem end_ne_35 : end_neProp 35 := by decide
private theorem end_ne_36 : end_neProp 36 := by decide
private theorem end_ne_37 : end_neProp 37 := by decide
private theorem end_ne_38 : end_neProp 38 := by decide
private theorem end_ne_39 : end_neProp 39 := by decide
private theorem end_ne_40 : end_neProp 40 := by decide
private theorem end_ne_41 : end_neProp 41 := by decide
private theorem end_ne_42 : end_neProp 42 := by decide
private theorem end_ne_43 : end_neProp 43 := by decide
private theorem end_ne_44 : end_neProp 44 := by decide
private theorem end_ne_45 : end_neProp 45 := by decide
private theorem end_ne_46 : end_neProp 46 := by decide
private theorem end_ne_47 : end_neProp 47 := by decide
private theorem end_ne_48 : end_neProp 48 := by decide
private theorem end_ne_49 : end_neProp 49 := by decide
private theorem end_ne_50 : end_neProp 50 := by decide
private theorem end_ne_51 : end_neProp 51 := by decide
private theorem end_ne_52 : end_neProp 52 := by decide
private theorem end_ne_53 : end_neProp 53 := by decide
private theorem end_ne_54 : end_neProp 54 := by decide
private theorem end_ne_55 : end_neProp 55 := by decide
private theorem end_ne_56 : end_neProp 56 := by decide
private theorem end_ne_57 : end_neProp 57 := by decide
private theorem end_ne_58 : end_neProp 58 := by decide
private theorem end_ne_59 : end_neProp 59 := by decide
private theorem end_ne_60 : end_neProp 60 := by decide
private theorem end_ne_61 : end_neProp 61 := by decide
private theorem end_ne_62 : end_neProp 62 := by decide
private theorem end_ne_63 : end_neProp 63 := by decide
private theorem end_ne_64 : end_neProp 64 := by decide
private theorem end_ne_65 : end_neProp 65 := by decide
private theorem end_ne_66 : end_neProp 66 := by decide
private theorem end_ne_67 : end_neProp 67 := by decide
theorem end_ne_checked (s : ArcId) : end_neProp s := by
  fin_cases s
  · exact end_ne_00
  · exact end_ne_01
  · exact end_ne_02
  · exact end_ne_03
  · exact end_ne_04
  · exact end_ne_05
  · exact end_ne_06
  · exact end_ne_07
  · exact end_ne_08
  · exact end_ne_09
  · exact end_ne_10
  · exact end_ne_11
  · exact end_ne_12
  · exact end_ne_13
  · exact end_ne_14
  · exact end_ne_15
  · exact end_ne_16
  · exact end_ne_17
  · exact end_ne_18
  · exact end_ne_19
  · exact end_ne_20
  · exact end_ne_21
  · exact end_ne_22
  · exact end_ne_23
  · exact end_ne_24
  · exact end_ne_25
  · exact end_ne_26
  · exact end_ne_27
  · exact end_ne_28
  · exact end_ne_29
  · exact end_ne_30
  · exact end_ne_31
  · exact end_ne_32
  · exact end_ne_33
  · exact end_ne_34
  · exact end_ne_35
  · exact end_ne_36
  · exact end_ne_37
  · exact end_ne_38
  · exact end_ne_39
  · exact end_ne_40
  · exact end_ne_41
  · exact end_ne_42
  · exact end_ne_43
  · exact end_ne_44
  · exact end_ne_45
  · exact end_ne_46
  · exact end_ne_47
  · exact end_ne_48
  · exact end_ne_49
  · exact end_ne_50
  · exact end_ne_51
  · exact end_ne_52
  · exact end_ne_53
  · exact end_ne_54
  · exact end_ne_55
  · exact end_ne_56
  · exact end_ne_57
  · exact end_ne_58
  · exact end_ne_59
  · exact end_ne_60
  · exact end_ne_61
  · exact end_ne_62
  · exact end_ne_63
  · exact end_ne_64
  · exact end_ne_65
  · exact end_ne_66
  · exact end_ne_67
def targetsProp (s : ArcId) : Prop := ∀ j : Fin 3,rowTarget (arcRow s j)=arcId (target s j)
instance (s : ArcId) : Decidable (targetsProp s) := by unfold targetsProp; infer_instance
private theorem targets_00 : targetsProp 0 := by decide
private theorem targets_01 : targetsProp 1 := by decide
private theorem targets_02 : targetsProp 2 := by decide
private theorem targets_03 : targetsProp 3 := by decide
private theorem targets_04 : targetsProp 4 := by decide
private theorem targets_05 : targetsProp 5 := by decide
private theorem targets_06 : targetsProp 6 := by decide
private theorem targets_07 : targetsProp 7 := by decide
private theorem targets_08 : targetsProp 8 := by decide
private theorem targets_09 : targetsProp 9 := by decide
private theorem targets_10 : targetsProp 10 := by decide
private theorem targets_11 : targetsProp 11 := by decide
private theorem targets_12 : targetsProp 12 := by decide
private theorem targets_13 : targetsProp 13 := by decide
private theorem targets_14 : targetsProp 14 := by decide
private theorem targets_15 : targetsProp 15 := by decide
private theorem targets_16 : targetsProp 16 := by decide
private theorem targets_17 : targetsProp 17 := by decide
private theorem targets_18 : targetsProp 18 := by decide
private theorem targets_19 : targetsProp 19 := by decide
private theorem targets_20 : targetsProp 20 := by decide
private theorem targets_21 : targetsProp 21 := by decide
private theorem targets_22 : targetsProp 22 := by decide
private theorem targets_23 : targetsProp 23 := by decide
private theorem targets_24 : targetsProp 24 := by decide
private theorem targets_25 : targetsProp 25 := by decide
private theorem targets_26 : targetsProp 26 := by decide
private theorem targets_27 : targetsProp 27 := by decide
private theorem targets_28 : targetsProp 28 := by decide
private theorem targets_29 : targetsProp 29 := by decide
private theorem targets_30 : targetsProp 30 := by decide
private theorem targets_31 : targetsProp 31 := by decide
private theorem targets_32 : targetsProp 32 := by decide
private theorem targets_33 : targetsProp 33 := by decide
private theorem targets_34 : targetsProp 34 := by decide
private theorem targets_35 : targetsProp 35 := by decide
private theorem targets_36 : targetsProp 36 := by decide
private theorem targets_37 : targetsProp 37 := by decide
private theorem targets_38 : targetsProp 38 := by decide
private theorem targets_39 : targetsProp 39 := by decide
private theorem targets_40 : targetsProp 40 := by decide
private theorem targets_41 : targetsProp 41 := by decide
private theorem targets_42 : targetsProp 42 := by decide
private theorem targets_43 : targetsProp 43 := by decide
private theorem targets_44 : targetsProp 44 := by decide
private theorem targets_45 : targetsProp 45 := by decide
private theorem targets_46 : targetsProp 46 := by decide
private theorem targets_47 : targetsProp 47 := by decide
private theorem targets_48 : targetsProp 48 := by decide
private theorem targets_49 : targetsProp 49 := by decide
private theorem targets_50 : targetsProp 50 := by decide
private theorem targets_51 : targetsProp 51 := by decide
private theorem targets_52 : targetsProp 52 := by decide
private theorem targets_53 : targetsProp 53 := by decide
private theorem targets_54 : targetsProp 54 := by decide
private theorem targets_55 : targetsProp 55 := by decide
private theorem targets_56 : targetsProp 56 := by decide
private theorem targets_57 : targetsProp 57 := by decide
private theorem targets_58 : targetsProp 58 := by decide
private theorem targets_59 : targetsProp 59 := by decide
private theorem targets_60 : targetsProp 60 := by decide
private theorem targets_61 : targetsProp 61 := by decide
private theorem targets_62 : targetsProp 62 := by decide
private theorem targets_63 : targetsProp 63 := by decide
private theorem targets_64 : targetsProp 64 := by decide
private theorem targets_65 : targetsProp 65 := by decide
private theorem targets_66 : targetsProp 66 := by decide
private theorem targets_67 : targetsProp 67 := by decide
theorem targets_checked (s : ArcId) : targetsProp s := by
  fin_cases s
  · exact targets_00
  · exact targets_01
  · exact targets_02
  · exact targets_03
  · exact targets_04
  · exact targets_05
  · exact targets_06
  · exact targets_07
  · exact targets_08
  · exact targets_09
  · exact targets_10
  · exact targets_11
  · exact targets_12
  · exact targets_13
  · exact targets_14
  · exact targets_15
  · exact targets_16
  · exact targets_17
  · exact targets_18
  · exact targets_19
  · exact targets_20
  · exact targets_21
  · exact targets_22
  · exact targets_23
  · exact targets_24
  · exact targets_25
  · exact targets_26
  · exact targets_27
  · exact targets_28
  · exact targets_29
  · exact targets_30
  · exact targets_31
  · exact targets_32
  · exact targets_33
  · exact targets_34
  · exact targets_35
  · exact targets_36
  · exact targets_37
  · exact targets_38
  · exact targets_39
  · exact targets_40
  · exact targets_41
  · exact targets_42
  · exact targets_43
  · exact targets_44
  · exact targets_45
  · exact targets_46
  · exact targets_47
  · exact targets_48
  · exact targets_49
  · exact targets_50
  · exact targets_51
  · exact targets_52
  · exact targets_53
  · exact targets_54
  · exact targets_55
  · exact targets_56
  · exact targets_57
  · exact targets_58
  · exact targets_59
  · exact targets_60
  · exact targets_61
  · exact targets_62
  · exact targets_63
  · exact targets_64
  · exact targets_65
  · exact targets_66
  · exact targets_67
def edgesProp (s : ArcId) : Prop := ∀ j : Fin 3,j.val ≤ (lastIndex s).val → arcRow s j ∈ outgoing (arcId s)
instance (s : ArcId) : Decidable (edgesProp s) := by unfold edgesProp; infer_instance
private theorem edges_00 : edgesProp 0 := by decide
private theorem edges_01 : edgesProp 1 := by decide
private theorem edges_02 : edgesProp 2 := by decide
private theorem edges_03 : edgesProp 3 := by decide
private theorem edges_04 : edgesProp 4 := by decide
private theorem edges_05 : edgesProp 5 := by decide
private theorem edges_06 : edgesProp 6 := by decide
private theorem edges_07 : edgesProp 7 := by decide
private theorem edges_08 : edgesProp 8 := by decide
private theorem edges_09 : edgesProp 9 := by decide
private theorem edges_10 : edgesProp 10 := by decide
private theorem edges_11 : edgesProp 11 := by decide
private theorem edges_12 : edgesProp 12 := by decide
private theorem edges_13 : edgesProp 13 := by decide
private theorem edges_14 : edgesProp 14 := by decide
private theorem edges_15 : edgesProp 15 := by decide
private theorem edges_16 : edgesProp 16 := by decide
private theorem edges_17 : edgesProp 17 := by decide
private theorem edges_18 : edgesProp 18 := by decide
private theorem edges_19 : edgesProp 19 := by decide
private theorem edges_20 : edgesProp 20 := by decide
private theorem edges_21 : edgesProp 21 := by decide
private theorem edges_22 : edgesProp 22 := by decide
private theorem edges_23 : edgesProp 23 := by decide
private theorem edges_24 : edgesProp 24 := by decide
private theorem edges_25 : edgesProp 25 := by decide
private theorem edges_26 : edgesProp 26 := by decide
private theorem edges_27 : edgesProp 27 := by decide
private theorem edges_28 : edgesProp 28 := by decide
private theorem edges_29 : edgesProp 29 := by decide
private theorem edges_30 : edgesProp 30 := by decide
private theorem edges_31 : edgesProp 31 := by decide
private theorem edges_32 : edgesProp 32 := by decide
private theorem edges_33 : edgesProp 33 := by decide
private theorem edges_34 : edgesProp 34 := by decide
private theorem edges_35 : edgesProp 35 := by decide
private theorem edges_36 : edgesProp 36 := by decide
private theorem edges_37 : edgesProp 37 := by decide
private theorem edges_38 : edgesProp 38 := by decide
private theorem edges_39 : edgesProp 39 := by decide
private theorem edges_40 : edgesProp 40 := by decide
private theorem edges_41 : edgesProp 41 := by decide
private theorem edges_42 : edgesProp 42 := by decide
private theorem edges_43 : edgesProp 43 := by decide
private theorem edges_44 : edgesProp 44 := by decide
private theorem edges_45 : edgesProp 45 := by decide
private theorem edges_46 : edgesProp 46 := by decide
private theorem edges_47 : edgesProp 47 := by decide
private theorem edges_48 : edgesProp 48 := by decide
private theorem edges_49 : edgesProp 49 := by decide
private theorem edges_50 : edgesProp 50 := by decide
private theorem edges_51 : edgesProp 51 := by decide
private theorem edges_52 : edgesProp 52 := by decide
private theorem edges_53 : edgesProp 53 := by decide
private theorem edges_54 : edgesProp 54 := by decide
private theorem edges_55 : edgesProp 55 := by decide
private theorem edges_56 : edgesProp 56 := by decide
private theorem edges_57 : edgesProp 57 := by decide
private theorem edges_58 : edgesProp 58 := by decide
private theorem edges_59 : edgesProp 59 := by decide
private theorem edges_60 : edgesProp 60 := by decide
private theorem edges_61 : edgesProp 61 := by decide
private theorem edges_62 : edgesProp 62 := by decide
private theorem edges_63 : edgesProp 63 := by decide
private theorem edges_64 : edgesProp 64 := by decide
private theorem edges_65 : edgesProp 65 := by decide
private theorem edges_66 : edgesProp 66 := by decide
private theorem edges_67 : edgesProp 67 := by decide
theorem edges_checked (s : ArcId) : edgesProp s := by
  fin_cases s
  · exact edges_00
  · exact edges_01
  · exact edges_02
  · exact edges_03
  · exact edges_04
  · exact edges_05
  · exact edges_06
  · exact edges_07
  · exact edges_08
  · exact edges_09
  · exact edges_10
  · exact edges_11
  · exact edges_12
  · exact edges_13
  · exact edges_14
  · exact edges_15
  · exact edges_16
  · exact edges_17
  · exact edges_18
  · exact edges_19
  · exact edges_20
  · exact edges_21
  · exact edges_22
  · exact edges_23
  · exact edges_24
  · exact edges_25
  · exact edges_26
  · exact edges_27
  · exact edges_28
  · exact edges_29
  · exact edges_30
  · exact edges_31
  · exact edges_32
  · exact edges_33
  · exact edges_34
  · exact edges_35
  · exact edges_36
  · exact edges_37
  · exact edges_38
  · exact edges_39
  · exact edges_40
  · exact edges_41
  · exact edges_42
  · exact edges_43
  · exact edges_44
  · exact edges_45
  · exact edges_46
  · exact edges_47
  · exact edges_48
  · exact edges_49
  · exact edges_50
  · exact edges_51
  · exact edges_52
  · exact edges_53
  · exact edges_54
  · exact edges_55
  · exact edges_56
  · exact edges_57
  · exact edges_58
  · exact edges_59
  · exact edges_60
  · exact edges_61
  · exact edges_62
  · exact edges_63
  · exact edges_64
  · exact edges_65
  · exact edges_66
  · exact edges_67
def firstProp (s : ArcId) : Prop := endpoint s 0=(3:ℤ) • label s 0+integerM (endpoint (target s 0) (slotEnd s 0 0))
instance (s : ArcId) : Decidable (firstProp s) := by unfold firstProp; infer_instance
private theorem first_00 : firstProp 0 := by decide
private theorem first_01 : firstProp 1 := by decide
private theorem first_02 : firstProp 2 := by decide
private theorem first_03 : firstProp 3 := by decide
private theorem first_04 : firstProp 4 := by decide
private theorem first_05 : firstProp 5 := by decide
private theorem first_06 : firstProp 6 := by decide
private theorem first_07 : firstProp 7 := by decide
private theorem first_08 : firstProp 8 := by decide
private theorem first_09 : firstProp 9 := by decide
private theorem first_10 : firstProp 10 := by decide
private theorem first_11 : firstProp 11 := by decide
private theorem first_12 : firstProp 12 := by decide
private theorem first_13 : firstProp 13 := by decide
private theorem first_14 : firstProp 14 := by decide
private theorem first_15 : firstProp 15 := by decide
private theorem first_16 : firstProp 16 := by decide
private theorem first_17 : firstProp 17 := by decide
private theorem first_18 : firstProp 18 := by decide
private theorem first_19 : firstProp 19 := by decide
private theorem first_20 : firstProp 20 := by decide
private theorem first_21 : firstProp 21 := by decide
private theorem first_22 : firstProp 22 := by decide
private theorem first_23 : firstProp 23 := by decide
private theorem first_24 : firstProp 24 := by decide
private theorem first_25 : firstProp 25 := by decide
private theorem first_26 : firstProp 26 := by decide
private theorem first_27 : firstProp 27 := by decide
private theorem first_28 : firstProp 28 := by decide
private theorem first_29 : firstProp 29 := by decide
private theorem first_30 : firstProp 30 := by decide
private theorem first_31 : firstProp 31 := by decide
private theorem first_32 : firstProp 32 := by decide
private theorem first_33 : firstProp 33 := by decide
private theorem first_34 : firstProp 34 := by decide
private theorem first_35 : firstProp 35 := by decide
private theorem first_36 : firstProp 36 := by decide
private theorem first_37 : firstProp 37 := by decide
private theorem first_38 : firstProp 38 := by decide
private theorem first_39 : firstProp 39 := by decide
private theorem first_40 : firstProp 40 := by decide
private theorem first_41 : firstProp 41 := by decide
private theorem first_42 : firstProp 42 := by decide
private theorem first_43 : firstProp 43 := by decide
private theorem first_44 : firstProp 44 := by decide
private theorem first_45 : firstProp 45 := by decide
private theorem first_46 : firstProp 46 := by decide
private theorem first_47 : firstProp 47 := by decide
private theorem first_48 : firstProp 48 := by decide
private theorem first_49 : firstProp 49 := by decide
private theorem first_50 : firstProp 50 := by decide
private theorem first_51 : firstProp 51 := by decide
private theorem first_52 : firstProp 52 := by decide
private theorem first_53 : firstProp 53 := by decide
private theorem first_54 : firstProp 54 := by decide
private theorem first_55 : firstProp 55 := by decide
private theorem first_56 : firstProp 56 := by decide
private theorem first_57 : firstProp 57 := by decide
private theorem first_58 : firstProp 58 := by decide
private theorem first_59 : firstProp 59 := by decide
private theorem first_60 : firstProp 60 := by decide
private theorem first_61 : firstProp 61 := by decide
private theorem first_62 : firstProp 62 := by decide
private theorem first_63 : firstProp 63 := by decide
private theorem first_64 : firstProp 64 := by decide
private theorem first_65 : firstProp 65 := by decide
private theorem first_66 : firstProp 66 := by decide
private theorem first_67 : firstProp 67 := by decide
theorem first_checked (s : ArcId) : firstProp s := by
  fin_cases s
  · exact first_00
  · exact first_01
  · exact first_02
  · exact first_03
  · exact first_04
  · exact first_05
  · exact first_06
  · exact first_07
  · exact first_08
  · exact first_09
  · exact first_10
  · exact first_11
  · exact first_12
  · exact first_13
  · exact first_14
  · exact first_15
  · exact first_16
  · exact first_17
  · exact first_18
  · exact first_19
  · exact first_20
  · exact first_21
  · exact first_22
  · exact first_23
  · exact first_24
  · exact first_25
  · exact first_26
  · exact first_27
  · exact first_28
  · exact first_29
  · exact first_30
  · exact first_31
  · exact first_32
  · exact first_33
  · exact first_34
  · exact first_35
  · exact first_36
  · exact first_37
  · exact first_38
  · exact first_39
  · exact first_40
  · exact first_41
  · exact first_42
  · exact first_43
  · exact first_44
  · exact first_45
  · exact first_46
  · exact first_47
  · exact first_48
  · exact first_49
  · exact first_50
  · exact first_51
  · exact first_52
  · exact first_53
  · exact first_54
  · exact first_55
  · exact first_56
  · exact first_57
  · exact first_58
  · exact first_59
  · exact first_60
  · exact first_61
  · exact first_62
  · exact first_63
  · exact first_64
  · exact first_65
  · exact first_66
  · exact first_67
def lastProp (s : ArcId) : Prop := endpoint s 1=(3:ℤ) • label s (lastIndex s)+integerM (endpoint (target s (lastIndex s)) (slotEnd s (lastIndex s) 1))
instance (s : ArcId) : Decidable (lastProp s) := by unfold lastProp; infer_instance
private theorem last_00 : lastProp 0 := by decide
private theorem last_01 : lastProp 1 := by decide
private theorem last_02 : lastProp 2 := by decide
private theorem last_03 : lastProp 3 := by decide
private theorem last_04 : lastProp 4 := by decide
private theorem last_05 : lastProp 5 := by decide
private theorem last_06 : lastProp 6 := by decide
private theorem last_07 : lastProp 7 := by decide
private theorem last_08 : lastProp 8 := by decide
private theorem last_09 : lastProp 9 := by decide
private theorem last_10 : lastProp 10 := by decide
private theorem last_11 : lastProp 11 := by decide
private theorem last_12 : lastProp 12 := by decide
private theorem last_13 : lastProp 13 := by decide
private theorem last_14 : lastProp 14 := by decide
private theorem last_15 : lastProp 15 := by decide
private theorem last_16 : lastProp 16 := by decide
private theorem last_17 : lastProp 17 := by decide
private theorem last_18 : lastProp 18 := by decide
private theorem last_19 : lastProp 19 := by decide
private theorem last_20 : lastProp 20 := by decide
private theorem last_21 : lastProp 21 := by decide
private theorem last_22 : lastProp 22 := by decide
private theorem last_23 : lastProp 23 := by decide
private theorem last_24 : lastProp 24 := by decide
private theorem last_25 : lastProp 25 := by decide
private theorem last_26 : lastProp 26 := by decide
private theorem last_27 : lastProp 27 := by decide
private theorem last_28 : lastProp 28 := by decide
private theorem last_29 : lastProp 29 := by decide
private theorem last_30 : lastProp 30 := by decide
private theorem last_31 : lastProp 31 := by decide
private theorem last_32 : lastProp 32 := by decide
private theorem last_33 : lastProp 33 := by decide
private theorem last_34 : lastProp 34 := by decide
private theorem last_35 : lastProp 35 := by decide
private theorem last_36 : lastProp 36 := by decide
private theorem last_37 : lastProp 37 := by decide
private theorem last_38 : lastProp 38 := by decide
private theorem last_39 : lastProp 39 := by decide
private theorem last_40 : lastProp 40 := by decide
private theorem last_41 : lastProp 41 := by decide
private theorem last_42 : lastProp 42 := by decide
private theorem last_43 : lastProp 43 := by decide
private theorem last_44 : lastProp 44 := by decide
private theorem last_45 : lastProp 45 := by decide
private theorem last_46 : lastProp 46 := by decide
private theorem last_47 : lastProp 47 := by decide
private theorem last_48 : lastProp 48 := by decide
private theorem last_49 : lastProp 49 := by decide
private theorem last_50 : lastProp 50 := by decide
private theorem last_51 : lastProp 51 := by decide
private theorem last_52 : lastProp 52 := by decide
private theorem last_53 : lastProp 53 := by decide
private theorem last_54 : lastProp 54 := by decide
private theorem last_55 : lastProp 55 := by decide
private theorem last_56 : lastProp 56 := by decide
private theorem last_57 : lastProp 57 := by decide
private theorem last_58 : lastProp 58 := by decide
private theorem last_59 : lastProp 59 := by decide
private theorem last_60 : lastProp 60 := by decide
private theorem last_61 : lastProp 61 := by decide
private theorem last_62 : lastProp 62 := by decide
private theorem last_63 : lastProp 63 := by decide
private theorem last_64 : lastProp 64 := by decide
private theorem last_65 : lastProp 65 := by decide
private theorem last_66 : lastProp 66 := by decide
private theorem last_67 : lastProp 67 := by decide
theorem last_checked (s : ArcId) : lastProp s := by
  fin_cases s
  · exact last_00
  · exact last_01
  · exact last_02
  · exact last_03
  · exact last_04
  · exact last_05
  · exact last_06
  · exact last_07
  · exact last_08
  · exact last_09
  · exact last_10
  · exact last_11
  · exact last_12
  · exact last_13
  · exact last_14
  · exact last_15
  · exact last_16
  · exact last_17
  · exact last_18
  · exact last_19
  · exact last_20
  · exact last_21
  · exact last_22
  · exact last_23
  · exact last_24
  · exact last_25
  · exact last_26
  · exact last_27
  · exact last_28
  · exact last_29
  · exact last_30
  · exact last_31
  · exact last_32
  · exact last_33
  · exact last_34
  · exact last_35
  · exact last_36
  · exact last_37
  · exact last_38
  · exact last_39
  · exact last_40
  · exact last_41
  · exact last_42
  · exact last_43
  · exact last_44
  · exact last_45
  · exact last_46
  · exact last_47
  · exact last_48
  · exact last_49
  · exact last_50
  · exact last_51
  · exact last_52
  · exact last_53
  · exact last_54
  · exact last_55
  · exact last_56
  · exact last_57
  · exact last_58
  · exact last_59
  · exact last_60
  · exact last_61
  · exact last_62
  · exact last_63
  · exact last_64
  · exact last_65
  · exact last_66
  · exact last_67
def seamsProp (s : ArcId) : Prop := ∀ j : Fin 2,(3:ℤ) • label s j.castSucc+integerM (endpoint (target s j.castSucc) (slotEnd s j.castSucc 1))=(3:ℤ) • label s j.succ+integerM (endpoint (target s j.succ) (slotEnd s j.succ 0))
instance (s : ArcId) : Decidable (seamsProp s) := by unfold seamsProp; infer_instance
private theorem seams_00 : seamsProp 0 := by decide
private theorem seams_01 : seamsProp 1 := by decide
private theorem seams_02 : seamsProp 2 := by decide
private theorem seams_03 : seamsProp 3 := by decide
private theorem seams_04 : seamsProp 4 := by decide
private theorem seams_05 : seamsProp 5 := by decide
private theorem seams_06 : seamsProp 6 := by decide
private theorem seams_07 : seamsProp 7 := by decide
private theorem seams_08 : seamsProp 8 := by decide
private theorem seams_09 : seamsProp 9 := by decide
private theorem seams_10 : seamsProp 10 := by decide
private theorem seams_11 : seamsProp 11 := by decide
private theorem seams_12 : seamsProp 12 := by decide
private theorem seams_13 : seamsProp 13 := by decide
private theorem seams_14 : seamsProp 14 := by decide
private theorem seams_15 : seamsProp 15 := by decide
private theorem seams_16 : seamsProp 16 := by decide
private theorem seams_17 : seamsProp 17 := by decide
private theorem seams_18 : seamsProp 18 := by decide
private theorem seams_19 : seamsProp 19 := by decide
private theorem seams_20 : seamsProp 20 := by decide
private theorem seams_21 : seamsProp 21 := by decide
private theorem seams_22 : seamsProp 22 := by decide
private theorem seams_23 : seamsProp 23 := by decide
private theorem seams_24 : seamsProp 24 := by decide
private theorem seams_25 : seamsProp 25 := by decide
private theorem seams_26 : seamsProp 26 := by decide
private theorem seams_27 : seamsProp 27 := by decide
private theorem seams_28 : seamsProp 28 := by decide
private theorem seams_29 : seamsProp 29 := by decide
private theorem seams_30 : seamsProp 30 := by decide
private theorem seams_31 : seamsProp 31 := by decide
private theorem seams_32 : seamsProp 32 := by decide
private theorem seams_33 : seamsProp 33 := by decide
private theorem seams_34 : seamsProp 34 := by decide
private theorem seams_35 : seamsProp 35 := by decide
private theorem seams_36 : seamsProp 36 := by decide
private theorem seams_37 : seamsProp 37 := by decide
private theorem seams_38 : seamsProp 38 := by decide
private theorem seams_39 : seamsProp 39 := by decide
private theorem seams_40 : seamsProp 40 := by decide
private theorem seams_41 : seamsProp 41 := by decide
private theorem seams_42 : seamsProp 42 := by decide
private theorem seams_43 : seamsProp 43 := by decide
private theorem seams_44 : seamsProp 44 := by decide
private theorem seams_45 : seamsProp 45 := by decide
private theorem seams_46 : seamsProp 46 := by decide
private theorem seams_47 : seamsProp 47 := by decide
private theorem seams_48 : seamsProp 48 := by decide
private theorem seams_49 : seamsProp 49 := by decide
private theorem seams_50 : seamsProp 50 := by decide
private theorem seams_51 : seamsProp 51 := by decide
private theorem seams_52 : seamsProp 52 := by decide
private theorem seams_53 : seamsProp 53 := by decide
private theorem seams_54 : seamsProp 54 := by decide
private theorem seams_55 : seamsProp 55 := by decide
private theorem seams_56 : seamsProp 56 := by decide
private theorem seams_57 : seamsProp 57 := by decide
private theorem seams_58 : seamsProp 58 := by decide
private theorem seams_59 : seamsProp 59 := by decide
private theorem seams_60 : seamsProp 60 := by decide
private theorem seams_61 : seamsProp 61 := by decide
private theorem seams_62 : seamsProp 62 := by decide
private theorem seams_63 : seamsProp 63 := by decide
private theorem seams_64 : seamsProp 64 := by decide
private theorem seams_65 : seamsProp 65 := by decide
private theorem seams_66 : seamsProp 66 := by decide
private theorem seams_67 : seamsProp 67 := by decide
theorem seams_checked (s : ArcId) : seamsProp s := by
  fin_cases s
  · exact seams_00
  · exact seams_01
  · exact seams_02
  · exact seams_03
  · exact seams_04
  · exact seams_05
  · exact seams_06
  · exact seams_07
  · exact seams_08
  · exact seams_09
  · exact seams_10
  · exact seams_11
  · exact seams_12
  · exact seams_13
  · exact seams_14
  · exact seams_15
  · exact seams_16
  · exact seams_17
  · exact seams_18
  · exact seams_19
  · exact seams_20
  · exact seams_21
  · exact seams_22
  · exact seams_23
  · exact seams_24
  · exact seams_25
  · exact seams_26
  · exact seams_27
  · exact seams_28
  · exact seams_29
  · exact seams_30
  · exact seams_31
  · exact seams_32
  · exact seams_33
  · exact seams_34
  · exact seams_35
  · exact seams_36
  · exact seams_37
  · exact seams_38
  · exact seams_39
  · exact seams_40
  · exact seams_41
  · exact seams_42
  · exact seams_43
  · exact seams_44
  · exact seams_45
  · exact seams_46
  · exact seams_47
  · exact seams_48
  · exact seams_49
  · exact seams_50
  · exact seams_51
  · exact seams_52
  · exact seams_53
  · exact seams_54
  · exact seams_55
  · exact seams_56
  · exact seams_57
  · exact seams_58
  · exact seams_59
  · exact seams_60
  · exact seams_61
  · exact seams_62
  · exact seams_63
  · exact seams_64
  · exact seams_65
  · exact seams_66
  · exact seams_67
def weight_boundsProp (s : ArcId) : Prop := 6 ≤ weight s ∧ weight s ≤ 10
instance (s : ArcId) : Decidable (weight_boundsProp s) := by unfold weight_boundsProp; infer_instance
private theorem weight_bounds_00 : weight_boundsProp 0 := by decide
private theorem weight_bounds_01 : weight_boundsProp 1 := by decide
private theorem weight_bounds_02 : weight_boundsProp 2 := by decide
private theorem weight_bounds_03 : weight_boundsProp 3 := by decide
private theorem weight_bounds_04 : weight_boundsProp 4 := by decide
private theorem weight_bounds_05 : weight_boundsProp 5 := by decide
private theorem weight_bounds_06 : weight_boundsProp 6 := by decide
private theorem weight_bounds_07 : weight_boundsProp 7 := by decide
private theorem weight_bounds_08 : weight_boundsProp 8 := by decide
private theorem weight_bounds_09 : weight_boundsProp 9 := by decide
private theorem weight_bounds_10 : weight_boundsProp 10 := by decide
private theorem weight_bounds_11 : weight_boundsProp 11 := by decide
private theorem weight_bounds_12 : weight_boundsProp 12 := by decide
private theorem weight_bounds_13 : weight_boundsProp 13 := by decide
private theorem weight_bounds_14 : weight_boundsProp 14 := by decide
private theorem weight_bounds_15 : weight_boundsProp 15 := by decide
private theorem weight_bounds_16 : weight_boundsProp 16 := by decide
private theorem weight_bounds_17 : weight_boundsProp 17 := by decide
private theorem weight_bounds_18 : weight_boundsProp 18 := by decide
private theorem weight_bounds_19 : weight_boundsProp 19 := by decide
private theorem weight_bounds_20 : weight_boundsProp 20 := by decide
private theorem weight_bounds_21 : weight_boundsProp 21 := by decide
private theorem weight_bounds_22 : weight_boundsProp 22 := by decide
private theorem weight_bounds_23 : weight_boundsProp 23 := by decide
private theorem weight_bounds_24 : weight_boundsProp 24 := by decide
private theorem weight_bounds_25 : weight_boundsProp 25 := by decide
private theorem weight_bounds_26 : weight_boundsProp 26 := by decide
private theorem weight_bounds_27 : weight_boundsProp 27 := by decide
private theorem weight_bounds_28 : weight_boundsProp 28 := by decide
private theorem weight_bounds_29 : weight_boundsProp 29 := by decide
private theorem weight_bounds_30 : weight_boundsProp 30 := by decide
private theorem weight_bounds_31 : weight_boundsProp 31 := by decide
private theorem weight_bounds_32 : weight_boundsProp 32 := by decide
private theorem weight_bounds_33 : weight_boundsProp 33 := by decide
private theorem weight_bounds_34 : weight_boundsProp 34 := by decide
private theorem weight_bounds_35 : weight_boundsProp 35 := by decide
private theorem weight_bounds_36 : weight_boundsProp 36 := by decide
private theorem weight_bounds_37 : weight_boundsProp 37 := by decide
private theorem weight_bounds_38 : weight_boundsProp 38 := by decide
private theorem weight_bounds_39 : weight_boundsProp 39 := by decide
private theorem weight_bounds_40 : weight_boundsProp 40 := by decide
private theorem weight_bounds_41 : weight_boundsProp 41 := by decide
private theorem weight_bounds_42 : weight_boundsProp 42 := by decide
private theorem weight_bounds_43 : weight_boundsProp 43 := by decide
private theorem weight_bounds_44 : weight_boundsProp 44 := by decide
private theorem weight_bounds_45 : weight_boundsProp 45 := by decide
private theorem weight_bounds_46 : weight_boundsProp 46 := by decide
private theorem weight_bounds_47 : weight_boundsProp 47 := by decide
private theorem weight_bounds_48 : weight_boundsProp 48 := by decide
private theorem weight_bounds_49 : weight_boundsProp 49 := by decide
private theorem weight_bounds_50 : weight_boundsProp 50 := by decide
private theorem weight_bounds_51 : weight_boundsProp 51 := by decide
private theorem weight_bounds_52 : weight_boundsProp 52 := by decide
private theorem weight_bounds_53 : weight_boundsProp 53 := by decide
private theorem weight_bounds_54 : weight_boundsProp 54 := by decide
private theorem weight_bounds_55 : weight_boundsProp 55 := by decide
private theorem weight_bounds_56 : weight_boundsProp 56 := by decide
private theorem weight_bounds_57 : weight_boundsProp 57 := by decide
private theorem weight_bounds_58 : weight_boundsProp 58 := by decide
private theorem weight_bounds_59 : weight_boundsProp 59 := by decide
private theorem weight_bounds_60 : weight_boundsProp 60 := by decide
private theorem weight_bounds_61 : weight_boundsProp 61 := by decide
private theorem weight_bounds_62 : weight_boundsProp 62 := by decide
private theorem weight_bounds_63 : weight_boundsProp 63 := by decide
private theorem weight_bounds_64 : weight_boundsProp 64 := by decide
private theorem weight_bounds_65 : weight_boundsProp 65 := by decide
private theorem weight_bounds_66 : weight_boundsProp 66 := by decide
private theorem weight_bounds_67 : weight_boundsProp 67 := by decide
theorem weight_bounds_checked (s : ArcId) : weight_boundsProp s := by
  fin_cases s
  · exact weight_bounds_00
  · exact weight_bounds_01
  · exact weight_bounds_02
  · exact weight_bounds_03
  · exact weight_bounds_04
  · exact weight_bounds_05
  · exact weight_bounds_06
  · exact weight_bounds_07
  · exact weight_bounds_08
  · exact weight_bounds_09
  · exact weight_bounds_10
  · exact weight_bounds_11
  · exact weight_bounds_12
  · exact weight_bounds_13
  · exact weight_bounds_14
  · exact weight_bounds_15
  · exact weight_bounds_16
  · exact weight_bounds_17
  · exact weight_bounds_18
  · exact weight_bounds_19
  · exact weight_bounds_20
  · exact weight_bounds_21
  · exact weight_bounds_22
  · exact weight_bounds_23
  · exact weight_bounds_24
  · exact weight_bounds_25
  · exact weight_bounds_26
  · exact weight_bounds_27
  · exact weight_bounds_28
  · exact weight_bounds_29
  · exact weight_bounds_30
  · exact weight_bounds_31
  · exact weight_bounds_32
  · exact weight_bounds_33
  · exact weight_bounds_34
  · exact weight_bounds_35
  · exact weight_bounds_36
  · exact weight_bounds_37
  · exact weight_bounds_38
  · exact weight_bounds_39
  · exact weight_bounds_40
  · exact weight_bounds_41
  · exact weight_bounds_42
  · exact weight_bounds_43
  · exact weight_bounds_44
  · exact weight_bounds_45
  · exact weight_bounds_46
  · exact weight_bounds_47
  · exact weight_bounds_48
  · exact weight_bounds_49
  · exact weight_bounds_50
  · exact weight_bounds_51
  · exact weight_bounds_52
  · exact weight_bounds_53
  · exact weight_bounds_54
  · exact weight_bounds_55
  · exact weight_bounds_56
  · exact weight_bounds_57
  · exact weight_bounds_58
  · exact weight_bounds_59
  · exact weight_bounds_60
  · exact weight_bounds_61
  · exact weight_bounds_62
  · exact weight_bounds_63
  · exact weight_bounds_64
  · exact weight_bounds_65
  · exact weight_bounds_66
  · exact weight_bounds_67
def parameter_contractionProp (s : ArcId) : Prop := ∀ j : Fin 3,j.val ≤ (lastIndex s).val → 10*weight s ≤ 9*((lastIndex s).val+1)*weight (target s j)
instance (s : ArcId) : Decidable (parameter_contractionProp s) := by unfold parameter_contractionProp; infer_instance
private theorem parameter_contraction_00 : parameter_contractionProp 0 := by decide
private theorem parameter_contraction_01 : parameter_contractionProp 1 := by decide
private theorem parameter_contraction_02 : parameter_contractionProp 2 := by decide
private theorem parameter_contraction_03 : parameter_contractionProp 3 := by decide
private theorem parameter_contraction_04 : parameter_contractionProp 4 := by decide
private theorem parameter_contraction_05 : parameter_contractionProp 5 := by decide
private theorem parameter_contraction_06 : parameter_contractionProp 6 := by decide
private theorem parameter_contraction_07 : parameter_contractionProp 7 := by decide
private theorem parameter_contraction_08 : parameter_contractionProp 8 := by decide
private theorem parameter_contraction_09 : parameter_contractionProp 9 := by decide
private theorem parameter_contraction_10 : parameter_contractionProp 10 := by decide
private theorem parameter_contraction_11 : parameter_contractionProp 11 := by decide
private theorem parameter_contraction_12 : parameter_contractionProp 12 := by decide
private theorem parameter_contraction_13 : parameter_contractionProp 13 := by decide
private theorem parameter_contraction_14 : parameter_contractionProp 14 := by decide
private theorem parameter_contraction_15 : parameter_contractionProp 15 := by decide
private theorem parameter_contraction_16 : parameter_contractionProp 16 := by decide
private theorem parameter_contraction_17 : parameter_contractionProp 17 := by decide
private theorem parameter_contraction_18 : parameter_contractionProp 18 := by decide
private theorem parameter_contraction_19 : parameter_contractionProp 19 := by decide
private theorem parameter_contraction_20 : parameter_contractionProp 20 := by decide
private theorem parameter_contraction_21 : parameter_contractionProp 21 := by decide
private theorem parameter_contraction_22 : parameter_contractionProp 22 := by decide
private theorem parameter_contraction_23 : parameter_contractionProp 23 := by decide
private theorem parameter_contraction_24 : parameter_contractionProp 24 := by decide
private theorem parameter_contraction_25 : parameter_contractionProp 25 := by decide
private theorem parameter_contraction_26 : parameter_contractionProp 26 := by decide
private theorem parameter_contraction_27 : parameter_contractionProp 27 := by decide
private theorem parameter_contraction_28 : parameter_contractionProp 28 := by decide
private theorem parameter_contraction_29 : parameter_contractionProp 29 := by decide
private theorem parameter_contraction_30 : parameter_contractionProp 30 := by decide
private theorem parameter_contraction_31 : parameter_contractionProp 31 := by decide
private theorem parameter_contraction_32 : parameter_contractionProp 32 := by decide
private theorem parameter_contraction_33 : parameter_contractionProp 33 := by decide
private theorem parameter_contraction_34 : parameter_contractionProp 34 := by decide
private theorem parameter_contraction_35 : parameter_contractionProp 35 := by decide
private theorem parameter_contraction_36 : parameter_contractionProp 36 := by decide
private theorem parameter_contraction_37 : parameter_contractionProp 37 := by decide
private theorem parameter_contraction_38 : parameter_contractionProp 38 := by decide
private theorem parameter_contraction_39 : parameter_contractionProp 39 := by decide
private theorem parameter_contraction_40 : parameter_contractionProp 40 := by decide
private theorem parameter_contraction_41 : parameter_contractionProp 41 := by decide
private theorem parameter_contraction_42 : parameter_contractionProp 42 := by decide
private theorem parameter_contraction_43 : parameter_contractionProp 43 := by decide
private theorem parameter_contraction_44 : parameter_contractionProp 44 := by decide
private theorem parameter_contraction_45 : parameter_contractionProp 45 := by decide
private theorem parameter_contraction_46 : parameter_contractionProp 46 := by decide
private theorem parameter_contraction_47 : parameter_contractionProp 47 := by decide
private theorem parameter_contraction_48 : parameter_contractionProp 48 := by decide
private theorem parameter_contraction_49 : parameter_contractionProp 49 := by decide
private theorem parameter_contraction_50 : parameter_contractionProp 50 := by decide
private theorem parameter_contraction_51 : parameter_contractionProp 51 := by decide
private theorem parameter_contraction_52 : parameter_contractionProp 52 := by decide
private theorem parameter_contraction_53 : parameter_contractionProp 53 := by decide
private theorem parameter_contraction_54 : parameter_contractionProp 54 := by decide
private theorem parameter_contraction_55 : parameter_contractionProp 55 := by decide
private theorem parameter_contraction_56 : parameter_contractionProp 56 := by decide
private theorem parameter_contraction_57 : parameter_contractionProp 57 := by decide
private theorem parameter_contraction_58 : parameter_contractionProp 58 := by decide
private theorem parameter_contraction_59 : parameter_contractionProp 59 := by decide
private theorem parameter_contraction_60 : parameter_contractionProp 60 := by decide
private theorem parameter_contraction_61 : parameter_contractionProp 61 := by decide
private theorem parameter_contraction_62 : parameter_contractionProp 62 := by decide
private theorem parameter_contraction_63 : parameter_contractionProp 63 := by decide
private theorem parameter_contraction_64 : parameter_contractionProp 64 := by decide
private theorem parameter_contraction_65 : parameter_contractionProp 65 := by decide
private theorem parameter_contraction_66 : parameter_contractionProp 66 := by decide
private theorem parameter_contraction_67 : parameter_contractionProp 67 := by decide
theorem parameter_contraction_checked (s : ArcId) : parameter_contractionProp s := by
  fin_cases s
  · exact parameter_contraction_00
  · exact parameter_contraction_01
  · exact parameter_contraction_02
  · exact parameter_contraction_03
  · exact parameter_contraction_04
  · exact parameter_contraction_05
  · exact parameter_contraction_06
  · exact parameter_contraction_07
  · exact parameter_contraction_08
  · exact parameter_contraction_09
  · exact parameter_contraction_10
  · exact parameter_contraction_11
  · exact parameter_contraction_12
  · exact parameter_contraction_13
  · exact parameter_contraction_14
  · exact parameter_contraction_15
  · exact parameter_contraction_16
  · exact parameter_contraction_17
  · exact parameter_contraction_18
  · exact parameter_contraction_19
  · exact parameter_contraction_20
  · exact parameter_contraction_21
  · exact parameter_contraction_22
  · exact parameter_contraction_23
  · exact parameter_contraction_24
  · exact parameter_contraction_25
  · exact parameter_contraction_26
  · exact parameter_contraction_27
  · exact parameter_contraction_28
  · exact parameter_contraction_29
  · exact parameter_contraction_30
  · exact parameter_contraction_31
  · exact parameter_contraction_32
  · exact parameter_contraction_33
  · exact parameter_contraction_34
  · exact parameter_contraction_35
  · exact parameter_contraction_36
  · exact parameter_contraction_37
  · exact parameter_contraction_38
  · exact parameter_contraction_39
  · exact parameter_contraction_40
  · exact parameter_contraction_41
  · exact parameter_contraction_42
  · exact parameter_contraction_43
  · exact parameter_contraction_44
  · exact parameter_contraction_45
  · exact parameter_contraction_46
  · exact parameter_contraction_47
  · exact parameter_contraction_48
  · exact parameter_contraction_49
  · exact parameter_contraction_50
  · exact parameter_contraction_51
  · exact parameter_contraction_52
  · exact parameter_contraction_53
  · exact parameter_contraction_54
  · exact parameter_contraction_55
  · exact parameter_contraction_56
  · exact parameter_contraction_57
  · exact parameter_contraction_58
  · exact parameter_contraction_59
  · exact parameter_contraction_60
  · exact parameter_contraction_61
  · exact parameter_contraction_62
  · exact parameter_contraction_63
  · exact parameter_contraction_64
  · exact parameter_contraction_65
  · exact parameter_contraction_66
  · exact parameter_contraction_67
def adjacentProp (s : ArcId) : Prop := ∀ i j : Fin 3,j.val ≤ (lastIndex s).val → i.val+1=j.val → SamePlacements (rowRaw (arcRow s i)++rowRaw (arcRow s j)) (translated (overlapShift s i j) (config (overlapId s i j))) ∧ overlapId s i j ∈ singletonIds ∧ (3:ℤ) • label s i+integerM (endpoint (target s i) (slotEnd s i 1))=(3:ℤ) • integerM (overlapShift s i j)+integerM (pointNum (overlapId s i j))
instance (s : ArcId) : Decidable (adjacentProp s) := by unfold adjacentProp; infer_instance
private theorem adjacent_00 : adjacentProp 0 := by decide
private theorem adjacent_01 : adjacentProp 1 := by decide
private theorem adjacent_02 : adjacentProp 2 := by decide
private theorem adjacent_03 : adjacentProp 3 := by decide
private theorem adjacent_04 : adjacentProp 4 := by decide
private theorem adjacent_05 : adjacentProp 5 := by decide
private theorem adjacent_06 : adjacentProp 6 := by decide
private theorem adjacent_07 : adjacentProp 7 := by decide
private theorem adjacent_08 : adjacentProp 8 := by decide
private theorem adjacent_09 : adjacentProp 9 := by decide
private theorem adjacent_10 : adjacentProp 10 := by decide
private theorem adjacent_11 : adjacentProp 11 := by decide
private theorem adjacent_12 : adjacentProp 12 := by decide
private theorem adjacent_13 : adjacentProp 13 := by decide
private theorem adjacent_14 : adjacentProp 14 := by decide
private theorem adjacent_15 : adjacentProp 15 := by decide
private theorem adjacent_16 : adjacentProp 16 := by decide
private theorem adjacent_17 : adjacentProp 17 := by decide
private theorem adjacent_18 : adjacentProp 18 := by decide
private theorem adjacent_19 : adjacentProp 19 := by decide
private theorem adjacent_20 : adjacentProp 20 := by decide
private theorem adjacent_21 : adjacentProp 21 := by decide
private theorem adjacent_22 : adjacentProp 22 := by decide
private theorem adjacent_23 : adjacentProp 23 := by decide
private theorem adjacent_24 : adjacentProp 24 := by decide
private theorem adjacent_25 : adjacentProp 25 := by decide
private theorem adjacent_26 : adjacentProp 26 := by decide
private theorem adjacent_27 : adjacentProp 27 := by decide
private theorem adjacent_28 : adjacentProp 28 := by decide
private theorem adjacent_29 : adjacentProp 29 := by decide
private theorem adjacent_30 : adjacentProp 30 := by decide
private theorem adjacent_31 : adjacentProp 31 := by decide
private theorem adjacent_32 : adjacentProp 32 := by decide
private theorem adjacent_33 : adjacentProp 33 := by decide
private theorem adjacent_34 : adjacentProp 34 := by decide
private theorem adjacent_35 : adjacentProp 35 := by decide
private theorem adjacent_36 : adjacentProp 36 := by decide
private theorem adjacent_37 : adjacentProp 37 := by decide
private theorem adjacent_38 : adjacentProp 38 := by decide
private theorem adjacent_39 : adjacentProp 39 := by decide
private theorem adjacent_40 : adjacentProp 40 := by decide
private theorem adjacent_41 : adjacentProp 41 := by decide
private theorem adjacent_42 : adjacentProp 42 := by decide
private theorem adjacent_43 : adjacentProp 43 := by decide
private theorem adjacent_44 : adjacentProp 44 := by decide
private theorem adjacent_45 : adjacentProp 45 := by decide
private theorem adjacent_46 : adjacentProp 46 := by decide
private theorem adjacent_47 : adjacentProp 47 := by decide
private theorem adjacent_48 : adjacentProp 48 := by decide
private theorem adjacent_49 : adjacentProp 49 := by decide
private theorem adjacent_50 : adjacentProp 50 := by decide
private theorem adjacent_51 : adjacentProp 51 := by decide
private theorem adjacent_52 : adjacentProp 52 := by decide
private theorem adjacent_53 : adjacentProp 53 := by decide
private theorem adjacent_54 : adjacentProp 54 := by decide
private theorem adjacent_55 : adjacentProp 55 := by decide
private theorem adjacent_56 : adjacentProp 56 := by decide
private theorem adjacent_57 : adjacentProp 57 := by decide
private theorem adjacent_58 : adjacentProp 58 := by decide
private theorem adjacent_59 : adjacentProp 59 := by decide
private theorem adjacent_60 : adjacentProp 60 := by decide
private theorem adjacent_61 : adjacentProp 61 := by decide
private theorem adjacent_62 : adjacentProp 62 := by decide
private theorem adjacent_63 : adjacentProp 63 := by decide
private theorem adjacent_64 : adjacentProp 64 := by decide
private theorem adjacent_65 : adjacentProp 65 := by decide
private theorem adjacent_66 : adjacentProp 66 := by decide
private theorem adjacent_67 : adjacentProp 67 := by decide
theorem adjacent_checked (s : ArcId) : adjacentProp s := by
  fin_cases s
  · exact adjacent_00
  · exact adjacent_01
  · exact adjacent_02
  · exact adjacent_03
  · exact adjacent_04
  · exact adjacent_05
  · exact adjacent_06
  · exact adjacent_07
  · exact adjacent_08
  · exact adjacent_09
  · exact adjacent_10
  · exact adjacent_11
  · exact adjacent_12
  · exact adjacent_13
  · exact adjacent_14
  · exact adjacent_15
  · exact adjacent_16
  · exact adjacent_17
  · exact adjacent_18
  · exact adjacent_19
  · exact adjacent_20
  · exact adjacent_21
  · exact adjacent_22
  · exact adjacent_23
  · exact adjacent_24
  · exact adjacent_25
  · exact adjacent_26
  · exact adjacent_27
  · exact adjacent_28
  · exact adjacent_29
  · exact adjacent_30
  · exact adjacent_31
  · exact adjacent_32
  · exact adjacent_33
  · exact adjacent_34
  · exact adjacent_35
  · exact adjacent_36
  · exact adjacent_37
  · exact adjacent_38
  · exact adjacent_39
  · exact adjacent_40
  · exact adjacent_41
  · exact adjacent_42
  · exact adjacent_43
  · exact adjacent_44
  · exact adjacent_45
  · exact adjacent_46
  · exact adjacent_47
  · exact adjacent_48
  · exact adjacent_49
  · exact adjacent_50
  · exact adjacent_51
  · exact adjacent_52
  · exact adjacent_53
  · exact adjacent_54
  · exact adjacent_55
  · exact adjacent_56
  · exact adjacent_57
  · exact adjacent_58
  · exact adjacent_59
  · exact adjacent_60
  · exact adjacent_61
  · exact adjacent_62
  · exact adjacent_63
  · exact adjacent_64
  · exact adjacent_65
  · exact adjacent_66
  · exact adjacent_67
def nonadjacentProp (s : ArcId) : Prop := ∀ i j : Fin 3,j.val ≤ (lastIndex s).val → i.val+1<j.val → ¬Viable (rowRaw (arcRow s i)++rowRaw (arcRow s j)) ∨ (0<rank (overlapId s i j) ∧ SamePlacements (rowRaw (arcRow s i)++rowRaw (arcRow s j)) (translated (overlapShift s i j) (config (overlapId s i j))))
instance (s : ArcId) : Decidable (nonadjacentProp s) := by unfold nonadjacentProp; infer_instance
private theorem nonadjacent_00 : nonadjacentProp 0 := by decide
private theorem nonadjacent_01 : nonadjacentProp 1 := by decide
private theorem nonadjacent_02 : nonadjacentProp 2 := by decide
private theorem nonadjacent_03 : nonadjacentProp 3 := by decide
private theorem nonadjacent_04 : nonadjacentProp 4 := by decide
private theorem nonadjacent_05 : nonadjacentProp 5 := by decide
private theorem nonadjacent_06 : nonadjacentProp 6 := by decide
private theorem nonadjacent_07 : nonadjacentProp 7 := by decide
private theorem nonadjacent_08 : nonadjacentProp 8 := by decide
private theorem nonadjacent_09 : nonadjacentProp 9 := by decide
private theorem nonadjacent_10 : nonadjacentProp 10 := by decide
private theorem nonadjacent_11 : nonadjacentProp 11 := by decide
private theorem nonadjacent_12 : nonadjacentProp 12 := by decide
private theorem nonadjacent_13 : nonadjacentProp 13 := by decide
private theorem nonadjacent_14 : nonadjacentProp 14 := by decide
private theorem nonadjacent_15 : nonadjacentProp 15 := by decide
private theorem nonadjacent_16 : nonadjacentProp 16 := by decide
private theorem nonadjacent_17 : nonadjacentProp 17 := by decide
private theorem nonadjacent_18 : nonadjacentProp 18 := by decide
private theorem nonadjacent_19 : nonadjacentProp 19 := by decide
private theorem nonadjacent_20 : nonadjacentProp 20 := by decide
private theorem nonadjacent_21 : nonadjacentProp 21 := by decide
private theorem nonadjacent_22 : nonadjacentProp 22 := by decide
private theorem nonadjacent_23 : nonadjacentProp 23 := by decide
private theorem nonadjacent_24 : nonadjacentProp 24 := by decide
private theorem nonadjacent_25 : nonadjacentProp 25 := by decide
private theorem nonadjacent_26 : nonadjacentProp 26 := by decide
private theorem nonadjacent_27 : nonadjacentProp 27 := by decide
private theorem nonadjacent_28 : nonadjacentProp 28 := by decide
private theorem nonadjacent_29 : nonadjacentProp 29 := by decide
private theorem nonadjacent_30 : nonadjacentProp 30 := by decide
private theorem nonadjacent_31 : nonadjacentProp 31 := by decide
private theorem nonadjacent_32 : nonadjacentProp 32 := by decide
private theorem nonadjacent_33 : nonadjacentProp 33 := by decide
private theorem nonadjacent_34 : nonadjacentProp 34 := by decide
private theorem nonadjacent_35 : nonadjacentProp 35 := by decide
private theorem nonadjacent_36 : nonadjacentProp 36 := by decide
private theorem nonadjacent_37 : nonadjacentProp 37 := by decide
private theorem nonadjacent_38 : nonadjacentProp 38 := by decide
private theorem nonadjacent_39 : nonadjacentProp 39 := by decide
private theorem nonadjacent_40 : nonadjacentProp 40 := by decide
private theorem nonadjacent_41 : nonadjacentProp 41 := by decide
private theorem nonadjacent_42 : nonadjacentProp 42 := by decide
private theorem nonadjacent_43 : nonadjacentProp 43 := by decide
private theorem nonadjacent_44 : nonadjacentProp 44 := by decide
private theorem nonadjacent_45 : nonadjacentProp 45 := by decide
private theorem nonadjacent_46 : nonadjacentProp 46 := by decide
private theorem nonadjacent_47 : nonadjacentProp 47 := by decide
private theorem nonadjacent_48 : nonadjacentProp 48 := by decide
private theorem nonadjacent_49 : nonadjacentProp 49 := by decide
private theorem nonadjacent_50 : nonadjacentProp 50 := by decide
private theorem nonadjacent_51 : nonadjacentProp 51 := by decide
private theorem nonadjacent_52 : nonadjacentProp 52 := by decide
private theorem nonadjacent_53 : nonadjacentProp 53 := by decide
private theorem nonadjacent_54 : nonadjacentProp 54 := by decide
private theorem nonadjacent_55 : nonadjacentProp 55 := by decide
private theorem nonadjacent_56 : nonadjacentProp 56 := by decide
private theorem nonadjacent_57 : nonadjacentProp 57 := by decide
private theorem nonadjacent_58 : nonadjacentProp 58 := by decide
private theorem nonadjacent_59 : nonadjacentProp 59 := by decide
private theorem nonadjacent_60 : nonadjacentProp 60 := by decide
private theorem nonadjacent_61 : nonadjacentProp 61 := by decide
private theorem nonadjacent_62 : nonadjacentProp 62 := by decide
private theorem nonadjacent_63 : nonadjacentProp 63 := by decide
private theorem nonadjacent_64 : nonadjacentProp 64 := by decide
private theorem nonadjacent_65 : nonadjacentProp 65 := by decide
private theorem nonadjacent_66 : nonadjacentProp 66 := by decide
private theorem nonadjacent_67 : nonadjacentProp 67 := by decide
theorem nonadjacent_checked (s : ArcId) : nonadjacentProp s := by
  fin_cases s
  · exact nonadjacent_00
  · exact nonadjacent_01
  · exact nonadjacent_02
  · exact nonadjacent_03
  · exact nonadjacent_04
  · exact nonadjacent_05
  · exact nonadjacent_06
  · exact nonadjacent_07
  · exact nonadjacent_08
  · exact nonadjacent_09
  · exact nonadjacent_10
  · exact nonadjacent_11
  · exact nonadjacent_12
  · exact nonadjacent_13
  · exact nonadjacent_14
  · exact nonadjacent_15
  · exact nonadjacent_16
  · exact nonadjacent_17
  · exact nonadjacent_18
  · exact nonadjacent_19
  · exact nonadjacent_20
  · exact nonadjacent_21
  · exact nonadjacent_22
  · exact nonadjacent_23
  · exact nonadjacent_24
  · exact nonadjacent_25
  · exact nonadjacent_26
  · exact nonadjacent_27
  · exact nonadjacent_28
  · exact nonadjacent_29
  · exact nonadjacent_30
  · exact nonadjacent_31
  · exact nonadjacent_32
  · exact nonadjacent_33
  · exact nonadjacent_34
  · exact nonadjacent_35
  · exact nonadjacent_36
  · exact nonadjacent_37
  · exact nonadjacent_38
  · exact nonadjacent_39
  · exact nonadjacent_40
  · exact nonadjacent_41
  · exact nonadjacent_42
  · exact nonadjacent_43
  · exact nonadjacent_44
  · exact nonadjacent_45
  · exact nonadjacent_46
  · exact nonadjacent_47
  · exact nonadjacent_48
  · exact nonadjacent_49
  · exact nonadjacent_50
  · exact nonadjacent_51
  · exact nonadjacent_52
  · exact nonadjacent_53
  · exact nonadjacent_54
  · exact nonadjacent_55
  · exact nonadjacent_56
  · exact nonadjacent_57
  · exact nonadjacent_58
  · exact nonadjacent_59
  · exact nonadjacent_60
  · exact nonadjacent_61
  · exact nonadjacent_62
  · exact nonadjacent_63
  · exact nonadjacent_64
  · exact nonadjacent_65
  · exact nonadjacent_66
  · exact nonadjacent_67
def exitsProp (s : ArcId) : Prop := ∀ e ∈ outgoing (arcId s),rank (rowTarget e)=0 → (∃ j : Fin 3,j.val ≤ (lastIndex s).val ∧ arcRow s j=e) ∨ (rowTarget e ∈ finiteIds ∧ ∀ p ∈ finiteNumerators (rowTarget e),∃ j : Fin 3,∃ k : Fin 2,j.val ≤ (lastIndex s).val ∧ (3:ℤ) • integerM (rowShift e)+integerM p=(3:ℤ) • label s j+integerM (endpoint (target s j) k))
instance (s : ArcId) : Decidable (exitsProp s) := by unfold exitsProp; infer_instance
private theorem exits_00 : exitsProp 0 := by decide
private theorem exits_01 : exitsProp 1 := by decide
private theorem exits_02 : exitsProp 2 := by decide
private theorem exits_03 : exitsProp 3 := by decide
private theorem exits_04 : exitsProp 4 := by decide
private theorem exits_05 : exitsProp 5 := by decide
private theorem exits_06 : exitsProp 6 := by decide
private theorem exits_07 : exitsProp 7 := by decide
private theorem exits_08 : exitsProp 8 := by decide
private theorem exits_09 : exitsProp 9 := by decide
private theorem exits_10 : exitsProp 10 := by decide
private theorem exits_11 : exitsProp 11 := by decide
private theorem exits_12 : exitsProp 12 := by decide
private theorem exits_13 : exitsProp 13 := by decide
private theorem exits_14 : exitsProp 14 := by decide
private theorem exits_15 : exitsProp 15 := by decide
private theorem exits_16 : exitsProp 16 := by decide
private theorem exits_17 : exitsProp 17 := by decide
private theorem exits_18 : exitsProp 18 := by decide
private theorem exits_19 : exitsProp 19 := by decide
private theorem exits_20 : exitsProp 20 := by decide
private theorem exits_21 : exitsProp 21 := by decide
private theorem exits_22 : exitsProp 22 := by decide
private theorem exits_23 : exitsProp 23 := by decide
private theorem exits_24 : exitsProp 24 := by decide
private theorem exits_25 : exitsProp 25 := by decide
private theorem exits_26 : exitsProp 26 := by decide
private theorem exits_27 : exitsProp 27 := by decide
private theorem exits_28 : exitsProp 28 := by decide
private theorem exits_29 : exitsProp 29 := by decide
private theorem exits_30 : exitsProp 30 := by decide
private theorem exits_31 : exitsProp 31 := by decide
private theorem exits_32 : exitsProp 32 := by decide
private theorem exits_33 : exitsProp 33 := by decide
private theorem exits_34 : exitsProp 34 := by decide
private theorem exits_35 : exitsProp 35 := by decide
private theorem exits_36 : exitsProp 36 := by decide
private theorem exits_37 : exitsProp 37 := by decide
private theorem exits_38 : exitsProp 38 := by decide
private theorem exits_39 : exitsProp 39 := by decide
private theorem exits_40 : exitsProp 40 := by decide
private theorem exits_41 : exitsProp 41 := by decide
private theorem exits_42 : exitsProp 42 := by decide
private theorem exits_43 : exitsProp 43 := by decide
private theorem exits_44 : exitsProp 44 := by decide
private theorem exits_45 : exitsProp 45 := by decide
private theorem exits_46 : exitsProp 46 := by decide
private theorem exits_47 : exitsProp 47 := by decide
private theorem exits_48 : exitsProp 48 := by decide
private theorem exits_49 : exitsProp 49 := by decide
private theorem exits_50 : exitsProp 50 := by decide
private theorem exits_51 : exitsProp 51 := by decide
private theorem exits_52 : exitsProp 52 := by decide
private theorem exits_53 : exitsProp 53 := by decide
private theorem exits_54 : exitsProp 54 := by decide
private theorem exits_55 : exitsProp 55 := by decide
private theorem exits_56 : exitsProp 56 := by decide
private theorem exits_57 : exitsProp 57 := by decide
private theorem exits_58 : exitsProp 58 := by decide
private theorem exits_59 : exitsProp 59 := by decide
private theorem exits_60 : exitsProp 60 := by decide
private theorem exits_61 : exitsProp 61 := by decide
private theorem exits_62 : exitsProp 62 := by decide
private theorem exits_63 : exitsProp 63 := by decide
private theorem exits_64 : exitsProp 64 := by decide
private theorem exits_65 : exitsProp 65 := by decide
private theorem exits_66 : exitsProp 66 := by decide
private theorem exits_67 : exitsProp 67 := by decide
theorem exits_checked (s : ArcId) : exitsProp s := by
  fin_cases s
  · exact exits_00
  · exact exits_01
  · exact exits_02
  · exact exits_03
  · exact exits_04
  · exact exits_05
  · exact exits_06
  · exact exits_07
  · exact exits_08
  · exact exits_09
  · exact exits_10
  · exact exits_11
  · exact exits_12
  · exact exits_13
  · exact exits_14
  · exact exits_15
  · exact exits_16
  · exact exits_17
  · exact exits_18
  · exact exits_19
  · exact exits_20
  · exact exits_21
  · exact exits_22
  · exact exits_23
  · exact exits_24
  · exact exits_25
  · exact exits_26
  · exact exits_27
  · exact exits_28
  · exact exits_29
  · exact exits_30
  · exact exits_31
  · exact exits_32
  · exact exits_33
  · exact exits_34
  · exact exits_35
  · exact exits_36
  · exact exits_37
  · exact exits_38
  · exact exits_39
  · exact exits_40
  · exact exits_41
  · exact exits_42
  · exact exits_43
  · exact exits_44
  · exact exits_45
  · exact exits_46
  · exact exits_47
  · exact exits_48
  · exact exits_49
  · exact exits_50
  · exact exits_51
  · exact exits_52
  · exact exits_53
  · exact exits_54
  · exact exits_55
  · exact exits_56
  · exact exits_57
  · exact exits_58
  · exact exits_59
  · exact exits_60
  · exact exits_61
  · exact exits_62
  · exact exits_63
  · exact exits_64
  · exact exits_65
  · exact exits_66
  · exact exits_67

end RauzyN4.Coloured.Common.ArcData

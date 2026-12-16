import RauzyN4.FillingGraphData

/-! Exact original graph word and affine parameter checks. -/
noncomputable section
namespace RauzyN4.Coloured.Common.FillingChecks
open Data OccurrenceData FillingData
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def refinementVertex : ParentId → VertexId → VertexId := ![![0,2,3,4,5,0,0,0,0,0,0,0],![0,2,3,4,5,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,4,5,6,7,9,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,3,4,5,0,0,0,0,0,0,0,0],![0,2,3,4,5,6,0,0,0,0,0,0],![0,2,3,0,0,0,0,0,0,0,0,0],![0,5,6,7,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,2,3,4,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,3,4,5,0,0,0,0,0,0,0,0],![0,2,3,4,5,0,0,0,0,0,0,0],![0,4,5,6,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,2,3,4,0,0,0,0,0,0,0,0],![0,2,3,4,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,3,4,5,6,0,0,0,0,0,0,0],![0,3,4,5,0,0,0,0,0,0,0,0],![0,2,3,4,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,2,3,4,5,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,2,0,0,0,0,0,0,0,0,0,0],![0,2,3,4,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,3,4,5,6,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,0,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0]]

def relationEdgeMap : RelationId → EdgeSlot → EdgeSlot := ![![0,1,2,3,4,5,6,7,8,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,6,7,8,9,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,6,7,8,9,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,6,7,8,9,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![2,4,5,6,7,8,9,18,19,21,2,2,2,2,2,2,2,2,2,2,2,2,2,2],![2,4,5,6,7,8,9,18,19,21,2,2,2,2,2,2,2,2,2,2,2,2,2,2],![2,4,5,6,7,8,9,18,19,21,2,2,2,2,2,2,2,2,2,2,2,2,2,2],![2,4,5,6,7,8,9,18,19,21,2,2,2,2,2,2,2,2,2,2,2,2,2,2],![2,4,5,6,7,8,9,18,19,21,2,2,2,2,2,2,2,2,2,2,2,2,2,2],![0,1,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![3,10,12,13,14,15,16,20,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],![3,10,12,13,14,15,16,20,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],![3,10,12,13,14,15,16,20,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],![3,10,12,13,14,15,16,20,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],![3,10,12,13,14,15,16,20,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],![0,11,13,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![1,11,22,23,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],![0,1,2,3,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,4,5,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![3,5,6,7,8,9,12,13,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],![3,5,6,7,8,9,12,13,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],![3,5,6,7,8,9,12,13,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],![3,5,6,7,8,9,12,13,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],![3,5,6,7,8,9,12,13,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],![0,1,4,6,10,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,4,6,10,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,4,6,10,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,2,14,15,16,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,2,14,15,16,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,2,14,15,16,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![2,3,5,7,8,9,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],![2,3,5,7,8,9,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],![2,3,5,7,8,9,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],![0,1,4,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,10,11,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![1,10,13,14,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],![0,1,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,4,5,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,4,5,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,4,5,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,3,7,8,9,10,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,3,7,8,9,10,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,3,7,8,9,10,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,4,5,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![5,6,7,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5],![0,5,8,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![5,6,7,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5],![0,5,8,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,4,5,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,4,5,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,4,5,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,3,7,8,9,10,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,3,7,8,9,10,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,3,7,8,9,10,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,5,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![1,5,8,9,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],![0,1,3,4,5,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,3,4,5,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,3,4,5,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,2,7,8,9,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,2,7,8,9,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,2,7,8,9,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,3,4,5,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,3,4,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![1,3,6,7,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]]

def relationVertexMap : RelationId → VertexId → VertexId := ![![1,0,2,3,4,5,1,1,1,1,1,1],![1,0,2,3,4,5,1,1,1,1,1,1],![1,0,2,3,4,5,1,1,1,1,1,1],![1,0,2,3,4,5,1,1,1,1,1,1],![1,0,2,3,4,5,1,1,1,1,1,1],![1,0,2,3,1,1,1,1,1,1,1,1],![1,0,2,3,1,1,1,1,1,1,1,1],![1,0,2,3,1,1,1,1,1,1,1,1],![1,0,4,5,1,1,1,1,1,1,1,1],![1,0,4,5,1,1,1,1,1,1,1,1],![1,0,4,5,1,1,1,1,1,1,1,1],![0,1,2,3,0,0,0,0,0,0,0,0],![0,2,0,0,0,0,0,0,0,0,0,0],![2,0,3,5,7,8,2,2,2,2,2,2],![2,0,3,5,7,8,2,2,2,2,2,2],![2,0,3,5,7,8,2,2,2,2,2,2],![2,0,3,5,7,8,2,2,2,2,2,2],![2,0,3,5,7,8,2,2,2,2,2,2],![3,8,11,3,3,3,3,3,3,3,3,3],![1,3,6,9,1,1,1,1,1,1,1,1],![1,3,6,9,1,1,1,1,1,1,1,1],![1,3,6,9,1,1,1,1,1,1,1,1],![1,3,6,9,1,1,1,1,1,1,1,1],![1,3,6,9,1,1,1,1,1,1,1,1],![1,3,10,11,1,1,1,1,1,1,1,1],![4,8,10,11,4,4,4,4,4,4,4,4],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![1,2,0,3,1,1,1,1,1,1,1,1],![1,2,4,5,1,1,1,1,1,1,1,1],![1,0,3,5,1,1,1,1,1,1,1,1],![1,0,3,5,1,1,1,1,1,1,1,1],![1,0,3,5,1,1,1,1,1,1,1,1],![1,0,3,5,1,1,1,1,1,1,1,1],![1,0,3,5,1,1,1,1,1,1,1,1],![1,0,6,7,1,1,1,1,1,1,1,1],![1,0,6,7,1,1,1,1,1,1,1,1],![1,0,6,7,1,1,1,1,1,1,1,1],![2,4,6,7,2,2,2,2,2,2,2,2],![2,4,6,7,2,2,2,2,2,2,2,2],![2,4,6,7,2,2,2,2,2,2,2,2],![1,0,2,3,1,1,1,1,1,1,1,1],![3,4,5,7,3,3,3,3,3,3,3,3],![3,4,5,7,3,3,3,3,3,3,3,3],![3,4,5,7,3,3,3,3,3,3,3,3],![2,3,4,8,9,2,2,2,2,2,2,2],![1,2,6,9,1,1,1,1,1,1,1,1],![1,2,0,8,1,1,1,1,1,1,1,1],![0,1,2,3,0,0,0,0,0,0,0,0],![1,0,2,3,4,1,1,1,1,1,1,1],![1,0,2,3,4,1,1,1,1,1,1,1],![1,0,2,3,4,1,1,1,1,1,1,1],![1,0,2,3,4,1,1,1,1,1,1,1],![1,0,2,3,4,1,1,1,1,1,1,1],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![1,2,3,5,1,1,1,1,1,1,1,1],![1,2,3,5,1,1,1,1,1,1,1,1],![1,2,3,5,1,1,1,1,1,1,1,1],![1,2,0,4,6,1,1,1,1,1,1,1],![1,2,0,4,6,1,1,1,1,1,1,1],![1,2,0,4,6,1,1,1,1,1,1,1],![1,0,3,5,1,1,1,1,1,1,1,1],![1,0,2,4,1,1,1,1,1,1,1,1],![2,3,4,6,7,2,2,2,2,2,2,2],![1,3,5,1,1,1,1,1,1,1,1,1],![1,3,0,7,1,1,1,1,1,1,1,1],![0,1,2,3,4,0,0,0,0,0,0,0],![0,1,2,3,4,0,0,0,0,0,0,0],![0,1,2,3,4,0,0,0,0,0,0,0],![0,1,2,3,4,0,0,0,0,0,0,0],![0,1,2,3,4,0,0,0,0,0,0,0],![1,0,2,3,4,1,1,1,1,1,1,1],![1,0,2,3,4,1,1,1,1,1,1,1],![1,0,2,3,4,1,1,1,1,1,1,1],![1,0,2,3,4,5,1,1,1,1,1,1],![1,0,2,3,4,5,1,1,1,1,1,1],![1,0,2,3,4,5,1,1,1,1,1,1],![1,0,2,3,4,5,1,1,1,1,1,1],![1,0,2,3,4,5,1,1,1,1,1,1],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,2,4,6,7,0,0,0,0,0,0,0],![1,2,5,1,1,1,1,1,1,1,1,1],![1,2,3,7,1,1,1,1,1,1,1,1],![1,2,3,5,1,1,1,1,1,1,1,1],![1,2,3,5,1,1,1,1,1,1,1,1],![1,2,3,5,1,1,1,1,1,1,1,1],![1,2,0,4,6,1,1,1,1,1,1,1],![1,2,0,4,6,1,1,1,1,1,1,1],![1,2,0,4,6,1,1,1,1,1,1,1],![1,0,2,3,4,1,1,1,1,1,1,1],![1,0,2,3,4,1,1,1,1,1,1,1],![1,0,2,3,4,1,1,1,1,1,1,1],![1,0,2,3,4,1,1,1,1,1,1,1],![1,0,2,3,4,1,1,1,1,1,1,1],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![1,0,2,3,4,5,1,1,1,1,1,1],![1,0,2,3,4,5,1,1,1,1,1,1],![1,0,2,3,4,5,1,1,1,1,1,1],![1,0,2,3,4,5,1,1,1,1,1,1],![1,0,2,3,4,5,1,1,1,1,1,1],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![1,0,2,3,1,1,1,1,1,1,1,1],![1,0,2,3,1,1,1,1,1,1,1,1],![1,0,2,3,1,1,1,1,1,1,1,1],![1,0,2,3,1,1,1,1,1,1,1,1],![1,0,2,3,1,1,1,1,1,1,1,1],![1,0,2,3,4,1,1,1,1,1,1,1],![1,0,2,3,4,1,1,1,1,1,1,1],![1,0,2,3,4,1,1,1,1,1,1,1],![1,0,2,3,4,1,1,1,1,1,1,1],![1,0,2,3,4,1,1,1,1,1,1,1],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![2,0,3,6,7,2,2,2,2,2,2,2],![1,2,5,7,1,1,1,1,1,1,1,1],![1,2,4,6,1,1,1,1,1,1,1,1],![0,1,4,5,0,0,0,0,0,0,0,0],![0,1,4,5,0,0,0,0,0,0,0,0],![0,1,4,5,0,0,0,0,0,0,0,0],![2,3,4,5,2,2,2,2,2,2,2,2],![2,3,4,5,2,2,2,2,2,2,2,2],![2,3,4,5,2,2,2,2,2,2,2,2],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,0,0,0,0,0,0,0,0],![0,1,2,3,4,0,0,0,0,0,0,0],![0,1,2,3,4,0,0,0,0,0,0,0],![0,1,2,3,4,0,0,0,0,0,0,0],![1,3,5,1,1,1,1,1,1,1,1,1],![0,1,4,5,0,0,0,0,0,0,0,0],![2,3,4,5,2,2,2,2,2,2,2,2]]


def ParentChecks (p : ParentId) : Prop :=
  graphParent (library p)=p ∧ graphParent (assembly p)=p ∧
  graphAssembly (library p)=false ∧ graphAssembly (assembly p)=true ∧
  (∀ v,vertexNum (assembly p) (refinementVertex p v)=vertexNum (library p) v) ∧
  refinementVertex p 0=0 ∧
  (∀ e : EdgeSlot,
    walkChecked (assembly p) (refinementVertex p (source (library p) e))
      (refinementVertex p (target (library p) e)) (refineWord p e)=true ∧
    refineWord p e=([(refineBranchSlot p e 0,!ArcData.reverse (physicalArc (edgeId (library p) e)) 0),
      (refineBranchSlot p e 1,!ArcData.reverse (physicalArc (edgeId (library p) e)) 1),
      (refineBranchSlot p e 2,!ArcData.reverse (physicalArc (edgeId (library p) e)) 2)]).take
        ((ArcData.lastIndex (physicalArc (edgeId (library p) e))).val+1) ∧
    (∀ j : Fin 3,j.val ≤ (ArcData.lastIndex (physicalArc (edgeId (library p) e))).val →
      let f:=edgeId (assembly p) (refineBranchSlot p e j)
      let a:=physicalArc (edgeId (library p) e)
      physicalScaled f=true ∧ physicalArc f=ArcData.target a j ∧
      physicalShift f=physicalShift (edgeId (library p) e)+ArcData.label a j)) ∧
  (∀ r ∈ parentRelations p,relationParent r=p)
instance (p : ParentId) : Decidable (ParentChecks p) := by unfold ParentChecks; infer_instance

def LoopChecks (s : LoopId) : Prop :=
  loopWord s=basisWord (library (loopParent s)) (loopIndex s) ∧
  (loopIndex s).val < rank (library (loopParent s)) ∧
  walkChecked (library (loopParent s)) 0 0 (loopWord s)=true ∧
  walkChecked (assembly (loopParent s)) 0 0 (refinedLoopWord s)=true ∧
  refinedLoopWord s=refinement (loopParent s) (loopWord s)
instance (s : LoopId) : Decidable (LoopChecks s) := by unfold LoopChecks; infer_instance

def RelationChecks (r : RelationId) : Prop :=
  relationRow r ∈ outgoing (parentId (relationParent r)) ∧
  rowTarget (relationRow r)=parentId (loopParent (relationChild r)) ∧
  (∀ e : EdgeSlot,let x:=edgeId (assembly (relationParent r)) (relationEdgeMap r e)
    let y:=edgeId (library (loopParent (relationChild r))) e
    physicalScaled x=true ∧ physicalScaled y=false ∧ physicalArc x=physicalArc y ∧
    physicalShift x=integerM (rowShift (relationRow r))+integerM (physicalShift y)) ∧
  (∀ v : VertexId,vertexNum (assembly (relationParent r)) (relationVertexMap r v)=
    (3:ℤ) • integerM (rowShift (relationRow r))+integerM (vertexNum (library (loopParent (relationChild r))) v)) ∧
  relationVertexMap r 0=relationStart r ∧
  (∀ e : EdgeSlot,source (assembly (relationParent r)) (relationEdgeMap r e)=
      relationVertexMap r (source (library (loopParent (relationChild r))) e)) ∧
  (∀ e : EdgeSlot,target (assembly (relationParent r)) (relationEdgeMap r e)=
      relationVertexMap r (target (library (loopParent (relationChild r))) e)) ∧
  relationWord r=(loopWord (relationChild r)).map (fun a => (relationEdgeMap r a.1,a.2)) ∧
  walkChecked (assembly (relationParent r)) (relationStart r) (relationStart r) (relationWord r)=true ∧
  relationBasedWord r=stemWord (assembly (relationParent r)) (relationStart r)++relationWord r++
    FreeGroup.invRev (stemWord (assembly (relationParent r)) (relationStart r)) ∧
  walkChecked (assembly (relationParent r)) 0 0 (relationBasedWord r)=true
instance (r : RelationId) : Decidable (RelationChecks r) := by unfold RelationChecks; infer_instance

private theorem parent_000 : ParentChecks 0 := by decide
private theorem parent_001 : ParentChecks 1 := by decide
private theorem parent_002 : ParentChecks 2 := by decide
private theorem parent_003 : ParentChecks 3 := by decide
private theorem parent_004 : ParentChecks 4 := by decide
private theorem parent_005 : ParentChecks 5 := by decide
private theorem parent_006 : ParentChecks 6 := by decide
private theorem parent_007 : ParentChecks 7 := by decide
private theorem parent_008 : ParentChecks 8 := by decide
private theorem parent_009 : ParentChecks 9 := by decide
private theorem parent_010 : ParentChecks 10 := by decide
private theorem parent_011 : ParentChecks 11 := by decide
private theorem parent_012 : ParentChecks 12 := by decide
private theorem parent_013 : ParentChecks 13 := by decide
private theorem parent_014 : ParentChecks 14 := by decide
private theorem parent_015 : ParentChecks 15 := by decide
private theorem parent_016 : ParentChecks 16 := by decide
private theorem parent_017 : ParentChecks 17 := by decide
private theorem parent_018 : ParentChecks 18 := by decide
private theorem parent_019 : ParentChecks 19 := by decide
private theorem parent_020 : ParentChecks 20 := by decide
private theorem parent_021 : ParentChecks 21 := by decide
private theorem parent_022 : ParentChecks 22 := by decide
private theorem parent_023 : ParentChecks 23 := by decide
private theorem parent_024 : ParentChecks 24 := by decide
private theorem parent_025 : ParentChecks 25 := by decide
private theorem parent_026 : ParentChecks 26 := by decide
private theorem parent_027 : ParentChecks 27 := by decide
private theorem parent_028 : ParentChecks 28 := by decide
private theorem parent_029 : ParentChecks 29 := by decide
private theorem parent_030 : ParentChecks 30 := by decide
private theorem parent_031 : ParentChecks 31 := by decide
private theorem parent_032 : ParentChecks 32 := by decide
private theorem parent_033 : ParentChecks 33 := by decide
private theorem parent_034 : ParentChecks 34 := by decide
private theorem parent_035 : ParentChecks 35 := by decide
private theorem parent_036 : ParentChecks 36 := by decide
private theorem parent_037 : ParentChecks 37 := by decide
theorem parent_checked (x : ParentId) : ParentChecks x := by
  fin_cases x
  · exact parent_000
  · exact parent_001
  · exact parent_002
  · exact parent_003
  · exact parent_004
  · exact parent_005
  · exact parent_006
  · exact parent_007
  · exact parent_008
  · exact parent_009
  · exact parent_010
  · exact parent_011
  · exact parent_012
  · exact parent_013
  · exact parent_014
  · exact parent_015
  · exact parent_016
  · exact parent_017
  · exact parent_018
  · exact parent_019
  · exact parent_020
  · exact parent_021
  · exact parent_022
  · exact parent_023
  · exact parent_024
  · exact parent_025
  · exact parent_026
  · exact parent_027
  · exact parent_028
  · exact parent_029
  · exact parent_030
  · exact parent_031
  · exact parent_032
  · exact parent_033
  · exact parent_034
  · exact parent_035
  · exact parent_036
  · exact parent_037

private theorem loop_000 : LoopChecks 0 := by decide
private theorem loop_001 : LoopChecks 1 := by decide
private theorem loop_002 : LoopChecks 2 := by decide
private theorem loop_003 : LoopChecks 3 := by decide
private theorem loop_004 : LoopChecks 4 := by decide
private theorem loop_005 : LoopChecks 5 := by decide
private theorem loop_006 : LoopChecks 6 := by decide
private theorem loop_007 : LoopChecks 7 := by decide
private theorem loop_008 : LoopChecks 8 := by decide
private theorem loop_009 : LoopChecks 9 := by decide
private theorem loop_010 : LoopChecks 10 := by decide
private theorem loop_011 : LoopChecks 11 := by decide
private theorem loop_012 : LoopChecks 12 := by decide
private theorem loop_013 : LoopChecks 13 := by decide
private theorem loop_014 : LoopChecks 14 := by decide
private theorem loop_015 : LoopChecks 15 := by decide
private theorem loop_016 : LoopChecks 16 := by decide
private theorem loop_017 : LoopChecks 17 := by decide
private theorem loop_018 : LoopChecks 18 := by decide
private theorem loop_019 : LoopChecks 19 := by decide
private theorem loop_020 : LoopChecks 20 := by decide
private theorem loop_021 : LoopChecks 21 := by decide
private theorem loop_022 : LoopChecks 22 := by decide
private theorem loop_023 : LoopChecks 23 := by decide
private theorem loop_024 : LoopChecks 24 := by decide
private theorem loop_025 : LoopChecks 25 := by decide
private theorem loop_026 : LoopChecks 26 := by decide
private theorem loop_027 : LoopChecks 27 := by decide
private theorem loop_028 : LoopChecks 28 := by decide
private theorem loop_029 : LoopChecks 29 := by decide
private theorem loop_030 : LoopChecks 30 := by decide
private theorem loop_031 : LoopChecks 31 := by decide
private theorem loop_032 : LoopChecks 32 := by decide
private theorem loop_033 : LoopChecks 33 := by decide
private theorem loop_034 : LoopChecks 34 := by decide
private theorem loop_035 : LoopChecks 35 := by decide
private theorem loop_036 : LoopChecks 36 := by decide
private theorem loop_037 : LoopChecks 37 := by decide
private theorem loop_038 : LoopChecks 38 := by decide
private theorem loop_039 : LoopChecks 39 := by decide
private theorem loop_040 : LoopChecks 40 := by decide
private theorem loop_041 : LoopChecks 41 := by decide
private theorem loop_042 : LoopChecks 42 := by decide
private theorem loop_043 : LoopChecks 43 := by decide
private theorem loop_044 : LoopChecks 44 := by decide
private theorem loop_045 : LoopChecks 45 := by decide
private theorem loop_046 : LoopChecks 46 := by decide
private theorem loop_047 : LoopChecks 47 := by decide
private theorem loop_048 : LoopChecks 48 := by decide
private theorem loop_049 : LoopChecks 49 := by decide
private theorem loop_050 : LoopChecks 50 := by decide
private theorem loop_051 : LoopChecks 51 := by decide
private theorem loop_052 : LoopChecks 52 := by decide
private theorem loop_053 : LoopChecks 53 := by decide
private theorem loop_054 : LoopChecks 54 := by decide
private theorem loop_055 : LoopChecks 55 := by decide
private theorem loop_056 : LoopChecks 56 := by decide
private theorem loop_057 : LoopChecks 57 := by decide
private theorem loop_058 : LoopChecks 58 := by decide
private theorem loop_059 : LoopChecks 59 := by decide
private theorem loop_060 : LoopChecks 60 := by decide
private theorem loop_061 : LoopChecks 61 := by decide
private theorem loop_062 : LoopChecks 62 := by decide
private theorem loop_063 : LoopChecks 63 := by decide
private theorem loop_064 : LoopChecks 64 := by decide
private theorem loop_065 : LoopChecks 65 := by decide
private theorem loop_066 : LoopChecks 66 := by decide
private theorem loop_067 : LoopChecks 67 := by decide
private theorem loop_068 : LoopChecks 68 := by decide
private theorem loop_069 : LoopChecks 69 := by decide
private theorem loop_070 : LoopChecks 70 := by decide
private theorem loop_071 : LoopChecks 71 := by decide
private theorem loop_072 : LoopChecks 72 := by decide
private theorem loop_073 : LoopChecks 73 := by decide
private theorem loop_074 : LoopChecks 74 := by decide
private theorem loop_075 : LoopChecks 75 := by decide
private theorem loop_076 : LoopChecks 76 := by decide
private theorem loop_077 : LoopChecks 77 := by decide
private theorem loop_078 : LoopChecks 78 := by decide
private theorem loop_079 : LoopChecks 79 := by decide
private theorem loop_080 : LoopChecks 80 := by decide
private theorem loop_081 : LoopChecks 81 := by decide
private theorem loop_082 : LoopChecks 82 := by decide
private theorem loop_083 : LoopChecks 83 := by decide
theorem loop_checked (x : LoopId) : LoopChecks x := by
  fin_cases x
  · exact loop_000
  · exact loop_001
  · exact loop_002
  · exact loop_003
  · exact loop_004
  · exact loop_005
  · exact loop_006
  · exact loop_007
  · exact loop_008
  · exact loop_009
  · exact loop_010
  · exact loop_011
  · exact loop_012
  · exact loop_013
  · exact loop_014
  · exact loop_015
  · exact loop_016
  · exact loop_017
  · exact loop_018
  · exact loop_019
  · exact loop_020
  · exact loop_021
  · exact loop_022
  · exact loop_023
  · exact loop_024
  · exact loop_025
  · exact loop_026
  · exact loop_027
  · exact loop_028
  · exact loop_029
  · exact loop_030
  · exact loop_031
  · exact loop_032
  · exact loop_033
  · exact loop_034
  · exact loop_035
  · exact loop_036
  · exact loop_037
  · exact loop_038
  · exact loop_039
  · exact loop_040
  · exact loop_041
  · exact loop_042
  · exact loop_043
  · exact loop_044
  · exact loop_045
  · exact loop_046
  · exact loop_047
  · exact loop_048
  · exact loop_049
  · exact loop_050
  · exact loop_051
  · exact loop_052
  · exact loop_053
  · exact loop_054
  · exact loop_055
  · exact loop_056
  · exact loop_057
  · exact loop_058
  · exact loop_059
  · exact loop_060
  · exact loop_061
  · exact loop_062
  · exact loop_063
  · exact loop_064
  · exact loop_065
  · exact loop_066
  · exact loop_067
  · exact loop_068
  · exact loop_069
  · exact loop_070
  · exact loop_071
  · exact loop_072
  · exact loop_073
  · exact loop_074
  · exact loop_075
  · exact loop_076
  · exact loop_077
  · exact loop_078
  · exact loop_079
  · exact loop_080
  · exact loop_081
  · exact loop_082
  · exact loop_083

private theorem relation_000 : RelationChecks 0 := by decide
private theorem relation_001 : RelationChecks 1 := by decide
private theorem relation_002 : RelationChecks 2 := by decide
private theorem relation_003 : RelationChecks 3 := by decide
private theorem relation_004 : RelationChecks 4 := by decide
private theorem relation_005 : RelationChecks 5 := by decide
private theorem relation_006 : RelationChecks 6 := by decide
private theorem relation_007 : RelationChecks 7 := by decide
private theorem relation_008 : RelationChecks 8 := by decide
private theorem relation_009 : RelationChecks 9 := by decide
private theorem relation_010 : RelationChecks 10 := by decide
private theorem relation_011 : RelationChecks 11 := by decide
private theorem relation_012 : RelationChecks 12 := by decide
private theorem relation_013 : RelationChecks 13 := by decide
private theorem relation_014 : RelationChecks 14 := by decide
private theorem relation_015 : RelationChecks 15 := by decide
private theorem relation_016 : RelationChecks 16 := by decide
private theorem relation_017 : RelationChecks 17 := by decide
private theorem relation_018 : RelationChecks 18 := by decide
private theorem relation_019 : RelationChecks 19 := by decide
private theorem relation_020 : RelationChecks 20 := by decide
private theorem relation_021 : RelationChecks 21 := by decide
private theorem relation_022 : RelationChecks 22 := by decide
private theorem relation_023 : RelationChecks 23 := by decide
private theorem relation_024 : RelationChecks 24 := by decide
private theorem relation_025 : RelationChecks 25 := by decide
private theorem relation_026 : RelationChecks 26 := by decide
private theorem relation_027 : RelationChecks 27 := by decide
private theorem relation_028 : RelationChecks 28 := by decide
private theorem relation_029 : RelationChecks 29 := by decide
private theorem relation_030 : RelationChecks 30 := by decide
private theorem relation_031 : RelationChecks 31 := by decide
private theorem relation_032 : RelationChecks 32 := by decide
private theorem relation_033 : RelationChecks 33 := by decide
private theorem relation_034 : RelationChecks 34 := by decide
private theorem relation_035 : RelationChecks 35 := by decide
private theorem relation_036 : RelationChecks 36 := by decide
private theorem relation_037 : RelationChecks 37 := by decide
private theorem relation_038 : RelationChecks 38 := by decide
private theorem relation_039 : RelationChecks 39 := by decide
private theorem relation_040 : RelationChecks 40 := by decide
private theorem relation_041 : RelationChecks 41 := by decide
private theorem relation_042 : RelationChecks 42 := by decide
private theorem relation_043 : RelationChecks 43 := by decide
private theorem relation_044 : RelationChecks 44 := by decide
private theorem relation_045 : RelationChecks 45 := by decide
private theorem relation_046 : RelationChecks 46 := by decide
private theorem relation_047 : RelationChecks 47 := by decide
private theorem relation_048 : RelationChecks 48 := by decide
private theorem relation_049 : RelationChecks 49 := by decide
private theorem relation_050 : RelationChecks 50 := by decide
private theorem relation_051 : RelationChecks 51 := by decide
private theorem relation_052 : RelationChecks 52 := by decide
private theorem relation_053 : RelationChecks 53 := by decide
private theorem relation_054 : RelationChecks 54 := by decide
private theorem relation_055 : RelationChecks 55 := by decide
private theorem relation_056 : RelationChecks 56 := by decide
private theorem relation_057 : RelationChecks 57 := by decide
private theorem relation_058 : RelationChecks 58 := by decide
private theorem relation_059 : RelationChecks 59 := by decide
private theorem relation_060 : RelationChecks 60 := by decide
private theorem relation_061 : RelationChecks 61 := by decide
private theorem relation_062 : RelationChecks 62 := by decide
private theorem relation_063 : RelationChecks 63 := by decide
private theorem relation_064 : RelationChecks 64 := by decide
private theorem relation_065 : RelationChecks 65 := by decide
private theorem relation_066 : RelationChecks 66 := by decide
private theorem relation_067 : RelationChecks 67 := by decide
private theorem relation_068 : RelationChecks 68 := by decide
private theorem relation_069 : RelationChecks 69 := by decide
private theorem relation_070 : RelationChecks 70 := by decide
private theorem relation_071 : RelationChecks 71 := by decide
private theorem relation_072 : RelationChecks 72 := by decide
private theorem relation_073 : RelationChecks 73 := by decide
private theorem relation_074 : RelationChecks 74 := by decide
private theorem relation_075 : RelationChecks 75 := by decide
private theorem relation_076 : RelationChecks 76 := by decide
private theorem relation_077 : RelationChecks 77 := by decide
private theorem relation_078 : RelationChecks 78 := by decide
private theorem relation_079 : RelationChecks 79 := by decide
private theorem relation_080 : RelationChecks 80 := by decide
private theorem relation_081 : RelationChecks 81 := by decide
private theorem relation_082 : RelationChecks 82 := by decide
private theorem relation_083 : RelationChecks 83 := by decide
private theorem relation_084 : RelationChecks 84 := by decide
private theorem relation_085 : RelationChecks 85 := by decide
private theorem relation_086 : RelationChecks 86 := by decide
private theorem relation_087 : RelationChecks 87 := by decide
private theorem relation_088 : RelationChecks 88 := by decide
private theorem relation_089 : RelationChecks 89 := by decide
private theorem relation_090 : RelationChecks 90 := by decide
private theorem relation_091 : RelationChecks 91 := by decide
private theorem relation_092 : RelationChecks 92 := by decide
private theorem relation_093 : RelationChecks 93 := by decide
private theorem relation_094 : RelationChecks 94 := by decide
private theorem relation_095 : RelationChecks 95 := by decide
private theorem relation_096 : RelationChecks 96 := by decide
private theorem relation_097 : RelationChecks 97 := by decide
private theorem relation_098 : RelationChecks 98 := by decide
private theorem relation_099 : RelationChecks 99 := by decide
private theorem relation_100 : RelationChecks 100 := by decide
private theorem relation_101 : RelationChecks 101 := by decide
private theorem relation_102 : RelationChecks 102 := by decide
private theorem relation_103 : RelationChecks 103 := by decide
private theorem relation_104 : RelationChecks 104 := by decide
private theorem relation_105 : RelationChecks 105 := by decide
private theorem relation_106 : RelationChecks 106 := by decide
private theorem relation_107 : RelationChecks 107 := by decide
private theorem relation_108 : RelationChecks 108 := by decide
private theorem relation_109 : RelationChecks 109 := by decide
private theorem relation_110 : RelationChecks 110 := by decide
private theorem relation_111 : RelationChecks 111 := by decide
private theorem relation_112 : RelationChecks 112 := by decide
private theorem relation_113 : RelationChecks 113 := by decide
private theorem relation_114 : RelationChecks 114 := by decide
private theorem relation_115 : RelationChecks 115 := by decide
private theorem relation_116 : RelationChecks 116 := by decide
private theorem relation_117 : RelationChecks 117 := by decide
private theorem relation_118 : RelationChecks 118 := by decide
private theorem relation_119 : RelationChecks 119 := by decide
private theorem relation_120 : RelationChecks 120 := by decide
private theorem relation_121 : RelationChecks 121 := by decide
private theorem relation_122 : RelationChecks 122 := by decide
private theorem relation_123 : RelationChecks 123 := by decide
private theorem relation_124 : RelationChecks 124 := by decide
private theorem relation_125 : RelationChecks 125 := by decide
private theorem relation_126 : RelationChecks 126 := by decide
private theorem relation_127 : RelationChecks 127 := by decide
private theorem relation_128 : RelationChecks 128 := by decide
private theorem relation_129 : RelationChecks 129 := by decide
private theorem relation_130 : RelationChecks 130 := by decide
private theorem relation_131 : RelationChecks 131 := by decide
private theorem relation_132 : RelationChecks 132 := by decide
private theorem relation_133 : RelationChecks 133 := by decide
private theorem relation_134 : RelationChecks 134 := by decide
private theorem relation_135 : RelationChecks 135 := by decide
private theorem relation_136 : RelationChecks 136 := by decide
private theorem relation_137 : RelationChecks 137 := by decide
private theorem relation_138 : RelationChecks 138 := by decide
private theorem relation_139 : RelationChecks 139 := by decide
private theorem relation_140 : RelationChecks 140 := by decide
private theorem relation_141 : RelationChecks 141 := by decide
private theorem relation_142 : RelationChecks 142 := by decide
private theorem relation_143 : RelationChecks 143 := by decide
private theorem relation_144 : RelationChecks 144 := by decide
private theorem relation_145 : RelationChecks 145 := by decide
private theorem relation_146 : RelationChecks 146 := by decide
private theorem relation_147 : RelationChecks 147 := by decide
private theorem relation_148 : RelationChecks 148 := by decide
private theorem relation_149 : RelationChecks 149 := by decide
private theorem relation_150 : RelationChecks 150 := by decide
private theorem relation_151 : RelationChecks 151 := by decide
private theorem relation_152 : RelationChecks 152 := by decide
private theorem relation_153 : RelationChecks 153 := by decide
private theorem relation_154 : RelationChecks 154 := by decide
private theorem relation_155 : RelationChecks 155 := by decide
private theorem relation_156 : RelationChecks 156 := by decide
private theorem relation_157 : RelationChecks 157 := by decide
private theorem relation_158 : RelationChecks 158 := by decide
private theorem relation_159 : RelationChecks 159 := by decide
theorem relation_checked (x : RelationId) : RelationChecks x := by
  fin_cases x
  · exact relation_000
  · exact relation_001
  · exact relation_002
  · exact relation_003
  · exact relation_004
  · exact relation_005
  · exact relation_006
  · exact relation_007
  · exact relation_008
  · exact relation_009
  · exact relation_010
  · exact relation_011
  · exact relation_012
  · exact relation_013
  · exact relation_014
  · exact relation_015
  · exact relation_016
  · exact relation_017
  · exact relation_018
  · exact relation_019
  · exact relation_020
  · exact relation_021
  · exact relation_022
  · exact relation_023
  · exact relation_024
  · exact relation_025
  · exact relation_026
  · exact relation_027
  · exact relation_028
  · exact relation_029
  · exact relation_030
  · exact relation_031
  · exact relation_032
  · exact relation_033
  · exact relation_034
  · exact relation_035
  · exact relation_036
  · exact relation_037
  · exact relation_038
  · exact relation_039
  · exact relation_040
  · exact relation_041
  · exact relation_042
  · exact relation_043
  · exact relation_044
  · exact relation_045
  · exact relation_046
  · exact relation_047
  · exact relation_048
  · exact relation_049
  · exact relation_050
  · exact relation_051
  · exact relation_052
  · exact relation_053
  · exact relation_054
  · exact relation_055
  · exact relation_056
  · exact relation_057
  · exact relation_058
  · exact relation_059
  · exact relation_060
  · exact relation_061
  · exact relation_062
  · exact relation_063
  · exact relation_064
  · exact relation_065
  · exact relation_066
  · exact relation_067
  · exact relation_068
  · exact relation_069
  · exact relation_070
  · exact relation_071
  · exact relation_072
  · exact relation_073
  · exact relation_074
  · exact relation_075
  · exact relation_076
  · exact relation_077
  · exact relation_078
  · exact relation_079
  · exact relation_080
  · exact relation_081
  · exact relation_082
  · exact relation_083
  · exact relation_084
  · exact relation_085
  · exact relation_086
  · exact relation_087
  · exact relation_088
  · exact relation_089
  · exact relation_090
  · exact relation_091
  · exact relation_092
  · exact relation_093
  · exact relation_094
  · exact relation_095
  · exact relation_096
  · exact relation_097
  · exact relation_098
  · exact relation_099
  · exact relation_100
  · exact relation_101
  · exact relation_102
  · exact relation_103
  · exact relation_104
  · exact relation_105
  · exact relation_106
  · exact relation_107
  · exact relation_108
  · exact relation_109
  · exact relation_110
  · exact relation_111
  · exact relation_112
  · exact relation_113
  · exact relation_114
  · exact relation_115
  · exact relation_116
  · exact relation_117
  · exact relation_118
  · exact relation_119
  · exact relation_120
  · exact relation_121
  · exact relation_122
  · exact relation_123
  · exact relation_124
  · exact relation_125
  · exact relation_126
  · exact relation_127
  · exact relation_128
  · exact relation_129
  · exact relation_130
  · exact relation_131
  · exact relation_132
  · exact relation_133
  · exact relation_134
  · exact relation_135
  · exact relation_136
  · exact relation_137
  · exact relation_138
  · exact relation_139
  · exact relation_140
  · exact relation_141
  · exact relation_142
  · exact relation_143
  · exact relation_144
  · exact relation_145
  · exact relation_146
  · exact relation_147
  · exact relation_148
  · exact relation_149
  · exact relation_150
  · exact relation_151
  · exact relation_152
  · exact relation_153
  · exact relation_154
  · exact relation_155
  · exact relation_156
  · exact relation_157
  · exact relation_158
  · exact relation_159

def certificate_00 : Relator.Certificate where
  rank := rank (assembly 0)
  relators := (parentRelations 0).map (fun r => wordLabel (assembly 0) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩,⟨1,2,true,[],[]⟩,⟨2,3,true,[],[]⟩,⟨3,4,true,[],[]⟩,⟨4,5,true,[],[]⟩]
  checked := by decide

def certificate_01 : Relator.Certificate where
  rank := rank (assembly 1)
  relators := (parentRelations 1).map (fun r => wordLabel (assembly 1) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩,⟨1,2,true,[],[]⟩,⟨2,3,true,[],[]⟩,⟨3,4,true,[],[]⟩,⟨4,5,true,[],[]⟩,⟨5,6,true,[],[]⟩]
  checked := by decide

def certificate_02 : Relator.Certificate where
  rank := rank (assembly 2)
  relators := (parentRelations 2).map (fun r => wordLabel (assembly 2) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩,⟨1,2,true,[],[]⟩]
  checked := by decide

def certificate_03 : Relator.Certificate where
  rank := rank (assembly 3)
  relators := (parentRelations 3).map (fun r => wordLabel (assembly 3) (relationBasedWord r))
  steps := [⟨0,2,true,[],[]⟩,⟨2,4,true,[],[]⟩,⟨3,10,true,[],[]⟩,⟨4,12,true,[],[]⟩,⟨5,1,true,[],[]⟩,⟨1,3,true,[],[]⟩,⟨6,5,true,[],[]⟩,⟨7,6,true,[],[]⟩,⟨8,7,true,[],[]⟩,⟨9,8,true,[],[]⟩,⟨10,11,true,[],[]⟩,⟨11,9,true,[],[]⟩,⟨12,13,true,[],[]⟩]
  checked := by decide

def certificate_04 : Relator.Certificate where
  rank := rank (assembly 4)
  relators := (parentRelations 4).map (fun r => wordLabel (assembly 4) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩,⟨1,2,true,[],[]⟩,⟨2,3,true,[],[]⟩]
  checked := by decide

def certificate_05 : Relator.Certificate where
  rank := rank (assembly 5)
  relators := (parentRelations 5).map (fun r => wordLabel (assembly 5) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩,⟨1,2,true,[],[]⟩]
  checked := by decide

def certificate_06 : Relator.Certificate where
  rank := rank (assembly 6)
  relators := (parentRelations 6).map (fun r => wordLabel (assembly 6) (relationBasedWord r))
  steps := [⟨1,3,true,[],[]⟩,⟨5,2,true,[],[]⟩,⟨0,1,false,[],[]⟩,⟨2,4,true,[],[]⟩,⟨3,7,true,[],[]⟩,⟨4,8,true,[],[]⟩,⟨6,5,true,[],[]⟩,⟨7,6,true,[],[]⟩,⟨8,9,true,[],[]⟩,⟨9,10,true,[],[]⟩,⟨10,11,true,[],[]⟩]
  checked := by decide

def certificate_07 : Relator.Certificate where
  rank := rank (assembly 7)
  relators := (parentRelations 7).map (fun r => wordLabel (assembly 7) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩]
  checked := by decide

def certificate_08 : Relator.Certificate where
  rank := rank (assembly 8)
  relators := (parentRelations 8).map (fun r => wordLabel (assembly 8) (relationBasedWord r))
  steps := [⟨0,2,true,[],[]⟩,⟨1,3,true,[],[]⟩,⟨2,4,true,[],[]⟩,⟨3,1,true,[],[]⟩,⟨4,5,true,[],[]⟩,⟨5,6,true,[],[]⟩]
  checked := by decide

def certificate_09 : Relator.Certificate where
  rank := rank (assembly 9)
  relators := (parentRelations 9).map (fun r => wordLabel (assembly 9) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩]
  checked := by decide

def certificate_10 : Relator.Certificate where
  rank := rank (assembly 10)
  relators := (parentRelations 10).map (fun r => wordLabel (assembly 10) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩,⟨1,2,true,[],[]⟩,⟨2,3,true,[],[]⟩,⟨3,4,true,[],[]⟩,⟨4,5,true,[],[]⟩]
  checked := by decide

def certificate_11 : Relator.Certificate where
  rank := rank (assembly 11)
  relators := (parentRelations 11).map (fun r => wordLabel (assembly 11) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩,⟨1,2,true,[],[]⟩,⟨2,3,true,[],[]⟩]
  checked := by decide

def certificate_12 : Relator.Certificate where
  rank := rank (assembly 12)
  relators := (parentRelations 12).map (fun r => wordLabel (assembly 12) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩]
  checked := by decide

def certificate_13 : Relator.Certificate where
  rank := rank (assembly 13)
  relators := (parentRelations 13).map (fun r => wordLabel (assembly 13) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩,⟨1,2,true,[],[]⟩,⟨2,3,true,[],[]⟩,⟨3,4,true,[],[]⟩,⟨4,5,true,[],[]⟩,⟨5,6,true,[],[]⟩]
  checked := by decide

def certificate_14 : Relator.Certificate where
  rank := rank (assembly 14)
  relators := (parentRelations 14).map (fun r => wordLabel (assembly 14) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩,⟨1,2,true,[],[]⟩]
  checked := by decide

def certificate_15 : Relator.Certificate where
  rank := rank (assembly 15)
  relators := (parentRelations 15).map (fun r => wordLabel (assembly 15) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩,⟨1,2,true,[],[]⟩,⟨2,3,true,[],[]⟩]
  checked := by decide

def certificate_16 : Relator.Certificate where
  rank := rank (assembly 16)
  relators := (parentRelations 16).map (fun r => wordLabel (assembly 16) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩,⟨1,2,true,[],[]⟩,⟨2,3,true,[],[]⟩,⟨3,4,true,[],[]⟩,⟨4,5,true,[],[]⟩]
  checked := by decide

def certificate_17 : Relator.Certificate where
  rank := rank (assembly 17)
  relators := (parentRelations 17).map (fun r => wordLabel (assembly 17) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩,⟨1,2,true,[],[]⟩,⟨2,3,true,[],[]⟩]
  checked := by decide

def certificate_18 : Relator.Certificate where
  rank := rank (assembly 18)
  relators := (parentRelations 18).map (fun r => wordLabel (assembly 18) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩,⟨1,2,true,[],[]⟩,⟨2,3,true,[],[]⟩,⟨3,4,true,[],[]⟩,⟨4,5,true,[],[]⟩]
  checked := by decide

def certificate_19 : Relator.Certificate where
  rank := rank (assembly 19)
  relators := (parentRelations 19).map (fun r => wordLabel (assembly 19) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩,⟨1,2,true,[],[]⟩,⟨2,3,true,[],[]⟩,⟨3,4,true,[],[]⟩,⟨4,5,true,[],[]⟩]
  checked := by decide

def certificate_20 : Relator.Certificate where
  rank := rank (assembly 20)
  relators := (parentRelations 20).map (fun r => wordLabel (assembly 20) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩,⟨1,2,true,[],[]⟩,⟨2,3,true,[],[]⟩]
  checked := by decide

def certificate_21 : Relator.Certificate where
  rank := rank (assembly 21)
  relators := (parentRelations 21).map (fun r => wordLabel (assembly 21) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩,⟨1,2,true,[],[]⟩,⟨2,3,true,[],[]⟩]
  checked := by decide

def certificate_22 : Relator.Certificate where
  rank := rank (assembly 22)
  relators := (parentRelations 22).map (fun r => wordLabel (assembly 22) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩,⟨1,2,true,[],[]⟩,⟨2,3,true,[],[]⟩]
  checked := by decide

def certificate_23 : Relator.Certificate where
  rank := rank (assembly 23)
  relators := (parentRelations 23).map (fun r => wordLabel (assembly 23) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩,⟨1,2,true,[],[]⟩,⟨2,3,true,[],[]⟩,⟨3,4,true,[],[]⟩,⟨4,5,true,[],[]⟩,⟨5,6,true,[],[]⟩]
  checked := by decide

def certificate_24 : Relator.Certificate where
  rank := rank (assembly 24)
  relators := (parentRelations 24).map (fun r => wordLabel (assembly 24) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩,⟨1,2,true,[],[]⟩,⟨2,3,true,[],[]⟩,⟨3,4,true,[],[]⟩,⟨4,5,true,[],[]⟩]
  checked := by decide

def certificate_25 : Relator.Certificate where
  rank := rank (assembly 25)
  relators := (parentRelations 25).map (fun r => wordLabel (assembly 25) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩,⟨1,2,true,[],[]⟩,⟨2,3,true,[],[]⟩]
  checked := by decide

def certificate_26 : Relator.Certificate where
  rank := rank (assembly 26)
  relators := (parentRelations 26).map (fun r => wordLabel (assembly 26) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩,⟨1,2,true,[],[]⟩,⟨2,3,true,[],[]⟩,⟨3,4,true,[],[]⟩,⟨4,5,true,[],[]⟩]
  checked := by decide

def certificate_27 : Relator.Certificate where
  rank := rank (assembly 27)
  relators := (parentRelations 27).map (fun r => wordLabel (assembly 27) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩,⟨1,2,true,[],[]⟩,⟨2,3,true,[],[]⟩,⟨3,4,true,[],[]⟩,⟨4,5,true,[],[]⟩]
  checked := by decide

def certificate_28 : Relator.Certificate where
  rank := rank (assembly 28)
  relators := (parentRelations 28).map (fun r => wordLabel (assembly 28) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩,⟨1,2,true,[],[]⟩,⟨2,3,true,[],[]⟩]
  checked := by decide

def certificate_29 : Relator.Certificate where
  rank := rank (assembly 29)
  relators := (parentRelations 29).map (fun r => wordLabel (assembly 29) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩,⟨1,2,true,[],[]⟩,⟨2,3,true,[],[]⟩,⟨3,4,true,[],[]⟩,⟨4,5,true,[],[]⟩]
  checked := by decide

def certificate_30 : Relator.Certificate where
  rank := rank (assembly 30)
  relators := (parentRelations 30).map (fun r => wordLabel (assembly 30) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩,⟨1,2,true,[],[]⟩,⟨2,3,true,[],[]⟩,⟨3,4,true,[],[]⟩,⟨4,5,true,[],[]⟩]
  checked := by decide

def certificate_31 : Relator.Certificate where
  rank := rank (assembly 31)
  relators := (parentRelations 31).map (fun r => wordLabel (assembly 31) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩,⟨1,2,true,[],[]⟩,⟨2,3,true,[],[]⟩]
  checked := by decide

def certificate_32 : Relator.Certificate where
  rank := rank (assembly 32)
  relators := (parentRelations 32).map (fun r => wordLabel (assembly 32) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩,⟨1,2,true,[],[]⟩,⟨2,3,true,[],[]⟩]
  checked := by decide

def certificate_33 : Relator.Certificate where
  rank := rank (assembly 33)
  relators := (parentRelations 33).map (fun r => wordLabel (assembly 33) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩,⟨1,2,true,[],[]⟩,⟨2,3,true,[],[]⟩,⟨3,4,true,[],[]⟩,⟨4,5,true,[],[]⟩,⟨5,6,true,[],[]⟩]
  checked := by decide

def certificate_34 : Relator.Certificate where
  rank := rank (assembly 34)
  relators := (parentRelations 34).map (fun r => wordLabel (assembly 34) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩,⟨1,2,true,[],[]⟩,⟨2,3,true,[],[]⟩,⟨3,4,true,[],[]⟩,⟨4,5,true,[],[]⟩]
  checked := by decide

def certificate_35 : Relator.Certificate where
  rank := rank (assembly 35)
  relators := (parentRelations 35).map (fun r => wordLabel (assembly 35) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩,⟨1,2,true,[],[]⟩,⟨2,3,true,[],[]⟩]
  checked := by decide

def certificate_36 : Relator.Certificate where
  rank := rank (assembly 36)
  relators := (parentRelations 36).map (fun r => wordLabel (assembly 36) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩,⟨1,2,true,[],[]⟩,⟨2,3,true,[],[]⟩]
  checked := by decide

def certificate_37 : Relator.Certificate where
  rank := rank (assembly 37)
  relators := (parentRelations 37).map (fun r => wordLabel (assembly 37) (relationBasedWord r))
  steps := [⟨0,1,true,[],[]⟩,⟨1,2,true,[],[]⟩,⟨2,3,true,[],[]⟩]
  checked := by decide

def certificate : ParentId → Relator.Certificate := ![certificate_00,certificate_01,certificate_02,certificate_03,certificate_04,certificate_05,certificate_06,certificate_07,certificate_08,certificate_09,certificate_10,certificate_11,certificate_12,certificate_13,certificate_14,certificate_15,certificate_16,certificate_17,certificate_18,certificate_19,certificate_20,certificate_21,certificate_22,certificate_23,certificate_24,certificate_25,certificate_26,certificate_27,certificate_28,certificate_29,certificate_30,certificate_31,certificate_32,certificate_33,certificate_34,certificate_35,certificate_36,certificate_37]

theorem certificate_binding : ∀ p,(certificate p).rank=rank (assembly p) ∧
  (certificate p).relators=(parentRelations p).map (fun r => wordLabel (assembly p) (relationBasedWord r)) := by
  intro p; fin_cases p <;> exact ⟨rfl,rfl⟩

theorem library_basis_complete : ∀ p (k : Fin 13),k.val < rank (library p) → ∃ s : LoopId,loopParent s=p ∧ loopIndex s=k := by decide

end RauzyN4.Coloured.Common.FillingChecks

import RauzyN4.UnionGraphContractions
import RauzyN4.CofaceRowReferences

noncomputable section
namespace RauzyN4.Coloured.Common.UnionGraphs
open Cofaces
structure ExpandedCase where
  id : Fin 1220
  certificate : Certificate
  binding : certificate.raw.members=(Cofaces.Table.row id).expanded
end RauzyN4.Coloured.Common.UnionGraphs

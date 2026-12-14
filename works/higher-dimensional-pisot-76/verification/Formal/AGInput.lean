import AGTileExistence
import AGTileRegular
import AGTileDisjoint
import AStars
import AMatrix

/-! Unconditional actual geometric input: no hull point, overlap or spectral
conclusion is supplied as a hypothesis. -/
noncomputable section
open Set
namespace Aperiodic76.Concrete

theorem seedTiling_legal : Legal (rule K) seedTiling :=
  seedTiling_legal_of_disjoint K_disjoint

theorem exists_tiling : ∃ T : Patch, Legal (rule K) T :=
  ⟨seedTiling,seedTiling_legal⟩

def concreteInput : Input where
  toRule := rule K
  compact := K_compact
  regular := K_regular
  inside := K_inside
  equation := K_equation
  disjoint := K_disjoint
  primitive := primitive K
  flc := concrete_flc K
  exists_tiling := exists_tiling

@[simp] theorem concreteInput_toRule : concreteInput.toRule=rule K := rfl

theorem actualHull_nonempty : Nonempty (Hull concreteInput.toRule) :=
  ⟨⟨seedTiling,seedTiling_legal⟩⟩

theorem actualHull_aperiodic (T : Hull concreteInput.toRule) (v : P)
    (hv : shift v T.1=T.1) : v=0 :=
  legal_no_nonzero_period K T.2 v hv

theorem actualHull_counting_irreducible :
    Irreducible ((incidence concreteInput.toRule).charpoly.map (Int.castRingHom ℚ)) := by
  exact incidence_charpoly_irreducible_rat K

#print axioms seedTiling_legal
#print axioms concreteInput
#print axioms actualHull_nonempty
#print axioms actualHull_aperiodic
#print axioms actualHull_counting_irreducible
end Aperiodic76.Concrete

-- SPDX-License-Identifier: Apache-2.0
import SupplementAll
import PaperExactCosts
import PaperMainTheorem
import DegreeCyclotomic

/-! Exact, universe-polymorphic registration of original component clauses.
A printed signature is never used as a proposition: type_of% reads the imported declaration.
This register does not assert that an arbitrary conjunction translates prose by itself. -/
namespace ATGV3.Submission

/-- Conjunction of exact source clauses registered for t:main. -/
theorem clauseTMain.{v306q0,v306q1} :
    (type_of% (@ATGV3.Realization.OrbitEvaluation.main_ambient)) ∧
    (type_of% (@ATGV3.Upper.PairFrame.nonempty_iff_regular_subgroup.{v306q0,v306q1})) ∧
    (type_of% (@ATGV3.Realization.OrbitEvaluation.symmetric_ambient)) ∧
    (type_of% (@ATGV3.Realization.OrbitEvaluation.alternating_ambient)) ∧
    (type_of% (@ATGV3.Realization.OrbitEvaluation.cubic_ambient)) ∧
    (type_of% (@ATGV3.Realization.OrbitEvaluation.three_thresholds)) ∧
    (type_of% (@ATGV3.Realization.OrbitEvaluation.denominator_slice)) ∧
    (type_of% (@ATGV3.Realization.OrbitEvaluation.three_ambient_thresholds)) ∧
    (type_of% (@ATGV3.Realization.OrbitEvaluation.ambient_denominator_slice)) ∧
    (type_of% (@ATGV3.Realization.OrbitEvaluation.cyclic_degree_ambient)) ∧
    (type_of% (@ATGV3.Realization.OrbitEvaluation.paper_denominator_and_dimension)) :=
  ⟨@ATGV3.Realization.OrbitEvaluation.main_ambient,
   @ATGV3.Upper.PairFrame.nonempty_iff_regular_subgroup.{v306q0,v306q1},
   @ATGV3.Realization.OrbitEvaluation.symmetric_ambient,
   @ATGV3.Realization.OrbitEvaluation.alternating_ambient,
   @ATGV3.Realization.OrbitEvaluation.cubic_ambient,
   @ATGV3.Realization.OrbitEvaluation.three_thresholds,
   @ATGV3.Realization.OrbitEvaluation.denominator_slice,
   @ATGV3.Realization.OrbitEvaluation.three_ambient_thresholds,
   @ATGV3.Realization.OrbitEvaluation.ambient_denominator_slice,
   @ATGV3.Realization.OrbitEvaluation.cyclic_degree_ambient,
   @ATGV3.Realization.OrbitEvaluation.paper_denominator_and_dimension⟩
#print axioms clauseTMain

/-- Conjunction of exact source clauses registered for t:matching. -/
theorem clauseTMatching :
    (type_of% (@ATGV3.Realization.Criterion.matching_minimum)) ∧
    (type_of% (@ATGV3.Realization.Criterion.effective_necessary)) ∧
    (type_of% (@ATGV3.Realization.Criterion.matching_criterion)) ∧
    (type_of% (@ATGV3.Realization.Criterion.discriminant_criterion)) ∧
    (type_of% (@ATGV3.Realization.Criterion.matching_ambient)) :=
  ⟨@ATGV3.Realization.Criterion.matching_minimum,
   @ATGV3.Realization.Criterion.effective_necessary,
   @ATGV3.Realization.Criterion.matching_criterion,
   @ATGV3.Realization.Criterion.discriminant_criterion,
   @ATGV3.Realization.Criterion.matching_ambient⟩
#print axioms clauseTMatching

/-! The original data-valued map is retained as data (not a theorem). -/
noncomputable def dataCentroid_baseChange.{v9q0,v9q1,v9q2,v9q3,v9q4} : type_of% (@ATGV3.Center.Change.centroid_baseChange.{v9q0,v9q1,v9q2,v9q3,v9q4}) :=
  @ATGV3.Center.Change.centroid_baseChange.{v9q0,v9q1,v9q2,v9q3,v9q4}

/-! The original data-valued map is retained as data (not a theorem). -/
noncomputable def dataBinaryCentroid.{v11q0,v11q1,v11q2,v11q3,v11q4,v11q5,v11q6} : type_of% (@ATGV3.Center.binaryCentroid.{v11q0,v11q1,v11q2,v11q3,v11q4,v11q5,v11q6}) :=
  @ATGV3.Center.binaryCentroid.{v11q0,v11q1,v11q2,v11q3,v11q4,v11q5,v11q6}

/-- Conjunction of exact source clauses registered for l:primitive. -/
theorem clauseLPrimitive.{v16q0,v15q0,v15q1,v15q2,v15q3,v14q0,v14q1,v14q2,v14q3,v20q0,v21q0,v21q1,v21q2,v21q3,v12q0,v12q1,v12q2,v12q3,v17q0,v17q1,v17q2,v17q3,v19q0,v19q1,v19q2,v19q3,v18q0,v18q1,v18q2,v18q3} :
    (type_of% (@ATGV3.Center.finite_direct_sum.{v16q0})) ∧
    (type_of% (@ATGV3.Center.centroid_finiteDimensional.{v15q0,v15q1,v15q2,v15q3})) ∧
    (type_of% (@ATGV3.Center.centroid_comm.{v14q0,v14q1,v14q2,v14q3})) ∧
    (type_of% (@ATGV3.Center.primitive_orthogonal.{v20q0})) ∧
    (type_of% (@ATGV3.Center.sum_blocks.{v21q0,v21q1,v21q2,v21q3})) ∧
    (type_of% (@ATGV3.Center.block_mixed.{v12q0,v12q1,v12q2,v12q3})) ∧
    (type_of% (@ATGV3.Center.nonzero_legs.{v17q0,v17q1,v17q2,v17q3})) ∧
    (type_of% (@ATGV3.Center.pieces_complete.{v19q0,v19q1,v19q2,v19q3})) ∧
    (type_of% (@ATGV3.Center.pieces_bound.{v18q0,v18q1,v18q2,v18q3})) :=
  ⟨@ATGV3.Center.finite_direct_sum.{v16q0},
   @ATGV3.Center.centroid_finiteDimensional.{v15q0,v15q1,v15q2,v15q3},
   @ATGV3.Center.centroid_comm.{v14q0,v14q1,v14q2,v14q3},
   @ATGV3.Center.primitive_orthogonal.{v20q0},
   @ATGV3.Center.sum_blocks.{v21q0,v21q1,v21q2,v21q3},
   @ATGV3.Center.block_mixed.{v12q0,v12q1,v12q2,v12q3},
   @ATGV3.Center.nonzero_legs.{v17q0,v17q1,v17q2,v17q3},
   @ATGV3.Center.pieces_complete.{v19q0,v19q1,v19q2,v19q3},
   @ATGV3.Center.pieces_bound.{v18q0,v18q1,v18q2,v18q3}⟩
#print axioms clauseLPrimitive

/-- Conjunction of exact source clauses registered for l:block. -/
theorem clauseLBlock.{v10q0,v10q1,v10q2,v10q3,v10q4,v10q5,v10q6,v10q7,v10q8,v286q0,v286q1,v286q2,v286q3,v286q4,v286q5,v286q6,v286q7,v286q8,v286q9,v286q10,v286q11,v286q12,v286q13,v76q0,v76q1,v76q2,v76q3,v76q4,v76q5,v76q6,v76q7,v76q8,v76q9} :
    (type_of% (@ATGV3.Center.SplitMap.necessary.{v10q0,v10q1,v10q2,v10q3,v10q4,v10q5,v10q6,v10q7,v10q8})) ∧
    (type_of% (@ATGV3.Realization.Rectangular.family_necessary.{v286q0,v286q1,v286q2,v286q3,v286q4,v286q5,v286q6,v286q7,v286q8,v286q9,v286q10,v286q11,v286q12,v286q13})) ∧
    (type_of% (@ATGV3.Realization.Criterion.effective_necessary)) ∧
    (type_of% (@ATGV3.Fiber.packet_witness.{v76q0,v76q1,v76q2,v76q3,v76q4,v76q5,v76q6,v76q7,v76q8,v76q9})) :=
  ⟨@ATGV3.Center.SplitMap.necessary.{v10q0,v10q1,v10q2,v10q3,v10q4,v10q5,v10q6,v10q7,v10q8},
   @ATGV3.Realization.Rectangular.family_necessary.{v286q0,v286q1,v286q2,v286q3,v286q4,v286q5,v286q6,v286q7,v286q8,v286q9,v286q10,v286q11,v286q12,v286q13},
   @ATGV3.Realization.Criterion.effective_necessary,
   @ATGV3.Fiber.packet_witness.{v76q0,v76q1,v76q2,v76q3,v76q4,v76q5,v76q6,v76q7,v76q8,v76q9}⟩
#print axioms clauseLBlock

/-- Conjunction of exact source clauses registered for l:path. -/
theorem clauseLPath.{v97q0,v97q1,v96q0,v96q1,v95q0,v95q1,v95q2,v95q3} :
    (type_of% (@ATGV3.Matching.nonpositive_iff_short.{v97q0,v97q1})) ∧
    (type_of% (@ATGV3.Matching.nonpositive_iff_potential.{v96q0,v96q1})) ∧
    (type_of% (@ATGV3.Matching.equivariant_criterion.{v95q0,v95q1,v95q2,v95q3})) :=
  ⟨@ATGV3.Matching.nonpositive_iff_short.{v97q0,v97q1},
   @ATGV3.Matching.nonpositive_iff_potential.{v96q0,v96q1},
   @ATGV3.Matching.equivariant_criterion.{v95q0,v95q1,v95q2,v95q3}⟩
#print axioms clauseLPath

/-- Conjunction of exact source clauses registered for l:drift. -/
theorem clauseLDrift.{v299q0,v299q1,v299q2,v299q3,v300q0,v300q1,v300q2,v300q3} :
    (type_of% (@ATGV3.Rigidity.finiteDrift.{v299q0,v299q1,v299q2,v299q3})) ∧
    (type_of% (@ATGV3.Rigidity.finite_drift_cycle.{v300q0,v300q1,v300q2,v300q3})) :=
  ⟨@ATGV3.Rigidity.finiteDrift.{v299q0,v299q1,v299q2,v299q3},
   @ATGV3.Rigidity.finite_drift_cycle.{v300q0,v300q1,v300q2,v300q3}⟩
#print axioms clauseLDrift

/-- Conjunction of exact source clauses registered for p:budget. -/
theorem clausePBudget.{v268q0,v268q1} :
    (type_of% (@ATGV3.Realization.OrbitEvaluation.heavyEffective_budget)) ∧
    (type_of% (@ATGV3.Realization.OrbitEvaluation.simultaneous_counts)) ∧
    (type_of% (@ATGV3.Realization.OrbitEvaluation.kappa_concentrated.{v268q0,v268q1})) ∧
    (type_of% (@ATGV3.Realization.OrbitEvaluation.kappa_at_good_prime)) ∧
    (type_of% (@ATGV3.Realization.Rectangular.budget_on_support)) :=
  ⟨@ATGV3.Realization.OrbitEvaluation.heavyEffective_budget,
   @ATGV3.Realization.OrbitEvaluation.simultaneous_counts,
   @ATGV3.Realization.OrbitEvaluation.kappa_concentrated.{v268q0,v268q1},
   @ATGV3.Realization.OrbitEvaluation.kappa_at_good_prime,
   @ATGV3.Realization.Rectangular.budget_on_support⟩
#print axioms clausePBudget

/-- Conjunction of exact source clauses registered for t:rigid. -/
theorem clauseTRigid.{v292q0,v292q1,v292q2,v292q3,v292q4,v292q5,v292q6,v289q0,v289q1,v289q2,v289q3,v289q4,v289q5,v289q6,v13q0,v13q1,v13q2,v13q3} :
    (type_of% (@ATGV3.Realization.Rectangular.specified_successor.{v292q0,v292q1,v292q2,v292q3,v292q4,v292q5,v292q6})) ∧
    (type_of% (@ATGV3.Realization.Rectangular.local_support_rigidity.{v289q0,v289q1,v289q2,v289q3,v289q4,v289q5,v289q6})) ∧
    (type_of% (@ATGV3.Realization.Rectangular.support_rigidity)) ∧
    (type_of% (@ATGV3.Center.center_multiplication.{v13q0,v13q1,v13q2,v13q3})) :=
  ⟨@ATGV3.Realization.Rectangular.specified_successor.{v292q0,v292q1,v292q2,v292q3,v292q4,v292q5,v292q6},
   @ATGV3.Realization.Rectangular.local_support_rigidity.{v289q0,v289q1,v289q2,v289q3,v289q4,v289q5,v289q6},
   @ATGV3.Realization.Rectangular.support_rigidity,
   @ATGV3.Center.center_multiplication.{v13q0,v13q1,v13q2,v13q3}⟩
#print axioms clauseTRigid

/-- Conjunction of exact source clauses registered for p:s3. -/
theorem clausePS3.{v270q0,v270q1,v270q2} :
    (type_of% (@ATGV3.Realization.OrbitEvaluation.cubic_ambient)) ∧
    (type_of% (@ATGV3.Realization.Rectangular.good_prime_s3)) ∧
    (type_of% (@ATGV3.Realization.OrbitEvaluation.nonnormal_cubic_symmetric.{v270q0,v270q1,v270q2})) ∧
    (type_of% (@ATGV3.Realization.OrbitEvaluation.cubic_dimension_iff)) ∧
    (type_of% (@ATGV3.Realization.OrbitEvaluation.cyclic_field_dimension_iff)) :=
  ⟨@ATGV3.Realization.OrbitEvaluation.cubic_ambient,
   @ATGV3.Realization.Rectangular.good_prime_s3,
   @ATGV3.Realization.OrbitEvaluation.nonnormal_cubic_symmetric.{v270q0,v270q1,v270q2},
   @ATGV3.Realization.OrbitEvaluation.cubic_dimension_iff,
   @ATGV3.Realization.OrbitEvaluation.cyclic_field_dimension_iff⟩
#print axioms clausePS3

/-- Conjunction of exact source clauses registered for l:orbitcycle. -/
theorem clauseLOrbitcycle.{v225q0,v225q1,v225q2,v225q3,v223q0,v223q1,v223q2,v223q3,v227q0,v227q1,v227q2,v227q3} :
    (type_of% (@ATGV3.OrbitBound.Circuit.orbit_cycle.{v225q0,v225q1,v225q2,v225q3})) ∧
    (type_of% (@ATGV3.OrbitBound.Circuit.cycle_bound.{v223q0,v223q1,v223q2,v223q3})) ∧
    (type_of% (@ATGV3.OrbitBound.short_return.{v227q0,v227q1,v227q2,v227q3})) :=
  ⟨@ATGV3.OrbitBound.Circuit.orbit_cycle.{v225q0,v225q1,v225q2,v225q3},
   @ATGV3.OrbitBound.Circuit.cycle_bound.{v223q0,v223q1,v223q2,v223q3},
   @ATGV3.OrbitBound.short_return.{v227q0,v227q1,v227q2,v227q3}⟩
#print axioms clauseLOrbitcycle

/-! The original data-valued map is retained as data (not a theorem). -/
noncomputable def dataFixedPairEquiv.{v264q0} : type_of% (@ATGV3.Realization.OrbitEvaluation.fixedPairEquiv.{v264q0}) :=
  @ATGV3.Realization.OrbitEvaluation.fixedPairEquiv.{v264q0}

/-- Conjunction of exact source clauses registered for t:orbitGap. -/
theorem clauseTOrbitGap.{v306q0,v306q1,v288q0,v288q1,v288q2,v288q3,v288q4,v288q5,v288q6,v309q0,v309q1,v309q2,v309q3} :
    (type_of% (@ATGV3.Upper.PairFrame.nonempty_iff_regular_subgroup.{v306q0,v306q1})) ∧
    (type_of% (@ATGV3.Realization.Rectangular.local_orbit_gap.{v288q0,v288q1,v288q2,v288q3,v288q4,v288q5,v288q6})) ∧
    (type_of% (@ATGV3.Upper.PairFrame.subgroup_from_gap.{v309q0,v309q1,v309q2,v309q3})) :=
  ⟨@ATGV3.Upper.PairFrame.nonempty_iff_regular_subgroup.{v306q0,v306q1},
   @ATGV3.Realization.Rectangular.local_orbit_gap.{v288q0,v288q1,v288q2,v288q3,v288q4,v288q5,v288q6},
   @ATGV3.Upper.PairFrame.subgroup_from_gap.{v309q0,v309q1,v309q2,v309q3}⟩
#print axioms clauseTOrbitGap

/-- Conjunction of exact source clauses registered for p:upper. -/
theorem clausePUpper.{v313q0,v313q1,v313q2,v313q3} :
    (type_of% (@ATGV3.Upper.embedding_upper.{v313q0,v313q1,v313q2,v313q3})) :=
  @ATGV3.Upper.embedding_upper.{v313q0,v313q1,v313q2,v313q3}
#print axioms clausePUpper

/-- Conjunction of exact source clauses registered for p:pairUpper. -/
theorem clausePPairUpper.{v308q0,v308q1,v308q2,v308q3,v305q0,v305q1,v305q2,v305q3,v304q0,v304q1,v307q0,v307q1,v307q2,v307q3,v307q4,v311q0,v311q1,v312q0,v312q1,v312q2,v312q3,v312q4,v312q5,v312q6,v310q0,v310q1} :
    (type_of% (@ATGV3.Upper.PairFrame.of_regular_product.{v308q0,v308q1,v308q2,v308q3})) ∧
    (type_of% (@ATGV3.Upper.PairFrame.exists_of_regular_product.{v305q0,v305q1,v305q2,v305q3})) ∧
    (type_of% (@ATGV3.Upper.PairFrame.direct_product.{v304q0,v304q1})) ∧
    (type_of% (@ATGV3.Upper.PairFrame.number_field_upper.{v307q0,v307q1,v307q2,v307q3,v307q4})) ∧
    (type_of% (@ATGV3.Upper.PairFrame.two_orbit_upper.{v311q0,v311q1})) ∧
    (type_of% (@ATGV3.Upper.PairFrame.two_orbit_witness.{v312q0,v312q1,v312q2,v312q3,v312q4,v312q5,v312q6})) ∧
    (type_of% (@ATGV3.Upper.PairFrame.subgroup_orbit.{v310q0,v310q1})) :=
  ⟨@ATGV3.Upper.PairFrame.of_regular_product.{v308q0,v308q1,v308q2,v308q3},
   @ATGV3.Upper.PairFrame.exists_of_regular_product.{v305q0,v305q1,v305q2,v305q3},
   @ATGV3.Upper.PairFrame.direct_product.{v304q0,v304q1},
   @ATGV3.Upper.PairFrame.number_field_upper.{v307q0,v307q1,v307q2,v307q3,v307q4},
   @ATGV3.Upper.PairFrame.two_orbit_upper.{v311q0,v311q1},
   @ATGV3.Upper.PairFrame.two_orbit_witness.{v312q0,v312q1,v312q2,v312q3,v312q4,v312q5,v312q6},
   @ATGV3.Upper.PairFrame.subgroup_orbit.{v310q0,v310q1}⟩
#print axioms clausePPairUpper

/-- Conjunction of exact source clauses registered for c:twoCycles. -/
theorem clauseCTwoCycles.{v321q0,v321q1,v321q2,v321q3} :
    (type_of% (@ATGV3.Upper.twoCycles_upper.{v321q0,v321q1,v321q2,v321q3})) :=
  @ATGV3.Upper.twoCycles_upper.{v321q0,v321q1,v321q2,v321q3}
#print axioms clauseCTwoCycles

/-- Conjunction of exact source clauses registered for c:small. -/
theorem clauseCSmall :
    (type_of% (@ATGV3.Realization.OrbitEvaluation.small_degree_minimum)) ∧
    (type_of% (@ATGV3.Realization.OrbitEvaluation.degree_two_to_seven_minimum)) ∧
    (type_of% (@ATGV3.Realization.OrbitEvaluation.small_degree_ambient_minimum)) :=
  ⟨@ATGV3.Realization.OrbitEvaluation.small_degree_minimum,
   @ATGV3.Realization.OrbitEvaluation.degree_two_to_seven_minimum,
   @ATGV3.Realization.OrbitEvaluation.small_degree_ambient_minimum⟩
#print axioms clauseCSmall

/-- Conjunction of exact source clauses registered for c:effective. -/
theorem clauseCEffective :
    (type_of% (@ATGV3.Realization.OrbitEvaluation.feasible_gcd)) ∧
    (type_of% (@ATGV3.Realization.Criterion.tableSearch_iff)) ∧
    (type_of% (@ATGV3.Realization.OrbitEvaluation.search_minimum)) ∧
    (type_of% (@ATGV3.Realization.OrbitEvaluation.search_ambient_minimum)) :=
  ⟨@ATGV3.Realization.OrbitEvaluation.feasible_gcd,
   @ATGV3.Realization.Criterion.tableSearch_iff,
   @ATGV3.Realization.OrbitEvaluation.search_minimum,
   @ATGV3.Realization.OrbitEvaluation.search_ambient_minimum⟩
#print axioms clauseCEffective

/-- Conjunction of exact source clauses registered for l:scalar. -/
theorem clauseLScalar.{v63q0,v63q1,v295q0,v295q1,v295q2,v296q0,v296q1,v296q2,v297q0,v297q1,v297q2,v297q3} :
    (type_of% (@ATGV3.Realization.Rectangular.width_one_iff)) ∧
    (type_of% (@ATGV3.Descent.content_exponent_iff.{v63q0,v63q1})) ∧
    (type_of% (@ATGV3.Descent.scalarThreshold_product)) ∧
    (type_of% (@ATGV3.Realization.scalar_quotients_integral.{v295q0,v295q1,v295q2})) ∧
    (type_of% (@ATGV3.Realization.scalar_witness_iff.{v296q0,v296q1,v296q2})) ∧
    (type_of% (@ATGV3.Realization.signed_weight_thresholds.{v297q0,v297q1,v297q2,v297q3})) ∧
    (type_of% (@ATGV3.Realization.OrbitEvaluation.scalar_ambient_minimum)) ∧
    (type_of% (@ATGV3.Realization.OrbitEvaluation.scalar_minimum_value)) :=
  ⟨@ATGV3.Realization.Rectangular.width_one_iff,
   @ATGV3.Descent.content_exponent_iff.{v63q0,v63q1},
   @ATGV3.Descent.scalarThreshold_product,
   @ATGV3.Realization.scalar_quotients_integral.{v295q0,v295q1,v295q2},
   @ATGV3.Realization.scalar_witness_iff.{v296q0,v296q1,v296q2},
   @ATGV3.Realization.signed_weight_thresholds.{v297q0,v297q1,v297q2,v297q3},
   @ATGV3.Realization.OrbitEvaluation.scalar_ambient_minimum,
   @ATGV3.Realization.OrbitEvaluation.scalar_minimum_value⟩
#print axioms clauseLScalar

/-- Conjunction of exact source clauses registered for l:localcenter. -/
theorem clauseLLocalcenter.{v62q0,v62q1,v62q2,v62q3,v62q4,v67q0,v67q1,v60q0,v60q1,v60q2,v60q3,v60q4,v60q5,v60q6,v64q0,v64q1,v64q2,v64q3,v64q4,v64q5,v64q6,v65q0,v65q1,v65q2,v65q3,v65q4,v61q0,v61q1,v61q2,v61q3,v61q4} :
    (type_of% (@ATGV3.Descent.LocalInteger.integral_centres_rat.{v62q0,v62q1,v62q2,v62q3,v62q4})) ∧
    (type_of% (@ATGV3.Fiber.PrimeFibre.localResidue.{v67q0,v67q1})) ∧
    (type_of% (@ATGV3.Descent.LocalInteger.both_of_fibre.{v60q0,v60q1,v60q2,v60q3,v60q4,v60q5,v60q6})) ∧
    (type_of% (@ATGV3.Descent.order_local_center.{v64q0,v64q1,v64q2,v64q3,v64q4,v64q5,v64q6})) ∧
    (type_of% (@ATGV3.Descent.preservingCenter_iff.{v65q0,v65q1,v65q2,v65q3,v65q4})) ∧
    (type_of% (@ATGV3.Descent.LocalInteger.integral_centres.{v61q0,v61q1,v61q2,v61q3,v61q4})) :=
  ⟨@ATGV3.Descent.LocalInteger.integral_centres_rat.{v62q0,v62q1,v62q2,v62q3,v62q4},
   @ATGV3.Fiber.PrimeFibre.localResidue.{v67q0,v67q1},
   @ATGV3.Descent.LocalInteger.both_of_fibre.{v60q0,v60q1,v60q2,v60q3,v60q4,v60q5,v60q6},
   @ATGV3.Descent.order_local_center.{v64q0,v64q1,v64q2,v64q3,v64q4,v64q5,v64q6},
   @ATGV3.Descent.preservingCenter_iff.{v65q0,v65q1,v65q2,v65q3,v65q4},
   @ATGV3.Descent.LocalInteger.integral_centres.{v61q0,v61q1,v61q2,v61q3,v61q4}⟩
#print axioms clauseLLocalcenter

/-- Conjunction of exact source clauses registered for p:missing. -/
theorem clausePMissing.{v77q0,v77q1,v63q0,v63q1,v78q0,v78q1,v70q0,v70q1,v70q2,v70q3,v70q4,v70q5,v70q6,v70q7,v70q8} :
    (type_of% (@ATGV3.Fiber.missing_ambient)) ∧
    (type_of% (@ATGV3.Fiber.scaled_content_bound.{v77q0,v77q1})) ∧
    (type_of% (@ATGV3.Descent.content_exponent_iff.{v63q0,v63q1})) ∧
    (type_of% (@ATGV3.Fiber.missing_actual)) ∧
    (type_of% (@ATGV3.Fiber.missing_scalar)) ∧
    (type_of% (@ATGV3.Fiber.scaled_integer_order.{v78q0,v78q1})) ∧
    (type_of% (@ATGV3.Fiber.max_content_scaled.{v70q0,v70q1,v70q2,v70q3,v70q4,v70q5,v70q6,v70q7,v70q8})) ∧
    (type_of% (@ATGV3.Fiber.missing_all_primes)) ∧
    (type_of% (@ATGV3.Fiber.missing_denominator_iff)) :=
  ⟨@ATGV3.Fiber.missing_ambient,
   @ATGV3.Fiber.scaled_content_bound.{v77q0,v77q1},
   @ATGV3.Descent.content_exponent_iff.{v63q0,v63q1},
   @ATGV3.Fiber.missing_actual,
   @ATGV3.Fiber.missing_scalar,
   @ATGV3.Fiber.scaled_integer_order.{v78q0,v78q1},
   @ATGV3.Fiber.max_content_scaled.{v70q0,v70q1,v70q2,v70q3,v70q4,v70q5,v70q6,v70q7,v70q8},
   @ATGV3.Fiber.missing_all_primes,
   @ATGV3.Fiber.missing_denominator_iff⟩
#print axioms clausePMissing

/-- Conjunction of exact source clauses registered for t:full. -/
theorem clauseTFull :
    (type_of% (@ATGV3.Fiber.full_prime_fibres)) ∧
    (type_of% (@ATGV3.Fiber.full_denominators)) ∧
    (type_of% (@ATGV3.Realization.OrbitEvaluation.full_ambient_denominators)) :=
  ⟨@ATGV3.Fiber.full_prime_fibres,
   @ATGV3.Fiber.full_denominators,
   @ATGV3.Realization.OrbitEvaluation.full_ambient_denominators⟩
#print axioms clauseTFull

/-- Conjunction of exact source clauses registered for t:cost. -/
theorem clauseTCost.{v111q0,v111q1,v111q2,v111q3} :
    (type_of% (@ATGV3.Minors.single_lower.{v111q0,v111q1,v111q2,v111q3})) ∧
    (type_of% (@ATGV3.Minors.simultaneous_sharp)) ∧
    (type_of% (@ATGV3.Minors.minimum_height)) ∧
    (type_of% (@ATGV3.Minors.single_cost_ambient)) ∧
    (type_of% (@ATGV3.Minors.paper_single_cost)) :=
  ⟨@ATGV3.Minors.single_lower.{v111q0,v111q1,v111q2,v111q3},
   @ATGV3.Minors.simultaneous_sharp,
   @ATGV3.Minors.minimum_height,
   @ATGV3.Minors.single_cost_ambient,
   @ATGV3.Minors.paper_single_cost⟩
#print axioms clauseTCost

/-- Conjunction of exact source clauses registered for l:short. -/
theorem clauseLShort.{v303q0,v302q0,v302q1,v301q0,v301q1} :
    (type_of% (@ATGV3.ShortBox.short_number_field.{v303q0})) ∧
    (type_of% (@ATGV3.ShortBox.short_fractional.{v302q0,v302q1})) ∧
    (type_of% (@ATGV3.ShortBox.short_finite_index.{v301q0,v301q1})) :=
  ⟨@ATGV3.ShortBox.short_number_field.{v303q0},
   @ATGV3.ShortBox.short_fractional.{v302q0,v302q1},
   @ATGV3.ShortBox.short_finite_index.{v301q0,v301q1}⟩
#print axioms clauseLShort

/-- Conjunction of exact source clauses registered for c:infinite. -/
theorem clauseCInfinite.{v83q0,v83q1} :
    (type_of% (@ATGV3.Gamma.cyclic_sharp)) ∧
    (type_of% (@ATGV3.Gamma.cyclic_costs)) ∧
    (type_of% (@ATGV3.Gamma.unbounded_beta.{v83q0,v83q1})) ∧
    (type_of% (@ATGV3.Gamma.stable_of_generator)) ∧
    (type_of% (@ATGV3.Gamma.cost_of_generator)) :=
  ⟨@ATGV3.Gamma.cyclic_sharp,
   @ATGV3.Gamma.cyclic_costs,
   @ATGV3.Gamma.unbounded_beta.{v83q0,v83q1},
   @ATGV3.Gamma.stable_of_generator,
   @ATGV3.Gamma.cost_of_generator⟩
#print axioms clauseCInfinite

/-- Conjunction of exact source clauses registered for t:joint. -/
theorem clauseTJoint.{v102q0,v102q1,v102q2,v102q3} :
    (type_of% (@ATGV3.Minors.joint_cost_ambient)) ∧
    (type_of% (@ATGV3.Upper.joint_dimension)) ∧
    (type_of% (@ATGV3.Minors.joint_lower.{v102q0,v102q1,v102q2,v102q3})) ∧
    (type_of% (@ATGV3.Upper.sharp_joint)) ∧
    (type_of% (@ATGV3.Minors.joint_minimum)) ∧
    (type_of% (@ATGV3.Upper.radix_joint)) ∧
    (type_of% (@ATGV3.Upper.joint_ambient_minimum)) ∧
    (type_of% (@ATGV3.Minors.joint_width_and_endpoints)) ∧
    (type_of% (@ATGV3.Upper.joint_separate_minimum)) ∧
    (type_of% (@ATGV3.Minors.paper_joint_cost)) :=
  ⟨@ATGV3.Minors.joint_cost_ambient,
   @ATGV3.Upper.joint_dimension,
   @ATGV3.Minors.joint_lower.{v102q0,v102q1,v102q2,v102q3},
   @ATGV3.Upper.sharp_joint,
   @ATGV3.Minors.joint_minimum,
   @ATGV3.Upper.radix_joint,
   @ATGV3.Upper.joint_ambient_minimum,
   @ATGV3.Minors.joint_width_and_endpoints,
   @ATGV3.Upper.joint_separate_minimum,
   @ATGV3.Minors.paper_joint_cost⟩
#print axioms clauseTJoint

/-- Conjunction of exact source clauses registered for p:jointquad. -/
theorem clausePJointquad.{v106q0,v106q1,v106q2,v106q3} :
    (type_of% (@ATGV3.Minors.quad_lower.{v106q0,v106q1,v106q2,v106q3})) ∧
    (type_of% (@ATGV3.Minors.chain_of_increasing)) ∧
    (type_of% (@ATGV3.Minors.quad_profile)) ∧
    (type_of% (@ATGV3.Minors.consecutive_count)) ∧
    (type_of% (@ATGV3.Minors.consecutive_chain)) ∧
    (type_of% (@ATGV3.Upper.sharp_quadratic)) ∧
    (type_of% (@ATGV3.Minors.quadratic_minimum)) ∧
    (type_of% (@ATGV3.Upper.quadratic_ambient_minimum)) :=
  ⟨@ATGV3.Minors.quad_lower.{v106q0,v106q1,v106q2,v106q3},
   @ATGV3.Minors.chain_of_increasing,
   @ATGV3.Minors.quad_profile,
   @ATGV3.Minors.consecutive_count,
   @ATGV3.Minors.consecutive_chain,
   @ATGV3.Upper.sharp_quadratic,
   @ATGV3.Minors.quadratic_minimum,
   @ATGV3.Upper.quadratic_ambient_minimum⟩
#print axioms clausePJointquad

/-- Conjunction of exact source clauses registered for p:bq. -/
theorem clausePBq :
    (type_of% (@ATGV3.Biquadratic.Explicit.four_exact)) ∧
    (type_of% (@ATGV3.Biquadratic.basis_rectangular)) ∧
    (type_of% (@ATGV3.Biquadratic.Explicit.four_ambient_minimum)) :=
  ⟨@ATGV3.Biquadratic.Explicit.four_exact,
   @ATGV3.Biquadratic.basis_rectangular,
   @ATGV3.Biquadratic.Explicit.four_ambient_minimum⟩
#print axioms clausePBq

end ATGV3.Submission

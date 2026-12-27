/-
Copyright (c) 2026 Chunqing Liu and Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import ATG.P12.All

/-! Root type and transitive axiom queries. See the separate run receipts. -/

#check @ATG.P12.quadratic_feas_iff
#print axioms ATG.P12.quadratic_feas_iff

#check @ATG.P12.principal_spectra_characterization
#print axioms ATG.P12.principal_spectra_characterization

#check @ATG.P12.fixed_format_principal_spectra
#print axioms ATG.P12.fixed_format_principal_spectra

#check @ATG.Factor.of_integral_entries
#print axioms ATG.Factor.of_integral_entries

#check @ATG.Factor.quad_to_split
#print axioms ATG.Factor.quad_to_split

#check @ATG.Factor.split_to_quad
#print axioms ATG.Factor.split_to_quad

#check @ATG.Feas.cancel
#print axioms ATG.Feas.cancel

#check @ATG.Feas.mul
#print axioms ATG.Feas.mul

#check @ATG.Feas.of_dvd
#print axioms ATG.Feas.of_dvd

#check @ATG.Feas.refl
#print axioms ATG.Feas.refl

#check @ATG.Geo.Fiber.decompose
#print axioms ATG.Geo.Fiber.decompose

#check @ATG.Geo.Fiber.graph
#print axioms ATG.Geo.Fiber.graph

#check @ATG.Geo.Fiber.least_exists
#print axioms ATG.Geo.Fiber.least_exists

#check @ATG.Geo.Fiber.square_isolate
#print axioms ATG.Geo.Fiber.square_isolate

#check @ATG.Geo.Fiber.travel
#print axioms ATG.Geo.Fiber.travel

#check @ATG.Geo.Fiber.width_part
#print axioms ATG.Geo.Fiber.width_part

#check @ATG.Geo.Fiber.width_transfer
#print axioms ATG.Geo.Fiber.width_transfer

#check @ATG.Geo.closure_fixed
#print axioms ATG.Geo.closure_fixed

#check @ATG.Geo.closure_fixed_sym
#print axioms ATG.Geo.closure_fixed_sym

#check @ATG.Geo.linear_universal
#print axioms ATG.Geo.linear_universal

#check @ATG.Geo.marked_dyadic
#print axioms ATG.Geo.marked_dyadic

#check @ATG.Geo.marked_lower
#print axioms ATG.Geo.marked_lower

#check @ATG.Geo.marked_table_iff
#print axioms ATG.Geo.marked_table_iff

#check @ATG.Geo.marked_table_min
#print axioms ATG.Geo.marked_table_min

#check @ATG.Geo.max_op
#print axioms ATG.Geo.max_op

#check @ATG.Geo.mean_op
#print axioms ATG.Geo.mean_op

#check @ATG.Geo.short_labels
#print axioms ATG.Geo.short_labels

#check @ATG.Geo.square_matrixTensor_iff
#print axioms ATG.Geo.square_matrixTensor_iff

#check @ATG.Geo.sum_op
#print axioms ATG.Geo.sum_op

#check @ATG.P12.Center.CentralAction
#print axioms ATG.P12.Center.CentralAction

#check @ATG.P12.Center.Concise
#print axioms ATG.P12.Center.Concise

#check @ATG.P12.Center.Primitive
#print axioms ATG.P12.Center.Primitive

#check @ATG.P12.Center.Sites
#print axioms ATG.P12.Center.Sites

#check @ATG.P12.Center.act_site_comp
#print axioms ATG.P12.Center.act_site_comp

#check @ATG.P12.Center.assemble
#print axioms ATG.P12.Center.assemble

#check @ATG.P12.Center.blockMatrix
#print axioms ATG.P12.Center.blockMatrix

#check @ATG.P12.Center.blockMatrix_add
#print axioms ATG.P12.Center.blockMatrix_add

#check @ATG.P12.Center.blockMatrix_mul
#print axioms ATG.P12.Center.blockMatrix_mul

#check @ATG.P12.Center.blockMatrix_smul
#print axioms ATG.P12.Center.blockMatrix_smul

#check @ATG.P12.Center.centerConjugation
#print axioms ATG.P12.Center.centerConjugation

#check @ATG.P12.Center.centerProductEquiv
#print axioms ATG.P12.Center.centerProductEquiv

#check @ATG.P12.Center.central_action_products
#print axioms ATG.P12.Center.central_action_products

#check @ATG.P12.Center.central_add
#print axioms ATG.P12.Center.central_add

#check @ATG.P12.Center.central_blocks_iff
#print axioms ATG.P12.Center.central_blocks_iff

#check @ATG.P12.Center.central_conjugation_iff
#print axioms ATG.P12.Center.central_conjugation_iff

#check @ATG.P12.Center.central_diagonal_blocks
#print axioms ATG.P12.Center.central_diagonal_blocks

#check @ATG.P12.Center.central_extension_iff
#print axioms ATG.P12.Center.central_extension_iff

#check @ATG.P12.Center.central_scalar
#print axioms ATG.P12.Center.central_scalar

#check @ATG.P12.Center.commRingOfConcise
#print axioms ATG.P12.Center.commRingOfConcise

#check @ATG.P12.Center.commonCenter
#print axioms ATG.P12.Center.commonCenter

#check @ATG.P12.Center.common_action_block_diagonal
#print axioms ATG.P12.Center.common_action_block_diagonal

#check @ATG.P12.Center.common_center_finite
#print axioms ATG.P12.Center.common_center_finite

#check @ATG.P12.Center.common_center_mul_comm
#print axioms ATG.P12.Center.common_center_mul_comm

#check @ATG.P12.Center.commute_of_concise
#print axioms ATG.P12.Center.commute_of_concise

#check @ATG.P12.Center.concise_direct_sum
#print axioms ATG.P12.Center.concise_direct_sum

#check @ATG.P12.Center.cycleTensor
#print axioms ATG.P12.Center.cycleTensor

#check @ATG.P12.Center.cycle_action
#print axioms ATG.P12.Center.cycle_action

#check @ATG.P12.Center.directSum
#print axioms ATG.P12.Center.directSum

#check @ATG.P12.Center.effectiveDimensions
#print axioms ATG.P12.Center.effectiveDimensions

#check @ATG.P12.Center.effective_dimensions_preserved
#print axioms ATG.P12.Center.effective_dimensions_preserved

#check @ATG.P12.Center.effective_support_isomorphisms
#print axioms ATG.P12.Center.effective_support_isomorphisms

#check @ATG.P12.Center.eq_of_spanning_columns
#print axioms ATG.P12.Center.eq_of_spanning_columns

#check @ATG.P12.Center.extendTensor
#print axioms ATG.P12.Center.extendTensor

#check @ATG.P12.Center.firstFlattening
#print axioms ATG.P12.Center.firstFlattening

#check @ATG.P12.Center.first_flattening_dimension
#print axioms ATG.P12.Center.first_flattening_dimension

#check @ATG.P12.Center.flattening_dimensions_positive
#print axioms ATG.P12.Center.flattening_dimensions_positive

#check @ATG.P12.Center.mat
#print axioms ATG.P12.Center.mat

#check @ATG.P12.Center.op₁
#print axioms ATG.P12.Center.op₁

#check @ATG.P12.Center.op₁_mul
#print axioms ATG.P12.Center.op₁_mul

#check @ATG.P12.Center.op₁₂
#print axioms ATG.P12.Center.op₁₂

#check @ATG.P12.Center.op₁₃
#print axioms ATG.P12.Center.op₁₃

#check @ATG.P12.Center.op₂
#print axioms ATG.P12.Center.op₂

#check @ATG.P12.Center.op₂_mul
#print axioms ATG.P12.Center.op₂_mul

#check @ATG.P12.Center.op₂₃
#print axioms ATG.P12.Center.op₂₃

#check @ATG.P12.Center.op₃
#print axioms ATG.P12.Center.op₃

#check @ATG.P12.Center.op₃_mul
#print axioms ATG.P12.Center.op₃_mul

#check @ATG.P12.Center.pieces_exist
#print axioms ATG.P12.Center.pieces_exist

#check @ATG.P12.Center.pieces_unique
#print axioms ATG.P12.Center.pieces_unique

#check @ATG.P12.Center.primitive_center_decomposition
#print axioms ATG.P12.Center.primitive_center_decomposition

#check @ATG.P12.Center.primitive_map_iff
#print axioms ATG.P12.Center.primitive_map_iff

#check @ATG.P12.Center.site_actions_on_summand
#print axioms ATG.P12.Center.site_actions_on_summand

#check @ATG.P12.Center.sitesConjugation
#print axioms ATG.P12.Center.sitesConjugation

#check @ATG.P12.Center.summandMap
#print axioms ATG.P12.Center.summandMap

#check @ATG.P12.Center.summand_dimensions_preserved
#print axioms ATG.P12.Center.summand_dimensions_preserved

#check @ATG.P12.Center.summand_map_injective
#print axioms ATG.P12.Center.summand_map_injective

#check @ATG.P12.Center.supp
#print axioms ATG.P12.Center.supp

#check @ATG.P12.Center.support_image
#print axioms ATG.P12.Center.support_image

#check @ATG.P12.Center.support_iso
#print axioms ATG.P12.Center.support_iso

#check @ATG.P12.Center.support_le_image
#print axioms ATG.P12.Center.support_le_image

#check @ATG.P12.Center.tensor_primitive_summands
#print axioms ATG.P12.Center.tensor_primitive_summands

#check @ATG.P12.Center.transport_actions
#print axioms ATG.P12.Center.transport_actions

#check @ATG.P12.Center.transport_primitive
#print axioms ATG.P12.Center.transport_primitive

#check @ATG.P12.Center.transport_summand
#print axioms ATG.P12.Center.transport_summand

#check @ATG.P12.Center.undo_site_units
#print axioms ATG.P12.Center.undo_site_units

#check @ATG.P12.Center.unitConjugation
#print axioms ATG.P12.Center.unitConjugation

#check @ATG.P12.Center.unit_action_injective
#print axioms ATG.P12.Center.unit_action_injective

#check @ATG.P12.ExactAt
#print axioms ATG.P12.ExactAt

#check @ATG.P12.MinimaInequalities.coefficient_minimum_le
#print axioms ATG.P12.MinimaInequalities.coefficient_minimum_le

#check @ATG.P12.MinimaInequalities.normalize_covector
#print axioms ATG.P12.MinimaInequalities.normalize_covector

#check @ATG.P12.MinimaInequalities.primitive_pure_minimum_exists
#print axioms ATG.P12.MinimaInequalities.primitive_pure_minimum_exists

#check @ATG.P12.MinimaInequalities.primitive_pure_value_exists
#print axioms ATG.P12.MinimaInequalities.primitive_pure_value_exists

#check @ATG.P12.MinimaInequalities.pure_minimum_le
#print axioms ATG.P12.MinimaInequalities.pure_minimum_le

#check @ATG.P12.MinimaTransport.annihilator_support
#print axioms ATG.P12.MinimaTransport.annihilator_support

#check @ATG.P12.MinimaTransport.contract_action
#print axioms ATG.P12.MinimaTransport.contract_action

#check @ATG.P12.MinimaTransport.contract_scaled
#print axioms ATG.P12.MinimaTransport.contract_scaled

#check @ATG.P12.MinimaTransport.matrixOver
#print axioms ATG.P12.MinimaTransport.matrixOver

#check @ATG.P12.MinimaTransport.pullCov
#print axioms ATG.P12.MinimaTransport.pullCov

#check @ATG.P12.MinimaTransport.pull_block_annihilators
#print axioms ATG.P12.MinimaTransport.pull_block_annihilators

#check @ATG.P12.MinimaTransport.pull_integral
#print axioms ATG.P12.MinimaTransport.pull_integral

#check @ATG.P12.MinimaTransport.pure_nonzero_values_transport
#print axioms ATG.P12.MinimaTransport.pure_nonzero_values_transport

#check @ATG.P12.MinimaTransport.scaled_coefficients_transport
#print axioms ATG.P12.MinimaTransport.scaled_coefficients_transport

#check @ATG.P12.PositiveDenominator
#print axioms ATG.P12.PositiveDenominator

#check @ATG.P12.QuadraticCosts
#print axioms ATG.P12.QuadraticCosts

#check @ATG.P12.RootContractions.CovectorPair
#print axioms ATG.P12.RootContractions.CovectorPair

#check @ATG.P12.RootContractions.annihilator₁
#print axioms ATG.P12.RootContractions.annihilator₁

#check @ATG.P12.RootContractions.annihilator₂
#print axioms ATG.P12.RootContractions.annihilator₂

#check @ATG.P12.RootContractions.annihilator₃
#print axioms ATG.P12.RootContractions.annihilator₃

#check @ATG.P12.RootContractions.contract
#print axioms ATG.P12.RootContractions.contract

#check @ATG.P12.RootContractions.contract_add_tensor
#print axioms ATG.P12.RootContractions.contract_add_tensor

#check @ATG.P12.RootContractions.contract_add₁
#print axioms ATG.P12.RootContractions.contract_add₁

#check @ATG.P12.RootContractions.contract_add₂
#print axioms ATG.P12.RootContractions.contract_add₂

#check @ATG.P12.RootContractions.contract_add₃
#print axioms ATG.P12.RootContractions.contract_add₃

#check @ATG.P12.RootContractions.contract_smul₁
#print axioms ATG.P12.RootContractions.contract_smul₁

#check @ATG.P12.RootContractions.contract_smul₂
#print axioms ATG.P12.RootContractions.contract_smul₂

#check @ATG.P12.RootContractions.contract_smul₃
#print axioms ATG.P12.RootContractions.contract_smul₃

#check @ATG.P12.RootContractions.contract_sum_tensor
#print axioms ATG.P12.RootContractions.contract_sum_tensor

#check @ATG.P12.RootContractions.inputEval
#print axioms ATG.P12.RootContractions.inputEval

#check @ATG.P12.RootContractions.inputFactor
#print axioms ATG.P12.RootContractions.inputFactor

#check @ATG.P12.RootContractions.inputRep
#print axioms ATG.P12.RootContractions.inputRep

#check @ATG.P12.RootContractions.input_eval_difference
#print axioms ATG.P12.RootContractions.input_eval_difference

#check @ATG.P12.RootContractions.input_rep_eval
#print axioms ATG.P12.RootContractions.input_rep_eval

#check @ATG.P12.RootContractions.input_rep_integral
#print axioms ATG.P12.RootContractions.input_rep_integral

#check @ATG.P12.RootContractions.integralCovector
#print axioms ATG.P12.RootContractions.integralCovector

#check @ATG.P12.RootContractions.integralPair
#print axioms ATG.P12.RootContractions.integralPair

#check @ATG.P12.RootContractions.mem_annihilator_sum₁
#print axioms ATG.P12.RootContractions.mem_annihilator_sum₁

#check @ATG.P12.RootContractions.mem_annihilator_sum₂
#print axioms ATG.P12.RootContractions.mem_annihilator_sum₂

#check @ATG.P12.RootContractions.mem_annihilator_sum₃
#print axioms ATG.P12.RootContractions.mem_annihilator_sum₃

#check @ATG.P12.RootContractions.numerator
#print axioms ATG.P12.RootContractions.numerator

#check @ATG.P12.RootContractions.numerator_mem
#print axioms ATG.P12.RootContractions.numerator_mem

#check @ATG.P12.RootContractions.outputEval
#print axioms ATG.P12.RootContractions.outputEval

#check @ATG.P12.RootContractions.outputFactor
#print axioms ATG.P12.RootContractions.outputFactor

#check @ATG.P12.RootContractions.outputRep
#print axioms ATG.P12.RootContractions.outputRep

#check @ATG.P12.RootContractions.output_eval_difference
#print axioms ATG.P12.RootContractions.output_eval_difference

#check @ATG.P12.RootContractions.output_rep_eval
#print axioms ATG.P12.RootContractions.output_rep_eval

#check @ATG.P12.RootContractions.output_rep_integral
#print axioms ATG.P12.RootContractions.output_rep_integral

#check @ATG.P12.RootContractions.pack
#print axioms ATG.P12.RootContractions.pack

#check @ATG.P12.RootContractions.pureAt
#print axioms ATG.P12.RootContractions.pureAt

#check @ATG.P12.RootContractions.pureValues
#print axioms ATG.P12.RootContractions.pureValues

#check @ATG.P12.RootContractions.pure_input_rep
#print axioms ATG.P12.RootContractions.pure_input_rep

#check @ATG.P12.RootContractions.pure_of_scaled_difference
#print axioms ATG.P12.RootContractions.pure_of_scaled_difference

#check @ATG.P12.RootContractions.pure_output_rep
#print axioms ATG.P12.RootContractions.pure_output_rep

#check @ATG.P12.RootContractions.quad_contract_isolated_root
#print axioms ATG.P12.RootContractions.quad_contract_isolated_root

#check @ATG.P12.RootContractions.quad_contract_representatives
#print axioms ATG.P12.RootContractions.quad_contract_representatives

#check @ATG.P12.RootContractions.quad_gap_times
#print axioms ATG.P12.RootContractions.quad_gap_times

#check @ATG.P12.RootContractions.quad_kron_contract
#print axioms ATG.P12.RootContractions.quad_kron_contract

#check @ATG.P12.RootContractions.quad_kron_root_blocks
#print axioms ATG.P12.RootContractions.quad_kron_root_blocks

#check @ATG.P12.RootContractions.rootBlock
#print axioms ATG.P12.RootContractions.rootBlock

#check @ATG.P12.RootContractions.rootPureAt
#print axioms ATG.P12.RootContractions.rootPureAt

#check @ATG.P12.RootContractions.rootPureValues
#print axioms ATG.P12.RootContractions.rootPureValues

#check @ATG.P12.RootContractions.root_block_annihilator₁
#print axioms ATG.P12.RootContractions.root_block_annihilator₁

#check @ATG.P12.RootContractions.root_block_annihilator₂
#print axioms ATG.P12.RootContractions.root_block_annihilator₂

#check @ATG.P12.RootContractions.root_block_annihilator₃
#print axioms ATG.P12.RootContractions.root_block_annihilator₃

#check @ATG.P12.RootContractions.root_block_contract
#print axioms ATG.P12.RootContractions.root_block_contract

#check @ATG.P12.RootContractions.root_coefficients_mem_iff
#print axioms ATG.P12.RootContractions.root_coefficients_mem_iff

#check @ATG.P12.RootContractions.root_gap_sq
#print axioms ATG.P12.RootContractions.root_gap_sq

#check @ATG.P12.RootContractions.root_pure_nonzero_values_eq_image
#print axioms ATG.P12.RootContractions.root_pure_nonzero_values_eq_image

#check @ATG.P12.RootContractions.root_pure_values_both
#print axioms ATG.P12.RootContractions.root_pure_values_both

#check @ATG.P12.RootContractions.root_pure_values_eq_image
#print axioms ATG.P12.RootContractions.root_pure_values_eq_image

#check @ATG.P12.ValuationShifts.AdditiveOnNonzero
#print axioms ATG.P12.ValuationShifts.AdditiveOnNonzero

#check @ATG.P12.ValuationShifts.coefficientValuations
#print axioms ATG.P12.ValuationShifts.coefficientValuations

#check @ATG.P12.ValuationShifts.coefficient_valuation_exists_least
#print axioms ATG.P12.ValuationShifts.coefficient_valuation_exists_least

#check @ATG.P12.ValuationShifts.exists_isLeast_of_discrete_range
#print axioms ATG.P12.ValuationShifts.exists_isLeast_of_discrete_range

#check @ATG.P12.ValuationShifts.familyPureValues
#print axioms ATG.P12.ValuationShifts.familyPureValues

#check @ATG.P12.ValuationShifts.integral_contract_mem
#print axioms ATG.P12.ValuationShifts.integral_contract_mem

#check @ATG.P12.ValuationShifts.isLeast_coefficient_discriminant_shift
#print axioms ATG.P12.ValuationShifts.isLeast_coefficient_discriminant_shift

#check @ATG.P12.ValuationShifts.isLeast_coefficient_gap_shift
#print axioms ATG.P12.ValuationShifts.isLeast_coefficient_gap_shift

#check @ATG.P12.ValuationShifts.isLeast_pure_discriminant_shift
#print axioms ATG.P12.ValuationShifts.isLeast_pure_discriminant_shift

#check @ATG.P12.ValuationShifts.nonzeroValuations
#print axioms ATG.P12.ValuationShifts.nonzeroValuations

#check @ATG.P12.ValuationShifts.nonzero_valuations_mul_image
#print axioms ATG.P12.ValuationShifts.nonzero_valuations_mul_image

#check @ATG.P12.ValuationShifts.pure_valuation_exists_least_of_discrete
#print axioms ATG.P12.ValuationShifts.pure_valuation_exists_least_of_discrete

#check @ATG.P12.ValuationShifts.rootBlockFamily
#print axioms ATG.P12.ValuationShifts.rootBlockFamily

#check @ATG.P12.ValuationShifts.rootFamilyPureValues
#print axioms ATG.P12.ValuationShifts.rootFamilyPureValues

#check @ATG.P12.ValuationShifts.root_family_pure_valuation_set_shift
#print axioms ATG.P12.ValuationShifts.root_family_pure_valuation_set_shift

#check @ATG.P12.ValuationShifts.root_family_pure_values_eq_image
#print axioms ATG.P12.ValuationShifts.root_family_pure_values_eq_image

#check @ATG.P12.ValuationShifts.value_discriminant
#print axioms ATG.P12.ValuationShifts.value_discriminant

#check @ATG.P12.approximate_cuts_preserving_zeros
#print axioms ATG.P12.approximate_cuts_preserving_zeros

#check @ATG.P12.approximate_positive_cuts
#print axioms ATG.P12.approximate_positive_cuts

#check @ATG.P12.arithmetic_weight_windows
#print axioms ATG.P12.arithmetic_weight_windows

#check @ATG.P12.block_direct
#print axioms ATG.P12.block_direct

#check @ATG.P12.closure_fixed_directed
#print axioms ATG.P12.closure_fixed_directed

#check @ATG.P12.closure_quadratic_costs
#print axioms ATG.P12.closure_quadratic_costs

#check @ATG.P12.closure_quadratic_l1
#print axioms ATG.P12.closure_quadratic_l1

#check @ATG.P12.common_factor_cancellation
#print axioms ATG.P12.common_factor_cancellation

#check @ATG.P12.direct_integral
#print axioms ATG.P12.direct_integral

#check @ATG.P12.distinct_zero_cost
#print axioms ATG.P12.distinct_zero_cost

#check @ATG.P12.drop_zero_cut_weights
#print axioms ATG.P12.drop_zero_cut_weights

#check @ATG.P12.exact_at_iff
#print axioms ATG.P12.exact_at_iff

#check @ATG.P12.hamming_cost
#print axioms ATG.P12.hamming_cost

#check @ATG.P12.hamming_rational_least
#print axioms ATG.P12.hamming_rational_least

#check @ATG.P12.hamming_spectrum
#print axioms ATG.P12.hamming_spectrum

#check @ATG.P12.hamming_zero_iff_positive_coordinates
#print axioms ATG.P12.hamming_zero_iff_positive_coordinates

#check @ATG.P12.integer_directed_realization
#print axioms ATG.P12.integer_directed_realization

#check @ATG.P12.integer_feas_trans
#print axioms ATG.P12.integer_feas_trans

#check @ATG.P12.integer_rational_iff
#print axioms ATG.P12.integer_rational_iff

#check @ATG.P12.integral_basis_spectrum
#print axioms ATG.P12.integral_basis_spectrum

#check @ATG.P12.k32Distance
#print axioms ATG.P12.k32Distance

#check @ATG.P12.k32Weights
#print axioms ATG.P12.k32Weights

#check @ATG.P12.k32_exact_cost
#print axioms ATG.P12.k32_exact_cost

#check @ATG.P12.k32_not_mem_cut_cone
#print axioms ATG.P12.k32_not_mem_cut_cone

#check @ATG.P12.k32_weights_pos
#print axioms ATG.P12.k32_weights_pos

#check @ATG.P12.markedWindowWeights
#print axioms ATG.P12.markedWindowWeights

#check @ATG.P12.marked_window_feas_fifteen
#print axioms ATG.P12.marked_window_feas_fifteen

#check @ATG.P12.marked_window_is_least
#print axioms ATG.P12.marked_window_is_least

#check @ATG.P12.marked_window_not_principal
#print axioms ATG.P12.marked_window_not_principal

#check @ATG.P12.numericalTriangleTable
#print axioms ATG.P12.numericalTriangleTable

#check @ATG.P12.numerical_triangle_no_principal_spectra
#print axioms ATG.P12.numerical_triangle_no_principal_spectra

#check @ATG.P12.numerical_triangle_not_divisibility
#print axioms ATG.P12.numerical_triangle_not_divisibility

#check @ATG.P12.principal_direct
#print axioms ATG.P12.principal_direct

#check @ATG.P12.quad_den_one_iff
#print axioms ATG.P12.quad_den_one_iff

#check @ATG.P12.quadratic_asymmetry
#print axioms ATG.P12.quadratic_asymmetry

#check @ATG.P12.quadratic_cost
#print axioms ATG.P12.quadratic_cost

#check @ATG.P12.quadratic_cost_prime_sum
#print axioms ATG.P12.quadratic_cost_prime_sum

#check @ATG.P12.quadratic_costs_eq_arithmetic
#print axioms ATG.P12.quadratic_costs_eq_arithmetic

#check @ATG.P12.quadratic_den_prime_product
#print axioms ATG.P12.quadratic_den_prime_product

#check @ATG.P12.quadratic_exact_at_iff
#print axioms ATG.P12.quadratic_exact_at_iff

#check @ATG.P12.quadratic_example_minima
#print axioms ATG.P12.quadratic_example_minima

#check @ATG.P12.quadratic_exponent_two
#print axioms ATG.P12.quadratic_exponent_two

#check @ATG.P12.quadratic_least
#print axioms ATG.P12.quadratic_least

#check @ATG.P12.quadratic_prime_exponent
#print axioms ATG.P12.quadratic_prime_exponent

#check @ATG.P12.quadratic_spectrum
#print axioms ATG.P12.quadratic_spectrum

#check @ATG.P12.real_directed_approximation
#print axioms ATG.P12.real_directed_approximation

#check @ATG.P12.reduced_disc_factorization
#print axioms ATG.P12.reduced_disc_factorization

#check @ATG.P12.squarefree_block_spectrum
#print axioms ATG.P12.squarefree_block_spectrum

#check @ATG.P12.swapped_diagonal_feas
#print axioms ATG.P12.swapped_diagonal_feas

#check @ATG.P12.twoDiagonal
#print axioms ATG.P12.twoDiagonal

#check @ATG.P12.undo_basis
#print axioms ATG.P12.undo_basis

#check @ATG.P12.weighted_cut_sum_eq_zero_iff
#print axioms ATG.P12.weighted_cut_sum_eq_zero_iff

#check @ATG.P12.weighted_hamming
#print axioms ATG.P12.weighted_hamming

#check @ATG.P12.zero_distance_iff
#print axioms ATG.P12.zero_distance_iff

#check @ATG.P12.zero_split_basis
#print axioms ATG.P12.zero_split_basis

#check @ATG.PowChange.half_integral
#print axioms ATG.PowChange.half_integral

#check @ATG.PowChange.realize
#print axioms ATG.PowChange.realize

#check @ATG.PowDescent.descend
#print axioms ATG.PowDescent.descend

#check @ATG.RationalFeas.trans
#print axioms ATG.RationalFeas.trans

#check @ATG.SplitFrame.forward_necessary
#print axioms ATG.SplitFrame.forward_necessary

#check @ATG.SplitFrame.necessary
#print axioms ATG.SplitFrame.necessary

#check @ATG.SplitFrame.quadratic
#print axioms ATG.SplitFrame.quadratic

#check @ATG.SplitFrame.reverse_necessary
#print axioms ATG.SplitFrame.reverse_necessary

#check @ATG.Tran.finite_P
#print axioms ATG.Tran.finite_P

#check @ATG.Tran.transfer
#print axioms ATG.Tran.transfer

#check @ATG.approximate_cuts
#print axioms ATG.approximate_cuts

#check @ATG.choose_discriminants
#print axioms ATG.choose_discriminants

#check @ATG.closure_arithmetic
#print axioms ATG.closure_arithmetic

#check @ATG.directedD_triangle
#print axioms ATG.directedD_triangle

#check @ATG.directedDist_eq_zero_iff
#print axioms ATG.directedDist_eq_zero_iff

#check @ATG.directedDist_triangle
#print axioms ATG.directedDist_triangle

#check @ATG.exact_denominators
#print axioms ATG.exact_denominators

#check @ATG.factor_quad_quad_iff
#print axioms ATG.factor_quad_quad_iff

#check @ATG.feas_iff_factor
#print axioms ATG.feas_iff_factor

#check @ATG.least_denominator
#print axioms ATG.least_denominator

#check @ATG.mem_cutCone_iff_l1
#print axioms ATG.mem_cutCone_iff_l1

#check @ATG.principal_spectra_iff
#print axioms ATG.principal_spectra_iff

#check @ATG.product_all
#print axioms ATG.product_all

#check @ATG.product_exact
#print axioms ATG.product_exact

#check @ATG.product_least
#print axioms ATG.product_least

#check @ATG.qfeas_iff
#print axioms ATG.qfeas_iff

#check @ATG.quad_quad_all
#print axioms ATG.quad_quad_all

#check @ATG.quad_quad_iff
#print axioms ATG.quad_quad_iff

#check @ATG.quad_quad_least
#print axioms ATG.quad_quad_least

#check @ATG.quadratic_principal_spectra
#print axioms ATG.quadratic_principal_spectra

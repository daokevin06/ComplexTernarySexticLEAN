import TernarySextic

open TernarySextic.Cpx

-- Scope of the statements under verification
#print TernarySextic.Cpx.Poly
#print TernarySextic.Cpx.lin
#print TernarySextic.Cpx.Length
#print TernarySextic.Cpx.complexWaringRank
#print TernarySextic.Cpx.SexticRanks
#print TernarySextic.Cpx.UpperBound
#print TernarySextic.Cpx.witness
#check length_iff_unweighted
#check witness_rank
#check upper_thirteen
#check sum_of_thirteen_sixth_powers
#check maximum_thirteen

-- Rank and sharpness
#print axioms witness_homogeneous
#print axioms rank_le_iff
#print axioms witness_identity
#print axioms witness_thirteen
#print axioms moments_impossible
#print axioms witness_not_twelve
#print axioms witness_exact
#print axioms witness_rank
#print axioms thirteen_attained
#print axioms maximum_thirteen_iff

-- Apolar conics and binary forms
#print axioms Moments.degreeTwelve
#print axioms conic_apolar
#print axioms binary_six
#print axioms two_binary_twelve

-- The middle catalecticant and deflation
#print axioms ker_rank_one_sub
#print axioms middleMatrix_sub_power
#print axioms middle_sub_power
#print axioms ker_middle_deflated
#print axioms rank_middle_deflated
#print axioms length_of_deflated
#print axioms split_apolar
#print axioms single_apolar
#print axioms pure_polar
#print axioms deflated_homogeneous
#print axioms middleMatrix_sum_power
#print axioms inverse_pairing_sum
#print axioms exists_deflation_point
#print axioms eval_inversePairingPoly
#print axioms exists_deflation_avoiding

-- Apolarity and finite rank
#print axioms length_iff_unweighted
#print axioms finite_apolarity
#print axioms powers_separate
#print axioms exists_length
#print axioms rank_finite

-- Reduction to the plane section
#print axioms timesQuad_injective
#print axioms kernel_of_base_point
#print axioms quartics_free
#print axioms middle_expansion
#print axioms quartic_expansion
#print axioms length_of_apolar_intersection
#print axioms exists_reduced_deflation
#print axioms rank_nine_reduction
#print axioms reduced_cubic_twelve
#print axioms invertible_thirteen
#print axioms middle_add
#print axioms middle_smul

-- Dimensions and interpolation
#print axioms PlaneCount.count
#print axioms dimension_sextics
#print axioms range_eq_ker_of_ranks
#print axioms multiples_eval
#print axioms generated_of_ranks
#print axioms length_of_twelve_points
#print axioms quarticSection_of_ranks
#print axioms test_of_sextic
#print axioms sampleTests_of_separators

-- Repeated factors and double lines
#print axioms QuarticBase.at_most_six
#print axioms eigenMinor_apolar
#print axioms lift_gradient
#print axioms gradient_lift_surjective
#print axioms length_of_apolar_eigenscheme
#print axioms DoubleLine.lift_pair
#print axioms length_of_thirteen_eigenpoints
#print axioms DoubleLine.correction
#print axioms DoubleLine.length_of_generators
#print axioms CubicReduction.fixed_double_line
#print axioms CubicReduction.residual_pencil
#print axioms QuarticBase.perturb
#print axioms QuarticBase.reduced_thirteen
#print axioms eigen_not_generated_iff
#print axioms DoubleLine.generators_of_minimal
#print axioms Quadric.normal_form
#print axioms Quadric.quadric_bound
#print axioms EigenExceptional.principal_nonvanishing
#print axioms EigenExceptional.pencil_nonvanishing
#print axioms DoubleLine.exists_generators
#print axioms DoubleLine.double_line
#print axioms classify_repeated
#print axioms Bezoutian.sectionRanks
#print axioms EigenExceptional.principal_finite
#print axioms EigenExceptional.pencil_finite
#print axioms EigenExceptional.pencil_vertex
#print axioms DoubleLine.double_line_of_simple

-- Transversality and simple intersections
#print axioms TernarySextic.RegularValue.parametric
#print axioms EigenExceptional.pencil_transverse
#print axioms EigenRegular.regular_ae
#print axioms double_line_thirteen
#print axioms Interpolation.interpolate
#print axioms EigenExceptional.regular_choice
#print axioms EigenIndependence.bound
#print axioms EigenExceptional.principal_transverse
#print axioms EigenExceptional.residual_transverse
#print axioms Bezoutian.section_of_regular
#print axioms EigenOdd.no_cubic
#print axioms CubicReduction.finite_singular
#print axioms EigenOdd.no_cubic_on_chart
#print axioms Bezoutian.quartic_sections
#print axioms EigenExceptional.thirteen

-- The three cases and the maximum
#print axioms transverse_section
#print axioms eigen_bound
#print axioms quadratic_bound
#print axioms upper_thirteen
#print axioms sum_of_thirteen_sixth_powers
#print axioms maximum_thirteen

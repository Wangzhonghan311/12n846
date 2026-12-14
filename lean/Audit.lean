import Paper
open Knot846
#check Paper.infinite_order
#check Paper.infinite_order_if_checked
#check Paper.no_disk
#check Paper.no_KL
#check Paper.exclude_if_checked
#check Paper.pass_to_orders
#check Paper.order_data_of_KL
#check Paper.norm_for_character
#check Paper.bar_to_fox
#check Paper.Base.forward_bijective
#check Paper.Base.extend_cover
#check Paper.Base.hom_ext
#check Paper.last_rel
#check Paper.dt_check
#check Paper.unknot_bounds
#print Paper.Claim
#print Paper.World
#print Paper.World.slice
#print Paper.Geometric
#print Paper.Marking
#print Paper.Marking.exterior
#print Paper.Complement
#print Paper.Loop
#print Paper.Disk
#print Paper.Ball
#print Paper.S1
#print Paper.S3
#print Paper.flatModel
#print Paper.ProperFlat
#print Paper.BoundsDisk
#print Paper.ConcordanceLaws
#print Paper.KirkLivingston
#print Paper.SumTheorem
#print Paper.DiagramTheorem
#print Paper.FullWirtinger
#print Paper.Gluing
#print Paper.Inclusion
#print Paper.Data
#print Paper.Filling
#print Paper.Exterior.ker5
#print Paper.Exterior.s
#print Paper.Exterior.z
#print Paper.Exterior.degree
#print Paper.Exterior.deck
#print Paper.Admissible
#print Paper.KLCondition
#print Paper.correction
#print Paper.KLNorm
#print Paper.starL
#print Paper.t
#print Paper.twist
#print Paper.AlexanderOrder
#print Paper.Bar.H₁
#print Paper.Bar.Z
#print Paper.Bar.d₁
#print Paper.Bar.d₂
#print Paper.Crossed
#print Paper.Universal
#print Paper.pull
#print Paper.PD
#print Paper.labelsOK
#print Paper.extract
#print Paper.markArc
#print Paper.cross
#print Paper.Satisfies
#print Paper.dtRows
#print Paper.census
#check Knot846.no_order_data
#check Knot846.bad_order_of_arithmetic
#check Knot846.order_formula
#check Knot846.order_data_iff
#check Knot846.obstruction
#check Knot846.no_norm_data
#check Knot846.not_vacuous
#check Knot846.obstruction_if_checked
#check Knot846.all_characters
#check Knot846.shift_gen
#check Knot846.order_presented
#check Knot846.deleted_det
#check Knot846.norm_specialize
#print Knot846.HasOrderData
#print Knot846.IsOrder
#print Knot846.LocalNorm
#print Knot846.Loc
#print Knot846.denom
#print Knot846.FoxH1
#print Knot846.Cycles
#print Knot846.dOne
#print Knot846.dTwo
#print Knot846.dTwoRow
#print Knot846.fullDerivative
#print Knot846.basisLetter
#print Knot846.edge
#print Knot846.ξ
#print Knot846.conjugate
#print Knot846.shift
#print Knot846.Character
#print Knot846.mirror
#print Knot846.HasNormData
#print Knot846.NormAway
#print Knot846.GoodForm
#print Knot846.Stable
#print Knot846.Metabolic
#print Knot846.GroupN
#print Knot846.Presented
#print Knot846.relations
#print Knot846.relationMatrix
#print Knot846.diagramMatrix
#print Knot846.pd
#print Knot846.wordPair
#print Knot846.side
#print Knot846.deletedFox
#print Knot846.prefixDerivative
#print Knot846.Arithmetic
#print axioms Knot846.pd_relators
#print axioms Knot846.eigen_checks
#print axioms Knot846.cover_det
#print axioms Knot846.coordinates_bijective
#print axioms Knot846.all_characters
#print axioms Knot846.shift_gen
#print axioms Knot846.words_agree
#print axioms Knot846.deleted_det
#print axioms Knot846.ann_dual
#print axioms Knot846.find_word
#print axioms Knot846.runPacked_correct
#print axioms Knot846.jet_one
#print axioms Knot846.norm_even
#print axioms Knot846.primitive_scale
#print axioms Knot846.norm_specialize
#print axioms Knot846.specialization
#print axioms Knot846.not_vacuous
#print axioms Knot846.presentation_of_arithmetic
#print axioms Knot846.obstruction_if_checked
#print axioms Knot846.arithmetic_checked
#print axioms Knot846.obstruction
#print axioms Knot846.no_norm_data
#print axioms Knot846.order_intrinsic
#print axioms Knot846.local_to_norm
#print axioms Knot846.boundary_squared
#print axioms Knot846.forgetZ_bijective
#print axioms Knot846.fox_presentation
#print axioms Knot846.order_formula
#print axioms Knot846.order_iff
#print axioms Knot846.norm_order_iff
#print axioms Knot846.order_data_iff
#print axioms Knot846.bad_order_of_arithmetic
#print axioms Knot846.no_order_data
#print axioms Paper.infinite_order
#print axioms Paper.infinite_order_if_checked
#print axioms Paper.no_disk
#print axioms Paper.no_KL
#print axioms Paper.exclude_if_checked
#print axioms Paper.pass_to_orders
#print axioms Paper.order_data_of_KL
#print axioms Paper.norm_for_character
#print axioms Paper.bar_to_fox
#print axioms Paper.twist_matches
#print axioms Paper.fromFox
#print axioms Paper.fromBar
#print axioms Paper.to_rows
#print axioms Paper.from_rows
#print axioms Paper.graph_rel
#print axioms Paper.Universal.equiv
#print axioms Paper.push_lift
#print axioms Paper.push_ext
#print axioms Paper.Bar.δ_mul
#print axioms Paper.Bar.hom_ext
#print axioms Paper.Bar.lift
#print axioms Paper.reduce_KL
#print axioms Paper.star_poly
#print axioms Paper.twist_s
#print axioms Paper.twist_z
#print axioms Paper.Gluing.transfer
#print axioms Paper.Gluing.form
#print axioms Paper.Gluing.intertwine
#print axioms Paper.encode_link
#print axioms Paper.Gluing.total_pair
#print axioms Paper.Gluing.pair_same
#print axioms Paper.Gluing.base
#print axioms Paper.Base.forward_bijective
#print axioms Paper.Base.backward_exists
#print axioms Paper.q_turn
#print axioms Paper.shift_at
#print axioms Paper.row_formula
#print axioms Paper.Base.rel_lift
#print axioms Paper.Base.extend_cover
#print axioms Paper.Base.hom_ext
#print axioms Paper.rel_runner
#print axioms Paper.Exterior.track_mul
#print axioms Paper.Exterior.five_degree
#print axioms Paper.Run.mer_pow
#print axioms Paper.last_rel
#print axioms Paper.drop_last
#print axioms Paper.unknot_bounds
#print axioms Paper.pd_input
#print axioms Paper.extract_pd
#print axioms Paper.dt_check

import Controls

/-! Full declarations and audit of transitive axioms. -/

#print P10.Y
#check P10.Y
#print axioms P10.Y
#print P10.Cell
#check P10.Cell
#print axioms P10.Cell
#print P10.Duo
#check P10.Duo
#print axioms P10.Duo
#print P10.d
#check P10.d
#print axioms P10.d
#print P10.mass
#check P10.mass
#print axioms P10.mass
#print P10.rank
#check P10.rank
#print axioms P10.rank
#print P10.rho
#check P10.rho
#print axioms P10.rho
#print P10.valid
#check P10.valid
#print axioms P10.valid
#print P10.V
#check P10.V
#print axioms P10.V
#print P10.dist
#check P10.dist
#print axioms P10.dist
#print P10.adj
#check P10.adj
#print axioms P10.adj
#print P10.Iso
#check P10.Iso
#print axioms P10.Iso
#print P10.Arcs
#check P10.Arcs
#print axioms P10.Arcs
#print P10.edges
#check P10.edges
#print axioms P10.edges
#print P10.Conjecture61
#check P10.Conjecture61
#print axioms P10.Conjecture61
#print P10.tips
#check P10.tips
#print axioms P10.tips
#check P10.mem_tips
#print axioms P10.mem_tips
#check P10.tip_row
#print axioms P10.tip_row
#check P10.tip_col
#print axioms P10.tip_col
#check P10.tip_trans
#print axioms P10.tip_trans
#check P10.tips_card
#print axioms P10.tips_card
#check P10.d_transpose
#print axioms P10.d_transpose
#check P10.cell_row_lt
#print axioms P10.cell_row_lt
#check P10.cell_col_lt
#print axioms P10.cell_col_lt
#print P10.code
#check P10.code
#print axioms P10.code
#check P10.code_inj
#print axioms P10.code_inj
#check P10.code_subset
#print axioms P10.code_subset
#check P10.missing
#print axioms P10.missing
#check P10.tight_tip
#print axioms P10.tight_tip
#check P10.tight_strict
#print axioms P10.tight_strict
#print P10.tri
#check P10.tri
#print axioms P10.tri
#check P10.tri_succ
#print axioms P10.tri_succ
#check P10.tri_twice
#print axioms P10.tri_twice
#print P10.stairs
#check P10.stairs
#print axioms P10.stairs
#check P10.mem_stairs
#print axioms P10.mem_stairs
#check P10.tip_stairs
#print axioms P10.tip_stairs
#check P10.d_stairs
#print axioms P10.d_stairs
#check P10.card_stairs
#print axioms P10.card_stairs
#check P10.below_mem
#print axioms P10.below_mem
#check P10.stairs_le
#print axioms P10.stairs_le
#check P10.weight_lower
#print axioms P10.weight_lower
#check P10.min_eq
#print axioms P10.min_eq
#check P10.has_gap
#print axioms P10.has_gap
#check P10.pair_bound
#print axioms P10.pair_bound
#check P10.rho_lower
#print axioms P10.rho_lower
#check P10.rho_upper
#print axioms P10.rho_upper
#check P10.next_bound
#print axioms P10.next_bound
#check P10.rank_le
#print axioms P10.rank_le
#check P10.valid_bound
#print axioms P10.valid_bound
#print P10.Rep
#check P10.Rep
#print axioms P10.Rep
#check P10.Rep.swap
#print axioms P10.Rep.swap
#check P10.Rep.gap
#print axioms P10.Rep.gap
#check P10.Rep.side
#print axioms P10.Rep.side
#check P10.Rep.read_top
#print axioms P10.Rep.read_top
#check P10.Rep.read_le
#print axioms P10.Rep.read_le
#check P10.Rep.mono
#print axioms P10.Rep.mono
#check P10.Rep.le_iff
#print axioms P10.Rep.le_iff
#check P10.Rep.unique
#print axioms P10.Rep.unique
#print P10.shift
#check P10.shift
#print axioms P10.shift
#check P10.shift_inj
#print axioms P10.shift_inj
#print P10.top
#check P10.top
#print axioms P10.top
#check P10.top_card
#print axioms P10.top_card
#check P10.top_mem
#print axioms P10.top_mem
#print P10.leftArm
#check P10.leftArm
#print axioms P10.leftArm
#check P10.left_card
#print axioms P10.left_card
#check P10.left_mem
#print axioms P10.left_mem
#print P10.glued
#check P10.glued
#print axioms P10.glued
#check P10.glued_mem
#print axioms P10.glued_mem
#check P10.Rep.weight
#print axioms P10.Rep.weight
#print P10.Fits
#check P10.Fits
#print axioms P10.Fits
#print P10.Small
#check P10.Small
#print axioms P10.Small
#check P10.row_step
#print axioms P10.row_step
#print P10.trimmed
#check P10.trimmed
#print axioms P10.trimmed
#check P10.trimmed_mem
#print axioms P10.trimmed_mem
#print P10.readArm
#check P10.readArm
#print axioms P10.readArm
#check P10.readArm_mem
#print axioms P10.readArm_mem
#check P10.encode
#print axioms P10.encode
#check P10.Small.rows
#print axioms P10.Small.rows
#print P10.make
#check P10.make
#print axioms P10.make
#check P10.make_rep
#print axioms P10.make_rep
#check P10.Rep.card
#print axioms P10.Rep.card
#check P10.Rep.top_tip
#print axioms P10.Rep.top_tip
#check P10.Rep.degree
#print axioms P10.Rep.degree
#check P10.Rep.fits
#print axioms P10.Rep.fits
#print P10.Rise
#check P10.Rise
#print axioms P10.Rise
#check P10.exists_rise
#print axioms P10.exists_rise
#check P10.exists_fall
#print axioms P10.exists_fall
#check P10.Rise.src
#print axioms P10.Rise.src
#check P10.Rise.dst
#print axioms P10.Rise.dst
#check P10.Rise.wt
#print axioms P10.Rise.wt
#check P10.Rise.cmp
#print axioms P10.Rise.cmp
#check P10.Rise.eq_iff
#print axioms P10.Rise.eq_iff
#print P10.nextQ
#check P10.nextQ
#print axioms P10.nextQ
#check P10.next_strict
#print axioms P10.next_strict
#check P10.rho_next
#print axioms P10.rho_next
#print P10.Good
#check P10.Good
#print axioms P10.Good
#check P10.good_bounds
#print axioms P10.good_bounds
#check P10.strict_next_bound
#print axioms P10.strict_next_bound
#check P10.strict_next
#print axioms P10.strict_next
#print P10.Raises
#check P10.Raises
#print axioms P10.Raises
#check P10.Good.up
#print axioms P10.Good.up
#check P10.Good.down
#print axioms P10.Good.down
#check P10.Raises.rk
#print axioms P10.Raises.rk
#check P10.Raises.wt
#print axioms P10.Raises.wt
#check P10.Raises.valid_iff
#print axioms P10.Raises.valid_iff
#check P10.Raises.eq_iff
#print axioms P10.Raises.eq_iff
#check P10.same_profile
#print axioms P10.same_profile
#check P10.Raises.inc
#print axioms P10.Raises.inc
#check P10.Raises.dec
#print axioms P10.Raises.dec
#print P10.Regular
#check P10.Regular
#print axioms P10.Regular
#check P10.Raises.regular
#print axioms P10.Raises.regular
#check P10.regular_equiv
#print axioms P10.regular_equiv
#print P10.Box
#check P10.Box
#print axioms P10.Box
#print P10.paint
#check P10.paint
#print axioms P10.paint
#check P10.mem_paint
#print axioms P10.mem_paint
#check P10.paint_card
#print axioms P10.paint_card
#print P10.boxes
#check P10.boxes
#print axioms P10.boxes
#print P10.peaks
#check P10.peaks
#print axioms P10.peaks
#print P10.east
#check P10.east
#print axioms P10.east
#print P10.south
#check P10.south
#print axioms P10.south
#check P10.box_mem
#print axioms P10.box_mem
#check P10.peak_mem
#print axioms P10.peak_mem
#check P10.boxes_card
#print axioms P10.boxes_card
#check P10.peaks_card
#print axioms P10.peaks_card
#check P10.peak_iff
#print axioms P10.peak_iff
#check P10.boxes_east
#print axioms P10.boxes_east
#check P10.boxes_south
#print axioms P10.boxes_south
#check P10.boxes_le
#print axioms P10.boxes_le
#check P10.boxes_inj
#print axioms P10.boxes_inj
#check P10.boxes_meet
#print axioms P10.boxes_meet
#check P10.boxes_join
#print axioms P10.boxes_join
#check P10.mass_le
#print axioms P10.mass_le
#check P10.eq_mass
#print axioms P10.eq_mass
#check P10.modular
#print axioms P10.modular
#check P10.adj_meet
#print axioms P10.adj_meet
#check P10.reg_iff
#print axioms P10.reg_iff
#check P10.card_bounded
#print axioms P10.card_bounded
#check P10.finiteV
#print axioms P10.finiteV
#print P10.Plain
#check P10.Plain
#print axioms P10.Plain
#print P10.Extra
#check P10.Extra
#print axioms P10.Extra
#check P10.arcs_split
#print axioms P10.arcs_split
#check P10.plain_count
#print axioms P10.plain_count
#check P10.one_diff
#print axioms P10.one_diff
#check P10.step_peaks
#print axioms P10.step_peaks
#check P10.step_rise
#print axioms P10.step_rise
#check P10.diff_peak
#print axioms P10.diff_peak
#check P10.tip_new
#print axioms P10.tip_new
#check P10.tip_common
#print axioms P10.tip_common
#check P10.added_rank
#print axioms P10.added_rank
#check P10.join_mass
#print axioms P10.join_mass
#check P10.pair_sq
#print axioms P10.pair_sq
#print P10.Stable
#check P10.Stable
#print axioms P10.Stable
#check P10.stable_iff
#print axioms P10.stable_iff
#check P10.stable_next
#print axioms P10.stable_next
#check P10.step_iso
#print axioms P10.step_iso
#check P10.stable_count
#print axioms P10.stable_count
#check P10.iso_refl
#print axioms P10.iso_refl
#check P10.Iso.symm
#print axioms P10.Iso.symm
#check P10.Iso.trans
#print axioms P10.Iso.trans
#check P10.chain
#print axioms P10.chain
#check P10.sq_rho
#print axioms P10.sq_rho
#check P10.prod_rho
#print axioms P10.prod_rho
#check P10.sq_next
#print axioms P10.sq_next
#check P10.prod_next
#print axioms P10.prod_next
#check P10.square_stability
#print axioms P10.square_stability
#check P10.product_stability
#print axioms P10.product_stability
#print P10.Size
#check P10.Size
#print axioms P10.Size
#print P10.sizes
#check P10.sizes
#print axioms P10.sizes
#print P10.summit
#check P10.summit
#print axioms P10.summit
#print P10.depth
#check P10.depth
#print axioms P10.depth
#check P10.summit_mass
#print axioms P10.summit_mass
#check P10.summit_rank
#print axioms P10.summit_rank
#check P10.in_summit
#print axioms P10.in_summit
#check P10.peak_summit
#print axioms P10.peak_summit
#check P10.balanced_size
#print axioms P10.balanced_size
#check P10.only_summits
#print axioms P10.only_summits
#print P10.roof
#check P10.roof
#print axioms P10.roof
#check P10.roof_balance
#print axioms P10.roof_balance
#check P10.square_roof
#print axioms P10.square_roof
#check P10.product_roof
#print axioms P10.product_roof
#check P10.product_ne
#print axioms P10.product_ne
#print P10.Threshold
#check P10.Threshold
#print axioms P10.Threshold
#check P10.square_threshold
#print axioms P10.square_threshold
#check P10.product_threshold
#print axioms P10.product_threshold
#check P10.terminal
#print axioms P10.terminal
#print P10.cut
#check P10.cut
#print axioms P10.cut
#check P10.cut_boxes
#print axioms P10.cut_boxes
#check P10.cut_le
#print axioms P10.cut_le
#check P10.cut_mass
#print axioms P10.cut_mass
#check P10.survives
#print axioms P10.survives
#check P10.internal
#print axioms P10.internal
#check P10.split_dirs
#print axioms P10.split_dirs
#check P10.cut_peaks
#print axioms P10.cut_peaks
#check P10.cut_rank
#print axioms P10.cut_rank
#print P10.child
#check P10.child
#print axioms P10.child
#check P10.cut_inj
#print axioms P10.cut_inj
#check P10.cut_join
#print axioms P10.cut_join
#check P10.in_double
#print axioms P10.in_double
#check P10.cut_adj
#print axioms P10.cut_adj
#check P10.cut_of_le
#print axioms P10.cut_of_le
#print P10.Near
#check P10.Near
#print axioms P10.Near
#check P10.inner_iff
#print axioms P10.inner_iff
#check P10.cut_regular
#print axioms P10.cut_regular
#print P10.back
#check P10.back
#print axioms P10.back
#print P10.links
#check P10.links
#print axioms P10.links
#print P10.same
#check P10.same
#print axioms P10.same
#print P10.forbid
#check P10.forbid
#print axioms P10.forbid
#print P10.slots
#check P10.slots
#print axioms P10.slots
#check P10.east_peak
#print axioms P10.east_peak
#check P10.south_peak
#print axioms P10.south_peak
#check P10.swapped
#print axioms P10.swapped
#check P10.forbid_spec
#print axioms P10.forbid_spec
#check P10.slot_spec
#print axioms P10.slot_spec
#check P10.east_inj
#print axioms P10.east_inj
#check P10.links_count
#print axioms P10.links_count
#check P10.links_lt
#print axioms P10.links_lt
#check P10.links_gt
#print axioms P10.links_gt
#check P10.forbid_count
#print axioms P10.forbid_count
#check P10.slots_card
#print axioms P10.slots_card
#print P10.place
#check P10.place
#print axioms P10.place
#check P10.place_roof
#print axioms P10.place_roof
#check P10.place_inj
#print axioms P10.place_inj
#check P10.place_surj
#print axioms P10.place_surj
#check P10.single_count
#print axioms P10.single_count
#check P10.double_count
#print axioms P10.double_count
#check P10.delta
#print axioms P10.delta
#check P10.square_extra
#print axioms P10.square_extra
#check P10.product_extra
#print axioms P10.product_extra
#check P10.square_difference
#print axioms P10.square_difference
#check P10.product_difference
#print axioms P10.product_difference
#check P10.conjecture_6_1
#print axioms P10.conjecture_6_1
#check P10.adj_flip
#print axioms P10.adj_flip
#check P10.adj_ne
#print axioms P10.adj_ne
#print P10.flipArc
#check P10.flipArc
#print axioms P10.flipArc
#check P10.flip_ne
#print axioms P10.flip_ne
#print P10.endpoints
#check P10.endpoints
#print axioms P10.endpoints
#print P10.Unordered
#check P10.Unordered
#print axioms P10.Unordered
#print P10.orient
#check P10.orient
#print axioms P10.orient
#check P10.orient_spec
#print axioms P10.orient_spec
#print P10.ordered
#check P10.ordered
#print axioms P10.ordered
#check P10.ordered_ends
#print axioms P10.ordered_ends
#check P10.ordered_bij
#print axioms P10.ordered_bij
#check P10.arcs_twice
#print axioms P10.arcs_twice
#check P10.edges_unordered
#print axioms P10.edges_unordered
#print P10.Literal61
#check P10.Literal61
#print axioms P10.Literal61
#check P10.literal_6_1
#print axioms P10.literal_6_1
#check P10.empty_degree
#print axioms P10.empty_degree
#check P10.undirected_finite
#print axioms P10.undirected_finite
#check P10.Iso.edges_eq
#print axioms P10.Iso.edges_eq
#check P10.control_square
#print axioms P10.control_square
#check P10.control_product
#print axioms P10.control_product

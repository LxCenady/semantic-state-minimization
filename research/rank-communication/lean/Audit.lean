import E84All
import Lean.Util.CollectAxioms
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut roots := #[]
  for name in env.header.moduleNames, mod in env.header.moduleData do
    if name.toString.startsWith "E84" then
      let safe := mod.constants.filter (fun c => !c.isUnsafe)
      let thms := safe.filter (fun c => c.isTheorem)
      IO.println s!"MOD\t{name}\t{mod.constNames.size}\t{safe.size}\t{thms.size}"
      for c in safe do
        if let .axiomInfo _ := c then throwError "local axiom {c.name}"
        roots := roots.push c.name
  let collect := roots.forM CollectAxioms.collect
  let (_, s) := (collect.run env).run {}
  for ax in s.axioms do
    IO.println s!"AX\t{ax}"
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "unapproved axiom {ax}"
  IO.println s!"ROOTS\t{roots.size}"

#print axioms E84.finite_converse
#print axioms E84.sharp_limit
#print axioms E84.sharp_operational
#print axioms E84.variational
#print axioms E84.Cert.kappa_decimal
#print axioms E84.online_regret
#print axioms E84.visible_iff
#print axioms E84.rolling_wire
#print axioms E84.certified_finite
#print axioms E84.joint_endpoints
#print axioms E84.refinement_bits
#print axioms E84.defect_le
#print axioms E84.Cert.kappa_precise
#print axioms E84.Cert.kappa_original
#print axioms E84.Three.optimal
#print axioms E84.Three.no_cut
#print axioms E84.one_bit_exact
#print axioms E84.Bucket.minimax
#print axioms E84.Bucket.relative_limit
#print axioms E84.Bucket.saving_limit
#print axioms E84.Arith.length_bound
#print axioms E84.Arith.projection_packet
#print axioms E84.Arith.sum_with_remainder
#print axioms E84.union_answers
#print axioms E84.Plan.nearest
#print axioms E84.Plan.reservation_iff
#print axioms E84.Plan.optimal_segments
#print axioms E84.Forest.recurrence
#print axioms E84.fixed_price
#print axioms E84.exact_endpoints
#print axioms E84.extension_ratio
#print axioms E84.defer
#print axioms E84.Order.order_is_all_cuts
#print axioms E84.Order.ordered_price
#print axioms E84.Order.combined
#print axioms E84.Color.answer_count
#print axioms E84.Color.minimax
#print axioms E84.Color.opt_iff
#print axioms E84.Color.relative
#print axioms E84.Color.saving
#print axioms E84.Sparse.finite_density
#print axioms E84.Sparse.sparse_limit
#print axioms E84.Arc.arc_upper
#print axioms E84.Arc.arc_gap
#print axioms E84.Arc.explicit_limit
#print axioms E84.Arc.eventually_strict
#print axioms E84.Plan.price_exact
#print axioms E84.Plan.reserve_pay
#print axioms E84.Arith.SplitFrame.field_fits
#print axioms E84.Arith.SplitFrame.ledger
#print axioms E84.Arith.SplitFrame.rolling
#print axioms E84.Glue.join
#print axioms E84.Glue.silent
#print axioms E84.Glue.five
#print axioms E84.Shape.band_price
#print axioms E84.Shape.label_cost
#print axioms E84.Sparse.block_witness
#print axioms E84.Sparse.fixed
#print axioms E84.Sparse.band_lower
#print axioms E84.Sparse.remainder
#print axioms E84.Arc.strict_band
#print axioms E84.Arc.explicit_strict

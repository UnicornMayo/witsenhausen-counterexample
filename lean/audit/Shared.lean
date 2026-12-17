import WitsenhausenCore
import Lean.Util.FoldConsts

/- Verify that the wrappers with the old names really invoke the shared proofs.
The full theorem signatures and public definition bodies are checked separately. -/
open Lean Elab Command
#check WitsExt.Curvature.score.eq_1
#print axioms WitsExt.Curvature.score.eq_1
set_option maxHeartbeats 150000000
run_cmd do
  let env ← getEnv
  let edges := [
    (``AppendixA.gaussian_translation, ``AppendixA.positive_denom),
    (``AppendixA.gaussian_translation, ``AppendixA.type1_loss),
    (``AppendixA.type1_loss, ``AppendixA.Substitution.combined_loss),
    (``AppendixA.site_type1_strong, ``WitsExt.Site.type_one_old),
    (``AppendixA.Site.local_cost, ``WitsExt.Site.local_cost),
    (``AppendixA.price_joint, ``WitsExt.Site.price_joint),
    (``AppendixA.clipped_joint, ``WitsExt.Site.clipped_joint),
    (``AppendixD.Overlap.ordered, ``AppendixD.Overlap.ordered_means),
    (``AppendixD.Overlap.charge_int, ``AppendixD.Overlap.charge_int_means),
    (``AppendixD.Overlap.ordered_extended, ``AppendixD.Overlap.ordered_means_extended),
    (``AppendixD.Overlap.ordered_laws, ``AppendixD.Overlap.point_addition),
    (``AppendixD.Overlap.ordered_via_means, ``AppendixD.Overlap.ordered),
    (``AppendixD.Overlap.ordered_extended_via_means, ``AppendixD.Overlap.ordered_extended),
    (``AppendixD.Overlap.ordered_support_corollary, ``AppendixD.Overlap.ordered_laws),
    (``AppendixE.End.Centered.estimate, ``WitsExt.Binary.posterior_bound),
    (``AppendixE.End.Centered.binary_end, ``WitsExt.Binary.centered_binary),
    (``AppendixE.End.binary_end, ``WitsExt.Binary.binary_end_of_cdf),
    (``AppendixE.End.Ref.split, ``WitsExt.Continuation.Field.split),
    (``AppendixE.End.Ref.saving_eq, ``WitsExt.Continuation.Field.saving_eq),
    (``AppendixE.End.Ref.saves, ``WitsExt.Continuation.Field.nonnegative_saving),
    (``AppendixE.End.Ref.three_control, ``WitsExt.Continuation.Field.actions),
    (``AppendixE.End.Ref.int_group, ``WitsExt.Continuation.Field.int_group),
    (``AppendixE.End.Ref.v_cont, ``WitsExt.Continuation.Field.v_cont),
    (``AppendixE.End.Ref.mirror, ``WitsExt.Continuation.Field.mirror),
    (``AppendixE.End.Ref.neg_b, ``WitsExt.Continuation.Field.neg_b),
    (``AppendixE.End.Ref.neg_stiffness, ``WitsExt.Continuation.Field.neg_stiffness),
    (``AppendixE.End.Ref.neg_v, ``WitsExt.Continuation.Field.neg_v),
    (``AppendixE.End.Ref.neg_u, ``WitsExt.Continuation.Field.neg_u),
    (``AppendixE.End.Ref.neg_w, ``WitsExt.Continuation.Field.neg_w),
    (``AppendixE.End.Ref.int_nom, ``WitsExt.Continuation.Field.int_nom),
    (``AppendixE.End.Ref.nom_bound, ``WitsExt.Continuation.Field.nom_bound),
    (``AppendixE.End.Ref.H_bound, ``WitsExt.Continuation.Field.full_group),
    (``AppendixE.End.Ref.H_weak, ``WitsExt.Continuation.Field.CubicBounds.upper),
    (``AppendixE.End.Ref.terminal_integral, ``WitsExt.Continuation.Field.terminal_integral),
    (``AppendixE.End.Ref.reference_continuation, ``WitsExt.Continuation.numerical),
    (``AppendixE.End.Ref.actual_reference, ``WitsExt.Continuation.numerical_actual),
    (``AppendixE.Rank.loss, ``WitsExt.Curvature.loss),
    (``AppendixE.Rank.reserve, ``WitsExt.Curvature.fixed_reserve),
    (``AppendixE.Ref.midpoint, ``WitsExt.Radius.midpoint),
    (``AppendixE.Ref.onto, ``WitsExt.Radius.onto),
    (``AppendixE.Ref.ref_even, ``WitsExt.Radius.even),
    (``AppendixE.Ref.ref_lip, ``WitsExt.Radius.ref_lip),
    (``AppendixE.Ref.ref_strict, ``WitsExt.Radius.ref_strict),
    (``AppendixE.Ref.comparison, ``WitsExt.benchmark_comparison),
    (``AppendixE.Ref.law_unique, ``WitsExt.Radius.law_unique)]
  for (root,dep) in edges do
    let some th := env.find? root | throwError "missing {root}"
    unless th.isTheorem && th.getUsedConstantsAsSet.contains dep do
      throwError "expected {root} to use {dep}"
    logInfo m!"PASS {root} uses {dep}"
  logInfo m!"PASS {edges.length} direct dependencies"

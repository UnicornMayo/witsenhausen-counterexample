import XABLink
import XACLink
import XDLink
import Lean.Util.FoldConsts

/-! Inspect the final proof constants as loaded from disk, independently of
the substitution procedure. Reject any route back to the old special proofs. -/
open Lean Elab Command
set_option maxHeartbeats 600000000
set_option maxRecDepth 30000
run_cmd do
  let e ← getEnv
  let deny := #[``AppendixA.site_type1_strong, ``AppendixA.Site.local_cost,
    ``AppendixA.price_joint, ``AppendixA.clipped_joint,
    ``AppendixE.End.Centered.binary_end, ``AppendixE.End.binary_end,
    ``AppendixE.End.Ref.actual_reference, ``AppendixE.End.Ref.reference_continuation,
    ``AppendixE.pair_test, ``AppendixE.Fit.Compare.physical,
    ``AppendixE.Ref.comparison, ``AppendixE.Rank.reserve, ``AppendixE.Rank.loss]
  let expect := #[``WitsExt.Site.shift, ``WitsExt.Site.Data.Below.action,
    ``WitsExt.Binary.centered_binary, ``WitsExt.Binary.W_negative,
    ``WitsExt.Continuation.Field.reference_continuation, ``WitsExt.Curvature.reserve,
    ``WitsExt.Chart.coverage, ``AppendixE.Odds.Arc.actual_gradient_wide,
    ``WitsExt.Radius.comparison, ``WitsExt.Site.Data.price_joint,
    ``WitsExt.Site.Data.Joint.clip, ``WitsExt.Gap.location, ``WitsExt.Site.joint_rounding,
    ``AppendixD.Continued.sharpen]
  let mut roots := #[``WitsExt.all_policies, ``WitsExt.minimizer_lower, ``WitsExt.cor_mid_rms,
    ``WitsExt.cor_mid_rms_strict, ``WitsExt.Site.location_of_risk, ``WitsExt.Site.draw_bound,
    ``WitsRechecked.AppendixA.price_concave_mark, ``WitsRechecked.AppendixA.price_concave_state,
    ``WitsRechecked.AppendixA.price_concave_site, ``WitsRechecked.AppendixA.clipped_concave_mark,
    ``WitsRechecked.AppendixA.clipped_concave_state, ``WitsRechecked.AppendixA.clipped_concave_site]
  let mut seen : NameSet := {}
  while !roots.isEmpty do
    let n := roots.back!
    roots := roots.pop
    if seen.contains n then continue
    if deny.contains n then throwError "dependency on an old specialization {n}"
    seen := seen.insert n
    let some ci := e.find? n | throwError "missing {n}"
    for k in ci.getUsedConstantsAsSet do
      if !seen.contains k then roots := roots.push k
  for n in expect do
    unless seen.contains n do throwError "missing new route through {n}"
    logInfo m!"PASS proof dependency on {n}"
  logInfo m!"PASS checked {seen.toList.length} transitive constants, no dependency on any of {deny.size} listed old proofs"

#check WitsExt.minimizer_lower
#check WitsExt.all_policies
#check WitsExt.cor_mid_rms

#print axioms WitsRechecked.AppendixA.price_concave_site
#print axioms WitsRechecked.AppendixA.clipped_concave_site
#check WitsExt.mean_test

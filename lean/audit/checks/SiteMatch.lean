import VerifiedGeneralBCD
import SiteTransfer
import Lean.Util.CollectAxioms
open Lean Elab Command
open AppendixD.Overlap
set_option maxHeartbeats 15000000
set_option maxRecDepth 10000
run_cmd do
  let pairs := [(``ordered, ``ordered_via_means),
                (``ordered_extended, ``ordered_extended_via_means),
                (``ordered_laws, ``ordered_support_corollary)]
  for (old, new) in pairs do
    let a ← getConstInfo old
    let b ← getConstInfo new
    unless a.type == b.type do
      throwError "statement mismatch between {old} and {new}"
    logInfo m!"PASS same Lean type {old} = {new}"
  let env ← getEnv
  let expected := [(``GridTransfer.SiteLink.transfer,``WitsExt.Site.Data.local_cost),
    (``GridTransfer.SiteLink.transfer,``WitsExt.Site.Data.price_joint),
    (``GridTransfer.SiteLink.transfer,``GridTransfer.physical_grid_transfer),
    (``ordered_via_means,``ordered_means),
    (``ordered_extended_via_means,``ordered_means_extended),
    (``ordered_support_corollary,``point_addition),
    (``point_addition,``ordered_means_extended),
    (``AppendixD.Variable.segment_slope,``AppendixD.Variable.slow_restricted),
    (``GridTransfer.physical_grid_transfer,``MainPaper.Budget.adjacent_projections),
    (``GridTransfer.physical_grid_transfer,``WitsExt.Gap.gap_criterion),
    (``GridTransfer.physical_grid_transfer,``GridTransfer.rounding_moment),
    (``GridTransfer.physical_grid_transfer,``GridTransfer.Path.mesh_tests),
    (``AppendixD.retain_strict,``AppendixD.Junction.sharp),
    (``AppendixD.retain_strict,``AppendixD.Exterior.sharp)]
  for (root, key) in expected do
    let mut pending := [root]
    let mut seen : NameSet := {}
    while !pending.isEmpty && !seen.contains key do
      let name := pending.head!
      pending := pending.tail!
      if seen.contains name then continue
      seen := seen.insert name
      if let some c := env.find? name then
        for raw in c.getUsedConstantsAsSet do
          if [`AppendixD,`GridTransfer,`MainPaper,`WitsExt].any (fun k => k.isPrefixOf raw) ||
              raw.toString.startsWith "_private." then
            pending := raw :: pending
    unless seen.contains key do
      throwError "missing dependency {key} from {root}"
    logInfo m!"PASS {root} uses {key}"

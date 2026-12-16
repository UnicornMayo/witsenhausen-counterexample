# Earlier calculations for the outer measurements

The project runs this directory with `python3 -B checks/run.py --all`. It retains the previous physical comparisons as a check on the earlier derivations. Each child runs in a fresh interpreter with assertions enabled, using the inherited verification descriptor. An assertion failure or a nonzero exit status stops the run.

The [principal argument](../Guide.md) now uses the measured means of Appendix E directly. No conclusion from `physical/replay.py` is needed by `--value`. The physical equations imported from **entry/L63/physical** are a separate calculation and remain necessary.

| Earlier calculation | Current proof |
|---|---|
| Projection and handoff from the archived fourth-group row | E.3 and E.5, [two_boxes.py](../../checks/two_boxes.py). At the second comparison intersect the new cut and mean bounds with the existing profiles. |
| H64–66, H69–73 and the earlier pressure tests | D.2 and E.2, E.5–E.7. Use the charge at the true departure, the clipped mean of the log odds and the two slope bounds in their stated order. |
| I70, L70, the pair and ray comparisons | The [Gaussian supplement](../../Entry.pdf) §§7–8 and the direct estimates in E.3, E.5 and E.7. [CompactPrice.py](../methods/CompactPrice.py) and [Switch.py](../methods/Switch.py) evaluate the force and prices using the same Gaussian integrals. |
| Translated corners and inverse estimates | D.3 brackets both the cut and the mean by testing the sign of a decreasing price. Use lower and upper bounds on the corrections while keeping the inward cost function fixed. The last inward price uses only the bounds at 4.465 and 4.48. |

For the earlier programs, `proof/Ordinary-lower/match/` supplies the L63 export and trial data. The price calculations use the original coefficient and velocity files. Archived allowances are never added to the current cost bound. Use the [corrections](../../proof/Addenda.pdf) when consulting the historical arguments.


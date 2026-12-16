# Entry and first comparison

Use the [proof guide](../Guide.md) to identify the results that enter the paper. In the project root, the full principal command is `python3 -B checks/run.py --value`. To check this module alone, use `python3 -B verification/entry/replay.py` with the same Python environment. Keep assertions enabled. The module runs each calculation in its own interpreter and writes intermediate files only in a temporary directory.

## Work in the principal calculation

| Source | Role |
|---|---|
| I62 | `continuous/profiles.py` checks the cap, the masked price using the two distances 3.80 and 4.80, and the stationary bounds. `transfer.py` checks the coarse spacing and rounding implications. `contacts/ranks.py` checks the rank estimates. The path itself is computed by the project driver. |
| H63 | `early63/arithmetic.py`, the persistence and terminal chord tests, and `early63/geometry.py` supply the arithmetic in the [input list](../../proof/Ordinary-lower/H63/Inputs.md). Section 5 of the Gaussian supplement supplies the initial bounds at the first departure. The [early supplement](../../proof/Ordinary-lower/H63/Early.pdf) supplies the two uses of one proposed action. |
| L63 | `kernel.py` checks polynomial identities. `physical/entry.py` and `physical/entrance61.py` check the hypotheses for the joint system. `ray_rational.py` checks the ordered tails. [two_boxes.py](../../checks/two_boxes.py) imports the physical equations from this directory and recomputes the enclosures. |

The project driver also runs [the method scripts](../methods/) separately. The full-line contact test in `Moments.py` uses square completion, a Gaussian moment recurrence and exact rational arithmetic. `Separation.py` uses the same reciprocal polynomial as the ordered graph. `Departure.py` uses the four corners of each of ten rows. `Pair.py` and `Far.py` provide binary and directional contact tests. The final switch comparisons use `CompactPrice.py` and `Switch.py`.

## Archived comparisons in `--all`

The driver verifies the digests of both exported covers and the trial data in [match](../../proof/Ordinary-lower/match/). The extended run regenerates the L63 cover and checks byte agreement of all 56 row records, 21 exclusions with operands and both probes before separation. It checks the other archived cover as a second set of data. The new joint calculation in E.3 does not read either cover as a bound on the middle mean.

The extended run retains the earlier distance profiles, tilted price, derivative tests, departure subdivisions, early pair and local tests, and alternative successor estimates. It includes the old L63 switch tests, the `late76` comparisons, the earlier `price70` samples and checks on both exports. Their different hypotheses, truncations and tolerances belong to those calculations. The current phase comparison is in Appendix F of the article.


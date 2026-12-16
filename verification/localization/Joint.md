# Joint reconstruction at a fixed middle mean

The proof is in [the localization note](../Localization.pdf). The independent calculation in [Joint.py](Joint.py) tests Appendix E.2 for the original source only. Run from the package root with assertions enabled and python-flint 0.9.0.

```sh
python3.12 -B localization/Joint.py
python3.12 -B localization/Joint.py --wide
```

The two logs are [192 bits](Joint192.log) and [256 bits](Joint256.log). The precision option changes the working precision of the new calculation after importing the historical modules. Some shared routines select their own internal working precision.

## Dependency boundary

The calculation builds the reference and all the projection matrices in this file. Each panel length is formed **as one polynomial** before interval evaluation. For example the central length is the sum of the two first switch polynomials with opposite arguments. Subtracting separately evaluated absolute locations loses the common motion and can make the first moment update inconclusive. An earlier development attempt with that wider enclosure stopped at the coefficient guard, before making any claim.

The script does not use the historical reference evaluator, secant rows, reference preparation, projection, joint iteration or phase driver. It computes forward first derivatives in switch/mean coordinates and finite differences of the physical equations. The reference and the actual law need only have positive pressures at their own arguments. The preconditioner is a dyadic choice. Its quality affects the size of the interval, never the validity of inclusion. The 26 unconditional joint systems are distinct from the 61 branch updates. The 27th system is a separate implication invoked only after the eleven-panel budget.

The two calculations share the archived trial data, scalar Gaussian panel and point routines, starting geometry, moment and endpoint updates, elementary intersections and final readout inequalities. The new calculation depends on the same underlying physical estimates. It supplies no independent existence theorem, and a second precision does not replace the estimates. The historical shifted-source verification is retained unmodified.

## Comparison with the historical source

| Operation | Independent route | Archived route |
|---|---|---|
| Geometry and projections | `model`, `predictions`, `axes` | `basis`, `wings`, `direct` |
| Residual and derivative | `tangent`, `split` | `evaluate`, `prepare` |
| Secant system | `linearize`, `divided` | `source_rows`, `normalized` |
| Intersections and observables | `update`, `report_motion`, `single` | `compare_box`, `push`, `stages`, `phase`, `bracket` |
| Starting and profile inputs | Shared `state`, `force`, `store_traces` | Same |
| Central output bounds | Shared `readouts`, `prices` and `fourth_odds` | Same |

The archived source files are [two_boxes.py](../retained/checks/two_boxes.py) and [secants.py](../retained/verification/entry/L63/physical/secants.py). Replaying from the root using `verify.py` also checks the archives' manifests. The direct commands above assume the files have already been authenticated.

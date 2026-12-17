# Which proofs changed

The primary import contains the mathematical results and the revision proofs. Independent diagnostics can be added with the complete import. The original verified archive stays intact. The [source comparison](../reports/SourceComparison.tsv) records each file, its two sizes, both source hashes and its place in this release.

## Shared arguments

| Area | Simplification | What remains explicit |
| --- | --- | --- |
| A.1 | The price and its capped version now use the general joint comparison. The type-one site and local cost use the continuous shift and the general action inequality. | The slope identity, finite lower bound and benchmark polynomial estimates remain in the proof. The separate concavity statements and grid consequences are retained. |
| Gaussian translation | The wrapper obtains the integrability proof and loss estimate in one call to `type1_loss`, which uses `Substitution.combined_loss`. | The wrapper still proves denominator positivity and the published bound 0.001 + 0.52t. The stronger bound 0.52t was already the mathematical argument behind it. The correction, truncated excess and independent tail estimates have separate conclusions. |
| D.4 | Ordered supports imply ordered fitted means. The finite and extended moment estimates, integrability and point addition now share the latter proof. Earlier comparison names are aliases. | Overlapping supports are allowed by the fitted-mean theorem. No new moment condition was imposed on the extended form. |
| E.4 | The fixed terminal estimates at t ≥ 3.80 use the general positive-spacing result and the lower bound 0.96 on Φ(t/2). | The support, centering, mass and variance hypotheses remain in the original statements. The separate pointwise `Wtail` inequality remains. |
| E.7 | The Gaussian control and continuation estimates use the common field proof. The numerical instance supplies the cubic bounds, ordering and terminal sign. | The original numerical restrictions, centering hypothesis and free debit are still accepted. The general continuation still takes arbitrary admissible data. |
| E.8 | The two fixed-scale estimates come from the arbitrary-scale loss and reserve theorems at ξ = 5/8. | Positive denominators and the six-row application remain. Lean also generated an equation for the general score. |
| E.12 | The concrete reference radius uses the general midpoint law for the spacing comparison, regularity and uniqueness. | The original fixed points are kept. Uniqueness identifies them with the general ones. The stability and strict density-weighted RMS conclusions have the same assumptions. |

The [direct dependency checks](../reports/comparison-core/Shared.txt) inspect the actual proof terms. The [original statement tests](../reports/interfaces/TypeMatch.txt) check the ordered-support corollaries. The [terminal tests](../reports/interfaces/ExtensionsTerminal.txt) check independence from the earlier tail and binary estimates.

## What remains independent

The second route through `XRouted` still reconstructs the 73 downstream theorems under their comparison names. The [routing check](../reports/interfaces/ExtensionsUse.txt) inspects the transitive proof dependencies, including the alternative pair test for E.10. The earlier physical comparison retains an independent route. The finite Bellman sweep, nonattainment example, Gaussian closure example, finiteness counterexample in A.1 and all numerical tables used by the proofs remain in the main build.

The [five independent checks](Optional.md) have stronger or different conclusions. Their sources remain available and separately verified. Moving them out of the primary import makes no claim that the final lower bound implies their intermediate results.

## How to read the comparison

The [Lean comparison](../audit/Signatures.lean) reads the objects from the two verified builds as data. It checks each distinct externally named declaration, including generated names, using Lean expression equality up to renaming bound variables. It also checks the outer argument names after removing hygienic scopes, the explicit and implicit argument annotations, universe parameters, declaration kind, safety and non-theorem values. The comparison reports `ALPHA` when raw binder metadata differs. It rejects changes to the outer argument list. Proof terms may differ. Private and internal helpers are checked during replay and the theorem axiom audit, outside the public-name comparison.

The [public inventory](../reports/comparison-full/Public.tsv) records names, kinds, universe and type fingerprints, non-theorem value fingerprints, exact axiom sets and module locations. Those fingerprints support routine reruns. The [direct expression check](../reports/comparison-full/Signatures.txt) compares the stored Lean expressions themselves. A moved name can change the file needed for a narrow import. See the [migration guide](Imports.md).

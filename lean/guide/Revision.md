# Revision comparison for 9b0d135

Compared `8ed63d68f523ed7cdfa7362224b859e12181c777` with `9b0d1356b526b67e924cce59998421b2fc704601`. All 25 numbered theorem, proposition, lemma and corollary environments in Sections 2–6 match byte for byte, including titles, labels, formulas and hypotheses. Section order, numbering rules and the order of the statements are unchanged. The integrated sources and their main interface checks cover the same targets. The [comparison report](../reports/RevisionLive.txt) records the exact file digests. The [revision proofs](../src/LiveReview.lean) were included in the primary build. See their [signature report](../reports/interfaces/Revision.txt) and the [primary replay](../reports/kernel/Replay.txt).

| Results | Revision check against the integrated sources |
| --- | --- |
| 2.1–2.2 | The ordered-target theorem and signed-kernel proposition are unchanged. The new unnumbered paragraph after `eq:atoms-second` expands the square of two simultaneous estimator variations. The factor two is the real inner-product identity. `MainPaper.Response.gamma_pair` handles the bilinear form for switch directions. The companion proves the addition rule at a fixed observation and the integrated cross term given measurable variations with finite weighted energies. It does not derive the full smooth finite-atom expansion from first principles. |
| 3.1–3.4 | The left-inverse explanation now explicitly uses a deterministic sender. `MainPaper.Rigid.rigidity` includes that setting. The named squared norms for switch shifts agree with `MainPaper.Response.lambda_quad`, `transform_spikes` and `gamma_quad`. |
| 4.1–4.9 | The selected list has positive spacing. The subsequent graph setup still requires uniformly positive edge lengths and bounded positions, as in `Bellman.Graph.Bounds`. Theorem 4.8 and Algorithm 1 retain the same Bellman test. |
| 5.1–5.4 | At breakpoints reflection exchanges the two one-sided choices. `MainPaper.Local.Partition.ofCorrections` takes the reflected inputs for the left correction. The scalar comparison works on the supplied values with the stated symmetry and transfer identities. |
| 6.1–6.6 | The observation weight is translated by the site position, as in `MainPaper.Translation.ξ_eq`. The independent adjacent risk draws use `AppendixC.Source.markLaw`. Bellman scores are unadjusted. `Grid.CompleteAt`, `Grid.Cross` and `Grid.Span` use the raw price c + δ for adjusted c. The margin is deducted exactly once. The two adjusted minima, the 0.1669091 lower bound, stability constants and external premises are unchanged. |

The revised explanation after 6.6 covers every retained branch. Both interior and exterior rows extend `AppendixD.Retained`. For such a row h, `h.seg.center.low` gives center risk ≤ 0.17. For the optimal response, `h.seg.tight` with `h.isolated` bounds the slope by a constant below 0.041 + 0.033 × 0.17 = 0.04661 < 0.047. This uses the retained-branch hypotheses. Theorem 6.6 still states the separate bound 0.266 for arbitrary low-cost fitted laws.

The companion also proves the strict 0.047 rate bound directly for any retained branch on its entire closed interval. Rates at the endpoints refer to the canonical continuation.

## Appendices



**A.1.** The displayed local price is unchanged. The lemma now specifies positive d₀ and C̄. The Lean theorem `WitsExt.Site.Data.local_cost` works for arbitrary real d₀ and C̄. The slope identity **e′(z) = −2aτ(z)** remains necessary. It now appears in the preceding site-selection paragraph and in the proof. Lean retains it explicitly. The lemma still requires T ≥ 0 and a finite lower bound on W over [0,T] at each risk level. The separate concavity claims with x, z and ξ varying independently follow from `price_joint` and `Joint.clip`. The expanded shift argument and reflection of the weighted loss match `WitsExt.Site.shift_of_localMin`, `reflected` and `weighted_price`.

**E.** All twelve numbered statements match byte for byte. The rewritten condition |L| ≤ d is equivalent to |L/d| ≤ 1 for positive spacing. The last-group argument now explicitly restricts the inference d ≥ 7.30 to z ≤ 0, as in `AppendixE.Admissible.reserve`. The Taylor coefficient notation, Hermite references and posterior derivative notation leave the estimates unchanged.

**F.** The numbered posterior derivative lemma matches byte for byte. The revised prose cites the earlier Hermite definition and explains why zero mean eliminates the linear term. No bound or assumption changed.

**B.1.** The new text places the site choices and 0 < c < C̄ in the lemma itself. The location theorem already takes the local comparison only at a minimizing action and includes the omission test. `Family.nested_supremum` in the companion proves that the new iterated supremum equals the supremum over pairs. Each inner set contains the w = 1 price. All prices are bounded above by d². For an empty family both outer real suprema use Lean's convention of zero. The new proof of the price bound uses the same projection at both adjacent sites.

**C.1.** The complete section is byte-identical. The growing-prefix premise remains explicit.

**D.** All eight numbered statements are unchanged. The proof of D.3 clarifies that each D is paired with an independent d *after* the exchange. The branch-variance estimate now explicitly conditions on the state interval and uses two draws from that law. The separation, width and slope bounds are unchanged.

## Supplement and figure

The revised refitting calculation permits zero energy. The `AppendixE.Fit.Pair` estimates bound the tail directly without division by that energy. The spacing calculations use the same `AppendixE.Ref` estimates, including the left and right first spacings and the next bound. The figure identifies the 19-interval feasible policy more explicitly. Its numerical certificate remains an external premise.

## Last revision checked

The subsequent revision `fd003a2970e0cfb8b74061fb93a2a92fe4aa1439` adds an AI-assisted research and writing disclosure before the references in `main.tex` and updates `main.pdf`. Every mathematical section is byte-identical to `9b0d1356b526b67e924cce59998421b2fc704601`. The statement and assumption comparisons above apply through this revision.

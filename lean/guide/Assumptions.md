# Scope of the bounds

The [Lean signatures](../reports/interfaces/Guarantees.txt) show which hypotheses are needed.

| Conclusion | Additional premise |
| --- | --- |
| Lower bound 0.1669091 for a measurable minimizing pair | The supplied pair minimizes the cost. No numerical competitor is required. |
| Lower bound for all policies, including the randomized-sender transfer | Classical attainment by a measurable minimizing pair. The randomized law also has the benchmark first marginal. |
| Joint stability and the regular version of an optimal sender | A measurable competitor with cost at most 0.16692231009566, in addition to optimality and the stated measurability conditions. |
| The 0.01% comparison and the strict RMS conclusion below 0.040 | The respective statements take a measurable competitor of cost strictly below 0.166922310095540648. The RMS bound uses the density weights for the observed edges and covers every nearest center of the selected version. |

The classical existence theorem and the numerical feasible-policy certificate remain outside this proof package. No external numerical program is treated as a Lean proof.

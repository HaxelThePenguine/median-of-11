# External reviewer guide

Rocco Martino · Artifact version 1.0.3

The [one-page summary](summary.pdf) gives the argument in outline. The [manuscript](../paper/main.pdf) shows how a 24-gate median network on eleven inputs would yield a network with at most 18 gates on nine inputs, then rules out every possible surviving rank.

## Why does each deletion save at least three gates?

The [five-bit example](../docs/proof-overview.md#why-one-selected-bit-fixes-every-wire) illustrates why the selected bit accounts for the entire change in output weight. Check how this forces [every wire to be constant](../formal/Median11/ConcreteBoundary.lean#L167) within each boundary layer. At the first reuse of a wire, the two incoming supports together contain at most four inputs. Binary assignments on a balanced layer force a later gate to touch the outgoing wire. A separate input with a strict extreme then traces [all three encounters](../formal/Median11/ExtremePath.lean#L169).

As the extreme changes wires, follow the [bijection of surviving labels](../formal/Median11/Deletion.lean#L172). Its independence from the ordinary input values is what keeps the [reduced output wire fixed](../formal/Median11/Deletion.lean#L244). The [two deletion steps](../formal/Median11/LowerBound.lean#L50) use the layer of weight five at both widths.

## What rules out the remaining nine-wire networks?

The [certificate](../docs/certificate-format.md) excludes every sequence of at most 18 gates for ranks four and five. Duality covers rank six. Check that [each expansion](../formal/Median11/Expansion.lean#L88) covers every useful first gate of a shortest completion, including both orientations.

The delicate case is [reuse of an earlier exclusion](../formal/Median11/Pruning.lean#L163). The earlier proof must already be complete and cover at least the current budget. One permutation must carry both current images to sets containing the corresponding earlier images. Any successful suffix would then work on the earlier rows after relabelling, even if the two prefixes routed their extremes differently.

The [optimality theorem](../formal/Median11/Optimality.lean#L35) combines the lower bound with Dobbelaere's construction on each admissible ordered domain. The [validation notes](../docs/validation.md) explain how the archived bytes correspond to the Lean proof data. When reporting a [reproduction](../docs/reproducibility.md), please include the Git commit used. External human peer review and historical priority remain open.

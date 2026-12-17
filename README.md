# Optimality of a 25-Comparator Median Selection Network on Eleven Inputs

The minimum number of compare-exchanges needed to select the sixth smallest of eleven values is **25**. Bert Dobbelaere gave a network of that size. We prove that every shorter fixed sequence fails, even with unrestricted depth, either gate orientation and any fixed output wire.

## Why 25?

Let $C(n,r)$ be the minimum number of gates needed to select rank $r$ in ascending order on a fixed wire of our choice. Ranks start at one and ties count with multiplicity. The **deletion inequality** is the central step.

$$
\boxed{C(n,r)\ \ge\ 3+\min\{C(n-1,r-1),\,C(n-1,r)\}}
$$

Consider binary inputs with either $n-r$ or $n-r+1$ ones. Within each of these two layers, selecting rank $r$ forces every output wire to be constant. The inequality applies when $1<r<n$ and at least one layer has four or more bits of each kind per row.

At the first reuse of a wire, we can route a global minimum or maximum through two gates. Its new wire depends on at most four inputs. On the chosen layer we can set all of them to zero or all to one, forcing the wire to take either value. **It must meet a third gate** before its value can be constant. Deleting the extreme saves at least three gates. Deleting a minimum lowers the target rank by one, while deleting a maximum preserves it.

At width ten the two possible ranks are mirror images. Two deletions therefore give

$$
C(11,6)\ \ge\ 3+C(10,5)\ \ge\ 6+\min\{C(9,4),C(9,5)\}\ \ge\ 6+19=25.
$$

The last inequality uses two [certified exclusions](docs/certificate-format.md) of networks with at most 18 gates. The [worked proof](docs/proof-overview.md) explains the argument with a five-bit example and shows how to derive the central nine-input bound again from eight inputs.

## A network attaining the bound

[Dobbelaere's construction](https://bertdobbelaere.github.io/median_networks.html#N11L25D11) sends each smaller value upward. Read the gates from left to right. Wire 5, numbered from zero, carries the median on every totally ordered domain with at least two values.

![Dobbelaere's 25 compare-exchanges in execution order, with the median output marked on wire 5](paper/figures/network.svg)

| Read or inspect | Location |
| --- | --- |
| Manuscript | [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) |
| Proof | [Overview](docs/proof-overview.md) · [Lean 4 formalization](docs/formal-verification.md) · [`Median11.median11_optimal`](formal/Median11/Optimality.lean#L26) |
| Data | [Witness](median11_25.json) · [Certificate](certificate/) · [Format](docs/certificate-format.md) |
| Review | [One-page summary](review/summary.pdf) · [Reviewer guide](review/README.md) · [Technical validation](docs/validation.md) |

## Reproduce

Run these two checks from the repository root with Python 3.10 or newer. The first checks all 2,048 Boolean inputs. The second replays all 26 exclusions and reports 174,008 proof nodes.

```sh
python3 verify.py median11_25.json
python3 -O check_certificate.py
```

For the full Linux checks, including independent replay, regeneration and the Lean proofs, run

```sh
bash scripts/verify.sh
bash scripts/verify-lean.sh
bash scripts/evaluate-lean-archive.sh
```

See the [reproduction guide](docs/reproducibility.md) for prerequisites, expected output and PDF builds.

## Cite

Cite Rocco Martino, *Optimality of a 25-Comparator Median Selection Network on Eleven Inputs*, artifact version **1.0.3**, with the Git commit used. See [citation metadata](CITATION.cff), [version history](CHANGELOG.md) and [third-party attribution](THIRD-PARTY.md).

Earlier deposits record distinct versions. Use their version-specific DOIs when citing those snapshots. [v1.0.0-rc.1](https://doi.org/10.5281/zenodo.24397284) · [v1.0.0-rc.2](https://doi.org/10.5281/zenodo.24397716).

Development used substantial generative AI assistance. External human peer review and historical priority remain open.

# Scope and premises of the seven upstream sources

Use this guide with the [fixed source inventory](upstreams.json) and the [port tasks](README.md). The scope here comes from the pinned Lean declarations and checkpoint records. A source's axiom audit and a theorem's explicit analytic hypotheses answer different questions. The platform's proof acceptance remains the test for reusing a port as a project theorem.

| Source | Pinned Lean conclusion | Inputs to retain when porting |
|---|---|---|
| Wang, arXiv:2612.04863 | The reduction yields a prime plus a prime or a product of two primes for sufficiently large even integers, with the restriction `r^50000 ≤ q^37301` on the two factors in `N = p + r*q`. | The final representation wrapper takes `AnalyticBounds`. Its three fields are a signed-weight lower estimate, a correction upper estimate and an excluded-semiprime upper estimate. The latter carries the stated logarithmic coefficient and cutoff. [Reduction](https://github.com/WestriverOfJLU/goldbach-1745928/blob/70e18424dccaf9bf10046fb1056d89d5220acc25/Goldbach1745928/Reduction.lean#L109) |
| Linnik and exceptional-set methods, arXiv:2611.38910 | The Lean entry points cover an exceptional-set estimate, Goldbach representations in short intervals, and representations with eighteen powers of two. | They take RH or Dirichlet GRH as written, plus an external premise bundle. The bundle retains the finite binary verification, the four-adic circle estimate, the positive Fejér-weighted short-interval input, and the circle-method estimate above the Linnik bridge. [Main declarations](https://github.com/Visio-Vanitas/buchstab-switching/blob/a477ae933c0384b8a8318d1736e60fd07f865898/1%2B1/OnePlusOne/Main.lean) · [Premise bundle](https://github.com/Visio-Vanitas/buchstab-switching/blob/a477ae933c0384b8a8318d1736e60fd07f865898/1%2B1/OnePlusOne/External/Premises.lean) |
| Finite Chen sieve, arXiv:2612.02559 | The middle and upper project proves the actual sieve gap exceeds `0.00030 * sieveScale N` for even integers with `90 ≤ log N ≤ 4600` under the stated GRH hypothesis. The lower checkpoints record whole-row acceptance for 126 of 135 cells. | The partial checkpoint lists rows 74, 77 and 79–85, with uncovered logarithm intervals `[60,62]` and `[249/4,65]` in the whole-range assembly. Preserve Dirichlet GRH and the finite binary Goldbach input through `4 * 10^18` in that assembly. [Middle and upper entry point](https://github.com/Nero-17/Improved-sieve-for-the-finite-range-of-the-1-plus-2-Goldbach-problem/blob/7403b9ed8d6842ffe3c2a7c703322b8fec0f0d6b/lean-section4-middle-high/README.md) · [Lower partial checkpoint](https://github.com/Nero-17/Improved-sieve-for-the-finite-range-of-the-1-plus-2-Goldbach-problem/blob/7403b9ed8d6842ffe3c2a7c703322b8fec0f0d6b/lean-section4-low/checkpoints/2026-12-07/partial/README.md) |
| Threshold Chen sieve, arXiv:2612.04463 | The signed positivity declaration fixes its positive margin and threshold. The all-even wrapper gives positivity of the sieve quantity `D bAll N`. The shifted wrapper gives infinitely many primes with the stated factor condition on `p+2`. | Keep the signed row, positivity and exclusion hypotheses, the all-even cell premises and finite binary check, and the two separate literature inputs in the shifted theorem. The Lean shifted wrapper is parameterized at its own cutoff, `bShift = 0.72`. [Signed positivity](https://github.com/Nero-17/goldbach-below-two/blob/42aa1e5976dce65dc63631490c0f67958089c104/lean/GoldbachBelowTwo/Main/SignedThresholdPos.lean#L17) · [All-even wrapper](https://github.com/Nero-17/goldbach-below-two/blob/42aa1e5976dce65dc63631490c0f67958089c104/lean/GoldbachBelowTwo/External/OurProof/Bridges.lean#L209) · [Shifted wrapper](https://github.com/Nero-17/goldbach-below-two/blob/42aa1e5976dce65dc63631490c0f67958089c104/lean/GoldbachBelowTwo/Main/ShiftTwo.lean#L56) |
| Global Chen sieve, Zenodo 24603388 | The paper's global `1+2` represents even integers by a prime plus a prime or a product of two distinct primes. The Lean Sections 2–3 give conditional representations on their lower and upper bands. The Section 4 supplement verifies printed margins and interval coverage from 43 to 4600. | Maintain the explicit GRH inputs and distinguish numerical certificate checks from the analytic steps linking sieve values to the representations in Section 4. The Section 4 interval theorem applies at every real logarithm in that range. [Lean range theorems](https://github.com/Our-Proof/The-global-1-plus-2-Goldbach-conjecture/blob/e4aa0464dba2d3c313ac80a23d45e551191ef868/section-2-3-lean/ChenSections/Final.lean#L25) · [Section 4 certificate results](https://github.com/Our-Proof/The-global-1-plus-2-Goldbach-conjecture/blob/e4aa0464dba2d3c313ac80a23d45e551191ef868/section-4/zenodo-v1-numeric-lean/lean/Section4/CertificateResults.lean) |
| Corrádi, Hexagon 2612.01196v1 | The all-`N` wrappers concern reflected Liouville and Möbius cancellation over the natural integers. | The corresponding proofs use the vendored Dirichlet GRH result `New.grh`. Preserve the distinction between a theorem imported from that library and a zero-free-region premise passed explicitly to a theorem. [Result modules](https://github.com/Goldbach-Proofs/binary-goldbach-chowla/blob/631ef17a1a11c6d78557cf7d6fc6f5f2a9eeae6e/Results.lean) · [Liouville proof](https://github.com/Goldbach-Proofs/binary-goldbach-chowla/blob/631ef17a1a11c6d78557cf7d6fc6f5f2a9eeae6e/Conjectures/Goldbach/KcTargetThm15TwoLiouvilleAllN.lean) |
| Chowla over characteristic two, Hexagon 2612.01205 | Uniform correlation bounds concern polynomial rings over finite fields of characteristic two. The reflected binary Möbius result also uses polynomial targets. | Preserve the field, degree, shift and uniformity restrictions. Any use for integer Goldbach would need a separate transfer theorem that preserves the relevant prime-pair information. [Pinned library and results](https://github.com/CappuChira/fq-char2-full-chowla-collapse/tree/03a02ca52a0803bdcc7486e4851c4c78e078e468/lean) |

The integer binary Goldbach target is a representation as two primes for every even integer at least four. Prime-plus-almost-prime, prime pairs in short intervals, exceptional-set estimates, sums augmented with powers of two, and correlation bounds each provide a distinct intermediate result.

The [finite Chen and Zenodo certificate audit](CertificateAvailability.zh.md) identifies source, compiled objects and missing proof inputs separately. The [Corrádi and Chowla source audit](CorrelationSourceAudit.md) records dependency packaging and the missing integer prime-pair bridges.

## Inputs required by the paper versions

- Wang's published version uses `b = 93241 / 125000 = 0.745928`. The existing excluded-semiprime task uses `b = 37301 / 50000 = 0.74602`. Decreasing the exponent permits more excluded factors with `q^b < r ≤ q`, so the refined representation still requires the refined bound. Lean verified equivalence between the new frozen proposition and the exact excluded-semiprime input of the source refinement, with coefficient `678273257 / 10^8` multiplying `log(1/b)`. [Paper v1](https://arxiv.org/html/2612.04863v1) · [Pinned refined input](https://github.com/WestriverOfJLU/goldbach-1745928/blob/70e18424dccaf9bf10046fb1056d89d5220acc25/Goldbach1745928/RefinedBound.lean#L60-L64)
- Linnik's high-range Lean input is the existence of the eighteen-power representation. The paper derives it from a strict inequality for the weighted second moment and a reflection bound. The new proposition transcribes equations (1.6)–(1.10) on a unit interval and uses `Nat.log 2 (N / 8)` for the integer binary length. The link from that moment statement to the existing Lean representation input remains a separate formalization obligation. [Paper v1](https://arxiv.org/html/2611.38910v1#S1.SS3) · [Pinned high-range Lean input](https://github.com/Visio-Vanitas/buchstab-switching/blob/a477ae933c0384b8a8318d1736e60fd07f865898/1%2B1/OnePlusOne/External/Premises.lean#L44)
- The threshold Chen shifted-prime conclusion at `b = 18/25` follows in Lean 4.36.0 from the two frozen Wu and Wei task types. The checked application of the pinned `shift_two` wrapper uses only `propext`, `Classical.choice` and `Quot.sound`. Wu's eventual lower count uses coefficient `1104/1000`; Wei's eventual wedge upper count uses `(327/100) * log(1/b) + ε` for every positive `ε`. The paper's `b = 0.699998` version requires the separate stronger lower-count input cited in the source notes. [Pinned premise structure](https://github.com/Nero-17/goldbach-below-two/blob/42aa1e5976dce65dc63631490c0f67958089c104/lean/GoldbachBelowTwo/External/Premises.lean#L83-L108) · [Pinned shift assembly](https://github.com/Nero-17/goldbach-below-two/blob/42aa1e5976dce65dc63631490c0f67958089c104/lean/GoldbachBelowTwo/Main/ShiftTwo.lean#L52-L85)

The two new statements are in [PublishedVersionWave.lean](PublishedVersionWave.lean) with [task records](published-version-tasks.json).


## Finite Chen sieve checkpoint

The assembly bands are `[60,62]` and `[249/4,65]`. Whole-row acceptance for rows 75 and 76 covers the middle of the first band. The frozen task therefore asks for the actual-score margin on `[60,121/2]`, `[123/2,62]` and `[249/4,65]` under the original GRH hypotheses.

| Rows | Outstanding inputs in the partial checkpoint |
|---|---|
| 74 and 77 | The remaining finite or spectral branches and whole-row replay. Row 74 Sub8 already has a checked spectral root. |
| 79–81 | The cap337 roots and transfer of a verified window to the final definitions, the p367 census certificate, and outstanding cap373 components and gates. |
| 82–85 | The remaining numerical leaves, census inputs and regions, followed by their original row assemblies. |

The row 82 and 84 band sources use the real-to-integer marked-prime scan. The two scan and reciprocal-enclosure ports support those rows. The single row 74 block-assembly port captures the 24 blocks of 16 finite indices consumed by the checked spectral component. Each still needs the corresponding bounds or certificates to prove a missing row. [Pinned checkpoint](https://github.com/Nero-17/Improved-sieve-for-the-finite-range-of-the-1-plus-2-Goldbach-problem/blob/7403b9ed8d6842ffe3c2a7c703322b8fec0f0d6b/lean-section4-low/checkpoints/2026-12-07/partial/README.md)


## Zenodo Section 4 certificate boundary

The Lean certificate enumerates 2,019 cells with checked interval coverage and recorded margins. The repository overview reports 2,020 cells for the paper, so a port should use the specific table of the version it cites. [Lean cell count](https://github.com/Our-Proof/The-global-1-plus-2-Goldbach-conjecture/blob/e4aa0464dba2d3c313ac80a23d45e551191ef868/section-4/zenodo-v1-numeric-lean/lean/Section4/CertificateResults.lean#L18) · [Paper overview](https://github.com/Our-Proof/The-global-1-plus-2-Goldbach-conjecture/blob/e4aa0464dba2d3c313ac80a23d45e551191ef868/README.md)

The concrete Section 4 wrapper takes the cell cutoffs and their size condition, a lower bound for the actual weighted ordinary sum, and an upper bound for the unwanted triple sum. These analytic fields connect the recorded budgets to the exact Proposition 4.1 target. The odd-prime mask identity supports that connection while preserving the original sieve weights. [Concrete analytic interface](https://github.com/Our-Proof/The-global-1-plus-2-Goldbach-conjecture/blob/e4aa0464dba2d3c313ac80a23d45e551191ef868/section-4/zenodo-v1-numeric-lean/lean/Section4/Concrete.lean#L68) · [Frozen target](https://github.com/Our-Proof/The-global-1-plus-2-Goldbach-conjecture/blob/e4aa0464dba2d3c313ac80a23d45e551191ef868/section-4/zenodo-v1-numeric-lean/lean/Section4/Final.lean#L44)


## Wang assembly from the frozen analytic inputs

A Lean 4.36.0 compatibility check applied the fixed upstream representation theorem to the three frozen task types together. The resulting implication uses only `propext`, `Classical.choice` and `Quot.sound`. It yields, for all sufficiently large even `N`, a prime `p` and a prime `q` with `N = p + r*q`, where `r` is 1 or prime and `r^50000 ≤ q^37301`.

The three estimates are the [signed-weight lower input](https://www.goldbach.tech/?lemma=L-goldbach-port-wang-signed-weight-asymptotic-premise), [high-rank correction upper input](https://www.goldbach.tech/?lemma=L-goldbach-port-wang-high-rank-correction-asymptotic-premise) and [excluded-semiprime upper input](https://www.goldbach.tech/?lemma=L-goldbach-port-wang-excluded-semiprime-asymptotic-premise). The [truncation reduction](https://www.goldbach.tech/?lemma=L-goldbach-port-wang-excluded-semiprime-truncation-reduction) reduces the excluded-semiprime input to the large-product contribution. The three estimates remain the inputs to the checked implication. [Pinned assembly theorem](https://github.com/WestriverOfJLU/goldbach-1745928/blob/70e18424dccaf9bf10046fb1056d89d5220acc25/Goldbach1745928/Reduction.lean#L169)


## Linnik assembly from the frozen inputs

The pinned entry point builds with Lean 4.36.0 and the project's Mathlib. The four frozen tasks construct `OnePlusOnePremises` in Lean. The shell adapter checks equality of the two finite exceptional counts before translating the four-adic estimate.

With that bundle, the source produces the exceptional-set bound and the two eighteen-power variants under its Dirichlet nonvanishing hypothesis. Its short-interval theorem uses RH and the same bundle. The Lean check of this implication uses `propext`, `Classical.choice` and `Quot.sound`. [Pinned entry point](https://github.com/Visio-Vanitas/buchstab-switching/blob/a477ae933c0384b8a8318d1736e60fd07f865898/1%2B1/OnePlusOne/Main.lean)

- [Finite empirical base](https://www.goldbach.tech/?lemma=L-goldbach-port-linnik-empirical-goldbach-base-certificate)
- [Four-adic shell bound](https://www.goldbach.tech/?lemma=L-goldbach-port-linnik-fouradic-laplace-analytic-premise)
- [Fejér short-interval input](https://www.goldbach.tech/?lemma=L-goldbach-port-linnik-fejer-short-interval-analytic-premise)
- [Eighteen-power input above the bridge](https://www.goldbach.tech/?lemma=L-goldbach-port-linnik-eighteen-above-bridge-analytic-premise)


## Wang signed-weight inputs

Seven task records cover the eleven exact fields of the pinned `weightedLower_of_sieveBounds` theorem. Each bound retains its source endpoint, weight, sieve cutoff and quantifier over sufficiently large even targets. The two grouped tasks use separate eventual thresholds for each constituent estimate.

| Fields | Frozen input |
|---|---|
| S1 | [First-cutoff unmarked count lower bound](https://www.goldbach.tech/?lemma=L-goldbach-port-wang-sieve-s1-base-count-lower-premise) |
| S2 | [Second-cutoff unmarked count lower bound](https://www.goldbach.tech/?lemma=L-goldbach-port-wang-sieve-s2-second-cutoff-base-lower) |
| S3 | [Single-mark count upper bound with the original saving](https://www.goldbach.tech/?lemma=L-goldbach-port-wang-sieve-s3-single-mark-upper-premise) |
| S4–S6 | [Three adjacent single-mark count upper bounds](https://www.goldbach.tech/?lemma=L-goldbach-port-wang-sieve-s4-s5-s6-single-mark-upper-premises) |
| S7 | [C-band single-mark count upper bound](https://www.goldbach.tech/?lemma=L-goldbach-port-wang-sieve-s7-third-band-single-mark-upper) |
| S8–S10 | [Three pair-mark count lower bounds](https://www.goldbach.tech/?lemma=L-goldbach-port-wang-sieve-s8-s10-pair-mark-lower-bounds) |
| SBB | [Same-band unordered pair count lower bound](https://www.goldbach.tech/?lemma=L-goldbach-port-wang-sieve-sbb-same-band-pair-lower-premise) |

The Lean 4.36.0 assembly check compared each frozen type with its exact field, applied the upstream reduction, and weakened the checked lower constant `520025515 / 100000000` to `520024 / 100000`. The resulting implication depends only on `propext`, `Classical.choice` and `Quot.sound`. The eleven analytic inequalities remain the assumptions of that implication. [Pinned field assembly](https://github.com/WestriverOfJLU/goldbach-1745928/blob/70e18424dccaf9bf10046fb1056d89d5220acc25/Goldbach1745928/RoughSquareRemoval.lean#L260)

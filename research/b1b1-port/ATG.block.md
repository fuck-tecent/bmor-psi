# ATG — current block point

**Status:** blocked. No Type-II estimate is claimed. This is a compact, self-contained description for
a fresh mathematical review; it does not ask the reviewer to repeat the library survey.

**Sources:** `ATG.md` MA1–MA2, `Tensor.Dual.md`, `atg_type_ii.lean`, and `answer.md`.

**Evidence labels:**

* **[K-OAI]** kernel-checked in the native OpenAI Lean 4.34.1 environment;
* **[K-port]** kernel-checked in the Goldbach Lean 4.36.0 research development;
* **[P]** paper-level identity or proposal, not formalized;
* **[O]** open.

The two toolchains and dependency snapshots differ. No result has been imported from one into the
other.

---

## 1. Mathematical target

For even `N`, let `X=N/2`, `U=⌊N^(1/5)⌋₊`, and

```text
a_m = Σ_{d|m, d>U} μ(d).

rawTypeII N = Σ_{m,n>U, 2mn<N} a_m·Λ(n)·Λ(N-mn).
```

The target is

```text
∀ ε>0, ∃ N₀, ∀ N≥N₀, Even N → |rawTypeII N| ≤ εN.
```

The character formulation in `answer.md` uses

```text
Pχ = Σ_{X<j<N} Λ(j)·χ(j),
Dχ = Σ_{m,n>U, mn<X} a_m·Λ(n)·χ(mn),
```

and, with its stated GRH/reduction hypotheses and coprimality error,

```text
T_II(N) = (1/φ(N))·Σ_{χ mod N} χ(-1)·Dχ·conj(Pχ) + Oε(N^ε).
```

The essential information is the **signed shared-character bilinear correlation**, not a sum of
absolute values, an unsigned energy, or a rank bound alone.

---

## 2. The currently preferred mechanism

The best match found is the split-power probe mechanism in
`OAI/NumberTheory/Transcendence/Tensor/Dual`, not the hand-rolled Bombieri certificate.

For a finite format `I`, an integral functional `f : (Fin n → I) → ℤ` defines

```text
F(x) = Σ_{i : Fin n → I} f(i)·∏_k x(i k).
```

`splitDot f j a b` is the degree-`j` Taylor coefficient of `F(a+t b)`, and
`PairVanishes f θ a b` says that all coefficients with `j≤θn` vanish.

### Verified library components

* **[K-OAI]** `Multiplicity.assemblyStep` (`Dual/Multiplicity.lean:533`) eventually constructs `f`
  with coefficient height

  ```text
  |f i| ≤ 2^(10^6·B·(h/g)·n),
  ```

  nonvanishing on a prescribed target `Y`, and `PairVanishes f θ a b` for all qualifying cheap
  algebraic-integer atoms.

* **[K-OAI]** `LaurentMultiplicity.assemblyStep` is the lifted version. Both assembly theorems and
  their assembled `RobustPrice` / `Arith.TransferLaws` inputs have only the axioms
  `[propext, Classical.choice, Quot.sound]`.

* **[K-OAI]** `norm_splitDot_step` (`Dual/SplitPowerLocal.lean:98`) gives, in natural-log scale,

  ```text
  log ‖splitDot f j a b‖
    ≤ (c·(D+F+4) + H - (θ'-θ)·P)·n,
  ```

  where `c=1` at an Archimedean place and may be `0` in the ultrametric setting.  The estimate is
  **not conditional only on the displayed parameters**.  In addition to the format, coefficient,
  entry-size, and `0≤P` hypotheses, it requires

  ```text
  he   : ∀ i, ‖e i‖ ≤ exp (H-P),
  hvan : 0<P → ∀ t : K,
           PairVanishes f θ' (a-e) (b+t•e),
  hj   : (j:ℝ) ≤ θ*n.
  ```

  If `a'=a-e` and `b'=b+t•e`, then `a-a'=e` and `b-b'=-t•e`.  Thus `hvan` is high-order vanishing
  on the **entire rank-one perturbation family**, at the higher order `θ'`; it is not merely
  vanishing at the original pair `(a,b)`.  This is a central open obligation for the Goldbach route.

* **[K-OAI]** `PairVanishes.far` (`Dual/SplitPowerLocal.lean:145`) gives root separation when

  ```text
  D + F + 4 + H < θ·P.
  ```

  This numerical condition belongs specifically to `PairVanishes.far`; it is **not** a hypothesis of
  `norm_splitDot_step`.  For decay in the local norm estimate, the relevant negative-exponent
  condition is instead `c(D+F+4)+H<(θ'-θ)P`.  `PairVanishes.far` invokes the local step with its
  local parameter `θ=0`, which explains the relation between the two displays.

* **Degree eligibility.** `norm_splitDot_step` bounds only degrees with `j≤θn`.  A bridge at `j=1`
  therefore also needs `1≤θn` (equivalently `θ≥1/n` when `n>0`).  This is separate from the
  higher-order `θ'` vanishing family above.

These are real, substantive ingredients. The assembler does not merely postulate the existence of
its generic probe, but the local norm estimate also does not follow from the probe's existence alone.

---

## 3. The block in one sentence

**I have generic probe existence, local vanishing, and separation, but no Goldbach-specific
algebraic-integer atom and probe that simultaneously satisfy the cheapness, full perturbation-family
vanishing, and proximity conditions and carry the signed Type-II correlation.**

Constructing an atom and constructing a probe separately is not enough. They must be compatible
instances of the same assembly, with uniform bounds as `N` varies.

The current block is therefore a **joint construction and budget problem**, not a missing import,
a missing definition, or a remaining Lean assembly step.

---

## 4. Integrality has an exact paper-level repair; cheapness does not

Literal `(Dχ, conj Pχ)` cannot directly serve as `qbar`-valued algebraic-integer atoms: their
coordinates contain logarithms from `Λ`, and no general algebraic-integrality proof exists.

An exact prime-power decomposition avoids this particular obstacle. Define **[P]**

```text
Aχ(r) = Σ_{m,n>U, mn<X, n=r} a_m·χ(mr),
Bχ(s) = if X<s<N then χ(s) else 0.
```

Because `a_m∈ℤ` and character values are zero or roots of unity, these components and their complex
conjugates are algebraic integers. The original sums are recovered exactly:

```latex
D_\chi=\sum_r\Lambda(r)A_\chi(r),\qquad
P_\chi=\sum_s\Lambda(s)B_\chi(s),
```

and

```latex
D_\chi\overline{P_\chi}
=\sum_{r,s}\Lambda(r)\Lambda(s)\,
  A_\chi(r)\overline{B_\chi(s)}.
```

This includes prime powers and requires no Abel-summation approximation. It removes the literal
integrality obstruction. It does **not** prove the atom's house or price bounds, and it does not
make a multilinear probe linear in these components.

### House versus price

* **[P/O]** Crude house bounds look plausible: conjugation preserves root-of-unity modulus, and
  polynomial-in-`N` summation bounds should give logarithmic house parameters after normalization.
  These have not been formalized or proved uniformly for the proposed format.
* **[O]** `Atom.cheap` requires `TP` bounds at `w-g` and `w+d` for **every** conjugate, and for every
  nonzero evaluation parameter in the Laurent version.
* `TP` is an asymptotic exact tensor-supply condition, not a magnitude estimate. House bounds and
  GRH's bound on `|Pχ|` do not imply it.

Thus “make `(Dχ,conj Pχ)` cheap” remains open even after replacing them by the exact integral
components.

---

## 5. The second independent gap: probe–correlation alignment

`PairVanishes` concerns coefficients of

```text
Q(t) = Σ_w f(w)·∏_{k=1}^n (a(w_k)+t·b(w_k)).
```

Its degree-one coefficient is

```text
Σ_w f(w)·Σ_{s=1}^n b(w_s)·∏_{k≠s} a(w_k).
```

Goldbach instead needs a sum over **one shared character index**. The generic split-power
coefficient has independent word indices and many extra `a`-factors. Degree zero contains no `Pχ`;
higher degrees contain higher powers.

Therefore the generic statement

```text
splitDot f 0 Y Y ≠ 0
```

does not supply the signed bilinear bridge.

### Important correction to MA1 §5

MA1 proposed a bridge using `f` supported on tuples with exactly two equal character coordinates,
and a candidate identity involving `splitDot f 1 a b`. That identity and support choice are
**unverified candidates**, not proved encoding lemmas.

`Multiplicity.assemblyStep` does not allow this support to be prescribed after the fact. It produces
some probe nonzero on the target; no theorem says that this probe has MA1's proposed support.
Consequently MA1's “discharged” labels for nonvanishing and cheap-locus vanishing apply only to the
generic assembler, not to independently completed Goldbach obligations.

A valid application needs either:

1. a proof that the assembler's actual probe is compatible with the desired character bridge; or
2. a specialized assembly theorem producing a probe with the required format.

---

## 6. Complete list of linked obligations

| Obligation | Current status |
|---|---|
| Exact integral representation of character components | **[P]** prime-power decomposition above |
| Uniform house bounds in all conjugates | **[O]**, plausible but unproved |
| TP-cheapness at `w-g` and `w+d`, in all conjugates | **[O]**, no GRH-to-TP implication |
| Wire/triple `IsTarget` representation | **[O]** |
| Perturbation error bound `‖e i‖≤exp(H-P)` | **[O]** |
| Vanishing at order `θ'` on the whole rank-one family `(a-e,b+t•e)` | **[O]**, not just at `(a,b)` |
| Negative exponent `c(D+F+4)+H<(θ'-θ)P` for `norm_splitDot_step` | **[O]** |
| Target proximity and gain condition `D+F+4+H<θP` for `PairVanishes.far` | **[O]**, a separate specialization |
| Bridge degree eligibility `j≤θn`; for `j=1`, `1≤θn` | **[O]** |
| Shared-character polarization/contraction and signed bridge | **[O]** |
| Compatibility of that bridge with the assembler's actual `f` | **[O]** |
| Uniform eventual thresholds as the character format varies with `N` | **[O]** |
| Principal-character main term | **[O]** separately required |
| Conversion of exact local vanishing into quantitative `o(N)` smallness | **[O]**; needs separation/product-formula argument |

No row should be treated as closed by the generic assembler unless its Goldbach-specific hypotheses
are actually supplied.

---

## 7. Dead or insufficient alternatives—not the current block

These have already been checked and should not be reintroduced as solutions:

* **Same-entry product-formula amplification (M270).** If `p^r` divides a nonzero integer `A`, then
  `r log p≤log|A|`; a linear lower bound and strictly smaller Archimedean budget on that same entry
  conflict.
* **Fixed M269 height (M271).** `FixedTypeIIHeightGain` is formally false at `N=24`.
* **Constant pairing/adjusted degree (M276).** It is circular and yields an interface equivalent to
  the original open estimate.
* **Local rank alone (M279).** Local rank/degree fields do not imply gain; the displayed determinant
  has linear log-size in the Frobenius exponent.
* **Fixed structural Bombieri gain (M281).** It is exactly
  `|rawTypeII N|≤goldbachStructuralDegree N 2`, an `N^(4/5)` power-saving estimate, strictly stronger
  than the desired `o(N)`.
* **Mirror/Reveal alone (M280).** The new kernel-checked upper bound and the existing lower bound
  both scale as `n log q`. They do not produce an independent `o(N)` arithmetic degree law.
* **L1 or tropical heights.** Their known obstruction/counterexamples remain.

These negative results do not rule out the split-power route. They explain why the current block is
the joint atom/probe construction rather than any of those earlier models.

---

## 8. Precise problem for an advanced mathematical review

For each sufficiently large even `N`, investigate whether one can construct:

1. a finite integral prime-power character format, using components such as `Aχ(r)` and `Bχ(s)`;
2. atoms `(a,b)` with uniform house and all-conjugates `TP` bounds at the required price levels;
3. a wire/triple target `Y` and a probe `f` supplied by `Multiplicity.assemblyStep` (or a justified
   specialized variant), with the required proximity to `Y`, the error bound `‖e i‖≤exp(H-P)`, and
   high-order vanishing on the whole rank-one perturbation family `(a-e,b+t•e)`;
4. a mixed-degree identity or estimate linking `splitDot f j a b` to the signed shared-character
   Type-II correlation, including the logarithmic prime-power weights and `χ(-1)`, with `j≤θn` (so a
   degree-one bridge requires `1≤θn`);
5. parameters `D,F,H,P,θ,θ',n` giving a negative exponent in `norm_splitDot_step` (or separately
   satisfying `D+F+4+H<θP` for `PairVanishes.far`) uniformly in `N`, and a valid final contradiction
   or product-formula argument.

The central question is **whether these five conditions can be made compatible**. A construction
that only defines another degree parameter, another constant pairing, or another interface without
an independent bound should be considered circular and rejected.

Useful output would be either:

* an explicit atom/probe construction with verifiable price, bridge, and budget inequalities; or
* a concrete mathematical obstruction identifying which of the five conditions cannot hold.

Merely re-deriving the generic assembler or restating the open Type-II estimate does not advance
the problem.

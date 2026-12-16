# ATG — the question

**Purpose.** A self-contained problem statement for an independent mathematical review. Part I is
the original ATG path as set out in `answer.md`. Part II is the current state: what has been
established, what has been ruled out, one candidate mechanism with its specific gap, and the
question.

**Sources:** `answer.md`; `ATG.md` (MA1–MA2); `ATG.block.md`; `Tensor.Dual.md`;
`research/b1b1-port/atg_type_ii.lean` (M258–M281).

**Evidence labels used in Part II:**

* **[K-OAI]** kernel-checked in the native OpenAI Lean 4.34.1 environment;
* **[K-port]** kernel-checked in the Goldbach Lean 4.36.0 research development;
* **[P]** paper-level identity or calculation, not formalized;
* **[O]** open.

The two toolchains and dependency snapshots differ. No result has been imported from one into the
other. No Type-II estimate is claimed anywhere in this document.

---

# Part I — the ATG path (from `answer.md`)

> **Can Arithmetic Tensor Geometry extend Stepanov's method to number fields and close Type II for
> Goldbach?**
>
> **Yes to the first question. The second is a promising research direction, but there is still a
> substantive mathematical gap.**
>
> The interesting possibility is to apply Arithmetic Tensor Geometry (ATG) **directly to the Goldbach
> Type II sum**, going beyond its application to the extended Riemann hypothesis.

## I.1 ATG extends Stepanov's method to number fields

The December 11, 2026 preprint *The extended Riemann hypothesis for Dedekind zeta functions*
explicitly develops this analogy with Bombieri's version of Stepanov's method.

| Classical Stepanov method | Arithmetic Tensor Geometry |
|---|---|
| Curve over $\mathbb F_q$ | Arithmetic over a number field |
| Rational points | Prime ideals |
| Frobenius identity $x^q=x$ | Frobenius congruence $x^p\equiv x\pmod p$ |
| Auxiliary polynomial | Auxiliary tensor |
| Multiplicity of vanishing | Multiplicity through tagged powers |
| Degree bound | Global arithmetic size bound |
| Nonvanishing lemma | Geometric tensor lower bound |

Tensor geometry supplies a quantitative analogue of **nonvanishing**, while preserving the
multiplicity amplification needed for square-root cancellation.

See also the foundational *Arithmetic tensor geometry* preprint (December 11, 2026).

## I.2 What exactly remains for Goldbach?

Let $N$ be even and put $X=N/2$. Consider

$$
R(N)=\sum_{k<X}\Lambda(k)\Lambda(N-k).
$$

Using Vaughan's identity with $U=N^{1/5}$, define

$$
a_m=\sum_{\substack{d\mid m\\d>U}}\mu(d).
$$

Here $\Lambda$ is the von Mangoldt function and $\mu$ is the Möbius function. Assuming the
generalized Riemann hypothesis for Dirichlet $L$-functions (GRH), we can obtain the reduction

$$
\boxed{R(N)=X\mathfrak S(N)+T_{\mathrm{II}}(N)+O_\varepsilon(N^{9/10+\varepsilon})}
$$

where $\mathfrak S(N)$ is the Goldbach singular series and

$$
\boxed{T_{\mathrm{II}}(N)=
\sum_{\substack{m,n>U\\mn<X}}
a_m\Lambda(n)\Lambda(N-mn).}
$$

Consequently, proving

$$
T_{\mathrm{II}}(N)=o(N)
$$

uniformly for even $N$ would establish the asymptotic binary Goldbach conjecture under the stated
assumption.

Even a sufficiently strong one-sided lower bound would establish Goldbach for all sufficiently
large even integers.

## I.3 Why the existing ATG result falls short

Expand the Type II sum using Dirichlet characters modulo $N$. Define

$$
P_\chi=\sum_{X<j<N}\Lambda(j)\chi(j),
$$

where $j$ ranges over integers, and

$$
D_\chi=\sum_{\substack{m,n>U\\mn<X}}
a_m\Lambda(n)\chi(mn).
$$

Character orthogonality gives

$$
T_{\mathrm{II}}(N)=
\frac1{\varphi(N)}
\sum_{\chi\bmod N}
\chi(-1)D_\chi\overline{P_\chi}
+O_\varepsilon(N^\varepsilon).
$$

For nonprincipal characters, GRH supplies

$$
|P_\chi|\ll \sqrt N\log^2N.
$$

On a rectangular Type II block with $ML\asymp N$, applying Cauchy–Schwarz and orthogonality to the
nonprincipal contribution gives

$$
|T_{\mathrm{block}}|
\ll_\varepsilon
\sqrt{NML}\,N^\varepsilon
\asymp N^{1+\varepsilon}.
$$

**We land exactly at the critical exponent.**

What is missing is cancellation in the signed correlation across characters. This is closely related
to the even-versus-odd character statistics studied in *The Goldbach problem and random matrix
theory* (hexagon:2612.01049v1).

## I.4 A direct ATG approach

For $p>N/2$ prime and $1\le mn<N/2$, we have the exact equivalence

$$
\boxed{
p=N-mn
\iff
z^N=z^{mn+1}
\quad\text{for every }z\in\mathbb F_p.
}
$$

Indeed, by cyclicity of $\mathbb F_p^\times$, the right-hand side is equivalent to

$$
p-1\mid N-1-mn.
$$

But

$$
0<N-1-mn<2(p-1),
$$

so necessarily $N-1-mn=p-1$.

This gives us an exact Frobenius-based encoding of the Goldbach Type II incidence relation.
Moreover,

$$
z^{mn+1}=z(z^m)^n,
$$

which exposes the two multiplicative variables separately in a composition of power maps.

### The proposed construction

I would investigate an auxiliary tensor with three interacting indices.

- $m$ carries the Möbius-derived coefficient.
- $n$ carries the von Mangoldt coefficient.
- $p$ carries the reflected prime condition.

The construction would need to accomplish four things.

1. Encode the incidence $p+mn=N$ through local congruences.
2. Amplify its multiplicity using the tagged-power machinery of ATG.
3. Obtain a global arithmetic size bound through the product formula.
4. Establish a geometric lower bound that retains the signed bilinear information.

**Step 4 would require a new theorem.** The local identity alone also leaves the multiplicity and
global size estimates to be proved.

There is already a concrete difficulty. For a primitive root $g\bmod p$, the matrix

$$
K_{m,n}=g^{mn}
$$

has full rank on consecutive square blocks of size at most $p-1$, by the Vandermonde determinant. A
naive separation into low-rank factors therefore fails. A more sophisticated tensor construction
would be necessary.

## I.5 Assessment

| Question | Assessment |
|---|---|
| Can ATG reproduce Stepanov's method over number fields? | Yes, explicitly developed in the new preprint. |
| Can its GRH consequence handle the Type I contribution? | Yes, in the reduction above. |
| Can we encode the Goldbach Type II incidence through Frobenius? | Yes, exactly. |
| Does the current ATG theorem control its signed bilinear contribution? | No established deduction. |
| Could a new ATG multiplicity theorem close the gap? | Plausible research direction, currently unproved. |

**My recommendation is to target a bilinear extension of the ATG multiplicity and nonvanishing
argument.** The central question is whether the geometry can detect cancellation between arithmetic
weights attached to a shared multiplicative index while keeping the additive target $N$ fixed. That
would address the precise obstacle that survives GRH.

---

# Part II — the question

## II.1 The problem

Let `N` be even, `U = ⌊N^{1/5}⌋₊`, and `a_m = Σ_{d|m, d>U} μ(d)`. Define

```text
T_II(N) = Σ_{m,n > U, 2mn < N} a_m · Λ(n) · Λ(N − m·n)
```

Prove that `T_II(N) = o(N)` uniformly in even `N`.

This is the Type-II input to a conditional reduction: under GRH for Dirichlet `L`-functions,

```text
Σ_{k < N/2} Λ(k) Λ(N−k) = (N/2)·𝔖(N) + T_II(N) + O_ε(N^{9/10+ε})
```

so `T_II(N) = o(N)` gives the binary Goldbach asymptotic for all sufficiently large even `N`.

## II.2 What is already known about this quantity

By character orthogonality,

```text
T_II(N) = (1/φ(N)) Σ_{χ mod N} χ(−1) · D_χ · conj(P_χ) + O_ε(N^ε)
```

with `P_χ = Σ_{N/2 < j < N} Λ(j)χ(j)` and `D_χ = Σ_{m,n>U, mn<N/2} a_m Λ(n) χ(mn)`.

Cauchy–Schwarz on a Type-II block gives `N^{1+ε}` — exactly the critical exponent, no saving. The
even/odd character split gives `Σ⁺ = +(φ/2)T_II` and `Σ⁻ = −(φ/2)T_II`, so the halves add
constructively and `χ(−1)` is the reflection, not a cancellation. Published work relating Goldbach
to `L`-function zero statistics gives *equivalences*, not a saving.

## II.3 What has been ruled out, with the reason

These are recorded so they are not re-derived.

- **Absolute-value (L¹) heights.** `|Σ| ≤ Σ|·|` gives the gain for free, but
  `Σ|a_m Λ(n) Λ(N−mn)| ≈ 0.13·N log N` (measured), so the budget loses by exactly one `log N`.
- **Log-sup (tropical) heights.** The budget is `O(log N) = o(N)`, but the gain is provably false:
  the constant tensor has height `0` and signed sum `(N+1)²`. **[K-port]**
- **Any bound whose budget is the Archimedean size of the same integer carrying the multiplicity.**
  If `p^r | A` with `A ≠ 0`, then `r log p ≤ log|A|`, so a linear lower bound and a strictly smaller
  Archimedean budget on that entry are contradictory. **[K-port]**
- **Pointwise (all-`N`) gain statements.** The natural fixed-height formulation is false at
  `N = 24`. **[K-port]**
- **Reformulations.** Packaging the estimate as "gain + bridge + budget" is *equivalent* to the open
  estimate, not a route to it. **[K-port]**
- **Local rank data alone.** Fixed-residue Vandermonde rank retention does not imply any gain; its
  integer determinant has `Θ(N)` log-size. **[K-port]**
- **A fixed structural degree.** With degree `≈ N^{4/5}`, the gain becomes exactly
  `|T_II(N)| ≤ N^{4/5}` — a power saving, strictly stronger than the `o(N)` that is needed.
  **[K-port]**

## II.4 One candidate mechanism, and its specific gap

We surveyed a library of "tensor price" machinery in some depth. One mechanism there is a close
structural match, and we record it as a *candidate*, not as the answer.

For a finite index type `I`, an integer functional `f : (Fin n → I) → ℤ` defines a degree-`n` form

```text
F(x) = Σ_{i : Fin n → I} f(i) · ∏_k x(i k)
```

with `splitDot f j a b` its `j`-th Taylor coefficient along `a + t·b`, and `PairVanishes f θ a b`
saying all coefficients of order `j ≤ θn` vanish. Two results are proved there:

- **[K-OAI]** an existence theorem producing `f` with controlled coefficient height
  `|f i| ≤ 2^(10^6·B·(h/g)·n)`, nonvanishing at a prescribed integer target, and vanishing to order
  `θ·n` on every "cheap" algebraic-integer atom;
- **[K-OAI]** a norm estimate

  ```text
  log ‖splitDot f j a b‖ ≤ (c(D+F+4) + H − (θ'−θ)P)·n
  ```

  where `D` is format size, `F` coefficient height, `H` entry size, `P` a perturbation scale, and
  `c` is 1 archimedean / 0 ultrametric. Its hypothesis is high-order vanishing along the **rank-one
  perturbation family** `(a−e, b+t·e)` with `‖e‖ ≤ e^{H−P}`, at the higher order `θ'`.

The gap: nothing connects this to `T_II(N)`. The existence theorem's nonvanishing is at order `0`
with both legs equal to an integer target, whereas the character expansion needs an order-one
coefficient with two *different* legs sharing one character index. The probe produced is existential
with uncontrolled support; a probe supported so as to realise the correlation is a different object,
and no theorem relates them. Separately, the natural arithmetic objects are not algebraic integers:
`Λ(n) = log n` is transcendental, though one can split the logarithmic weights out of the character
sums exactly and keep integral components. **[P]**

## II.5 What we are asking

1. Is `T_II(N) = o(N)` provable by any method you know, or by one we have not considered? We would
   rather be told it is out of reach than be given a route that quietly assumes it.
2. Is the mechanism above viable? Specifically: can one construct a single auxiliary object that
   both (i) realises the signed shared-character correlation at some derivative order and (ii) has
   the high-order vanishing along a rank-one perturbation family that the norm estimate requires —
   with the cheapness and size budgets uniform in `N`?
3. If not, what is the obstruction? A clean statement that a whole class of routes cannot work would
   be as valuable as a construction.
4. If our framing is wrong — if the character expansion, the degree-`n` form, or the "price/height"
   abstraction is a bad coordinate system for this problem — please say so. We would rather discard
   the framework than force it.

## II.6 What would count as a useful answer

Either an explicit construction with verifiable inequalities, or a concrete obstruction identifying
what cannot hold. Restating the open estimate in different language does not help.

---

## Note on scope

Part I is `answer.md` verbatim in substance and is retained as the original framing. Part II is the
current state. The two differ in one respect worth flagging to a reviewer: Part I §I.4 lists four
things the construction must accomplish, and item 4 ("a geometric lower bound that retains the signed
bilinear information") is exactly the step that remains open. Nothing in Part II closes it.

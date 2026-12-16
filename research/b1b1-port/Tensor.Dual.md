# `Tensor.Dual` — survey of the OpenAI/math library for the ATG Type-II route

Survey of `~/github.com/openai/math/lean` for machinery that could serve the ATG route to the
Goldbach Type-II estimate, i.e. a statement of the shape

```text
log |kappa(T)|  <=  H(T) + cost(kappa)
```

for a placed tensor `T` and a **signed** contraction `kappa(T)` (a signed bilinear sum carrying
Moebius / von Mangoldt weights), together with an `o(N)` width/degree budget and multiplicity
amplification that raises local multiplicity without multiplying normalized global size.

- **Scope:** 8 subtrees, roughly 2000 files: `ExtendedRiemannHypothesis/{TensorRate, Price,
  Reflection, Resonance, Pressure, Activation, Clock, Primes, DigitSum, Angular, Comparison,
  Marginal, Read, Label, SpectralPrice, Zeta, LFunction}` and
  `Transcendence/{Tensor, TensorRate, Shared, MatrixApprox, LocalEstimates, VolumeComparison,
  SemialgebraicVolume, PeriodBounds/FlagTests}`.
- **Read-only.** Nothing in either repository was modified by this survey.
- **Toolchain:** openai/math is pinned to `leanprover/lean4:v4.34.1` with Mathlib `d13f23b723b8`;
  the Goldbach port is pinned to v4.36.0 / `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
  Nothing was imported across the two.
- **Verification convention below:** declarations marked **[V]** were read directly in the source
  and their statements checked; those marked **[S]** come from a directory survey and were not
  individually re-read.

---

## 1. Headline: the bridge exists in proved form, up to one named hypothesis

`OAI/NumberTheory/Transcendence/Tensor/Dual/SplitPowerLocal.lean:98` — **[V]**

```lean
lemma norm_splitDot_step [Infinite K] (hc : ArchCost K c)
    {f : (Fin n → I) → ℤ} {a b e : I → K} {D F θ θ' H P : ℝ}
    (hD : (Fintype.card I : ℝ) ≤ exp D)          -- format complexity
    (hf : ∀ i, |(f i : ℝ)| ≤ exp (F*n))          -- coefficient height of the signed functional
    (ha : ∀ i, ‖a i‖ ≤ exp H) (hb : ∀ i, ‖b i‖ ≤ exp H)   -- entry size
    (hP : 0 ≤ P) (he : ∀ i, ‖e i‖ ≤ exp (H-P))
    (hvan : 0 < P → ∀ t : K, PairVanishes f θ' (a - e) (b + t • e))
    {j : ℕ} (hj : (j : ℝ) ≤ θ*n) :
    ‖splitDot f j a b‖ ≤ exp ((c * (D + F + 4) + H - (θ'-θ)*P)*n)
```

with `splitDot` and `PairVanishes` at `Dual/SplitPower.lean:88` and `:124` — **[V]**

```lean
def splitDot (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) : R := ∑ i, (f i : R) * splitPower n j a b i
def PairVanishes (f : (Fin n → I) → ℤ) (θ : ℝ) (a b : I → R) : Prop :=
  ∀ j : ℕ, (j : ℝ) ≤ θ * n → splitDot f j a b = 0
```

`splitDot f 0 a b = ∑_i f(i)·∏_k a(i k)` is a **signed bilinear contraction with integer
coefficients**. The bound is exactly

```text
log ‖kappa‖  <=  c·(D + F + 4) + H  −  (θ' − θ)·P
```

i.e. format complexity `D`, plus coefficient height `F` of the signed functional, plus entry size
`H`, minus a multiplicity gain `(θ'−θ)·P`. The constant `c` is 1 at an Archimedean place and 0 at
an ultrametric one (`ArchCost K c`), so the statement is uniform over places. Docstring: *"Local
step. The error allowance is relative to the upper bound `H`, which helps absorb archimedean losses
in preprocessing the error."*

**This is the closest thing in the whole surveyed library to the missing bridge, and it is
discharged.** The single structural gap is that the right-hand side contains `H`, the entry
Archimedean size — which is exactly the quantity M270's obstruction says the budget may not be.

### 1.1 The matching gain theorem

`Dual/SplitPowerLocal.lean:145` — **[V]**

```lean
lemma PairVanishes.far {f : (Fin n → I) → ℤ} {θ : ℝ} {a : I → ℂ} {Y : I → ℤ}
    (h : PairVanishes f θ a ((fun i ↦ (Y i : ℂ)) - a))
    {D F H P : ℝ}
    (hn : 0 < n) (hD : (Fintype.card I : ℝ) ≤ exp D)
    (hf : ∀ i, |(f i : ℝ)| ≤ exp (F*n))
    (hY : ∀ i, |(Y i : ℝ)| ≤ exp H)
    (hne : splitDot f 0 Y 0 ≠ 0)
    (hP : 0 ≤ P) (hgain : D + F + 4 + H < θ*P) :
    ¬ (∀ i, ‖(Y i : ℂ) - a i‖ ≤ exp (H-P))
```

Docstring: *"Archimedean separation. A pair with base `a` and direction `Y-a` vanishing to high
order stays a definite distance from an integer point `Y` on which the form does not vanish."*

So the gain/budget trade is explicit: the gain is paid for by multiplicity `θ·P` against the
complexity `D + F + 4 + H`. The proof of `far` consumes `norm_splitDot_step` (line 165), so the
two form a matched pair.

### 1.2 The multiplicity machinery behind them

`Dual/Multiplicity.lean:523` and `:533` — **[V]**

```lean
public theorem LaurentMultiplicity.assemblyStep [Arith.TransferLaws] [RobustPrice] : LaurentMultiplicity
public theorem Multiplicity.assemblyStep        [Arith.TransferLaws] [RobustPrice] : Multiplicity
```

Both are **discharged** (as theorems producing the class, applied explicitly, not as `instance`s).
The class field `lift` (`Dual/Spec.lean:53`) gives, for all large `n`, an `f : (Fin n → I) → ℤ` with

```text
|f i| <= 2^(10^6 · B · h/g · n),   splitDot f 0 Y Y ≠ 0,
PairVanishes f θ a b  for every cheap atom a (price w−g) and every b (price w+d)
```

The spec docstring states the tradeoff: the multiplicity ratio `θ` can be taken independent of the
price overhead `h`; it is the **coefficient height** that grows with `h`.

### 1.3 A nonconstant signed functional extracting a signed sum

`Dual/Separation.lean:278` — **[V]**

```lean
public theorem mesh_separate [Arith.TransferLaws]
    (S : Submodule ℂ (I → ℂ)) (Y : I → ℤ) (D Q : ℤ) (hD : 0 < D) (hQ : 0 < Q) (H B : ℝ) (hH : 0 < H)
    (hgap : (Fintype.card I : ℝ) * H * B < D)
    (hfar : ¬ ∃ z d : I → ℤ, (fun i ↦ (z i : ℂ)) ∈ S ∧
      ∀ i, |(Y i : ℝ) - z i / D - Q * d i| ≤ (Fintype.card I : ℝ)^2/H) :
    ∃ f : I → ℤ, (∀ i, |(f i : ℝ)| ≤ Q * H) ∧ f ⬝ᵥ Y ≠ 0 ∧
      ∀ x : I → qbar, (integral) → (house ≤ B in all conjugates) → (all conjugates in S) →
        (fun i ↦ (f i : qbar)) ⬝ᵥ x = 0
```

This produces a **small integral signed functional, nonzero on the target, annihilating cheap
algebraic-integer atoms** — the object M277 tried to construct by hand (`goldbachDualCoeff`). The
direction here is lattice-geometry → functional, not functional → magnitude. `mesh_separate_restricted`
is at `:214`.

---

## 2. The signed-coefficient toolkit

| declaration | file:line | content | status |
|---|---|---|---|
| `signed_family` | `Tensor/Diagonal/PatchCut.lean:36` | dissociation: any bounded integer family `φ` has a signed generating family with coefficients in `{−1,0,1}` and `card I ≤ 2^d` | **[V]** |
| `signed_push` | `Tensor/SensorTwo/Trim.lean:170` | a signed local integral map with `{−1,0,+1}` coefficients, price-nonincreasing, preserving relative Frobenius approximation | **[V]** |
| `Vanish.box` | `Tensor/SensorTwo/Box.lean:246` | vanishing of order `θ + 2d/W` on the integer box `\|x_i\| ≤ W` propagates to all points, at cost `2d/W` **independent of the number of parameters** | **[V]** |
| `tp_sum_length` | `Tensor/Price/Sums.lean:109` | Kraft-weighted sum rule: summands may be cheaper in exchange for longer Kraft lengths; with `TP.neg`/`TP.sub` this prices signed sums | **[V]** |
| `TP.contract` / `TP.trace` | `Tensor/Price/Basic.lean:398`, `:403` | contraction is free; trace costs `p + dist s t · bits Y` | **[V]** |
| `eventually_compress` / `eventually_tp_span` | `Tensor/Dual/Symmetric.lean:128`, `:148` | many symmetric copies cost only `ε·n` extra bits — local multiplicity/symmetry without multiplying normalized global size | **[V]** |

`signed_family` and `signed_push` together are the ready-made answer to "bound `cost(kappa)` when
`kappa` is assembled from pieces": a signed contraction can be re-expressed with `{−1,0,1}`
coefficients over at most `2^d` generators.

---

## 3. The other paths, in decreasing order of fit

### 3.1 `Pressure/Sector` — budget on the multiplier's valuation

`ExtendedRiemannHypothesis/Pressure/Tag/Contraction.lean:24` — **[V]**

```lean
public theorem Laws.contract [AddCommMonoid B] (law : Laws p)
    (a : Graded K L X I) (b : Graded K L Y J) (r : Deg X I ≃+ Deg Y J × B)
    (u : Deg X I → K) (hu : a.degreeView.Pure u)
    (hl : b.label.center ≤ a.label.center)
    (hr : b.degreeView.comap (fun d => (r d).1) ≤ a.degreeView)
    (hsum : ∀ l e, HasSum (fun i => a.coeff l (r.symm (e, i)) * u (r.symm (e, i))) (b.coeff l e))
    (hscore : ∀ e i, u (r.symm (e, i)) ≠ 0 →
      b.score e + Real.log (v (u (r.symm (e, i)))) ≤ a.score (r.symm (e, i))) :
    b.pressure p ≤ a.pressure p
```

Contract a degree index by a **signed sum** with arbitrary multiplier `u`, pay `log v(u)` out of the
score, and the pressure does not go up. **The budget sits on the multiplier's valuation, not on the
Archimedean size of the output** — M270's same-entry obstruction escaped by construction. `Laws` is
discharged (`Pressure/Sector/Proof.lean:19`).

The budget half is also proved:

- `Pressure/Sector/Comparison.lean:102 Transform.pick` — the contraction cost is `w·log|t|/(m·n)`.
- `Pressure/Sector/Transform.lean:141 Transform.bound` — source total degrees are `≤ (m·n)·D`.
- `Pressure/Sector/Count.lean:45 Graded.count` — `log (Finset.Iic (n • d)).card / n → 0`, so that
  cost is `o(N)`. **[V]**
- `Pressure/Sector/Kernel.lean:62 repeat_rate` — multiplicity with no normalized loss.

### 3.2 The lossless root-of-unity transfer

`Transcendence/Shared/MvPolynomial/RootGrid.lean:116`, `:132`, `:162` — **[V]**

```lean
lemma sum_roots_extract {n : ℕ} [NeZero n] [Fintype (rootsOfUnity n ℂ)] ...
lemma exists_root_norm_ge_coeff (p : Polynomial A) (i : ℕ) (L : A →ₗ[ℂ] E) : ...
```

`Σ_{z ∈ μ_n} (z^i)⁻¹ • p.eval z = n • p.coeff i` — an **exact signed, character-weighted sum equals a
coefficient** — and `∃ z ∈ μ_n, ‖L(p.coeff d)‖ ≤ ‖L(eval z p)‖` for any `ℂ`-linear observation `L`,
with *"no loss in the degree or number of variables."*

This is the same root-of-unity contraction structure as the port's `rootAveragedDetector`
(M250/M258, `rootAveragedDetector_eq_indicator`), and it is lossless. The right-hand side is a
*magnitude* rather than a complexity functional, so it relocates the problem rather than closing it.

### 3.3 `Reflection/Fan` — the digit-split M279.3 asked for

- `Reflection/Fan/Theorem.lean:10 splitting : SplittingThm` — **[S]** exact additive decomposition
  in the ring into up to `Q+3` pieces at a cost of `10000·log² Q` extra log-width (`o(Q)`, hence
  `o(N)` for `Q ≤ N`).
- `Reflection/Fan/Spectral.lean:67 decompose` — **[S]** a **linear** partition of unity of operators,
  hence applicable to signed combinations.
- `Reflection/Fan/Pad.lean:167 pads_exist` — **[S]** `log card H ≤ log card G + Q^{-496}`.

### 3.4 `Reflection/FrobRead` — the Frobenius read is free at the normalized level

- `FrobRead/Propagation.lean:63 press_frob`, `FrobRead/MaskPrice.lean:21 maskPrice_frob` — **[S]**
  adding a copy leg for a genuine prime-field signal costs additive `Aq/t → 0`, using
  `ZMod.pow_card_pow : z ^ q ^ i = z` — the same engine as the Goldbach identity
  `z^N = z^{mn+1}` in `F_p`.
- Caveat: `FrobCover` is assumed, discharged only at `Activation/Extraction/Residue.lean:47`.

### 3.5 `Primes/Digit` — unit adjustment, and a multiplicity-vs-read-cost trade

- `Primes/Digit/Balance.lean:44 exists_balanced_generator` — **[V]**
  `∃ C > 0, ∀ I principal, I.absNorm = e^{dh} ⟹ ∃ y, ⟨y⟩ = I ∧ ∀ σ, e^{h−C} ≤ ‖σ y‖ ≤ e^{h+C}`,
  with `C` uniform in the prime. This is the library's way of decoupling "which integer you measure"
  from "the divisibility you use". **It weakens M270's obstruction rather than removing it**:
  `p^r | A` forces `log N((A)) ≥ r log p`, and the balanced generator has Archimedean size
  `(1/d)·log N((A)) + O(1)`, so the conflict `e ≤ δ` becomes `e ≤ [K:ℚ]·δ`. It would only help over a
  tower of growing degree.
- `Comparison/Saturation.lean:27 Saturation` — **[V]**
  `n·(τ·Δ·log q − C/R) ≤ J.readCost V (fun e i => Q.res (o i e)) (F.scale τ)`: the multiplicity `n`
  multiplies the left side while the right side is a **single read in the product group**.
- `Comparison/Gain.lean:62 gain` and `Activation/Statement.lean:27 ArithmeticBound` — **[V]** the
  framework's actual shape: `gain H J V lows y = (J.center (V.withFinal lows y) − H.center V −
  charge lows)/n`, and `ArithmeticBound` says the gain per lane stays bounded by a constant.

---

## 4. The library's own formal statement of M270's obstruction

`Transcendence/LocalEstimates/EmbeddingRates/Rates.lean:135` — **[V]**

```lean
lemma rate_abs_log (x : K) : Rate K (fun _ σ => |log ‖σ x‖|) (2 * height x)
lemma rate_abs_log_nat (N : ℕ) : Rate K (fun v _ => |log ‖(N : completedAt v)‖|) (2 * log N)
```

The total place-wise absolute log-size of a nonzero integer is `≤ 2·height x`. So *"the budget is the
Archimedean log-size of the same integer"* is a proved fact in the library, not only an observation
of ours. M270 is the correct reading of the framework.

---

## 5. What is **not** there

- **No flux lemma.** The ATG preprint's `modular:lem:flux` (`M ≥ F_B − o(N)` for a `0,±1` tensor with
  bijective support projection) has no counterpart. `Tensor/Robust/Grid.lean` mentions "boundary
  flux" only in a docstring, as the alternative its routing protocol replaces.
- **No `log(rank)` height functional.** `rank` appears only as an *error budget*
  (`Sensor/RawPrice.lean:204 tp_lowRank`, `Sensor/Game.lean:50`, `Sensor/Gate.lean:101`), never as a
  geometric height `H(T)` from which a magnitude is bounded.
- **No `o(N)` budget anywhere.** Every spec in `Transcendence/Tensor` assumes the fixed constant
  `Width L.supp 100`; the framework is per-copy asymptotic in `n`.
- **`Tropical/` is upper-bound only.** `Tropical/Laws.lean:222,239,275,305,482` all give
  `valOf(sum) ≤ …`. This independently confirms M263's `tropical_signed_height_gain_fails`.
- **The class of admissible functionals excludes signed sums.** `TensorRate/Basic.lean:30 IsPoint`
  requires additivity **for readable `t`** (locally disjoint, non-cancelling), and `Spectrum.lean:80
  point_iff` characterises the class as monotone semiring homs composed with `tensorClass`. A signed
  contraction is not in that class — the precise formal reason the bridge is absent elsewhere.
- **Assumed with no instance anywhere** (repo-wide grep): `Copy.Barrier`/`Sharp`
  (`Copy/Bounds.lean:317,338`), `Copy.Coordinate` (`:392`), `Copy.VolumeBound`, `ModularLaws`
  (`Modular.lean:39`), `CopyLaw`, `DilationLaw`, `Spectral`, `RankLine`, `FrobCover`.
- **Impossibility results** (useful as no-gos for naive couplings): `Tensor/Robust/Spec.lean:55
  RobustPrice` (a price gap `g` against an overhead `h` must satisfy `u·h < v·g`) and
  `Tensor/Robust/BlockSpec.lean:57 BlockObstruction` — the budget cannot be made `o(N)` while
  keeping the gain. `RobustPrice` is the closest analogue of the ATG paper's
  `modular:thm:diagonals` (same three-part error model), but qualitative (`∀ᶠ n`, no `−o(m)`) and a
  non-existence rather than a quantitative lower bound.
- **A clean negative on budgets**: `TensorRate/Copy/Divisibility.lean:230 least_ramp` — **[S]** a
  `2^n × 2^n` identity-like array requires denominator exponent `n²(2^n − 1)`, precision cost per
  unit `→ 1`.
- **The magnitude bounds that do exist carry obstructed budgets**: `log(card I)` (`Robust/Table.lean:155
  trim`), `n·(log n + h)` (`MatrixApprox/Det.lean:21 norm_det_le`, Hadamard), `R^d·remezCost d`
  (`Shared/Grid/Remez.lean:238 linear_le`, exponential in the degree).
- `Activation/Arch/Word.lean:44 arch_words` and `:25 arch_le_of_sum_le_exp` are exactly the two
  obstructed magnitude bounds (same-entry Archimedean, and L1) — so the library confirms those are
  the wrong shape.

---

## 6. Suggestions for the ATG route

**6.1 Reformulate the interface at the right scale.** `ATGBilinearHeightSystem.signed_height_gain`
as stated demands `ε·N ≤ height`, which no framework height can satisfy (`H = log rank ≤ log(N+1)`).
The library's own heights are logarithmic, and `norm_splitDot_step` is stated as
`log‖κ‖ ≤ (complexity + entry size − gain)·n`. Reparametrise to logarithmic scale — equivalently
take `height := e^H` — so that framework heights are admissible.

**6.2 Use `splitDot`/`PairVanishes` as the target rather than a hand-rolled certificate.** M272–M279
hand-rolled `BombieriTypeIICertificate` with an `independentDegree` field and then had to prove an
`o(N)` budget for it, which is what forced them into M270. The library's signed contraction is
`splitDot f j a b` with an explicit `D + F + 4 + H − (θ'−θ)P` bound and a matching gain theorem
`PairVanishes.far`. The single named hypothesis to discharge is `H`, the entry size.

**6.3 Put the budget on the multiplier's valuation, not on the output.** `Laws.contract` shows the
framework's own way: `b.score e + log v(u(...)) ≤ a.score(...)` with `u` signed. Combined with
`Graded.count` (subexponential degree count) this gives the `o(N)` cost without touching the output's
Archimedean size.

**6.4 Use the signed-coefficient toolkit for `cost(κ)`.** `signed_family` (coefficients in `{−1,0,1}`,
`card I ≤ 2^d`) and `signed_push` (price-nonincreasing, approximation-preserving) give a direct
route to bounding the coefficient height `F` in `norm_splitDot_step`.

**6.5 Try the lossless root-of-unity transfer first.** `sum_roots_extract` +
`exists_root_norm_ge_coeff` is the same structure as the port's root-averaged detector and is
lossless in degree and number of variables. If `rawTypeII N` can be presented as a coefficient
functional, this converts it to a single point evaluation at no cost — which is the cheapest possible
way to see whether `H` can be avoided.

**6.6 Treat `rate_abs_log` as the obstruction to beat, and `exists_balanced_generator` as the
partial escape.** The library proves the budget is the Archimedean size of the same integer; the
unit-adjustment trick weakens the conflict by the field degree `[K:ℚ]` but does not remove it. A
tower of extensions is the only way that direction pays.

**6.7 Do not re-derive the tropical or L1 cases.** The library confirms both are the wrong shape:
`Tropical/` is upper-bound only, and `arch_le_of_sum_le_exp` is the L1 bound with a `~N log N`
budget.

---

## 7. Caveats

- Nothing here was compiled against the port's pinned toolchain; the openai/math tree is v4.34.1.
- `[S]` items are directory-survey results, not individually re-read statements. Before relying on
  any of them, read the declaration.
- `norm_splitDot_step` bounds a *polynomial-coefficient* contraction (`splitPower n j a b i` is a
  product of `j` of the `n` coordinates). Whether the Goldbach witness can be presented in that
  shape is the first thing to check, and it is not checked here.
- The `Multiplicity`/`LaurentMultiplicity`/`NoisyProbe` chain is discharged via explicit
  `assemblyStep` theorems applied by hand, not `instance`s.

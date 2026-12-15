# b1-b1 port workspace

Target: `L-goldbach-frontier-type2-b1-b1`

```lean
Jdeep n = ∫ t in 0..1, (wideArcs n)ᶜ.indicator (fun x => S n τ₁ x * S n τ₁ x * E (-n x)) t
goal:    ∀ e > 0, ∃ N, ∀ n ≥ N, Even n → ‖Jdeep n‖ ≤ e * n
```

Files here are compiled inside the main project:

```sh
cd ~/github.com/fuck-tencent/goldback-work/lean
lake env lean ../../goldback-vinogradov/research/b1b1-port/atoms.lean
```

They import the verified module `PEqualNP.Outside.L_goldbach_frontier_type2_b1_b4`
(Mathlib-only, 8135 lines, its own olean) and reuse its machinery:

* `DyadicMixedB4Geometric.wave`, `phase`
* `DyadicMixedB4ArcGeometry.wide`, `radius`, `window`, `cell`
* `DyadicMixedB4ArcCenters.centered_deep_wave_integral`, `ramanujan`
* `DyadicMixedB4ArcDecomposition.split_shifted_wave`, `plainPolynomial`
* `DyadicMixedB4YoungIntegral.norm_indicator_product_le`
* `DyadicMixedB4OffWaveMoment.offWave_mass_le_weighted`
* `DyadicMixedB4LowBand.lowBandCoefficient`  (this **is** the task's `τ₁`)
* `DyadicMixedB4Scale.cutoffU / cutoffB / cutoffR / cutoffH`

## Milestone 1 (`atoms.lean`)

```lean
atomWave a U R t = ∑ r ∈ Icc (U+1) R, (Λ r : ℂ) * phase ((a*r : ℕ) * t)

plainPolynomial_tau1 (n) (t) :
  plainPolynomial n (fun m => (lowBandCoefficient (cutoffU n) (lowCut n) m : ℂ)) t
    = ∑ a ∈ Icc (cutoffU n + 1) (lowCut n),
        (lowMoebiusWeight (cutoffU n) a : ℂ) * atomWave a (cutoffU n) (n / a) t
```

Proved by instantiating the verified
`Conjectures.Goldbach.FrontierType2B1B1BilinearExpansion`.
So `S n τ₁` is a sum of atoms indexed by the small divisor `a ∈ (U, B₁]`,
with weight `c(a) = lowMoebiusWeight U a` and progression sum `atomWave a U (n/a)`.

## Parameter arithmetic for the b1-b4 split

`B = cutoffB n = ⌊n^(1/3)⌋`, `H = cutoffH n = 256·B·log²`, `R = cutoffR n = ⌊n^(1/9)⌋`,
`radius M = 1/(8M²)`.  `split_shifted_wave` asks for

| hypothesis | equivalent |
|---|---|
| `B ≤ M` | `M ≥ n^(1/3)` |
| `4·H·M ≤ n` | `M ≤ n^(2/3)/(1024 log²n)` |
| `R·n·radius M ≤ H` | `M ≥ n^(7/18)/(45 log n)` |
| atom step `g ≤ M` | `g ≤ M` |

The window `[n^(7/18), n^(2/3-o(1))]` is non-empty, so **take `M = ⌊n^(7/18)⌋`**.
The far part then costs

```text
‖F‖₂ · ‖G‖₂  ≲  √(n log³n) · W · M · log²n  =  n^(8/9+o(1))  =  o(n)
```

with `W = sup_u ∑_{step = u} |weight| ≤ τ(u) ≤ n^o(1)`.  This is *better* than the
`n^(31/32)` b1-b4 budget, so the far side has room to spare.

## The obstruction

For `τ₁` the `Λ`-weight sits on the **large** cofactor `r = m/a ≤ n/a`, not on a
bounded factor:

```text
τ₁(m) = ∑_{a | m, U < a ≤ B₁} c(a) · Λ(m/a).
```

`split_shifted_wave` expands `∫ (wideᶜ) F · wave g l r` in the Fourier modes of `F`
and needs the progression factor to be the **unweighted** geometric sum
`wave g l r t = ∑_{h ∈ (l,r]} e(g h t)`.  With `Λ` inside, the progression is

```text
atomWave a U N t = ∑_{r ≤ N} Λ(r) e(a r t),
```

a weighted geometric sum.  The near-window analysis (`progressionAverage`,
`windowKernel`) has no `Λ` weights, so it does not apply.  Moreover the atom step
would have to be `g = a·e` once `Λ = μ * log` is expanded, which is unbounded.

Note that in b1-b4 (and b4-b4) this problem does not arise precisely because
`τ₄` has `a > n^(2/3)`, hence cofactor `< n^(1/3)`: the `Λ` lands on a *bounded*
factor and can be absorbed into the atom weight.

## What is and is not weight-polymorphic

`centered_deep_wave_integral` and `split_shifted_wave` are **weight-polymorphic**:
their only arithmetic input is `wave_at_cell_center`, i.e. `q ∣ g ⟹ e(g h a/q) = 1`.
A weighted progression `∑_h c_h e(g h t)` satisfies the same identity, so the exact
decomposition

```text
Jdeep  =  far part (offWave)  +  near part (annuli, Ramanujan sums)
```

goes through verbatim for `atomWave`.  The two *bounds* differ:

* far part: needs a weighted analogue of `offWave_mass_le_weighted`, where the
  unweighted identity `∫ |wave g l r|² = r - l` is replaced by
  `∫ |∑_h Λ(h) e(g h t)|² = ∑_h Λ(h)²`.  Tractable; the far budget is `n^(8/9)`.
* near part: the Ramanujan/primitive-character evaluation
  `∑_h e(g h a/q) = c_q(...)` needs **unit** coefficients.  This is where the
  weight really bites, and where `Λ = μ * log` (or Vaughan) has to move the weight
  off the progression index.

## Plan to get unweighted waves

Use `Λ = μ * log`, i.e. `Λ(r) = ∑_{e | r} μ(e) log (r/e)`, so that

```text
atomWave a U N t = ∑_e μ(e) ∑_{k : U < e k ≤ N} log k · e(a e k t).
```

Now the progression index is `k` (unweighted except for the **smooth** factor
`log k`), and the atom is `e` with weight `μ(e)`.  Two routes to remove `log k`:

1. partial summation: `∑_k log k · e(g k t) = ∫ (1/u) ∑_{u < k ≤ K} e(g k t) du`,
   which is an integral of unweighted geometric sums;
2. dyadic decomposition `k ∈ (2^j, 2^{j+1}]` with `log k = (j+1) log 2 + O(1)`,
   the `O(1)` error being absorbed by the same `offWave_mass_le_weighted` bound.

Both reduce b1-b1 to the b1-b4 far/near split for atoms `(a, e)` with step `ae`
and unweighted waves, which is exactly the shape the imported machinery handles.

## Status

* `atoms.lean` — compiles, no `sorry`.
* next: the `Λ = μ * log` re-expansion of `atomWave` into unweighted waves.

## Milestone 2 (`b1b1_port.lean`): the exact b1-b1 far/near decomposition

The file now contains (all verified, no `sorry`):

```lean
wwave c u l r t      -- weighted progression ∑_{h ∈ (l,r]} c h · e(u h t)
woffWave c b u l r   -- the grid-neighbourhood complement of wwave
continuous_wwave
wwave_at_cell_center -- q ∣ g ⟹ wwave c g l r (t + a/q) = wwave c g l r t
integral_cell_wwave
centered_deep_wwave_integral  -- weighted centred annulus integral = Ramanujan sum
split_shifted_wwave           -- weighted far/near split
```

i.e. the two structural lemmas of the verified `b1-b4` module are re-proved for
arbitrary progression weights.  Their only arithmetic input is
`q ∣ g → e(g h a/q) = 1`, which is weight-independent.

Then:

```lean
plainPolynomial_tau1   -- S_{τ₁} = ∑_{a ∈ (U,B₁]} c(a) · wwave Λ a U (n/a)
deepIntegral_eq_task   -- the port's Jdeep equals the task integrand
deepIntegral_split     -- Jdeep = ∑_{a ∈ (U,B₁]} c(a) · (farPart n a + nearPart n a)
```

with

```text
farPart n a  = ∫_{wideArcsᶜ} S_{τ₁} · offWave(Λ, a, U, n/a)
nearPart n a = ∑_{q | a, q > R} ∑_{m ≤ n} τ₁(m) · c_q(m - n) ·
                 ∫_{window q} e((m-n)t) · wwave Λ a U (n/a)
```

**No new parameter arithmetic is needed**: `M := maximumStep n = cutoffU n * cutoffB n`
satisfies every hypothesis of `split_shifted_wwave`, because
`cutoffB n ≤ maximumStep n`, `cutoffR n ≤ cutoffB n` and
`cutoffR n · n · radius (maximumStep n) ≤ cutoffH n` are exactly
`cutoffs_ordered` and `cutoffR_covered` from the verified module, and the atom
steps are `a ≤ lowCut n ≤ cutoffB n ≤ maximumStep n`.

### Remaining two estimates

* **far**: needs the weighted analogue of `offWave_mass_le_weighted`, replacing
  `∫ |wave|² = r - l` by `∫ |wwave Λ|² = ∑_{h} Λ(h)²`.  Scale:
  `√n · maximumStep · W ≈ n^(43/48+o(1)) = o(n)`.
* **near**: must be bounded below `n^(43/48)`.  The crude bound
  (absolute values, `|c_q| ≤ q`, `|window| ≤ 2·radius M`) gives only
  `≈ n^(5/4+o(1))`, so the `progressionAverage` / `windowKernel` smoothing must
  be redone in weighted form.  This is the remaining substantial piece.

## Milestone 3: decoding the far-side machinery, and the exact gap

I read the far-side chain of the verified module:

```text
smoothKernel a c t = 1/(a + |t - c|)
nearestCenter  : ∃ i ≤ u, |u t - i| ≤ 1/2
waveBound      : ‖wave u l r t‖ ≤ (2/u) * smoothKernel (1/(n+1)) (i/u) t
pairEnv / awayPoint / awayBound
offWave_mass_le_pairwise / offWave_mass_le_weighted
```

`waveBound` is built from exactly two inputs:

```text
(1) length      ‖wave u l r t‖ ≤ n/u                       (from r - l ≤ n/u)
(2) oscillation ‖wave u l r t‖ * |t - i/u| ≤ 1/u           (from wave_sin)
```

and these give `‖wave‖ * (1/(n+1) + |t - i/u|) ≤ 2/u`, i.e.
`‖wave u l r t‖ ≤ (2/u) * smoothKernel (1/(n+1)) (i/u) t`.

For b1-b1 the progression is `Λ`-weighted, so the weighted `waveBound` needs

```text
(1) ‖wwave Λ u l r t‖ ≤ ∑_{h ∈ (l,r]} Λ h            -- proved below (wwave_mangoldt_cap)
(2) ‖wwave Λ u l r t‖ · |t - i/u| ≤ (log-factor) / u  -- MISSING
```

and (2) is precisely a **weighted exponential-sum estimate**:
with `θ = u t` and `‖θ‖ ≥ H/(u n)` (valid on `wideArcsᶜ`),

```text
‖∑_{h ∈ (l,r]} Λ(h) e(θ h)‖ * ‖θ‖/u  ≲  log^C n .
```

The standard route is `Λ = μ * log` followed by partial summation over the
*monotone* weight `log k`:

```text
∑_h Λ(h) e(θ h) = ∑_d μ(d) ∑_k log k · e(θ d k),
|∑_{k ≤ K} log k · e(θ d k)| ≤ 2 log K · sup_K' |∑_{k ≤ K'} e(θ d k)|
                             ≤ 2 log K / ‖d θ‖ .
```

This is the one genuinely missing analytic ingredient for the far side.

### What the far side can and cannot afford

* Target (as in b1-b4): `‖far‖ ≲ √n · maximumStep n · W = n^(43/48+o(1))`.
* The *trivial* far bound is `‖S_{τ₁}‖₂ · ‖G‖₂` with
  `‖S_{τ₁}‖₂² = ∑_m |τ₁(m)|² ≈ n log⁴ n` and `‖G‖₂² ≤ ‖S_{τ₁}‖₂²`, giving only
  `n log⁴ n` — a `log⁴` miss.  So the far side, too, cannot be closed by `L²`
  alone: it needs the weighted oscillation bound (2) to get `‖G‖_{L²(gridᶜ)}`
  down to `n^(19/48+o(1))`.

### Revised status

`deepIntegral_split` is exact and verified.  Both remaining estimates (far and
near) now reduce to the *same* missing analytic input: a weighted
(equivalently, `Λ = μ * log` + Abel) exponential-sum bound for
`∑_{h} Λ(h) e(θ h)` off the wide arcs.  Everything else (arc geometry,
Ramanujan sums, the split, the `L²` identities) is in place.

## Milestone 4: the verified Vinogradov minor-arc saving is usable

The catalogue module `Conjectures.Goldbach.VinogradovPolylogMinorSaving`
(verified, 9065 lines, imports only Mathlib) provides

```text
∀ A > 0, ∀ᶠ n, ∀ t ∈ [0,1],
  t ∉ arcsPoly (2⌈A⌉₊+16) n →
    ‖∑_{k ≤ n} Λ k · e(k t)‖ ≤ n · (log n)^(-A)
```

with `arcsPoly B n` the union of `[a/q ± (log₂(n+2))^B/(q n)]` over `q ≤ (log₂(n+2))^B`.

Two consequences for b1-b1:

1. **The arcs are inside the wide arcs.**  `arcsPoly_subset_wideSet` (proved in
   `b1b1_port.lean`) shows

   ```lean
   (log₂(n+2))^B ≤ cutoffB n → (log₂(n+2))^B ≤ cutoffH n → arcsPoly B n ⊆ wideSet n
   ```

   so `t ∉ wideArcs n` gives `t ∉ arcsPoly B n`.

2. **Passing to `θ = u t`.**  If `{u t}` lies in a polylog arc of denominator
   `q` and radius `P/(q n)`, then `t` lies within `P/(u q n)` of `p/(u q)`, and
   `u q ≤ B₁ · (log n)^B = n^(1/4+o(1)) ≤ n^(1/3) = cutoffB n`; also
   `P/(q n) ≤ H/(q n)` because `H = 256 n^(1/3) log² n ≫ P`.  Hence the
   Vinogradov arcs *pulled back along `u`* are still inside the wide arcs, and
   for `t ∉ wideArcs n`

   ```text
   ‖∑_{h ≤ n/u} Λ(h) · e(u h t)‖ ≤ (n/u) · (log n)^(-A) .
   ```

So the pointwise minor-arc input is *available* for the weighted progressions,
and it is stronger than the `‖wwave‖·|t - i/u| ≤ 1/u` ingredient of `awayBound`.

### Why this does not by itself close b1-b1

The target is the *signed* integral `∫_{Aᶜ} S_{τ₁}² e(-n t) dt`.  A pointwise
bound `|S_{τ₁}| ≤ n (log n)^(2-A)` only gives

```text
|Jdeep| ≤ ∫_{Aᶜ} |S|² ≤ sup|S| · ∫|S| ≤ n(log n)^(2-A) · n^(1/2) log² n ,
```

which still exceeds `n` by `n^(1/2)`.  The reason is structural: the `L²` mass
`∑_m |τ₁(m)|² ≈ n log⁴ n` sits mostly *on* `Aᶜ` (the wide arcs have measure
`O(log²n / n^(1/3))`), so no bound on `∫_{Aᶜ}|S|²` or on `sup_{Aᶜ}|S|` can prove
`o(n)`.  The saving has to come from the oscillation `e(-n t)`, i.e. from the
far/near dispersion and the coefficient structure — exactly as in the verified
b1-b4 proof.  The decomposition is done (`deepIntegral_split`); what is left is
the *weighted* `awayBound` / `offWave_mass_le_weighted`.

The Vinogradov module is nevertheless valuable: it removes the need for the
`wave_sin` oscillation ingredient in the weighted `waveBound`, since on `Aᶜ`
the whole weighted progression is already `≤ (n/u)(log n)^(-A)`.

## Milestone 5: route (b) "D = o(n)" is numerically FALSE

Route (b) was: show the main term `D = ∑_{m₁+m₂=n} τ₁(m₁)τ₁(m₂)` is `o(n)` by Möbius
cancellation, i.e. via `∑_{a ∈ (U,B₁]} c(a)/a = o(1)`.

`theta_numerics.py` computes `τ₁` exactly from the task definition (sieve over `a`
and `r`), for `n = 10^4 … 10^7`:

| n | U | B₁ | θ = ∑ c(a)/a | D/n | ∑\|τ₁\|²/n |
|---|---|---|---|---|---|
| 10^4 | 1 | 10 | −1.929 | 3.688 | 12.98 |
| 10^5 | 2 | 17 | −1.081 | 2.360 | 9.34 |
| 10^6 | 2 | 31 | −1.368 | 3.550 | 14.63 |
| 10^7 | 2 | 56 | −1.648 | 5.321 | 20.97 |

So `θ` is of order one and slowly growing, and `D = Θ(n θ²)`: **`D` is not `o(n)`.**

Structural reason (now proved in `b1b1_port.lean`):

```lean
sum_moebius_divisors_real (n) : ∑_{d | n} μ d = if n = 1 then 1 else 0
lowMoebiusWeight_eq_neg_small (U a) (1 < a) :
  lowMoebiusWeight U a = - ∑_{d | a, d ≤ U} μ d
```

so `c(a) = ∑_{U<d|a} μ d` is the Möbius sum over the **small** divisors.  For `U = 2`
this makes `c(a) = -1` exactly on odd prime powers and `0` elsewhere, whence

```text
θ ≈ - ∑_{p ≤ B₁} H_{B₁/p} / p ≈ - log B₁ · (log log B₁ + O(1)) ,
```

which is what the numbers show.  (Note `θ² ≈ 3.72, 1.17, 1.87, 2.72` against
`D/n ≈ 3.69, 2.36, 3.55, 5.32` — same order, ratio `≈ 2`.)

### Consequence for the strategy

The target `|D - W| = o(n)` with `D = Θ(n log log² n)` is a **main-term matching**
statement, not a smallness statement.  This is exactly what the verified `b1-b4`
proof does, and notably it does so **without ever computing a singular series**: it
proves `far` and `near` are each `n^(31/32+o(1))`, and the main term is cancelled
implicitly by the split.

Therefore the remaining gap for b1-b1 is unchanged and precise:

```text
∫_{gridᶜ} |S_{τ₁}|²  ≪  n^(1-δ)        (weighted L²-off-grid / weighted awayBound)
```

together with the near-side bound.  The numerics do *not* contradict this: the
`L²` mass `∑|τ₁|² ≈ n log log n` is small enough that a power saving off the grid
is plausible, exactly as in b1-b4.

## Milestone 6: Fourier orthogonality (foundation of the weighted Parseval identity)

Verified this round:

```lean
integral_phase_int (k : ℤ) :
  ∫_{0}^{1} phase (k t) dt = if k = 0 then 1 else 0

integral_phase_sub (a b : ℕ) :
  ∫_{0}^{1} phase (a t) * conj (phase (b t)) dt = if a = b then 1 else 0
```

The first is the orthogonality of the Fourier modes, proved exactly like the
verified `integral_E_circle`.  The second follows from the first via
`conj (phase x) = phase (-x)` and `phase_add`.

### Why this matters: the weighted Parseval identity

The far side of the b1-b4 proof consumes the unweighted identity
`∫ |wave u l r|² = r - l`.  For a `Λ`-weighted progression the correct value is

```text
∫ |wwave c u l r|² = ∑_{h ∈ (l,r]} ‖c h‖² .
```

With `integral_phase_sub`, the proof is a two-line computation once the double
sum is written out:

```text
‖wwave t‖² = ∑_{h,h'} c h · conj (c h') · phase ((h - h') u t)
∫ ‖wwave‖² = ∑_{h,h'} c h · conj (c h') · [h = h'] = ∑_h ‖c h‖² .
```

(The bookkeeping that remains is the `normSq` ⇄ `‖·‖²` ⇄ `z * conj z` rewrite and
the collapse `[(h - h') u = 0] = [h = h']` for `u > 0`.)

### Where the `∫_{gridᶜ}|S_{τ₁}|²` programme stands

| ingredient | status |
|---|---|
| atom expansion `S_{τ₁} = ∑_a c(a) wwave Λ a U (n/a)` | ✅ |
| exact far/near split `deepIntegral_split` | ✅ |
| orthogonal modes `integral_phase_int/sub` | ✅ |
| weighted Parseval `∫‖wwave‖² = ∑‖c h‖²` | next (computation outlined above) |
| weighted `L²` off-grid (`awayBound` analogue) | open — needs a large-sieve/second-moment input |
| near field: `wwave ≈ ∑ Λ h` on the window (error `π/(4M)`) | sketched, not formalised |

## Milestone 7: weighted Parseval (the `L²` workhorse)

```lean
integral_wwave_norm_sq (c) (hu : 0 < u) (l r) :
  ∫_{0}^{1} ‖wwave c u l r t‖² dt = ∑_{h ∈ (l,r]} ‖c h‖²

integral_wwave_mangoldt_norm_sq (u l r) (hu : 0 < u) :
  ∫_{0}^{1} ‖wwave Λ u l r t‖² dt = ∑_{h ∈ (l,r]} Λ(h)²

integral_tauCoeff_norm_sq (n) :
  ∫_{0}^{1} ‖plainPolynomial n (tauCoeff n) t‖² dt = ∑_{m ≤ n} ‖tauCoeff n m‖²
```

Proof of the first: reindex the progression over the fibre map `h ↦ h·u`
(`Finset.sum_fiberwise_of_maps_to`), apply the module's Fourier Parseval
`DyadicMixedB4Fourier.parseval_real`, and collapse
`∑_m ‖∑_{h·u = m} c h‖² = ∑_h ‖c h‖²` using injectivity of `h ↦ h·u` for
`u > 0` (so each fibre has at most one element).  The second and third are
immediate corollaries.

This is the exact replacement for the module's unweighted `∫|wave u l r|² = r − l`.
In particular

```text
∫_{gridᶜ} |S_{τ₁}|²  ≤  ∑_m |τ₁(m)|²  =  ∫_{0}^{1} |S_{τ₁}|² .
```

### Programme status

| ingredient | status |
|---|---|
| atom expansion `S_{τ₁} = ∑_a c(a)·wwave Λ a U (n/a)` | ✅ |
| exact far/near split `deepIntegral_split` | ✅ |
| Fourier-mode orthogonality `integral_phase_int/sub` | ✅ |
| weighted Parseval `∫‖wwave‖² = ∑‖c h‖²` | ✅ |
| near field: `wwave ≈ ∑ Λ h` on the window, error `π/(4M)` | next |
| weighted `L²` off-grid (`awayBound` analogue) | open — needs a second-moment/large-sieve input |

## Milestone 8: the near field is NOT "constant on the window" (correction)

I previously claimed that on the window `|x| ≤ radius M` the weighted progression
is essentially its total mass, with relative error `π/(4M)`.  **That was wrong** —
it dropped the `h` factor.  The verified honest statement is

```lean
wwave_mangoldt_sub_total_norm_le (u l r) (t) :
  ‖wwave Λ u l r t - ∑_{h ∈ (l,r]} Λ h‖
    ≤ 2π|t| · ∑_{h ∈ (l,r]} (u h) · Λ h
```

and `∑_{h ≤ N} h Λ h ≈ N²/2` against `∑_{h ≤ N} Λ h ≈ N`, so the relative error is

```text
≈ (π/2) · u · N · |t| = (π/2) n |t|      (since u N = n).
```

On the full window `|t| ≤ radius M = 1/(8M²)` with `M = maximumStep ≈ n^(19/48)`
this is `≈ n^(5/24)`, i.e. **huge**.  So the constant approximation is only valid on
the archimedean core

```text
|t| ≲ 1/n ,
```

and the rest of the annulus (`1/n ≤ |t| ≤ radius M`) genuinely needs the
oscillation / window-kernel analysis — which is precisely the `sineKernel` /
`scalarKernel` / `windowKernel` / `DyadicMixedB4Abel` stack that the verified
`b3-b4` module adds on top of `b1-b4` (the extra ~2200 lines).

So the near field splits as

```text
core   |x| ≤ 1/n        : wwave ≈ ∑ Λ h            (proved here)
annulus 1/n ≤ |x| ≤ ρ_q : ∫ e(k t) wwave  — window kernel, Ramanujan weights
```

which is the classical major-arc structure, and the verified `windowKernel`
machinery is exactly what handles the annulus.

### Programme status

| ingredient | status |
|---|---|
| atom expansion `S_{τ₁} = ∑_a c(a)·wwave Λ a U (n/a)` | ✅ |
| exact far/near split `deepIntegral_split` | ✅ |
| Fourier-mode orthogonality `integral_phase_int/sub` | ✅ |
| weighted Parseval `∫‖wwave‖² = ∑‖c h‖²` | ✅ |
| near core: `wwave = ∑ Λ h + O(2π|t|∑ h Λ h)` | ✅ |
| near annulus: window-kernel analysis | open (machinery exists in `b3-b4`, needs weighted port) |
| weighted `L²` off-grid (`awayBound` analogue) | open (needs second-moment/large-sieve input) |

## Milestone 9: archimedean decay of the window transform

Verified this round:

```lean
norm_integral_phase_osc (k : ℤ) (hk : k ≠ 0) {A B : ℝ} :
  ‖∫_{A}^{B} phase (k t) dt‖ ≤ 1 / (π |k|)

integral_ball_eq {ρ} (hρ : 0 ≤ ρ) (f) :
  ∫_{|x| ≤ ρ} f x dx = ∫_{-ρ}^{ρ} f x dx

norm_integral_ball_phase_le (k) (hk) (hρ : 0 ≤ ρ) :
  ‖∫_{|x| ≤ ρ} phase (k t) dt‖ ≤ 1 / (π |k|)

norm_integral_annulus_phase_le (k) (hk) (0 ≤ inner ≤ ρ) :
  ‖∫_{inner ≤ |x| ≤ ρ} phase (k t) dt‖ ≤ 2 / (π |k|)
```

The last one is the shape of the `window` (`= ball (radius M) \ ball inner`),
and it is the basic archimedean input of the near side.

### Consequence for the near side

Summing over the weighted progression gives the honest window bound

```text
|∫_{window q} phase (k t) · wwave Λ a U N t dt|
  ≤ ∑_{h ∈ (U, N]} Λ h · 2/(π |k + a h|) .
```

So a single window costs at least `≈ 1/|k|`, and summing over `h` gives
`≈ log²/a`.  Hence the near side cannot be closed by the window transform alone:
it must exploit the cancellation in the `m`-sum

```text
∑_m τ₁(m) · c_q(m - n)
```

which is exactly the Ramanujan / primitive-character large sieve step of the
verified `b1-b4` / `b3-b4` proofs.

### Programme status

| ingredient | status |
|---|---|
| atom expansion, exact far/near split | ✅ |
| Fourier orthogonality, weighted Parseval | ✅ |
| near core `wwave = ∑ Λ h + O(2π\|t\|∑ h Λ h)` | ✅ |
| archimedean window decay (ball/annulus) | ✅ |
| near annulus: weighted character large sieve | open (machinery exists in `b3-b4`) |
| weighted `L²` off-grid (`awayBound` analogue) | open (second-moment input) |

## Milestone 10: the exact reduction `Jdeep = D - W`

Verified this round:

```lean
def diagonalSum (n) := ∑_{m, m' ≤ n} if m + m' = n then τ₁(m) τ₁(m') else 0

plainPolynomial_sq_expand (n) (t) :
  S(t)² e(-n t) = ∑_{m, m' ≤ n} τ₁ m τ₁ m' · e(((m + m') - n) t)

integral_sq_phase_eq_diagonal (n) :
  ∫_{0}^{1} S(t)² e(-n t) dt = diagonalSum n

deepIntegral_eq_diagonal_sub_wide (n) :
  Jdeep n = diagonalSum n
              - ∫_{0}^{1} (wideSet n).indicator (S(t)² e(-n t)) dt
```

So the target `Jdeep = o(n)` is *exactly* the statement

```text
D  -  W  =  o(n) ,      D = ∑_{m + m' = n} τ₁(m) τ₁(m') ,   W = ∫_{wideArcs} S² e(-n·) .
```

Numerically `D/n ≈ 3.7, 2.4, 3.6, 5.3` for `n = 10^4 … 10^7` (and `D ≈ 2 n θ²` with
`θ = ∑ c(a)/a ≈ -log B₁ log log B₁`), so `Jdeep = o(n)` is a **main-term matching**
statement: `W` must reproduce `D` to relative accuracy `o(1)`.

## Warning on the far-side programme

My earlier proposal — "show `∫_{gridᶜ} |S_{τ₁}|² ≪ n^{1-δ}`" — now looks
**doubtful**, and I did not build on it.  Order-of-magnitude reasoning for a single
atom `a`:

* total mass `∫ |wwave Λ a U (n/a)|² = ∑_{h ≤ n/a} Λ(h)² ≈ (n/a) log(n/a)`;
* grid mass `∫_{grid_a} |wwave|²`: on the grid `‖a t‖ ≤ a·radius M ≈ n^{-13/24}`, so
  the progression is coherent only up to `h ≲ n^{13/24}`, giving
  `|wwave| ≈ n^{13/24}` on a set of measure `≈ a·n^{-19/24}`, i.e. mass
  `≈ n^{13/24}·a·n^{-19/24} = a·n^{-1/4}` — negligible against `(n/a)log(n/a)`.

If that is right, the grid removes almost none of the mass, and the far part is
`≈ ‖S_{τ₁}‖₂ ‖G‖₂ ≈ n·log^{Θ(1)}` — **not** `o(n)`.  In `b1-b4` the mechanism works
only because `τ₄`'s waves are short (`cofactor < n^{1/3}`), so their mass *is*
concentrated on the grid.  `τ₁` has no short cofactor, so the far/near split alone
cannot close b1-b1: the saving has to come from the `D`-`W` main-term cancellation
itself.

This should be checked (it is a paper computation), and it changes what the next
investment should be: either the main-term computation of `W` on the wide arcs, or
a genuinely new dispersion argument.  I am flagging it rather than porting thousands
of lines into a bound that may be false.

## Milestone 11: the far/near split provably cannot close b1-b1

I checked the warning of the previous milestone, analytically and numerically.

### Analytic

For one atom `a` with `N = n/a`, put `V(θ) = ∑_{h ∈ (U,N]} Λ(h) e(θ h)`.  On the
grid intervals `t = j/a + x`,

```text
wwave Λ a U N (t) = V(a x) ,
```

so

```text
∫_{grid_a} |wwave|²  =  ∫_{|θ| ≤ a·radius M} |V(θ)|² dθ ,
∫_{0}^{1}  |wwave|²  =  ∑_{h ≤ N} Λ(h)²  ≈  N log N .
```

The crude bound `|V| ≤ ψ(N) ≈ N` on the grid gives

```text
∫_{grid_a} |wwave|² ≤ 2·a·radius M · N² = n²/(4 a M²) ,
```

hence `‖G‖₂² ≤ n²/(4M²)·∑_a τ(a)²/a ≈ n^(29/24) log³` and
`far ≤ ‖S‖₂‖G‖₂ ≈ n^(53/48) log^(5/2)` — **larger than `n`**.  Using instead the
oscillation bound `|V(θ)| ≲ 1/‖θ‖` gives `∫_{grid_a} ≲ N`, so
`‖G‖₂² ≲ n∑_a τ(a)²/a ≈ n log³`, and `far ≲ n log^(5/2)`.  Either way the far part
is `n·log^{Θ(1)}`, **not** `o(n)`.

### Numerical (`vmass_numerics.py`)

`R(δ) := ∫_{|θ| ≤ δ}|V(θ)|²dθ / ∫₀¹|V|²` for `N = 2·10^4`:

| δ | δ·N | R(δ) |
|---|---|---|
| 0.001 | 20 | 0.2247 |
| 0.003 | 60 | 0.2278 |
| 0.010 | 200 | 0.2400 |
| 0.030 | 600 | 0.5128 |

(The `0.3`/`0.1` rows are unreliable: the spikes have width `1/N = 5·10^-5`, far
below the sampling step.)  In the b1-b1 regime `a·radius M·N = n/(8M²) = n^(5/24)/8`,
which for `n ≳ 10^16` is `≈ 10^3`, so `R ≈ 0.25`: **the grid captures only about a
quarter of the `L²` mass**, and `∫_{gridᶜ}|S_{τ₁}|² = Θ(n log^{1+o(1)})`.

### Conclusion

The verified `b1-b4` far/near mechanism **cannot** prove b1-b1: for `τ₄` the grid
captures essentially all the mass (short waves), for `τ₁` it captures only `1/log`
of it.  Since the off-grid mass is a positive fraction of `n log`, no absolute-value
bound on the far part can be `o(n)`; the saving has to come from the **signed**
cancellation `D - W = o(n)`, i.e. the main-term route (b) proper.

`b1-b1` therefore reduces to:

```text
W  =  D + o(n) ,      W = ∫_{wideArcs} S² e(-n·) ,   D = ∑_{m+m'=n} τ₁(m) τ₁(m') .
```

i.e. the classical major-arc main-term computation (singular series × archimedean
factor) with enough precision to cancel `D ≈ 2 n θ²`, `θ = ∑ c(a)/a`.

## Milestone 12: the `L²` size of `S_{τ₁}`

Verified this round:

```lean
sum_vonMangoldt_div_divisors (m) :
  ∑_{a | m} Λ(m/a) = log m

tauCoeff_abs_le (n m) {T} (0 ≤ T)
    (hc : ∀ a, U < a → a ≤ B₁ → |c(a)| ≤ T) :
  ‖τ₁(m)‖ ≤ T · log m

integral_tauCoeff_norm_sq_le (n) (0 < n) (0 ≤ T)
    (hc : ∀ a, U < a → a ≤ B₁ → |c(a)| ≤ T) :
  ∫_{0}^{1} ‖S_{τ₁}(t)‖² dt ≤ T² (n+1) (log n)²
```

The middle one is the pointwise bound `|τ₁(m)| ≤ T ∑_{a|m}Λ(m/a) = T log m`
(using `∑_{d|m} Λ(d) = log m`), and the last is its `L²` consequence via the
verified weighted Parseval `∫‖S‖² = ∑|τ₁|²`.

These are the two `F`-side inputs of any far estimate: a pointwise bound
`aBound : ∀ m, ‖τ₁(m)‖ ≤ A` and `‖S_{τ₁}‖₂² ≤ A² n`.

### Running status of the b1-b1 dossier

| layer | content | status |
|---|---|---|
| task definitions | `τ₁ = lowBandCoefficient`, `wideArcs = wide cutoffB cutoffH` | ✅ |
| atom expansion | `S_{τ₁} = ∑_a c(a) wwave Λ a U (n/a)` | ✅ |
| weighted far/near split | `deepIntegral_split` (exact) | ✅ |
| Fourier toolkit | orthogonality, weighted Parseval, archimedean ball/annulus decay | ✅ |
| exact reduction | `Jdeep = D − W` | ✅ |
| coefficient sizes | `|τ₁(m)| ≤ T log m`, `∫‖S‖² ≤ T² n log²` | ✅ |
| decisive negative | far/near cannot give `o(n)` (off-grid carries ~3/4 of `n log`) | ✅ |
| **what remains** | **`W = D + o(n)`**: major-arc main-term computation for `τ₁` | open |

The remaining step needs the major-arc approximation
`S(a/q + β) ≈ (1/q)(∑_{r mod q} e(ar/q)) v(β)` with `v(β) = ∑_m τ₁(m) e(mβ)`,
i.e. equidistribution of `τ₁` in residue classes modulo `q ≤ n^(1/3)` — a
Siegel–Walfisz-type input for the Möbius/divisor coefficient.  That is the
genuine research content of the cell, and the reason it is marked `challenge_only`.

## Milestone 13: the bridge to the prime-indicator major-arc model

Verified this round:

```lean
def primeWave (a U N) (t) :=
  ∑_{k ∈ (U,N]} (if k prime then log k else 0) · e(a k t)

def primePowerCorrection (a U N) (t) :=
  ∑_{k ∈ (U,N]} (Λ k - (if k prime then log k else 0)) · e(a k t)

atomWave_eq_primeWave_add_correction :
  atomWave a U N t = primeWave a U N t + primePowerCorrection a U N t

primePowerCorrection_norm_le :
  ‖primePowerCorrection a U N t‖ ≤ ∑_{k ∈ (U,N]} if k prime then 0 else Λ k

plainPolynomial_tauCoeff_prime_split :
  S_{τ₁}(t) = ∑_a c(a) · primeWave a U (n/a) t
                + ∑_a c(a) · primePowerCorrection a U (n/a) t
```

So `S_{τ₁}` is a finite combination of **dilated prime sums** plus a
prime-power correction.  This is the bridge to the verified major-arc model
`L_goldbach_frontier_medcore_bv_band` (and `spatial_lowmod_model_match`),
which are stated for `S n w` with `w = ` prime indicator.

### What remains, precisely

1. **Dilation**: `primeWave a U N (t) = S N w (a t)` up to the `k ≤ U` truncation
   (`∑_{k ≤ U} w k ≈ n^(1/16)`) and the `N = n/a` truncation.
   On the arc `t = a₀/q + β`, `a t` sits on the arc around `a a₀/q` with reduced
   denominator `q / gcd(a,q)`, so the model must be summed over the fibre.
2. **Apply the model** to each dilated prime sum, expand the square, and use
   the verified `bandRamanujan` / `K n` machinery.
3. **Bound `D`** by the same computation (it is the `q = 0` / full-circle term)
   and show the difference is `o(n)`.

### Dossier summary (13 verified milestones, 1091 lines, no `sorry`)

| layer | content |
|---|---|
| definitions | `τ₁ = lowBandCoefficient`, `wideArcs`, `tauCoeff`, `diagonalSum` |
| atom/prime structure | `plainPolynomial_tau1`, `primeWave`, `primePowerCorrection`, `…_prime_split` |
| weighted analysis | `wwave`, `woffWave`, `centered_deep_wwave_integral`, `split_shifted_wwave` |
| Fourier toolkit | `integral_phase_int/sub`, `integral_wwave_norm_sq`, ball/annulus decay |
| exact reduction | `deepIntegral_split`, `deepIntegral_eq_diagonal_sub_wide` |
| size bounds | `|τ₁(m)| ≤ T log m`, `∫‖S‖² ≤ T² n log²` |
| numerical evidence | `theta_numerics.py`, `vmass_numerics.py` |
| decisive negative | far/near cannot reach `o(n)` |

The remaining step is the major-arc model application — a substantial but
*standard* computation, with the prime-indicator version already verified in the
catalogue.

## Milestone 14: the dilation bridge is complete

```lean
def primeSum (N : ℕ) (θ : ℝ) : ℂ :=
  ∑_{k ≤ N} (if k prime then log k else 0) · e(k θ)

primeWave_eq_dilated (a U N) (hU : U ≤ N) :
  primeWave a U N t = primeSum N (a·t) - primeSum U (a·t)

plainPolynomial_tauCoeff_dilated (n) (hUa : ∀ a, U < a ≤ B₁ → U ≤ n/a) :
  S_{τ₁}(t)
    = ∑_{a ∈ (U,B₁]} c(a) · primeSum (n/a) (a·t)
    - ∑_{a ∈ (U,B₁]} c(a) · primeSum U (a·t)
    + ∑_{a ∈ (U,B₁]} c(a) · primePowerCorrection a U (n/a) t
```

`primeSum N` is *exactly* the object of the verified major-arc model
(`L_goldbach_frontier_medcore_bv_band` writes `S n w t = ∑_{k ≤ n} w(k) e(k t)`
with `w(k) = if k prime then log k else 0`).  So `S_{τ₁}` is now expressed as

```text
S_{τ₁}(t)  =  ∑_a c(a) S_{n/a} w (a t)   -   (short truncation)   +   (prime powers)
```

and the model can be applied term by term.

### Concrete remaining steps

1. **Model on each dilated arc.** On `t = a₀/q + β` with `q ∈ (n^(1/10), n^(1/3)]`,
   `a t` sits near `a a₀ / q`, whose reduced denominator is `q / gcd(a,q)`.
   Since `a ≤ B₁ = n^(1/4)` and `q > n^(1/10)`, the product `q·a` can exceed `Q₁`,
   so the fibre split over `gcd(a,q)` is needed.
2. **Expand the square** and use the verified `bandRamanujan` / `K n` formulas.
3. **Match against `D`** (the full-circle term) to get `o(n)`.

Steps 1-3 are a large but standard major-arc computation.  The verified pieces are:
`L_goldbach_frontier_medcore_bv_band` (band model for `S n w`),
`L_goldbach_frontier_spatial_lowmod_model_match` (small moduli),
`L_goldbach_frontier_spatial_macro_sinc_tail` (archimedean tail),
`bandRamanujan`, `K n` formulas.

## Milestone 15: interface lemma, and the full architecture located in the catalogue

```lean
primeSum_eq_module (N) (θ) :
  primeSum N θ = ∑_{k ≤ N} ↑(if k prime then log k else 0) · phase (k θ)
```

i.e. `primeSum` is literally the module's `S n w`.

### The catalogue already contains the whole minor-arc architecture (for `w`)

| module | lines | statement |
|---|---|---|
| `frontier_spatial_exact_split` | 697 | **exact** identity `minor = diag − offLowNear − offLowFar − offHighMod`, `minor = ∫_{(arcs)ᶜ}(S n w)²e(-n·)`, `arcs` = polylog (radius `Q²/(qn)`, `q ≤ Q²`) |
| `frontier_spatial_lowmod_model_match` | 7432 | `offLowNear = seriesLow + O(εn)`, `seriesLow = n ∑_{q ≤ log₂(n+2)} (μ(q)²/φ(q)²) ∑_a cos(2πna/q)` — **the singular series** |
| `frontier_spatial_macro_sinc_tail` | 6094 | `offLowFar = O(εn)` |
| `frontier_medcore_bv_band` | 1710 | medium-band model for `S n w` (Bombieri–Vinogradov) |

So the entire binary/ternary Goldbach minor-arc computation is formalised for the
**prime indicator** `w`: exact decomposition, singular series, and both tail
estimates.

### Consequence for b1-b1

The b1-b1 task is exactly the same architecture with `w` replaced by
`τ₁ = c * Λ` (equivalently `c * w` modulo prime powers, which the verified
`primePowerCorrection` controls).  Concretely:

1. port `spatial_exact_split` (an *exact* identity: expand `(S_{τ₁})²e(-n·)` over
   frequencies `m₁ + m₂ - n`, integrate over `arcsᶜ`, collect `sincKernel`);
2. port `lowmod_model_match` for the new coefficient — the local densities become
   `∑_a c(a)`-weighted sums instead of `1`;
3. port `macro_sinc_tail`.

This is a large but *known* port with a verified template, and the hard analytic
inputs (singular series, tail) are already solved in the `w` case.

### Dossier

15 verified milestones, 1132 lines, no `sorry`, branch `research/b1b1-arcsplit`.

## Milestone 16: the weighted phase-quadruple expansion (in the `exact_split` form)

```lean
wwave_pair_expand (c c') (a a') (U U' N N') (n) (t) :
  wwave c a U N t * wwave c' a' U' N' t * phase (-(n t))
    = ∑_{j ∈ (U,N]} ∑_{k ∈ (U',N']} c j c' k · phase ((a j + a' k - n) t)

plainPolynomial_sq_dilated_expand (n) (t) :
  S_{τ₁}(t)² e(-n t)
    = ∑_{a, a' ∈ (U,B₁]} c(a) c(a') ·
        ∑_{j ∈ (U, n/a]} ∑_{k ∈ (U, n/a']} Λ(j) Λ(k) ·
          e((a j + a' k - n) t)
```

(The second is the catalogue's verified `L-goldbach-frontier-type2-b1-b1-phase-quadruple-expansion`
re-derived in the `wwave`-factorised form that the integral stage consumes.)

This is the input of the `spatial_exact_split` port: integrating over the arc
complement now collects, for each quadruple `(a, a', j, k)`, the sinc kernel

```text
∫_{arcsᶜ} e((a j + a' k - n) t) dt
  = [a j + a' k = n] - ∑_{q} (Ramanujan cosine sum) · sinc(...)
```

with the frequency `m = a j + a' k - n` replacing `j + k - n` of the `w` case.

### Remaining port (honest scale)

The `w`-version is ~15k verified lines (`exact_split` 697, `lowmod_model_match`
7432, `macro_sinc_tail` 6094, `medcore_bv_band` 1710).  The `τ₁`-version is the
same architecture with `m = a j + a' k - n` in place of `m = j + k - n`, so:

1. `exact_split` port — exact identity, mechanical but long;
2. local densities: `1/φ(q)²` becomes `(∑_a c(a) ρ_a)²`-shaped sums;
3. archimedean tail: same form, extra `a`-sums.

This is a multi-session engineering project with a verified template, not an
open problem.

## Milestone 17: the archimedean sinc factor

```lean
integral_phase_symmetric_exp (m) (hm : m ≠ 0) (ρ) :
  ∫_{-ρ}^{ρ} e(m β) dβ = (e(2πi m ρ) - e(-2πi m ρ)) / (2πi m)

integral_phase_symmetric (m) (hm : m ≠ 0) (ρ) :
  ∫_{-ρ}^{ρ} e(m β) dβ = sin (2π m ρ) / (π m)

integral_ball_phase_eq_sinc (m) (hm) (hρ : 0 ≤ ρ) :
  ∫_{|x| ≤ ρ} e(m x) dx = sin (2π m ρ) / (π m)
```

The last is exactly the archimedean factor of the verified `sincKernel`
(`sin(2π m Q/(q n))/(π m)`), so the `exact_split` port can now collect it directly.

## Milestone 18: the arc split and the per-arc sinc factor

Ported from `arcsplit.lean` into the port file (now with `wideSet = wide cutoffB cutoffH`
and `logSq n = (log₂(n+2))²`):

```lean
arcSet n q a          -- the arc centred at a/q with radius cutoffH n/(q n)
arcSet_measurable
mem_wideSet_iff       -- membership in the arc-family form
fraction_inj          -- reduced fractions are injective
radius_sum_lt         -- Farey spacing vs. the radius sum
arcs_disjoint         -- the wide arcs are pairwise disjoint
arcSet_unique         -- a point lies in at most one arc
wideSet_indicator_eq_sum / integral_wideSet_eq_sum
                      -- ∫_{wideSet} f = ∑_{q,a} ∫_{arcSet q a} f
```

New:

```lean
arcSet_eq_Icc (n q a) :
  arcSet n q a = Icc (a/q - H/(qn)) (a/q + H/(qn))

integral_arcSet_phase (n q a) (m) (hm : m ≠ 0) :
  ∫_{arcSet n q a} e(m t) dt
    = e(m · a/q) · sin (2π m · H/(q n)) / (π m)
```

The last is exactly one term of the verified `sincKernel`
(`cos(2π m a/q) · sin(2π m Q/(q n))/(π m)` up to the `e` vs `cos` convention).

### Remaining to finish the `sincKernel` collection

The `wideSet` includes the arcs at `0/1` and `1/1`, which stick out of `[0,1]`;
so the clipped integral `∫₀¹ 1_{arc} e(m t)` equals the full `∫_{arcSet}` except
for the two boundary arcs, whose excess is an explicit finite term.  After
accounting for that (and using `arcs_disjoint`),

```text
∫_{(wideSet)ᶜ} e(m t) dt  =  [m = 0]  -  ∑_{q ≤ cutoffB n} ∑_{a, (a,q)=1}
                                e(m a/q) · sin(2π m H/(q n)) / (π m)   +  boundary term
```

which is the `τ₁`-version of `spatial_exact_split`'s sinc collection.

## Milestone 19: clipping lemma and the sinc sum

```lean
integral_arcSet_indicator_phase_of_inside (n q a) (m)
    (hleft : 0 < a/q - H/(qn)) (hright : a/q + H/(qn) < 1) :
  ∫_{0}^{1} 1_{arcSet n q a} e(m t) dt = ∫_{arcSet n q a} e(m t) dt

sum_arcSet_phase (n) (m) (hm : m ≠ 0) :
  ∑_{q ≤ cutoffB n} ∑_{a, (a,q)=1} ∫_{arcSet n q a} e(m t)
    = ∑_{q} ∑_{a} e(m a/q) · sin (2π m H/(q n)) / (π m)
```

The first says a strictly interior arc is not clipped by `[0,1]`; the second is the
`sincKernel` sum in closed form.

### Remaining for the complete sinc collection

Only the two boundary arcs `(q,a) = (1,0)` and `(1,1)` remain.  By `1`-periodicity
of `e(m·)`, their clipped contributions combine to exactly
`∫_{-ρ_1}^{ρ_1} e(m t) dt = sin(2π m H/n)/(π m)`, i.e. the *same* sinc term.  So
after that one lemma,

```text
∫_{0}^{1} 1_{wideSet n} e(m t) dt
  = ∑_{q ≤ cutoffB n} ∑_{a, (a,q)=1} e(m a/q) · sin(2π m H/(q n))/(π m)
```

and hence (using `∫_{0}^{1} e(m t) dt = [m=0]` for `m ≠ 0`)

```text
∫_{(wideSet n)ᶜ} e(m t) dt = - ∑_{q,a} e(m a/q) sin(2π m H/(q n))/(π m) .
```

That is the `τ₁`-analogue of `spatial_exact_split`'s sinc collection.

## Milestone 20: the boundary arcs combine by periodicity

```lean
phase_int (k : ℤ) : phase (k : ℝ) = 1

integral_boundary_arcs (m : ℤ) (ρ : ℝ) :
  ∫_{0}^{ρ} e(m t) dt + ∫_{1-ρ}^{1} e(m t) dt = ∫_{-ρ}^{ρ} e(m t) dt
```

The second is the `1`-periodicity statement behind the two boundary arcs
`(q,a) = (1,0)` and `(1,1)`: their clipped pieces together give exactly the full
ball at `0`, hence the same `sinc` term
`sin(2π m ρ₁)/(π m)`.

With `integral_arcSet_indicator_phase_of_inside` (interior arcs are not clipped)
and `sum_arcSet_phase`, the sinc collection is now complete up to the bookkeeping
of separating the `q = 1` case from `q ≥ 2`:

```text
∫_{0}^{1} 1_{wideSet n} e(m t) dt
  = ∑_{q ≤ cutoffB n} ∑_{a, (a,q)=1} e(m a/q) · sin(2π m H/(q n))/(π m) ,
```

hence

```text
∫_{(wideSet n)ᶜ} e(m t) dt = - ∑_{q,a} e(m a/q) sin(2π m H/(q n))/(π m)     (m ≠ 0).
```

## Milestone 21: the complement split

```lean
integral_compl_indicator_phase (n) (m) :
  ∫_{0}^{1} 1_{Aᶜ} e(m t) dt = ∫_{0}^{1} e(m t) dt - ∫_{0}^{1} 1_A e(m t) dt

integral_compl_indicator_phase_eq (n) (m) (hm : m ≠ 0) :
  ∫_{0}^{1} 1_{Aᶜ} e(m t) dt = - ∫_{0}^{1} 1_A e(m t) dt
```

Together with `integral_wideSet_eq_sum`, `integral_arcSet_phase`,
`integral_arcSet_indicator_phase_of_inside` and `integral_boundary_arcs`, every
ingredient of the sinc collection is now in place; only the case split
`q = 1` vs `q ≥ 2` remains to be written out.

## Full dossier at this point (21 verified milestones)

| # | content |
|---|---|
| 1 | deep-minor definitions, `Target` |
| 2-4 | weighted far/near split (`wwave`, `centered_deep_wwave_integral`, `split_shifted_wwave`) |
| 5 | `deepIntegral_split` (exact, atom by atom) |
| 6-7 | Fourier orthogonality, weighted Parseval |
| 8-9 | archimedean decay (ball/annulus), near-core error term |
| 10 | `Jdeep = D - W` |
| 11 | numerics: `D = Θ(n loglog²)`, off-grid carries ~3/4 of the `L²` mass |
| 12 | coefficient sizes `|τ₁(m)| ≤ T log m`, `∫‖S‖² ≤ T² n log²` |
| 13-14 | prime/major-arc split, dilation bridge `S_{τ₁} = ∑_a c(a) S_w(a·)` |
| 15 | `primeSum = S n w` interface |
| 16 | weighted phase-quadruple expansion |
| 17 | archimedean sinc factor `∫_{|x|≤ρ} e(m x) = sin(2πmρ)/(πm)` |
| 18 | wide-arc disjointness / integral split, per-arc sinc |
| 19 | clipping lemma, sinc sum over the arc family |
| 20 | boundary arcs combine by periodicity |
| 21 | complement split `∫_{Aᶜ} = [m=0] - ∫_A` |

Remaining (all porting, with verified templates):
* finish the `q = 1` case split of the sinc collection;
* multiply into `plainPolynomial_sq_dilated_expand` (the `τ₁` `exact_split`);
* port `lowmod_model_match` (local densities `1/φ(q)² → (∑_a c(a)…)²`);
* port `macro_sinc_tail`.

## Milestone 22: the `q = 1` boundary case

```lean
integral_arcSet_one_zero (n) (m) (0 ≤ ρ) (ρ < 1) :
  ∫_{0}^{1} 1_{arcSet n 1 0} e(m t) dt = ∫_{0}^{ρ} e(m t) dt          -- ρ = H/n

integral_arcSet_one_one (n) (m) (0 ≤ ρ) (ρ < 1) :
  ∫_{0}^{1} 1_{arcSet n 1 1} e(m t) dt = ∫_{1-ρ}^{1} e(m t) dt

sum_arcSet_one (n) (m) (hm : m ≠ 0) (0 ≤ ρ) (ρ < 1) :
  ∑_{a ∈ {0,1}} ∫_{0}^{1} 1_{arcSet n 1 a} e(m t) dt
    = sin (2π m ρ) / (π m)
```

The last is the `q = 1` contribution in closed form, using
`integral_boundary_arcs` and `integral_phase_symmetric`.

### What remains for the complete sinc collection

Only `q ≥ 2`: for those `a` is coprime and `a ≤ q` forces `1 ≤ a ≤ q-1`,
`ρ_q = H/(qn) < 1/q`, so the arc lies strictly inside `(0,1)` and
`integral_arcSet_indicator_phase_of_inside` + `integral_arcSet_phase` apply
(hypotheses: `H < n`).  Splitting `Icc 1 Q₁ = {1} ∪ Icc 2 Q₁` then gives

```text
∫_{0}^{1} 1_{wideSet n} e(m t) dt
  = ∑_{q ≤ cutoffB n} ∑_{a ∈ [1,q), (a,q)=1} e(m a/q) · sin(2π m H/(q n))/(π m)
```

and hence, by `integral_compl_indicator_phase_eq`,

```text
∫_{(wideSet n)ᶜ} e(m t) dt = - ∑_{q,a} e(m a/q) sin(2π m H/(q n))/(π m)   (m ≠ 0).
```

## Milestone 23: interior arcs and the interior sinc sum

```lean
integral_arcSet_clipped_eq_sinc (n q a) (m) (hm : m ≠ 0)
    (hleft : 0 < a/q - H/(qn)) (hright : a/q + H/(qn) < 1) :
  ∫_{0}^{1} 1_{arcSet n q a} e(m t) dt
    = e(m a/q) · sin(2π m H/(q n))/(π m)

sum_arcSet_phase_interior (n) (m) (hm) (hint : ∀ q ∈ Icc 2 Q₁, ∀ a, interior) :
  ∑_{q ∈ Icc 2 Q₁} ∑_{a} ∫_{0}^{1} 1_{arcSet n q a} e(m t)
    = ∑_{q ∈ Icc 2 Q₁} ∑_{a} e(m a/q) sin(2π m H/(q n))/(π m)
```

Together with `sum_arcSet_one` (the `q = 1` contribution), every per-index piece
of the sinc collection is now verified.  The only thing left is the pure
bookkeeping:

* split `Icc 1 (cutoffB n) = {1} ∪ Icc 2 (cutoffB n)`;
* note `(range (q+1)).filter (Coprime · q) = (range q).filter (Coprime · q)` for
  `q ≥ 2` (since `¬ Coprime q q`);
* discharge the interior hypotheses from `1 ≤ a ≤ q-1` and `H < n`.

### Assessment at this point

The dossier (23 verified milestones, 1726 lines, no `sorry`) contains every
structural ingredient of the `τ₁` circle-method computation:

| layer | verified content |
|---|---|
| definitions | `τ₁`, `wideArcs`, `tauCoeff`, `diagonalSum`, `primeSum`, `primeWave`, `primePowerCorrection` |
| atom/prime structure | `plainPolynomial_tau1`, `prime/major-arc split`, dilation bridge, weighted quadruple expansion |
| weighted analysis | `wwave`, `woffWave`, split lemmas, weighted Parseval |
| Fourier/archimedean | orthogonal modes, ball/annulus decay, sinc factor |
| arcs | disjointness, integral split, per-arc sinc, clipping, boundary, interior |
| global reductions | `deepIntegral_split`, `Jdeep = D - W`, complement split |
| sizes | `|τ₁(m)| ≤ T log m`, `∫‖S‖² ≤ T² n log²` |
| numerics | `D = Θ(n loglog²)`, off-grid carries ~3/4 of `L²` |
| negative | far/near cannot reach `o(n)` |

Remaining: the assembly of the sinc collection, then the `τ₁` `exact_split`, then
the ports of `lowmod_model_match` and `macro_sinc_tail`.

## Milestone 24: repository update — a new verified large sieve, and a heartbeat fix

### `maxHeartbeats` (important)

The port file is compiled with `lake env lean <path>`, which does **not** apply the
project's `leanOptions` (`maxHeartbeats = 4000000` from `leanfile.toml`). Several
earlier failures ("deterministic timeout at whnf", and possibly some of the
`simp`-shape mismatches) were caused by the default 200000 limit.  The file now
starts with

```lean
set_option maxHeartbeats 4000000
```

### A newly verified tool: the finite large sieve

`L-goldbach-finite-large-sieve` is **accepted** on the board (`proved: true`) and
proves (source at `~/github.com/fuck-tencent/goldback-artifacts/finite-large-sieve/`)

```lean
theorem L_goldbach_finite_large_sieve (N Q : ℕ) [NeZero Q] (a : ℕ → ℂ) :
  ∑_{r : ZMod Q} ‖∑_{n ≤ N} a n * ZMod.stdAddChar (r * n)‖²
    ≤ (N + Q) * ∑_{n ≤ N} ‖a n‖²
```

together with the `ZMod` Parseval identity.  This is exactly the single-modulus
large sieve needed for the near-side Ramanujan estimates (and for
`∑_q |∑_m a_m c_q(m-n)|²`-type bounds).  It is not yet on local `main`
(`1133bda2`), so it must be imported after merging upstream (now at `513184b2`)
or copied from the artifacts repository.

### Other repository news

* upstream `main` advanced `1133bda2 → 513184b2` (new tasks
  `L-goldbach-adaptive-minor-negative-tail`,
  `L-goldbach-dyn-short-restricted-power-saving`,
  `L-goldbach-short-window-power-exceptions`, …; new proved files
  `L_twin_primes_unconditional_short`, `DynThinWindowExceptions`, …).
* board: 1003 published, 940 accepted, 63 open.
* other sessions' branches in the research repo:
  `proof/finite-large-sieve`, `rebase/finite-large-sieve`,
  `rebase/type2-b1-b1-split` (the latter only adds the four prerequisite task
  JSONs, no Lean).

### New definition this round

```lean
def arcKernel (n : ℕ) (m : ℤ) : ℂ :=
  ∫_{0}^{1} 1_{wideSet n}ᶜ · e(m t) dt
```

so that the quadruple expansion reads
`Jdeep = ∑_{a,a'} c(a)c(a') ∑_{j,k} Λ(j)Λ(k) · arcKernel n (a j + a' k - n)`.
The formal term-by-term integration of `plainPolynomial_sq_dilated_expand` over
`wideSetᶜ` is what remains: the pointwise rewrite goes through, but the final
matching of the two nested-sum shapes (coefficient association) was not closed
this round.

## Milestone 25: the pointwise quadruple expansion with distributed indicator

```lean
deepIntegrand_eq_quadruple_sum (n) (t) :
  1_{wideSet n}ᶜ (S² e(-n·)) t
    = ∑_{a, a' ∈ (U,B₁]} (c a · c a') ·
        ∑_{j ∈ (U, n/a]} ∑_{k ∈ (U, n/a']} (Λ j · Λ k) ·
          1_{wideSet n}ᶜ (e((a j + a' k - n) ·)) t
```

This is the exact pointwise form the `exact_split` integration consumes: after
integrating over `[0,1]` and interchanging the finite sums with the integral
(using `intervalIntegral.integral_finsetSum` and
`indicator_intervalIntegrable`), each quadruple contributes
`arcKernel n (a j + a' k - n)`.

The remaining formal step is the nested `integral_finsetSum` interchange.  The
integrability side conditions need the `convert … using 1; ext x;
simp only [Finset.sum_apply]` pattern for `IntervalIntegrable.sum` (its conclusion
is stated for `∑ i ∈ s, f i` as a function, which is only definitionally the goal's
`fun x => ∑ i ∈ s, f i x`).

## Milestone 26: `Jdeep` as the integral of the expanded quadruple sum

```lean
deepIntegral_eq_integral_quadruple (n) :
  Jdeep n
    = ∫_{0}^{1} ∑_{a, a'} (c a · c a') ∑_{j ∈ (U,n/a]} ∑_{k ∈ (U,n/a']}
        (Λ j · Λ k) · 1_{wideSet n}ᶜ (e((a j + a' k - n)·)) t dt
```

This composes `deepIntegral_eq_task` (the `shiftedPolynomial` form) with the
pointwise quadruple expansion.  The only formal step left before the
`arcKernel` form is the four-level finite-sum interchange

```text
∫ ∑_{a} ∑_{a'} ∑_{j} ∑_{k} F a a' j k t dt
  = ∑_{a} ∑_{a'} ∑_{j} ∑_{k} ∫ F a a' j k t dt ,
```

with integrability of each `(a,a',j,k)` term supplied by
`indicator_intervalIntegrable` + `const_mul`, and the `IntervalIntegrable.sum`
defeq gap closed by `convert … using 1; ext x; simp only [Finset.sum_apply]`.

## Milestone 27: `Jdeep` in quadruple-sum form (`exact_split`, first half done)

```lean
intervalIntegrable_finset_sum' (s) (h) :
  (∀ i ∈ s, IntervalIntegrable (f i)) →
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t)

deepIntegral_eq_quadruple_sum (n) :
  Jdeep n
    = ∑_{a, a' ∈ (U,B₁]} (c a · c a') ·
        ∑_{j ∈ (U, n/a]} ∑_{k ∈ (U, n/a']} (Λ j · Λ k) ·
          arcKernel n ((a j) + (a' k) - n)
```

This is the `τ₁`-analogue of the first half of the verified `spatial_exact_split`:
the deep-minor integral is now an explicit quadruple sum over the atom indices,
each term weighted by the coefficient and by the arc kernel at the frequency
`a j + a' k - n`.

The remaining half is the explicit kernel formula

```text
arcKernel n m = [m = 0] - ∑_{q ≤ cutoffB n} ∑_{a, (a,q)=1}
                  e(m a/q) · sin(2π m H/(q n))/(π m)      (m ≠ 0),
```

whose ingredients are all verified (`integral_phase_symmetric`,
`integral_arcSet_phase`, `integral_arcSet_indicator_phase_of_inside`,
`integral_boundary_arcs`, `sum_arcSet_one`, `integral_compl_indicator_phase_eq`);
only the `q = 1` vs `q ≥ 2` case split remains (with `Nat.coprime_self q` for the
index-set equality).

### Dossier

27 verified milestones, 1811 lines, no `sorry`, branch `research/b1b1-arcsplit`.

## Handover: the next four fixes (all mechanical)

The three theorems attempted last round — `sum_range_one_rhs`,
`integral_wideSet_phase_eq_sinc_range`, `arcKernel_eq_sinc` — failed only on
tactic plumbing.  The exact fixes:

### 1. `hsplit` needs `1 ≤ cutoffB n` and a linear `omega`

```lean
-- add to the theorem's hypotheses:
(hQ : 1 ≤ cutoffB n)

-- and prove:
have hsplit : Finset.Icc 1 (cutoffB n) = insert 1 (Finset.Icc 2 (cutoffB n)) := by
  clear hn hρ0 hρ1          -- (cutoffB n)^2 in hn is non-linear: omega gives up
  ext q
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega
```

`hsplit` is *false* without `hQ` (when `cutoffB n = 0`, the left side is empty and
the right side is `{1}`).

### 2. Same `clear` in `hfilter`

```lean
have hfilter : ∀ q : ℕ, 2 ≤ q →
    (Finset.range (q+1)).filter (fun a => Nat.Coprime a q)
      = (Finset.range q).filter (fun a => Nat.Coprime a q) := by
  intro q hq
  clear hn hρ0 hρ1
  have hins : Finset.range (q+1) = insert q (Finset.range q) := by
    ext a; simp only [Finset.mem_range, Finset.mem_insert]; omega
  rw [hins, Finset.filter_insert, if_neg]
  intro hcop
  have := (Nat.coprime_self q).mp hcop      -- needs the explicit `q`
  omega
```

### 3. Split `Icc 1 Q₁` only once

```lean
rw [integral_wideSet_eq_sum n hn _ hcont, hsplit, Finset.sum_insert hnot1]
```

(`rw [hsplit]` already rewrites *both* occurrences; the second `sum_insert` fails
with "pattern not found".)

### 4. Drop the trailing `ring` in `arcKernel_eq_sinc`

```lean
unfold arcKernel
rw [integral_compl_indicator_phase_eq n m hm]
rw [integral_wideSet_phase_eq_sinc_range n m hm hn hQ hρ0 hρ1 hint]
-- no `ring` needed
```

### What this yields

```lean
arcKernel_eq_sinc (n) (m) (hm : m ≠ 0) (hn) (hQ) (hρ0) (hρ1) (hint) :
  arcKernel n m
    = - ∑ q ∈ Icc 1 (cutoffB n), ∑ a ∈ (range q).filter (Coprime · q),
          e(m a/q) · sin (2π m H/(q n))/(π m)
```

and substituting into `deepIntegral_eq_quadruple_sum` completes the `τ₁` version of
`spatial_exact_split`:

```text
Jdeep n = - ∑_{a,a',j,k} c(a)c(a')Λ(j)Λ(k) ·
             ∑_{q,a₀} e(m a₀/q) sin(2π m H/(q n))/(π m) ,     m = a j + a' k - n
```

After that:

5. aggregate the `q`-sum with the now-available verified large sieve
   `L_goldbach_finite_large_sieve` (merge upstream `513184b2` first, or copy from
   `~/github.com/fuck-tencent/goldback-artifacts/finite-large-sieve/`),
   giving the local densities `1/φ(q)² → (∑_a c(a) …)²`;
6. port the archimedean tail (`spatial_macro_sinc_tail`).

### Environment notes

* compile with `cd ~/github.com/fuck-tencent/goldback-work/lean && lake env lean
  ../../goldback-vinogradov/research/b1b1-port/b1b1_port.lean`
* the file sets `set_option maxHeartbeats 4000000` because `lake env lean <path>`
  does **not** apply the project's `leanOptions`;
* `IntervalIntegrable.sum`'s conclusion is `∑ i ∈ s, f i` (a function), which is
  only definitionally the goal's `fun t => ∑ i ∈ s, f i t`; use
  `intervalIntegrable_finset_sum'` (already in the file) or
  `convert … using 1; ext x; simp only [Finset.sum_apply]`;
* `Indicators` vs `setIntegral`: `integral_arcSet_indicator_phase_of_inside` and
  `integral_arcSet_one_zero/one` show the working pattern
  (`intervalIntegral.integral_of_le` → `setIntegral_indicator` → set identity).

## Milestone 28: the arc kernel in closed form (`exact_split` second half done)

```lean
sum_range_one_rhs (n) (m) :
  ∑_{a ∈ (range 1).filter (Coprime · 1)} e(m a/1) · sin(2π m H/(1·n))/(π m)
    = sin(2π m H/n)/(π m)

integral_wideSet_phase_eq_sinc_range (n) (m) (hm : m ≠ 0) (hn) (hQ : 1 ≤ cutoffB n)
    (hρ0) (hρ1) (hint) :
  ∫_{0}^{1} 1_{wideSet n} e(m t) dt
    = ∑_{q ≤ cutoffB n} ∑_{a ∈ (range q).filter (Coprime · q)}
        e(m a/q) · sin(2π m H/(q n))/(π m)

arcKernel_eq_sinc (n) (m) (hm : m ≠ 0) (hn) (hQ) (hρ0) (hρ1) (hint) :
  arcKernel n m
    = - ∑_{q ≤ cutoffB n} ∑_{a ∈ (range q).filter (Coprime · q)}
        e(m a/q) · sin(2π m H/(q n))/(π m)
```

The four fixes from the handover worked: `hQ : 1 ≤ cutoffB n`, `clear hn hρ0 hρ1`
before the `omega`s, a single `hsplit` rewrite (plus one extra `sum_insert` for the
copied right-hand sum), and the `(1 : ℝ)` casts in `sum_range_one_rhs` written as
`((1 : ℕ) : ℝ)` to match the goal.

### Combining with Milestone 27

```text
Jdeep n = ∑_{a,a',j,k} c(a)c(a')Λ(j)Λ(k) · arcKernel n (a j + a' k - n)
```

with the kernel now explicit.  The `m = 0` term is the last piece needed for the
full substitution (`arcKernel n 0 = 1 - |wideArcs ∩ (0,1]|`), after which

```text
Jdeep n = D - W ,   D = ∑_{a j + a' k = n} c(a)c(a')Λ(j)Λ(k) ,
                    W = ∑_{q ≤ Q₁} ∑_{a,a',j,k} c(a)c(a')Λ(j)Λ(k) c_q(m) sinc(mρ_q)
```

(both halves of the `τ₁` `spatial_exact_split`).

### Dossier

28 verified milestones, 1929 lines, no `sorry`, branch `research/b1b1-arcsplit`.

## Milestone 29: the kernel at zero frequency

```lean
arcKernel_zero (n) :
  arcKernel n 0 = ↑(volume.real ((wideSet n)ᶜ ∩ Set.Ioc 0 1))
```

(the complement measure, via `setIntegral_indicator` + `setIntegral_const`).

### The last interface for the full substitution

`deepIntegral_eq_quadruple_sum` + `arcKernel_eq_sinc` (`m ≠ 0`) + `arcKernel_zero`
(`m = 0`) now give, by `Finset.sum_congr` with a `by_cases h : m = 0` split,

```text
Jdeep n = ∑_{a,a'} (c a · c a') ∑_{j,k} (Λ j · Λ k) ·
   if a j + a' k = n
   then arcKernel n 0
   else - ∑_{q ≤ Q₁} ∑_{a₀ ∈ (range q), (a₀,q)=1} e(m a₀/q) sin(2π m H/(q n))/(π m)
```

i.e. `Jdeep = D·(1 - |A|) - W` with

```text
D = ∑_{a j + a' k = n} c(a)c(a')Λ(j)Λ(k)
W = ∑_{quad} c(a)c(a')Λ(j)Λ(k) ∑_q c_q(m) sin(2π m H/(q n))/(π m)
```

This is the complete `τ₁`-version of `spatial_exact_split`.  The remaining work is
the local-density aggregation (Milestone "second layer" in the handover).

### Dossier

29 verified milestones, 1966 lines, no `sorry`, branch `research/b1b1-arcsplit`.

## Milestone 30: the complete `τ₁` exact_split

```lean
def sineFactor (n) (m : ℤ) (q a : ℕ) : ℂ :=
  e(m a/q) · sin(2π m H/(q n))/(π m)

def sincSum (n) (m : ℤ) : ℂ :=
  ∑_{q ≤ cutoffB n} ∑_{a ∈ (range q), (a,q)=1} sineFactor n m q a

arcKernel_eq_neg_sincSum (n) (m) (hm : m ≠ 0) (…) :
  arcKernel n m = - sincSum n m

deepIntegral_eq_diagonal_sub_sinc (n) (hn) (hQ) (hρ0) (hρ1) (hint) :
  Jdeep n
    = ∑_{a,a'} (c a · c a') ∑_{j,k} (Λ j · Λ k) ·
        if a j + a' k = n then arcKernel n 0 else - sincSum n (a j + a' k - n)
```

This is the **complete `τ₁`-analogue of `spatial_exact_split`**:

```text
Jdeep = D · (1 - |A|) - W
D = ∑_{a j + a' k = n} c(a)c(a')Λ(j)Λ(k)          (the "q = ∞" local count)
W = ∑_{quad} c(a)c(a')Λ(j)Λ(k) ∑_q c_q(m) sin(2π m H/(q n))/(π m)
```

### What is left for b1-b1

Only the **local-density aggregation**:

1. compute `D` (a weighted count of `a j + a' k = n` with `Λ` weights) to `o(n)`
   precision — this needs an upper bound, not an asymptotic;
2. aggregate the `q`-sum in `W` using `L_goldbach_finite_large_sieve` (accepted;
   merge upstream `513184b2` to import it), replacing `1/φ(q)²` by the
   `∑_a c(a)`-weighted local density;
3. show `|D - W| = o(n)`.

### Dossier

30 verified milestones, 2035 lines, no `sorry`, branch `research/b1b1-arcsplit`.

## Correction before the "second layer": `D` cannot be bounded by `o(n)`

I had planned to "bound `D`" as the first step of the local-density layer.  That is
**wrong** and would waste effort:

```text
D = ∑_{a j + a' k = n} c(a)c(a')Λ(j)Λ(k) = ∑_{m + m' = n} τ₁(m)τ₁(m')
```

is the same diagonal that `theta_numerics.py` measures: `D/n = 3.688, 2.360, 3.550,
5.321` for `n = 10^4 … 10^7`, and `D ≈ 2 n θ²` with `θ = ∑ c(a)/a ≈ -log B₁ log log B₁`.
So `D = Θ(n log log² n)` — **not** `o(n)`, and no upper bound on `D` alone can help.

### What the second layer actually is

`Jdeep = D·(1-|A|) - W'` where `W'` is the `m ≠ 0` part of the wide-arc integral.
Since `D = Θ(n log log² n)`, the statement `Jdeep = o(n)` is precisely the
**main-term matching** `W' = D + o(n)` — the classical singular-series computation.
Nothing smaller suffices.

Two useful exact reformulations, both immediate from
`plainPolynomial_sq_dilated_expand` evaluated at `t = a₀/q`:

```text
∑_{a,a',j,k} c(a)c(a')Λ(j)Λ(k) · e((a j + a' k) a₀/q)
  = S_{τ₁}(a₀/q)² ,                                   (pointwise expansion)

∑_{quad} coeff · c_q(a j + a' k - n)
  = ∑_{a₀ ∈ (range q), (a₀,q)=1} e(-n a₀/q) · S_{τ₁}(a₀/q)² ,
```

so

```text
W = ∫_{A} S² e(-n·) = ∑_{q ≤ Q₁} ∑_{a₀, (a₀,q)=1}
      e(-n a₀/q) S_{τ₁}(a₀/q)² · sin(2π·(…))/(π·(…))
```

i.e. `W` is the arc integral, and matching it against `D` requires the
**major-arc approximation of `S_{τ₁}(a₀/q)`** —
`S_{τ₁}(a₀/q) ≈ (1/q) ∑_{r mod q} e(r a₀/q) · v(0)`-type, with `v` the archimedean
transform.  That needs the distribution of `τ₁ = c * Λ` in residue classes, i.e. the
`c`-weighted version of Bombieri–Vinogradov (the verified `w`-version is
`frontier_medcore_bv_band` + `frontier_spatial_lowmod_model_match`).

### Consequence for the plan

* Do **not** try to bound `D`.  The only viable route is:
  1. major-arc model for `S_{τ₁}(a₀/q)` (needs the `c`-weighted BV / Siegel–Walfisz);
  2. sum the model over `q ≤ Q₁` to get `W_model`;
  3. show `W_model = D + o(n)` (the singular series identity).

* Everything up to the model is now verified (30 milestones): the exact split, the
  kernel, the sinc sum, and the reformulation above.

* The cheapest next concrete lemma is the second displayed identity
  (`∑_{quad} coeff · c_q(m) = ∑_{a₀} e(-n a₀/q) S_{τ₁}(a₀/q)²`), which is a finite
  sum interchange using `plainPolynomial_sq_dilated_expand` at `t = a₀/q`.

## Milestone 31: the expansion summed over sample points

```lean
sum_plainPolynomial_sq_phase_eq_quad (n) (T : Finset ℝ) :
  ∑_{x ∈ T} S_{τ₁}(x)² e(-n x)
    = ∑_{x ∈ T} ∑_{a,a'} (c a · c a') ∑_{j,k} (Λ j · Λ k) · e((a j + a' k - n)·x)
```

Immediate from `plainPolynomial_sq_dilated_expand` (`Finset.sum_congr`).

### The remaining reordering (and the robust recipe)

The form needed for `W` has the `x`-sum **innermost** (it comes from `sincSum`),
while the formula above has it outermost.  The reordering

```text
∑_a ∑_a' ∑_j ∑_k ( coeff · ∑_x e(m x) )  =  ∑_x ∑_a ∑_a' ∑_j ∑_k ( coeff · e(m x) )
```

is a four-fold `Finset.sum_comm`.  `rw [Finset.sum_comm]` always rewrites the
*outermost* pair, so it cannot be used naively.  Two robust ways:

1. **`conv` descent**:
   ```lean
   conv_lhs => enter [2, a, 2, a', 2, j, 2, k]; rw [Finset.sum_comm]
   ```
   (repeat, descending to the innermost pair each time), or
2. **state the target with the `x`-sum outermost from the start** — i.e. prove the
   `W`-aggregation using `sum_plainPolynomial_sq_phase_eq_quad` and only later pull
   `∑_x` back inside with `Finset.mul_sum` at the innermost level (which is a
   local algebraic identity, `c * ∑ = ∑ c *`).

Route 2 is likely the cleanest: the `S_{τ₁}(a₀/q)²` form is exactly what the
major-arc model wants to approximate, so keeping the `a₀`-sum outermost is natural.

### Dossier

31 verified milestones, 2040 lines, no `sorry`, branch `research/b1b1-arcsplit`.

## Milestones 32-33: sinc as an arc integral; local coordinates

### The correction to the route-2 plan

Route 2 asked for

```text
W = ∑_q ∑_{a₀} e(-n a₀/q) · S(a₀/q)² · sinc(...)
```

That is **not** a valid identity: the sinc amplitude `sin(2πmρ)/(πm)` depends on the
frequency `m`, so it cannot be pulled out of the quadruple sum as a constant.  The
correct statement is that the sinc *is* an arc integral:

```lean
sineFactor_eq_arcIntegral (n q a m) (hm : m ≠ 0) :
  sineFactor n m q a = ∫ t in arcSet n q a, phase (m·t)          -- M32

sincSum_eq_sum_arcIntegral (n m) (hm : m ≠ 0) :
  sincSum n m = ∑_{q ≤ Q₁} ∑_{a<q,(a,q)=1} ∫_{arcSet n q a} phase (m·t)
```

so the frequency dependence stays inside.  Everything below uses that.

### Milestone 32: `Jdeep` as `D` minus arc integrals

```lean
deepIntegral_eq_diagonal_sub_arc_sum (n) :
  Jdeep n = diagonalSum n
    − ∑_{q ≤ Q₁} ∑_{a ∈ (range(q+1)),(a,q)=1}
        ∫₀¹ 1_{arcSet n q a} · S² · e(−n·)
```

(clipped arcs, the `integral_wideSet_eq_sum` normal form).

Then the **unclipping**: the `q = 1` arcs `0/1`, `1/1` stick out of `(0,1]`, but for a
`1`-periodic integrand the two clipped pieces recombine into the single full ball
`arcSet n 1 0`, and for `q ≥ 2` the numerator `a = q` is never coprime.  Hence

```lean
sum_arcSet_clipped_eq_sum_arcSet (n) (hQ : 1 ≤ cutoffB n) {f} (hf : Continuous f)
    (hper : ∀ u, f (u+1) = f u) (hint) (hρ0) (hρ1) :
  ∑_{q ∈ Icc 1 Q₁} ∑_{a ∈ (range(q+1)),(a,q)=1} ∫₀¹ 1_{arcSet n q a} f
    = ∑_{q ∈ Icc 1 Q₁} ∑_{a ∈ (range q),(a,q)=1} ∫_{arcSet n q a} f
```

with the `(range q)` family — exactly the `sincSum` index family.  Supporting lemmas:

```lean
plainPolynomial_add_one      -- S is 1-periodic
periodic_deepIntegrand       -- S²·e(−n·) is 1-periodic
integral_boundary_arcs_periodic  -- boundary pieces = full ball, any periodic f
arcSet_one_zero_eq_Icc
integral_arcSet_one_zero_gen / integral_arcSet_one_one_gen
sum_arcSet_one_gen           -- the q = 1 pair = ∫_{−ρ₁}^{ρ₁}
integral_arcSet_indicator_of_inside_gen
filter_range_succ_coprime    -- (range(q+1)) ∩ coprime = (range q) ∩ coprime for q ≥ 2
```

Result:

```lean
deepIntegral_eq_diagonal_sub_periodic_arc_sum (n) (hn) (hQ) (hρ0) (hρ1) (hint) :
  Jdeep n = D n − ∑_{q ≤ Q₁} ∑_{a<q,(a,q)=1} ∫_{arcSet n q a} S² e(−n·)
```

### Milestone 33: local coordinates on one arc

```lean
integral_arcSet_shift (n q a) :
  ∫_{arcSet n q a} S² e(−n·)
    = e(−n·a/q) · ∫_{−ρ_q}^{ρ_q} S(a/q+β)² e(−nβ) dβ        (ρ_q = H/(qn))
```

and therefore

```lean
deepIntegral_eq_diagonal_sub_shifted_arc_sum (n) (hn) (hQ) (hρ0) (hρ1) (hint) :
  Jdeep n = D n − ∑_{q ≤ Q₁} ∑_{a<q,(a,q)=1} e(−n·a/q) ·
      ∫_{−ρ_q}^{ρ_q} S(a/q+β)² e(−nβ) dβ
```

This is the **correct** form of the requested `W` identity, and the interface for the
major-arc approximation: `S(a/q+β)` is now a one-variable object on a short
archimedean interval.

### Dossier

33 verified milestones, 2336 lines, no `sorry`, branch `research/b1b1-arcsplit`.

---

## Cross-cell note: which matrix cells the `b1-b4` template can reach

*Strategy note (no Lean content). Live-board check, catalogue revision `970850fd`:
999 published / 939 accepted / 60 open.*

The whole `b1-b4` / `b4-b4` engine pivots on one number, `maximumStep`
(`L_goldbach_frontier_type2_b1_b4.lean`):

```lean
def wave (u l r : ℕ) (t : ℝ) : ℂ := ∑ h ∈ Ioc l r, phase ((u*h:ℕ)*t)   -- unweighted
def highAtoms (n) := Icc 1 (cutoffU n) ×ˢ Ioc (cutoffU n) (cutoffB n)   -- (d, cofactor)
def atomStep (atom) := atom.1 * atom.2                                  -- d · (m/a)
def atomWeight (atom) := (-(μ atom.1 : ℂ)) * (Λ atom.2 : ℂ)             -- Λ on the cofactor
def maximumStep (n) := cutoffU n * cutoffB n                            -- n^(19/48)
```

`wave` is **unweighted**, so the `Λ`-weighted factor must sit in the atom.
`upperBandWeight` attaches `Λ` to the *cofactor* `r = m/a`, hence the atom step is
`d·(m/a)` and the far-field (`offWave`/Young) budget is

```text
‖F‖₂ ‖G‖₂  ≲  √n · maximumStep · W ,      W = sup_u ∑_{step = u} |weight| ≤ n^o(1) ,
```

i.e. `√n` times the largest atom step. The template therefore works exactly when
the **cofactor** is at most `n^(1/3)`:

```text
√n · n^(1/16) · n^(1/3)  =  n^(43/48)  =  o(n) .
```

`τ₄` is the only band with a bounded cofactor (`a > n^(2/3) ⟹ m/a < n^(1/3)`).
Cell by cell, with `U = n^(1/16)`, `C` = cofactor cap of the expanded side and
`M = U·C`:

| cell | expanded side | `C` | `M` | far budget `√n·M` | board |
|---|---|---|---|---|---|
| b1-b4 | τ₄ | `n^(1/3)` | `n^(19/48)` | `n^(43/48)` | ACCEPTED |
| b2-b4 | τ₄ | `n^(1/3)` | `n^(19/48)` | `n^(43/48)` | ACCEPTED |
| b3-b4 | τ₄ | `n^(1/3)` | `n^(19/48)` | `n^(43/48)` | ACCEPTED |
| b4-b4 | τ₄ | `n^(1/3)` | `n^(19/48)` | `n^(43/48)` | ACCEPTED |
| b1-b1 | τ₁ | `n^(15/16)` | `n` | `n^(3/2)` | **open (this task)** |
| b1-b2 | τ₁ / τ₂ | `n^(15/16)` / `n^(3/4)` | `n` / `n^(13/16)` | `n^(3/2)` / `n^(21/16)` | open, claimed |
| b1-b3 | τ₁ / τ₃ | `n^(15/16)` / `n^(2/3)` | `n` / `n^(35/48)` | `n^(3/2)` / `n^(59/48)` | open, claimed |
| b2-b2 | τ₂ | `n^(3/4)` | `n^(13/16)` | `n^(21/16)` | **open** |
| b2-b3 | τ₂ / τ₃ | `n^(3/4)` / `n^(2/3)` | `n^(13/16)` / `n^(35/48)` | `n^(21/16)` / `n^(59/48)` | **open** |
| b3-b3-parity | τ₃ | `n^(2/3)` | `n^(35/48)` | `n^(59/48)` | **open** |

**The four accepted cells are exactly the four with cofactor `≤ n^(1/3)`.** Every
open cell misses the far budget by a positive power of `n`, on *both* sides, so
moving from b1-b1 to b2-b2 / b2-b3 buys nothing: the long-cofactor mechanism is
what is missing, not the choice of band. This is the parameter-arithmetic form of
the Milestone 11 finding (`τ₁`'s waves are not concentrated on the grid).

Also worth recording for the claim bookkeeping: on revision `970850fd` the
remaining open cells of this track are b1-b1, b1-b2, b1-b3, b2-b2, b2-b3,
b3-b3-parity; `desk.assignments` shows b1-b2 and b1-b3 as `working` under other
handles, so they are not claimable.

### What a port would still need: `low_band_progressions`

`upperBandWeight` has a strict `lower < a` but **no upper bound on `a`**, while the
catalogue's `τ_k` also requires `a ≤ B_k`. The low-band atom expansion is therefore
a separate identity (a `bandWeight` with the extra `a ≤ B`):

```lean
/-- Low-band atom expansion: `Λ` on the cofactor, `μ` on the short divisor.
The `k` range is the point: `a = d·k ≤ B`. -/
theorem low_band_progressions (limit cutoff lower B : ℕ) (hB : B ≤ limit) :
  ∑ m ∈ range (limit+1),
      (∑ a ∈ m.divisors.filter (fun a => lower < a ∧ a ≤ B ∧ cutoff < m / a),
          (∑ d ∈ a.divisors.filter (fun d => cutoff < d), w d) * c (m / a)) * phase m
    = ∑ b ∈ Ioc cutoff (limit / lower), ∑ d ∈ Icc 1 cutoff,
        (-w d) * c b *
          ∑ k ∈ Ioc (lower / d) (min (limit / (d * b)) (B / d)), phase (d * b * k)
```

The Möbius cancellation `∑_{d|a} w d = 0` for `a > 1` trades the large divisors
`d > cutoff` for the small ones `d ≤ cutoff` at the cost of a sign. Instantiations:
`(lower, B, cutoff) = (U, B₁, U)` for τ₁, `(B₁, B₂, U)` for τ₂, `(B₂, B₃, U)` for τ₃.

This lemma is *necessary* for any port, but it does **not** remove the obstruction
above: it constrains `a = d·k`, not the cofactor `m/a`.

### Independent check: the frequency-side budget is also too large

The alternative `K(h)` route (`Jdeep = ∑_h d(h) K(h)`, dispersion in the frequency
variable) cannot close by Cauchy–Schwarz either. With
`d(h) = ∑_{m+m'=n+h} τ₁(m) τ₁(m')`:

```text
∑_h |d(h)|²  =  ∫₀¹ |S_{τ₁}|⁴  ≥  (∫₀¹ |S_{τ₁}|²)²  =  (∑_m |τ₁(m)|²)² .
```

The `a = a'` diagonal contributes
`∑_a |c(a)|² ∑_{p ≤ n/a} Λ(p)² ≈ n log n · ∑_{a ∈ (U,B₁]} |c(a)|²/a`. For prime
`a ∈ (U,B₁]` one has `c(a) = −1`, and `∑_{U<p≤B₁} 1/p ≈ log 4` is a positive
constant, so `∑_m |τ₁(m)|² ≈ n log n · Θ(1)` and

```text
‖d‖₂ ‖K‖₂  ≥  (∑_m |τ₁(m)|²) · |K(0)|  ≈  n log n  >  n ,
```

because `K(0) = 1 − |wideArcs| ≥ 1/2`. So the method's own error budget exceeds
`εn` no matter how sharp the Ramanujan or kernel bounds are made; the signed
cancellation `D − W` has to be used in the space domain (Milestones 10–11), not in
the frequency domain.

## Milestone 34: upstream merge (`1fe24b28`) and why the "local density" triangle inequality cannot close b1-b1

### Merge

`goldback-work` was fast-forwarded `1133b2d2 → 1fe24b28` (32 commits).  The dossier
re-checks clean against the merged tree (2336 lines, no `sorry`, 1m40s).

The merge brings a **new, fully proved route**, `selberg-large-sieve-and-power-saving`.
All six of its modules are sorry-free and axiom-free on `main`:

| module | lines | content |
|---|---|---|
| `Conjectures.Goldbach.SelbergSharpLargeSieve` | 1382 | sharp large sieve: `∑_{i<M}‖∑_{k≤N} a k e(k x_i)‖² ≤ (N + max 1 (2/δ)) ∑‖a k‖²` for points `δ`-separated mod 1 |
| `Conjectures.Goldbach.UnconditionalMinorFiveSixths` | 3517 | `‖S_n(w,t)‖ ≤ n^(5/6+ε)` outside `wideArcs` |
| `Conjectures.Goldbach.DeepThreeQuartersFromFareyError` | 679 | Friedlander–Goldston error ⇒ 3/4 bound |
| `Conjectures.Goldbach.ThreeQuartersExceptionalDirichletWindows` | 632 | exceptional Dirichlet windows |
| `Conjectures.Goldbach.ThreeQuartersModelSqrtExceptions` | 2095 | conditional circle model ⇒ `X^(1/2+ε)` Goldbach exceptions |
| `Conjectures.Goldbach.DeepThreeQuartersExceptionalZeroCriterion` | 6599 | equivalence with the correction-only form |

Consequences for this port:

* `L_goldbach_finite_large_sieve` (the weak single-modulus `ZMod Q` version in
  `goldback-artifacts`) is **obsolete** — the sharp Selberg form with separation is
  on `main` and strictly stronger.  Do not add the old file.
* The only remaining open target of that route is
  `L-goldbach-frontier-deep-three-quarters-saving` itself.

### The quantitative obstruction to "local density absolute convergence"

Proposed route: bound `|Jdeep| ≤ ∑_q |A_q| · |weight − limit density|`.  Two problems.

**(1) There is no limit density in `q`.**  From `arcKernel_eq_neg_sincSum`,

```text
W = ∑_{q ≤ Q₁} ∑_{quads} coeff · c_q(m) · sin(2π m ρ_q)/(π m),    ρ_q = H/(q n) .
```

For fixed `m ≠ 0`, `sin(2π m ρ_q)/(π m) → 0` as `n → ∞` because `ρ_q → 0`.  So every
`q`-term tends to `0`; the sum over `q ≤ n^(1/3)` takes its value entirely from the
range `|m − n| ≲ 1/ρ_q = q n / H`, not from convergence of local densities in `q`.

**(2) The triangle inequality is off by `n^(1/3)`.**  By Milestone 33,

```text
Jdeep = D − ∑_{q ≤ Q₁} ∑_{a₀,(a₀,q)=1} e(−n a₀/q) ∫_{−ρ_q}^{ρ_q} S(a₀/q+β)² e(−nβ) dβ ,
```

and `∫_{arc}|S|² ≈ n/φ(q)` (the `|β| ≤ ρ_q` window integrates the `n` frequencies),
so for one modulus

```text
∑_{a₀} |A_q|  ≈  φ(q) · n/φ(q)  =  n ,
hence   ∑_{q ≤ Q₁} |A_q|  ≈  n · Q₁  =  n^(4/3) .
```

But the target is `|∑_q A_q| ≤ ε n`, and `∑_q A_q = D + O(εn) = Θ(n)`.  So the
`q`-sum has to cancel from `n^(4/3)` down to `n`: a factor `n^(1/3)`.  Any bound of the
form `|Jdeep| ≤ ∑_q |·| · |·|` is therefore *structurally* too lossy, no matter how
sharp the per-`q` estimate.  This is the quantitative form of Milestone 11.

**(3) A sup-norm route is also too lossy.**  `|Jdeep| ≤ ∫_{Aᶜ}|S|²`, and
`‖S‖₂² = ∑|τ₁|² ≈ n log⁴ n`, so `∫_{Aᶜ}|S|² ≤ ‖S‖_∞(Aᶜ) · n^(1/2) log² n`.  To get
`o(n)` one needs `‖S‖_∞(Aᶜ) ≲ n^(1/2−δ)`.  The newly merged 5/6 bound gives
`n^(4/3)`; even the open 3/4 bound gives `n^(5/4)`.  **Neither suffices**, and the
`1/2` threshold is exactly "major arcs up to `√n`".

### Where that leaves the port

`b1-b1` is a **signed main-term identity** (`W = D + o(n)`), not a smallness statement.
Every verified tool — `sincSum`, arc geometry, large sieve, 5/6 bound — is an
absolute-value or mean-square instrument, and each one provably loses at least
`n^(1/3)` (or `n^(1/4)` in the sup route) more than the budget `εn` allows.  The
dossier therefore stands as the exact reduction plus a proof that the available
method classes cannot finish it.

## Milestone 35: the exact position of b1-b1 in the upstream reduction chain

This is the last substantive finding of the port.  It supersedes the framing of
Milestone 34 (which said "no Type-II instrument exists"): the sharper statement is
that the upstream chain is **already assembled** and b1-b1 is literally one of six
missing cells in it.

### 35.1 Type-I is done, twice

**(a) Upstream, verified.**
`lean/PEqualNP/Outside/L_goldbach_frontier_vaughan_type1_elimination.lean`
(1569 lines, no `sorry`, on `main`):

```lean
theorem PEqualNP.Outside.L_goldbach_frontier_vaughan_type1_elimination :
  … ‖Jdeep n Λ Λ − Jdeep n (typeII n) (typeII n)‖ ≤ 60 * Z ,
        Z = (n:ℝ)^(23/24) * (Real.log n)^2  =  o(n)
```

So the whole `Λ × Λ` deep-minor problem reduces to the **Type-II coefficient**
with a sublinear error `n^(23/24) log² n`.

**(b) Local machinery.**
`goldback-vinogradov/research/vinogradov-local/` (`type1.lean`, `type1_bound.lean`
≈ 230 KB, `assembly.lean`, `separated_large_sieve.lean`, …).  Its own README records
the conclusion verbatim:

> For `U = n^(1/16)`, `C = O(log n)`, this is `o(n)` without any prime-distribution
> input.  **The remaining hard part is therefore the Type-II range, not the low
> Type-I terms.**

Support bound `‖∑_{k≤N} low U f k · E(k t)‖ ≤ (U+1)·C`; residue refinement
`‖S₂(a/q+β)‖ ≤ 4 q log n (1 + log q)` for `q ≥ 2U`; third-term fibre reindexing
`∑_{d,e≤U} … ≤ log(U²)·2q·2(1+log q)`.

Note: that directory is being actively edited by another session (mtime same day);
this port does not touch it.

### 35.2 `τ₁` **is** Vaughan's Type-II coefficient, band-truncated

```lean
-- upstream  typeII_coefficient (U m)
∑ a ∈ m.divisors.filter (U < a ∧ U < m/a),
    (∑ d ∈ a.divisors.filter (U < d), μ d) * Λ (m/a)

-- catalogue τ₁
∑ a ∈ m.divisors.filter (U < a ∧ a ≤ B₁ ∧ U < m/a),
    (∑ d ∈ a.divisors.filter (U < d), μ d) * Λ (m/a)
```

The two are **identical except for the extra `a ≤ B₁`**.  Hence `τ₁, τ₂, τ₃, τ₄` are
the band-splits of Vaughan's Type-II coefficient:

```text
τ₁ : a ∈ (U,  B₁] = (n^(1/16), n^(1/4)]
τ₂ : a ∈ (B₁, B₂] = (n^(1/4),  n^(1/3)]
τ₃ : a ∈ (B₂, B₃] = (n^(1/3),  n^(2/3)]
τ₄ : a ∈ (B₃, n/U] = (n^(2/3), n/U]
typeII = τ₁ + τ₂ + τ₃ + τ₄ .
```

### 35.3 The assembly theorem: ten cells

`lean/PEqualNP/Outside/L_goldbach_frontier_type2_matrix_bridge.lean` (58 lines,
no `sorry`) proves, from the following hypotheses,

```lean
intro hswap htype ⟨N₀,hsplit⟩ h11 h12 h14 h44 h22 h24 h13 h23 h34 h33 e he
```

that `‖deepMinor n‖ ≤ e * n`.  Reading the hypothesis list:

```text
Jdeep(Λ,Λ) = o(n)
  ← hswap + htype            swap + Type-I elimination      PROVED
  ← hsplit : typeII = τ₁+τ₂+τ₃+τ₄                          PROVED
  ← all ten cells (i,j)                                    ← the gap
```

The symmetric 4×4 matrix has exactly ten independent cells, and the hypothesis list
contains exactly those ten: `h11 h12 h13 h14 h22 h23 h24 h33 h34 h44`.  The budget is
split as `e/18` per hypothesis.

Board status (catalogue revision `970850fd`):

| cell | task | status |
|---|---|---|
| h11 | `…-type2-b1-b1` | **open**, `challenge_only`, 914 |
| h12 | `…-type2-b1-b2` | open, claimed by another handle |
| h13 | `…-type2-b1-b3` | open, claimed by another handle |
| h22 | `…-type2-b2-b2` | open, `challenge_only`, 914 |
| h23 | `…-type2-b2-b3` | open, `challenge_only`, 914 |
| h33 | `…-type2-b3-b3-parity` | open, `challenge_only`, 914 |
| h14 | `…-type2-b1-b4` | **proved** |
| h24 | `…-type2-b2-b4` | **proved** |
| h34 | `…-type2-b3-b4` | **proved** |
| h44 | `…-type2-b4-b4` | **proved** |

**Four of ten are proved, and they are exactly the `τ₄` column** — the short-cofactor
column (`a > n^(2/3) ⇒ m/a < n^(1/3)`), which is the only regime the far/near engine
reaches.  The six open cells all have long cofactors.

### 35.4 Why a naive port of the Type-I budget fails

Type-I elimination gives `n^(23/24)`.  For `τ₁` one would have to sum the same
estimate over the short divisors `a ∈ (U, B₁]`, with
`∑_{a≤B₁} |c(a)| ≤ ∑_{a≤B₁} τ(a) ≍ n^(1/4) log n`.  That gives

```text
n^(23/24) · n^(1/4)  =  n^(29/24) ,
```

i.e. **`n^(5/24)` over budget**.  (Estimate, not a verified statement.)  The `a`-sum
must therefore be treated *jointly* with Vaughan's `d, e` — which is precisely the
missing Type-II instrument.

### 35.5 Verdict

* b1-b1 is **not** an isolated problem.  It is cell `h11` of the ten-cell
  decomposition of `Jdeep(Λ,Λ) = o(n)`, and that conclusion is exactly the
  binary-Goldbach-type asymptotic for the log-weighted prime sum.
* All glue is verified: swap, Type-I elimination, `typeII = Στᵢ`, matrix assembly.
* The only open content is the six long-cofactor cells.  Every method available to
  this port fails on them by a quantified margin (Milestones 11, 34, and 35.4).
* Therefore: **no clear path to b1-b1 with the current toolset**; no PR can be
  opened; this dossier (exact reduction + quantified impossibilities + the position
  of the cell in the upstream chain) is the deliverable.

## Milestone 36: correction — the `d,e` joint treatment *does* exist, and it draws the gap at `n^(2/5)`

M34 claimed "there is no Type-II / Bombieri–Vinogradov instrument for the `τ` family
anywhere in the tree".  **That is wrong.**  There is a complete, verified Vaughan
Type-II bilinear engine.  Retracting it.

### 36.1 What exists

`lean/PEqualNP/Outside/L_goldbach_bulk_density_one.lean`
(10 406 lines, no `sorry`, on `main`; main theorem
`PEqualNP.Outside.L_goldbach_bulk_density_one`).  The Type-II machinery sits in
`OAI.Problem337.Vaughan`:

| theorem | content |
|---|---|
| `typeII_eq_hyperbola` | joint `d,e` parametrisation: `∑_{k≤N} (typeIICoefficient U * longPart V Λ) k · w k = ∑_{d·e≤N, d>U, e>V} typeIICoefficient U d · Λ e · w (d·e)` |
| `typeII_eq_sum_dyadic_blocks` | splits the hyperbolic region into dyadic blocks |
| `norm_typeII_le_dyadic_log_budget` | assembles per-block bounds with a `log` budget |
| `norm_bilinear_sq_le`, `norm_bilinear_sq_le_energy` | bilinear Cauchy–Schwarz on the `d,e` pair |
| `near_rational_hyperbolic_bilinear_sq_le` | the joint square bound at a near-rational phase: `‖∑_{m∈[L,U]} c m ∑_{n∈t} b n · column θ X n m‖² ≤ (∑‖c m‖²)·((2N/q+1)(2(U+1−L)+4q(1+log 2q)))·(∑‖b n‖²)` |
| `typeIIBlock_sq_le_raw / _normalized / _uniform` | per-block, uniform in the block |
| `optimized_typeIIBlock_bound` | per-block optimised |
| **`optimized_typeII_bound`** | `‖∑‖ ≤ 54·(1+log 2N)^4 · (N/√q + N^(4/5) + √(Nq))` for `|θ−a/q| ≤ 1/q²`, `q ≤ N`, `N^(2/5) ≥ 2` |

with

```lean
def optimizedCutoff (X : ℝ) : ℕ := ⌊X ^ (2/5 : ℝ)⌋₊
def approximationEnvelope (X q : ℝ) : ℝ := X/Real.sqrt q + X^(4/5:ℝ) + Real.sqrt (X*q)
```

So the engine covers the Type-II range **`d, e > N^(2/5)`**, and the envelope is the
classical `N/√q + N^(4/5) + √(Nq)`.

### 36.2 The precise coverage, and hence the gap

Vaughan's verified coverage in this tree is

```text
Type-I   : one factor ≤ U = n^(1/16)        -- type1_elimination, n^(23/24) error
Type-II  : both factors > n^(2/5)           -- optimized_typeII_bound
gap      : U < factor ≤ n^(2/5)             -- nothing
```

`U = ⌊n^(1/16)⌋` is literally the `U` in the task statements
(`vaughan_type1_elimination`, line 1500; `type1_cut_parameters` line 1150).

Cell by cell:

| band | range | vs Vaughan |
|---|---|---|
| τ₁ | `(n^(1/16), n^(1/4)]` | **entirely in the gap** |
| τ₂ | `(n^(1/4), n^(1/3)]` | **entirely in the gap** |
| τ₃ | `(n^(1/3), n^(2/3)]` | straddles `n^(2/5)`; `(n^(2/5), n^(2/3)]` covered |
| τ₄ | `(n^(2/3), n/U]` | fully in the Type-II range |

**This is the sharp reason why the four `-b4` cells are proved and the six others are
open**: the `τ₄` column is the only one whose divisor band lies entirely in a
Vaughan-covered range.  b1-b1 (`τ₁ × τ₁`) is entirely inside the classical
**Vaughan gap** `(n^(1/16), n^(2/5))`.

### 36.3 What this changes and what it does not

* **Changes:** the sentence in M34 "no Type-II instrument exists" is retracted.
  The correct statement is "the Type-II instrument exists but stops at `n^(2/5)`,
  and b1-b1's band `(n^(1/16), n^(1/4)]` is below it".
* **Does not change:** the verdict.  b1-b1 still has no available path.  Pushing
  `optimized_typeII_bound` from `N^(2/5)` down to `N^(1/4)` is a Type-II estimate at
  level `n^(1/4)` with one factor unbounded — i.e. exactly the Bombieri–Vinogradov
  strength input that is not formalized anywhere, and the `n^(5/24)` shortfall of
  §35.4 is the same obstruction seen from the Type-I side.
* The `a`-sum over `(n^(1/16), n^(1/4)]` in §35.4 is now interpretable precisely: it
  is *trying to push Vaughan's Type-II estimate down into the gap*, which is why the
  triangle inequality over `a` overruns by `n^(5/24)`.

### 36.4 Revised one-line summary

```text
最先进的已验证 Vaughan 覆盖 = {某因子 ≤ n^(1/16)} ∪ {两因子均 > n^(2/5)}
b1-b1 的除数带 (n^(1/16), n^(1/4)] 整段落在缺口里。
```

That, not "no instrument", is the reason b1-b1 is open for this port.

### 36.5 Correction to §36.2: τ₃ is *not* "half covered"

The §36.2 row for τ₃ ("straddles `n^(2/5)`; `(n^(2/5), n^(2/3)]` covered") is
**imprecise** and should not be used as a plan.  Two reasons.

**(i) Vaughan's Type-II condition is on *both* factors, not on the divisor alone.**
`optimized_typeII_bound` applies to `typeIICoefficient U' * longPart U' Λ` with
`U' = optimizedCutoff N = ⌊N^(2/5)⌋`, i.e. it needs

```text
a > N^(2/5)   AND   m/a > N^(2/5)      (hence m > N^(4/5)).
```

For τ₃ the divisor is `a ∈ (n^(1/3), n^(2/3)]` but the cofactor is only
`m/a ∈ (n^(1/16), n^(2/3)]`.  So the genuinely covered sub-region is

```text
{ a > n^(2/5)  ∧  m/a > n^(2/5) }  ⊆  { m > n^(4/5) } ,
```

which is much smaller than "the right half of the divisor band".  In particular the
whole piece with `m/a ≤ n^(2/5)` is outside Vaughan.

**(ii) τ₃ is a bounded band, not a `typeIICoefficient`.**  The verified coefficient has
only a *lower* bound `a > U'`; τ₃ also requires `a ≤ B₃ = n^(2/3)`.  Since
`a > n^(2/3)` and `m/a > n^(1/16)` is compatible with `m ≤ n`
(`n^(2/3+1/16) = n^(35/48) < n`), the truncation is not empty and has to be removed
separately, e.g. by writing τ₃ as a combination of `typeIICoefficient` at different
cutoffs plus the two boundary regions `{a > B₃}` and `{U < m/a ≤ B₂}`.  That bookkeeping
is routine; it does not change the budget.

> **⊘ RETRACTED — see M41.1.**  The support value in this paragraph is arithmetically
> wrong: `B₃·n^(2/5) = n^(2/3+2/5) = n^(16/15) > n`, so the support bound is **vacuous** and
> the small-cofactor piece is **full-range**.  The sentence "Piece (ii) is supported on
> `m ≤ n^(13/15)`" and the mass estimate after it must not be used.  The correct table is in
> M41.2.

**Consequence.**  b3-b3-parity is *not* tryable in the sense "we can close it".  What it
does support is a **partial reduction**: the sub-region
`a > n^(2/5) ∧ m/a > n^(2/5)` can be discharged by `optimized_typeII_bound`, leaving
(i) the gap band `a ∈ (n^(1/3), n^(2/5))` and (ii) the small-cofactor region
`m/a ≤ n^(2/5)`.  Piece (ii) is supported on `m ≤ B₃·n^(2/5) = n^(13/15)`, whose total
coefficient mass is `≈ n^(13/15) log² n` (estimate:
`∑_{a∈(B₂,B₃]} τ(a)/a ≈ (1/6) log² n`), so it is *small* as a mass but still needs a
bilinear `L²` handle because `Jdeep` is a product of two such sums.

So: no new path; the correct statement is "τ₃ has a Vaughan-covered sub-region, and two
named residual regions, neither of which is covered".

## Milestone 37: the local-count identity is verified

```lean
def ramanujanPhase (q : ℕ) (m : ℝ) : ℂ :=
  ∑ a₀ ∈ (Finset.range q).filter (fun a₀ => Nat.Coprime a₀ q), phase (m * (a₀/q))

theorem sum_comm_outer5 {α} [AddCommMonoid α] … :
  ∑_{x∈s} ∑_{y∈t} ∑_{y'∈t'} ∑_{z∈u y} ∑_{w∈v y'} f x y y' z w
    = ∑_{y∈t} ∑_{y'∈t'} ∑_{z∈u y} ∑_{w∈v y'} ∑_{x∈s} f x y y' z w

theorem quad_sum_ramanujan (n q : ℕ) :
  ∑_{a ∈ I₁} ∑_{a' ∈ I₁} (c a · c a') · ∑_{j ∈ I₂ a} ∑_{k ∈ I₂ a'} (Λ j · Λ k) ·
      ramanujanPhase q (a j + a' k − n)
    = ∑_{a₀ ∈ (range q), (a₀,q)=1} S_{τ₁}(a₀/q)² · e(−n a₀/q)
```

Two implementation notes worth keeping:

* `ramanujanPhase` is stated with a **real** frequency `m : ℝ`, deliberately.  The
  frequency produced by `plainPolynomial_sq_dilated_expand` is
  `(((a*j:ℕ):ℝ) + ((a'*k:ℕ):ℝ) - (n:ℝ))`; using `ℤ` here forces a cast rewrite in every
  single term.  With `ℝ` the two sides match syntactically and the proof is
  `simp only [ramanujanPhase, Finset.mul_sum]` followed by one `symm`.
* `sum_comm_outer5` is proved by four `Finset.sum_comm` rewrites interleaved with three
  `Finset.sum_congr` descents — `rw [Finset.sum_comm]` always rewrites the *outermost*
  pair, so the descent is mandatory.  It replaces the failed `conv_rhs` attempt of
  Milestone 31.

Content: `D` is the `q = ∞` local count, and the `q`-th term of the `sincSum` layer is
the finite-modulus local count.  This closes the bookkeeping of the "local density"
picture; the estimate that would use it is the one shown impossible in M34/M36.

Dossier: 2336 → 2409 lines, no `sorry`, 36 verified milestones.

## Milestone 38: the τ₃ "Vaughan-covered sub-region" is not reachable by instantiation

§36.5 proposed discharging the sub-region `a > n^(2/5) ∧ m/a > n^(2/5)` of `τ₃` with
`optimized_typeII_bound`.  Reading the interface shows this is **not** an instantiation.

### 38.1 Good news: the two cutoffs are separate

```lean
theorem norm_typeII_le_dyadic_log_budget (N U V : ℕ) (w : ℕ → ℂ) (B : ℝ)
    (hB0 : 0 ≤ B)
    (hB : ∀ j < Nat.log 2 N + 1, ‖typeIIBlock N U V j w‖ ≤ B) :
    ‖weightedSum (Ioc 0 N) w (typeIICoefficient U * longPart V Λ)‖
      ≤ (1 + Real.log N / Real.log 2) * B
```

So the Möbius cutoff `U` and the cofactor cutoff `V` are independent, and
`typeII_eq_hyperbola (N U V w)` / `typeII_eq_sum_dyadic_blocks` are stated for general
`U, V`.  For `τ₃` the natural pair would be `U = ⌊n^(1/16)⌋` (its Möbius truncation) and
`V = ⌊n^(2/5)⌋` (the cofactor floor).

### 38.2 Bad news: the block estimate is only proved at `U = V = N^(2/5)`

The single hypothesis `hB` is what carries all the analysis, and the only proved
supplier is

```lean
theorem optimized_typeIIBlock_bound (θ a q …) (N j …) :
    ‖typeIIBlock N (optimizedCutoff N) (optimizedCutoff N) j (phase …)‖ ≤ …
```

i.e. `U = V = ⌊N^(2/5)⌋`, with no `U, V` parameters at all.  Moreover
`typeIIBlock N U V j` is indexed by `VaughanDyadic.shell U N j`, so a *smaller* `U`
makes the block strictly larger and the bound strictly weaker.  Running the engine at
`U = ⌊n^(1/3)⌋` (τ₃'s divisor floor) or at `U = ⌊n^(1/16)⌋` requires **re-proving the
block-level Type-II estimate below `N^(2/5)`** — which is exactly "push Vaughan into the
gap", the same missing analysis as §35.4 / §36.3.

So the τ₃ sub-band reduction is not a bounded piece of formalisation; it is blocked at
the same place as b1-b1 itself.  The only part that *is* small is the purely
combinatorial band-split (`Finset.sum_filter` / `filter_filter`), i.e. definition
unfolding, which the platform's task rules explicitly refuse to count as a task.

### 38.3 Consequence

Nothing in the open cells of the Type-II matrix is reachable from the verified toolset.
The dossier is closed here:

```text
b1b1_port.lean  2409 lines, 36 verified milestones, no sorry
README.md       M1-M38
```

The durable value is: (i) the exact reduction chain `Jdeep = D − W` down to local
coordinates, in four independent normal forms (M29-M33); (ii) the local-count identity
(M37); (iii) quantified impossibilities for every method class available (M11, M34,
M36, M38); (iv) the position of b1-b1 as cell `h11` of the ten-cell `matrix_bridge`
(M35).

## Milestone 39: the two *mechanical* gaps of §38 are closed

§38 said "the block-level Type-II estimate must be reproved below `N^(2/5)`".  **That was
wrong.**  The block estimate is already stated for arbitrary cutoffs.  What is actually
needed is (i) a budget conversion that does not assume `U ≥ N^(2/5)`, and (ii) a divisor
*window* parameter.  Both are now verified.

### 39.1 The block estimate was already general

```lean
-- OAI.Problem337.Vaughan
theorem typeIIBlock_sq_le_uniform (θ a q) (hq) (hcop) (happrox) (N U V j) (hqN) (hU) (hV) :
  ‖typeIIBlock N U V j (fun k => phase (θ*k))‖^2
    ≤ 32 * N * (typeIILogScale N)^6 * (N/q + N/U + N/V + q)
```

`U` and `V` are free parameters; nothing forces `U = N^(2/5)`.  The `2/5` enters only
one step later.

### 39.2 The budget, with free cutoffs

```lean
theorem cutoff_squared_budget_general (X q C U V R : ℝ)
    (hX : 1 ≤ X) (hq : 0 < q) (hC : 0 ≤ C) (hU : 0 < U) (hV : 0 < V)
    (hbound : R^2 ≤ C * X * (1 + log (2X))^6 * (X/q + X/U + X/V + q)) :
  R ≤ √C * (1 + log (2X))^3 * (X/√q + X/√U + X/√V + √(X q))
```

`optimizedCutoff_squared_budget` is the special case `U = V = ⌊X^(2/5)⌋`, where
`X/√U = X^(4/5)`.  The identity that pins `2/5` is

```text
X · (X/U)  ≤  (X^(4/5))²  =  X^(8/5)      ⟺      U ≥ X^(2/5) .
```

For `U = X^(1/16)` the `U`-term is `X^(31/16)` against `X^(8/5)`: the loss is exactly
`X^(27/80)`.  The block scale becomes `X^(31/32) log³` and the summed scale
`X^(31/32) log⁴ = o(X)` — **the budget still closes**, so nothing analytic is lost here.

Instantiation (imports `PEqualNP.Outside.L_goldbach_bulk_density_one`):

```lean
theorem typeIIBlock_norm_le_general (θ a q) (hq) (hcop) (happrox) (N U V j)
    (hqN) (hU : 0 < U) (hV : 0 < V) (hN : 1 ≤ N) :
  ‖typeIIBlock N U V j (fun k => phase (θ*k))‖
    ≤ √32 * (1 + log (2N))^3 * (N/√q + N/√U + N/√V + √(N q))
```

### 39.3 The divisor window

The verified coefficient has *no upper bound* on the divisor `a`, and its Möbius cutoff
is tied to the same number:

```text
typeIICoefficient U m  = ∑_{a|m, m/a>U} (∑_{d|a, d>U} μ d) · Λ(m/a)
```

while `τ₃` needs `a ∈ (B₂, B₃]`.  The window is split off as a difference of half-lines:

```lean
/-- Möbius cutoff `U`, cofactor cutoff `V`, divisor only constrained by `a > L`. -/
def halfLineTypeII (U V L : ℕ) : ℕ → ℝ
/-- additionally `a ≤ H`. -/
def windowTypeII (U V L H : ℕ) : ℕ → ℝ
def cutoffB3 (n : ℕ) : ℕ := ⌊n^(2/3)⌋            -- B₃ (B₂ is the module's cutoffB)

theorem windowTypeII_eq_sub (U V L H m) (hLH : L ≤ H) :
  windowTypeII U V L H m = halfLineTypeII U V L m - halfLineTypeII U V H m

def tauThree (n : ℕ) : ℕ → ℝ := windowTypeII (U n) (U n) (B₂ n) (B₃ n)
theorem tauThree_apply (n m) :            -- exactly the catalogue's τ₃ display
  tauThree n m
    = ∑ a ∈ (Nat.divisors m).filter (B₂ < a ∧ a ≤ B₃ ∧ U < m/a), c_U(a) · Λ(m/a)
theorem tauThree_eq_sub (n m) (h : B₂ ≤ B₃) :
  tauThree n m = halfLineTypeII (U) (U) B₂ m - halfLineTypeII (U) (U) B₃ m
```

and the support statement behind §36.5(ii):

```lean
theorem le_mul_of_cofactor_le (m a H V₀) (ha : a ∣ m) (haH : a ≤ H) (hcof : m/a ≤ V₀) :
  m ≤ H * V₀
```

> **⊘ RETRACTED — see M41.1.**  `H · V₀ = n^(2/3+2/5) = n^(16/15) > n`, so this
> instantiation puts *no* restriction on `m`; the small-cofactor part of `τ₃` is full-range.
> The lemma `le_mul_of_cofactor_le` is correct — only this instantiation (`H = B₃`,
> `V₀ = n^(2/5)`) is not.  Correct table: M41.2.  (The trick *does* work for `τ₁` and `τ₂`.)

Two implementation notes:

* `windowTypeII_eq_sub` originally used `Finset.sum_sdiff`; in this Mathlib the
  statement does not have the `∑_{s₁\s₂} = ∑_{s₁} - ∑_{s₂}` orientation.  The working
  proof goes through `Finset.sum_filter` and `Finset.sum_sub_distrib`, reducing the
  identity to a pointwise `if`-case split on `L < a`, `V < m/a`, `a ≤ H`.
* `cutoff_squared_budget_general` needs `1 ≤ X`, not `0 < X`: `log (2X) ≥ 0` is used.

### 39.4 Correction to §38

**§38 is superseded.**  The correct statement of the remaining gap is now only §3 of the
three-way split:

| # | gap | status |
|---|---|---|
| 1 | budget with free cutoffs | **closed** (`cutoff_squared_budget_general`, `typeIIBlock_norm_le_general`) |
| 2 | divisor window parameter | **closed** (`windowTypeII`, `tauThree_eq_sub`) |
| 3 | the cofactor pieces falling out of the window difference, and the gap band `a ∈ (n^(1/3), n^(2/5))` | **open** |

So the τ₃ reduction now needs only: (a) a *sum* version of §39.2–39.3 (interchange of
the window difference with `weightedSum`), and (b) an estimate for the residual
cofactor range — item 3, which is the analytic input.

Dossier: 2578 lines (imports `L_goldbach_bulk_density_one`), 121 verified declarations (90 theorems, 22 defs, 9 lemmas),
no `sorry`.

## Milestone 40: Cauchy–Schwarz for the deep-minor pair integral

Both residual estimates of the `τ₃` reduction reduce to one inequality: the deep-minor
bilinear integral is bounded by the product of the two `L²` masses.  Verified:

```lean
theorem norm_phase (x : ℝ) : ‖phase x‖ = 1

/-- Cauchy–Schwarz for a product integral on a set inside `(0,1]`. -/
theorem norm_setIntegral_mul_le_sqrt {E : Set ℝ} (hE : MeasurableSet E)
    (hEsub : E ⊆ Set.Ioc (0:ℝ) 1) {f g : ℝ → ℂ} (Cf Cg : ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hfb : ∀ t, ‖f t‖ ≤ Cf) (hgb : ∀ t, ‖g t‖ ≤ Cg) :
  ‖∫ t in E, f t * g t‖
    ≤ √(∫ t in E, ‖f t‖²) * √(∫ t in E, ‖g t‖²)

/-- **Cross term**: `|Jdeep(u,v)| ≤ ‖S_u‖₂ ‖S_v‖₂`. -/
theorem norm_deepCross_le_sqrt {E} (hE) (hEsub) (n) (u v) (Cu Cv) (hu) (hv) :
  ‖∫ t in E, S_u t * S_v t * phase (-(n:ℝ)*t)‖
    ≤ √(∫ t in E, ‖S_u t‖²) * √(∫ t in E, ‖S_v t‖²)

/-- **Self term**: `|Jdeep(u,u)| ≤ ‖S_u‖₂²`. -/
theorem norm_deepSelf_le {E} (hE) (hEsub) (n) (u) (Cu) (hu) :
  ‖∫ t in E, S_u t * S_u t * phase (-(n:ℝ)*t)‖ ≤ ∫ t in E, ‖S_u t‖²
```

> **⊘ RETRACTED — see M41.1.**  Everything in this block up to the end of M40 is invalid:
> `B₃·n^(2/5) = n^(16/15) > n`, so the `τ₃` residual is **full-range**, its `L²` mass is
> `≈ ∑|τ₃|² ≈ n log²n`, and none of the four conclusions below (`‖S_res‖₂² = o(n)`,
> `|Jdeep(res,res)| = o(n)`, `|Jdeep(main,res)| = o(n)`,
> `Jdeep(τ₃,τ₃) = Jdeep(main,main) + o(n)`) follows.  The two Cauchy–Schwarz lemmas
> themselves are correct and general; only this application is not.  Do not build on the
> "outcome B" reduction.

Combined with the support lemma of M39 (`le_mul_of_cofactor_le`), the `τ₃` residual is
handled as follows: the residual (`a ≤ n^(2/5)` or `m/a ≤ n^(2/5)`) is supported on
`m ≤ B₃·n^(2/5) = n^(13/15)` **[INVALID: 16/15]**, so

```text
‖S_res‖₂² = ∑_{m ≤ n^(13/15)} |τ_res(m)|² = n^(13/15+o(1)) = o(n)
‖S_res‖₂  = n^(13/30+o(1))
```

and then

```text
|Jdeep(res,res)| ≤ ‖S_res‖₂²                    = o(n)
|Jdeep(main,res)| ≤ ‖S_τ₃‖₂ ‖S_res‖₂ = n^(14/15+o(1)) = o(n)
```

so `Jdeep(τ₃,τ₃) = Jdeep(main,main) + o(n)`.  **This is the reduction of outcome B** in the
outcome table; it is a reduction, not the task.

Landmines recorded:

* In this file `μ` is the Möbius arithmetic function (via
  `open scoped ArithmeticFunction.Moebius`), so `(μ := …)` cannot be used as a named
  argument — `integral_mul_norm_le_Lp_mul_Lq μ` parses `μ` as the Möbius function.
  Workaround: state the `MemLp` hypotheses with `ENNReal.ofReal 2` so the measure is
  inferred, and pass no `μ`.
* `Real.rpow_natCast`/`Real.rpow_two`: `integral_mul_norm_le_Lp_mul_Lq` produces
  `x ^ (2 : ℝ)` (real power), while the natural statement uses `x ^ 2`.  `Real.rpow_two`
  is the rewrite; `simp only [Real.rpow_natCast]` makes no progress on the literal.
* `(μ := …)` aside, `∫ t in E, ‖g t‖ ^ 2` prints beta-reduced but `rw` inside
  `Filter.Eventually.of_forall (fun t => ·)` sees `(fun t => …) t`; use
  `simp only [hnorm t]` rather than `rw`.
* `Jdeep`'s integrand is `(S_u * S_v) * phase`, while the general lemma yields
  `S_u * (S_v * phase)`; the bridge is one `integral_congr_ae` with `simp only [mul_assoc]`.

Dossier: 2578 -> 2680 lines, 126 verified declarations (95 theorems, 22 defs, 9 lemmas), no `sorry`.

## Milestone 41 (branch `research/b1b1-exponent-fix`): exponent correction + the `τ₁` peeling

This branch exists because M36.5 and M40 contain an arithmetic error that invalidates
their conclusions.  It does **not** rewrite those sections; it corrects them here.

### 41.1 The error

Both sections assert

```text
B₃ · n^(2/5) = n^(13/15)
```

Exact arithmetic: `2/3 + 2/5 = 10/15 + 6/15 = **16/15**`.  Since `16/15 > 1`, the bound
`m ≤ B₃ · n^(2/5)` is **weaker than `m ≤ n`**, i.e. vacuous.

The Lean lemmas are fine — `le_mul_of_cofactor_le` (M39) really does prove `m ≤ H · V₀`,
and M40's Cauchy–Schwarz lemmas are correct and general.  What is wrong is the
*instantiation* `H = B₃ = n^(2/3)`, `V₀ = n^(2/5)`.

**Consequently the following are NOT established** (they appear in M36.5 and M40):

```text
‖S_res‖₂² = n^(13/15+o(1)) = o(n)                    ✗
|Jdeep(res,res)| = o(n)                              ✗
|Jdeep(main,res)| ≤ n^(14/15+o(1)) = o(n)            ✗
Jdeep(τ₃,τ₃) = Jdeep(main,main) + o(n)               ✗
```

The `τ₃` residual is full-range, so its `L²` mass is `≈ ∑|τ₃|² ≈ n log²n`, not `o(n)`.

### 41.2 The correct table

Support of the low-cofactor part (`m/a ≤ V`) is `m ≤ H_i · V`.  With `V = n^(2/5)`:

| cell | divisor upper bound `H_i` | `H_i · V` | short support? |
|---|---|---|---|
| **τ₁** | `B₁ = n^(1/4)` | **`n^(13/20)`** | **yes** |
| **τ₂** | `B₂ = n^(1/3)` | **`n^(11/15)`** | **yes** |
| τ₃ | `B₃ = n^(2/3)` | `n^(16/15)` | no (vacuous) |
| τ₄ | `n/U = n^(15/16)` | `n^(107/80)` | no (vacuous) |

**The trick works for `τ₁` and `τ₂` and fails for `τ₃`** — the opposite of what M40 says.
The reason is structural: the support bound needs `H_i · V < n`, and `τ₃`'s divisor band
reaches `n^(2/3)`, which is already too high.

For `τ₃` the only short piece is `m/a ≤ n^(1/3−δ)` (giving `m ≤ n^(1−δ)`); the rest of the
cofactor interval, and the whole gap band `a ∈ (n^(1/3), n^(2/5))`, are full-range:
`n^(2/5) · n^(2/3) = n^(16/15)`.

### 41.3 What is verified here: the `τ₁` peeling

```lean
def lowBandCoefficientBot (n V : ℕ) : ℕ → ℝ   -- τ₁ with m/a ≤ V
def lowBandCoefficientTop (n V : ℕ) : ℕ → ℝ   -- τ₁ with V < m/a

theorem lowBandCoefficient_eq_bot_add_top (n V m) :
  lowBandCoefficient (U n) (B₁ n) m = Bot n V m + Top n V m

theorem lowBandCoefficientBot_eq_zero (n V m) (hm : B₁ n * V < m) : Bot n V m = 0

theorem lowBandCoefficientBot_abs_le (n V m) {T} (hT) (hc) :
  ‖(Bot n V m : ℂ)‖ ≤ T * Real.log m

theorem integral_plainPolynomial_norm_sq (n) (a : ℕ → ℂ) :
  ∫₀¹ ‖plainPolynomial n a t‖² = ∑_{m ≤ n} ‖a m‖²

theorem sum_bot_norm_sq_localize (n V) (hV : B₁ n * V ≤ n) :
  ∑_{m ≤ n} ‖Bot n V m‖² = ∑_{m ≤ B₁ n * V} ‖Bot n V m‖²

/-- **The peeling bound.** -/
theorem integral_bot_norm_sq_le (n V) (hV : B₁ n * V ≤ n) {T} (hT) (hc) :
  ∫₀¹ ‖S_{Bot n V}‖² ≤ T² * (B₁ n * V + 1) * (Real.log n)²
```

So the low-cofactor part's `L²` mass is bounded by an **explicit** quantity, and by M40's
`norm_deepSelf_le` / `norm_deepCross_le_sqrt` its self term and its cross term with `τ₁`
are controlled by it.

### 41.4 The two regimes for `V`

The bound is `T² · (B₁ V + 1) · log²n`, parametric in the coefficient bound `T`:

| choice of `T` | condition for `o(n)` | admissible `V` |
|---|---|---|
| crude `T ≤ B₁ = n^(1/4)` (from `abs_lowMoebiusWeight_le` + `a.divisors.card ≤ a`) | `B₁³ V = o(n)` | `V = n^(1/4 − δ)` |
| divisor bound `T = n^o(1)` | `B₁ V = o(n)` | **`V = n^(3/4 − δ)`** |

The second regime is the interesting one: it peels off everything with cofactor
`≤ n^(3/4−δ)`, leaving

```text
a ∈ (n^(1/16), n^(1/4)] ,   m/a > n^(3/4−δ) .
```

Since `Λ` is supported on prime powers, `m/a > n^(3/4−δ)` forces `m/a` to be essentially a
**prime**.  So `b1-b1` reduces to a "small divisor × large prime" Type-I object.

**Not yet formalized:** the instantiation `T ≤ B₁` (needs `a.divisors.card ≤ a`), and the
divisor bound `T = n^o(1)`.  The verified lemma is parametric in `T`, so both are one
instantiation away.

### 41.5 Status of the two questions

* **Is `h33` reachable?**  No.  Its residual is full-range (§41.2), the sup route is
  uniformly dead (`|Jdeep| ≲ N²/U` needs `U = ω(N)`), and one-sidedness only gives
  `Re Jdeep ≥ −∫_{Aᶜ}(Im T)²` with `T = S·e(−nt/2)`, still against a total `≈ n log²n`.
* **Can the `τ₃` cofactor interval + gap band be resolved?**  Not by support/Cauchy–Schwarz.
  Only `m/a ≤ n^(1/3−δ)` is short.  The rest needs a new minor-arc estimate.

Dossier on this branch: 2840 lines, no `sorry`.

## Milestone 42: both instantiations of the peeling bound

M41.4 listed two unformalised steps.  One is done; the other is replaced by a **free**
stronger regime, and the original "divisor bound" target is shown to be the only one that
needs new mathematics.

### 42.1 `T ≤ B₁` — done

```lean
theorem lowMoebiusWeight_abs_le_lowCut (n a : ℕ) (ha : a ≤ lowCut n) :
  |lowMoebiusWeight (cutoffU n) a| ≤ (lowCut n : ℝ)      -- card_divisors_le_self

theorem integral_bot_norm_sq_le_lowCut (n V : ℕ) (hV : lowCut n * V ≤ n) :
  ∫₀¹ ‖S_{Bot n V}‖²
    ≤ (B₁ n)² * (B₁ n · V + 1) * (log n)²
```

Scale: `B₁²·B₁·V = n^(1/2)·n^(1/4)·V = n^(3/4)V`, so `V = o(n^(1/4))` suffices.

### 42.2 The "divisor bound" step: `T` bounds the **coefficient**, not `d(m)`

M41.4 asked for `T = n^o(1)` from a divisor bound on `m ≤ B₁V`.  That is not what the
lemma needs.  Reading `lowBandCoefficientBot_abs_le`:

```lean
(hc : ∀ a, cutoffU n < a → a ≤ lowCut n → |lowMoebiusWeight (cutoffU n) a| ≤ T)
```

`T` bounds `c_U(a) = ∑_{U<d|a} μ(d)`, and by `lowMoebiusWeight_eq_neg_small`
(`c_U(a) = −∑_{d|a, d≤U} μ(d)` for `a > 1` — Möbius cancellation) we get **for free**

```lean
theorem lowMoebiusWeight_abs_le_cutoffU (U a : ℕ) (ha : 1 < a) :
  |lowMoebiusWeight U a| ≤ (U : ℝ)          -- ≤ #{d | a : d ≤ U} ≤ U

theorem integral_bot_norm_sq_le_cutoffU (n V : ℕ) (hV) (hU : 1 ≤ cutoffU n) :
  ∫₀¹ ‖S_{Bot n V}‖² ≤ (U n)² * (B₁ n · V + 1) * (log n)²
```

Scale: `U²·B₁·V = n^(1/8)·n^(1/4)·V = n^(3/8)V`, so **`V = o(n^(5/8))` suffices** —
strictly better than 42.1, and unconditional.

### 42.3 The three regimes

| `T` bound on `c_U(a)` | source | total scale | admissible `V` |
|---|---|---|---|
| `B₁ = n^(1/4)` | `card_divisors_le_self` | `n^(3/4)V` | `V = n^(1/4−δ)` |
| **`U = n^(1/16)`** | **Möbius cancellation (free)** | **`n^(3/8)V`** | **`V = n^(5/8−δ)`** |
| `n^ε` | divisor bound `d(n) = n^o(1)` | `n^(1/4+2ε)V` | `V = n^(3/4−2ε)` |

The free bound is `min(U, 2√a) = U` for `a ≤ B₁ = n^(1/4)` (paired divisors give
`#{d | a : d ≤ U} ≤ 2√a = n^(1/8) > n^(1/16)`), so `U` is the best **elementary** value.

### 42.4 What remains for the third regime

`V = n^(3/4−δ)` needs `max_{a ≤ n^(1/4)} d(a) = n^o(1)`, i.e.

```lean
∀ ε > 0, ∃ N, ∀ m ≥ N, (m.divisors.card : ℝ) ≤ (m : ℝ) ^ ε
```

**This is not in Mathlib.**  Grepping `Mathlib` for `divisors.card` gives only
`card_divisors_le_self : #n.divisors ≤ n` and `card_divisors` (the factorization product);
there is no `n^o(1)` bound, and no `2^{ω(n)}`-versus-`n` asymptotics.  Building it needs:
`Nat.card_divisors` (exists) + `∏_{p|n} p ∣ n` (exists, `prod_primeFactors_dvd`) +
`∏ p^{e_p} = n` + the `e+1 ≤ C_δ p^{δe}` estimate + absorbing `C_δ^{ω(n)}`.  That is a
standalone 200+ line formalisation and is **not** attempted here.

So the peeling is now verified in the two elementary regimes; the third is a clean,
well-scoped open formalisation target rather than an unknown.

Dossier: 2840 -> 2907 lines, no `sorry`.

## Milestone 43: towards `d(n) = n^o(1)` — step 1 of 3

Target (the third peeling regime, `V = n^(3/4−δ)`):

```lean
∀ ε > 0, ∃ N, ∀ m ≥ N, (m.divisors.card : ℝ) ≤ (m : ℝ) ^ ε
```

Not in Mathlib.  Plan, in three steps:

1. **exponent-vs-prime-power** (this milestone, done);
2. product assembly: `d(n) ≤ C_δ^(ω n) · n^δ`;
3. the `ω`-saving: `ω(n) ≤ ε' log n` eventually, from `(ω n)! ≤ n`.

### 43.1 Step 1 — verified

```lean
theorem add_one_le_rpow_mul (δ : ℝ) (hδ : 0 < δ) (p : ℕ) (hp : 2 ≤ p)
    (e : ℕ) (he : 1 ≤ e) :
  (e : ℝ) + 1 ≤ (2 / (δ * Real.log 2)) * (p : ℝ) ^ (δ * (e : ℝ))
```

Proof chain (all in Lean):

```text
2^δ = exp(δ log 2) ≥ 1 + δ log 2                    -- Real.rpow_def_of_pos, Real.add_one_le_exp
p^δ ≥ 2^δ                                          -- Real.rpow_le_rpow
(1 + δ log2)^e ≤ (p^δ)^e                            -- Bernoulli: one_add_mul_le_pow
(2/(δ log2))·(1 + e δ log2) = 2/(δ log2) + 2e ≥ e+1
p^(δ e) = (p^δ)^e                                   -- Real.rpow_mul, rpow_natCast
```

So `C_δ := 2/(δ log 2)` is an explicit, usable constant.

### 43.2 What steps 2 and 3 still need

* Step 2: `Nat.card_divisors` (exists: `#n.divisors = ∏_{p ∈ n.primeFactors}(n.factorization p + 1)`),
  then `∏ (e+1) ≤ ∏ C_δ p^(δ e) = C_δ^(ω n) · (∏ p^e)^δ = C_δ^(ω n) · n^δ`, using
  `Nat.prod_factorization_pow_eq_self` (exists) and `∏ x_i^δ = (∏ x_i)^δ` for `x_i ≥ 0`
  (elementary induction with `Real.mul_rpow`).  Estimated ~80 lines.
* Step 3: `ω! ≤ n` (the product of `ω` distinct primes is at least `ω!`), then
  `ω log ω ≲ log n`, giving `ω ≤ 2 log n / log log n`, hence `C_δ^ω ≤ n^(ε−δ)` eventually.
  Needs `Nat.factorial` growth estimates and `Real.log`/`log log` manipulation;
  estimated ~150–250 lines.

Neither step needs new mathematics; both are length.  Step 1 is the only part with a
genuine choice of constant.

Dossier: 2907 -> 2970 lines, no `sorry`.

## Milestone 44: `d(n) = n^o(1)` — step 2 of 3 done

Per the PR constraint (one Lean file, ≤ 2 MiB; the file is 152 KiB) everything goes into
`b1b1_port.lean` rather than a second module that would have to be inlined later.

### 44.1 Verified

```lean
/-- `∏ (x i)^δ = (∏ x i)^δ` for nonnegative factors. -/
theorem prod_rpow_eq_rpow_prod …

/-- Product monotonicity for nonnegative real factors.
    (`MulLeftMono ℝ` does *not* hold, so `Finset.prod_le_prod` is unusable here.) -/
theorem prod_le_prod_nonneg …

/-- **`d(n) ≤ C_δ^(ω n) · n^δ`** with `C_δ = 2/(δ log 2)`. -/
theorem card_divisors_le_pow_mul_rpow (n : ℕ) (δ : ℝ) (hδ : 0 < δ) (hn : 0 < n) :
  (n.divisors.card : ℝ) ≤ (2 / (δ * Real.log 2)) ^ n.primeFactors.card * (n : ℝ) ^ δ
```

Assembly: `Nat.card_divisors` ⟹ `d(n) = ∏_{p ∈ primeFactors}(e_p+1)`; step 1 applies
factorwise; `∏ p^(δ e_p) = (∏ p^e_p)^δ = n^δ` via `prod_rpow_eq_rpow_prod`,
`Nat.prod_factorization_pow_eq_self`, `Real.rpow_mul`, `Real.rpow_natCast`.

### 44.2 Landmines recorded

* `Finset.prod_le_prod` needs `[MulLeftMono N]`, which **fails for `ℝ`** (negatives).
  There is no `prod_le_prod_of_nonneg` in this Mathlib; `prod_le_prod_nonneg` above is
  the replacement (induction + `mul_le_mul`).
* `Nat.prod_factorization_pow_eq_self (hn : n ≠ 0) : n.factorization.prod (· ^ ·) = n`;
  to use it on `∏ p ∈ n.primeFactors, …` rewrite with
  `← Nat.prod_factorization_eq_prod_primeFactors` first.
* `rw [← hnat]` where `hnat : ∏ … = n` will also rewrite occurrences of `n` *inside*
  `n.primeFactors`.  Cast the ℕ identity to `ℝ` instead and `push_cast` it.
* `↑(e + 1)` (ℕ addition, then cast) versus `↑e + 1` (real addition) needs `push_cast`
  before applying step 1.

### 44.3 Step 3 remains — and why it is not short

Step 2 leaves `d(n) ≤ C_δ^ω · n^δ`.  For `d(n) ≤ n^ε` one needs
`C_δ^ω ≤ n^(ε−δ)`, i.e. `ω(n) log C_δ ≤ (ε−δ) log n`.

* `ω(n) ≤ log₂ n` (trivial) gives `ω log C_δ ≤ (log C_δ/log 2) log n`, and
  `log C_δ/log 2 ≤ ε/2` forces `δ ≥ 4/(ε log 2)·2^{−ε/2} → ∞` as `ε → 0`.  **Insufficient.**
* A `√(log n)` bound on `ω` would suffice, but is **false** in general; the truth is
  `ω(n) ≤ (1+o(1)) log n / log log n`, and the elementary route is
  `n ≥ ∏_{p|n} p ≥ ∏_{i≤ω}(i+1) = (ω+1)!`, whence `ω log ω ≲ log n`.

So step 3 needs `Nat.factorial` growth bounds plus `Real.log`/`Real.log ∘ Real.log`
manipulation: ~150–250 lines, no new mathematics.  The three ingredients are:

```text
(A)  ∏_{i<ω}(i+1) = ω! ≤ ∏_{p ∈ primeFactors} p ≤ n
(B)  ω! ≥ (ω/2)^(ω/2)          -- discard the small half of the factors
(C)  ω ≤ ε' log n when ω ≥ K(ε') and ε' log 2 · log(K/2) ≥ 2
```

Dossier: 2956 -> 3034 lines, no `sorry`.  (127 theorems, 24 defs, 9 lemmas.)

## Milestone 45: `d(n) = n^o(1)` — **complete**, and without any `log log`

M43 listed three steps and estimated 150–250 lines for step 3 (`ω(n)` saving via `ω! ≤ n`).
**Step 3 turned out to be unnecessary.**  There is a split that avoids `ω` entirely.

### 45.1 The idea

For a prime `p ≥ 2^(1/δ)`,

```text
e + 1 ≤ 2^e ≤ p^(δ e)          -- no constant at all, because 2 ≤ p^δ.
```

So only the primes **below** `2^(1/δ)` — at most `⌈2^(1/δ)⌉` of them, since they lie in
`Finset.range ⌈2^(1/δ)⌉` — carry the constant `C_δ = 2/(δ log 2)`.  Splitting
`n.primeFactors` into `small` (`p < ⌈2^(1/δ)⌉`) and `large`:

```text
∏_{small}(e+1) ≤ C_δ^(#small) · ∏_{small} p^(δ e) ≤ C_δ^(⌈2^(1/δ)⌉) · n^δ
∏_{large}(e+1) ≤ ∏_{large} p^(δ e)                ≤ n^δ
```

hence `d(n) ≤ C_δ^(⌈2^(1/δ)⌉) · n^(2δ)`.  **No `ω(n)`, no `log log`, no `ω!`.**

### 45.2 Verified

```lean
theorem add_one_le_two_pow (e : ℕ) : e + 1 ≤ 2 ^ e
theorem one_le_prod_of_one_le' …            -- 1 ≤ ∏ f for real f ≥ 1
theorem add_one_le_rpow_of_large (δ) (hδ) (p) (hp : 2^(1/δ) ≤ p) (e) :
  (e:ℝ) + 1 ≤ p^(δ e)
theorem card_divisors_le_const_mul_rpow (n) (δ) (hδ) (hn : 0 < n) :
  (n.divisors.card : ℝ) ≤
    (max (2/(δ log 2)) 1) ^ (Nat.ceil (2^(1/δ))) * n^(2δ)
/-- **`d(n) = n^o(1)`** -/
theorem card_divisors_le_rpow_eventually (ε : ℝ) (hε : 0 < ε) :
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n.divisors.card : ℝ) ≤ (n : ℝ) ^ ε
```

The constant is explicit: `B_δ = (max (2/(δ log 2)) 1)^(⌈2^(1/δ)⌉)`, and the threshold is
`N = ⌈B_(ε/4)^(2/ε)⌉ + 1` (using `δ = ε/4` so that `2δ = ε/2` leaves room for `B ≤ n^(ε/2)`).

### 45.3 Consequences for the peeling

`integral_bot_norm_sq_le` is now instantiable at `T = n^ε`:

```text
∫₀¹ ‖S_{Bot n V}‖²  ≤  T² · (B₁ V + 1) · log²n  =  n^(1/4 + 2ε) V · log²n
```

so `V = n^(3/4 − 2ε − δ')` gives `o(n)` — **the third regime of the M42 table**, and the
strongest the peeling can be.  The remaining formal step is to plug
`card_divisors_le_rpow_eventually` into `lowMoebiusWeight_abs_le`'s hypothesis `hc`
(`|c_U(a)| ≤ d(a) ≤ a^(4ε)` for `a ≤ B₁ = n^(1/4)`), which is now a one-liner in principle.

### 45.4 Landmines (all cost a compile round)

* `Finset.one_le_prod` **also** needs `MulLeftMono ℝ` — replaced by `one_le_prod_of_one_le'`.
* `Nat.lt_two_pow_self` has an implicit argument: `(n := e)`.
* `Real.rpow_le_rpow` unification: the first (nonnegativity) argument fixes `x`, so it must be
  `0 ≤ B^(2/ε)`, not `0 ≤ B`.
* Do not `s.find("  calc (n.divisors.card : ℝ)")` to patch — it matches the *earlier*
  occurrence in M44 and silently deletes the rest of the file.

Dossier: 3034 -> 3258 lines, no `sorry`.  (113 theorems, 24 defs, 12 lemmas.)

## Milestone 46: the third peeling regime is complete

`integral_bot_norm_sq_le`'s coefficient hypothesis is now discharged by the divisor bound.

```lean
theorem integral_bot_norm_sq_le_divisor (n V : ℕ) (hV : lowCut n * V ≤ n)
    {ε : ℝ} (hε : 0 < ε) {N : ℕ}
    (hdiv : ∀ m : ℕ, N ≤ m → (m.divisors.card : ℝ) ≤ (m : ℝ) ^ ε) :
  ∫₀¹ ‖S_{Bot n V}‖²
    ≤ (max (N:ℝ) ((lowCut n : ℝ) ^ ε)) ^ 2 * (B₁·V + 1) * (log n) ^ 2

/-- **Third regime**, no extra hypothesis. -/
theorem integral_bot_norm_sq_le_divisor_bound (n V : ℕ) (hV : lowCut n * V ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
  ∃ N : ℕ, ∫₀¹ ‖S_{Bot n V}‖²
    ≤ (max (N:ℝ) ((lowCut n : ℝ) ^ ε)) ^ 2 * (B₁·V + 1) * (log n) ^ 2
```

Discharge of `hc`: for `a ≥ N`,
`|c_U(a)| ≤ a.divisors.card ≤ a^ε ≤ (B₁ n)^ε`; for `a < N`,
`|c_U(a)| ≤ a.divisors.card ≤ a < N`.  So `T = max N (B₁ n)^ε`.

`max N (B₁ n)^ε` avoids needing `lowCut n ≤ n`, which is why the threshold is `B₁ n` and not `n`.

### The corrected three-regime table (final)

| `T` bound on `c_U(a)` | source | total scale | admissible `V` |
|---|---|---|---|
| `B₁ = n^(1/4)` | `card_divisors_le_self` | `n^(3/4) V` | `n^(1/4−δ)` |
| `U = n^(1/16)` | Möbius cancellation (free) | `n^(3/8) V` | `n^(5/8−δ)` |
| **`n^(ε/4)`** | **divisor bound `d(n)=n^o(1)` (M45)** | **`n^(1/4+ε/2) V`** | **`n^(3/4−ε/2−δ)`** |

So `V = n^(3/4−δ')` for any `δ' > ε/2`: the peeling removes **all cofactors below
`n^(3/4−δ)`**, leaving

```text
a ∈ (n^(1/16), n^(1/4)] ,   m/a > n^(3/4−δ) ,
```

and since `m ≤ n` forces `m/a ≤ n^(15/16)`, the surviving cofactor window is only
`(n^(3/4−δ), n^(15/16)]`.

### What this does and does not give

* **Does**: the `τ₁` low-cofactor part is `L²`-small with an explicit bound, unconditionally.
  Combined with M40 (`norm_deepSelf_le`, `norm_deepCross_le_sqrt`), the self and cross terms
  involving `S_{Bot}` are `o(n)`.
* **Does not**: close b1-b1.  The remaining piece is `Jdeep(τ₁^Top, τ₁^Top)`, whose cofactor
  is `> n^(3/4−δ)` — a full-range signed object, not a short one.  The sign problem is
  untouched.

Dossier: 3258 -> 3297 lines, 115 theorems / 24 defs / 9 lemmas, no `sorry`.

## Milestone 47: the exponent sharpens from `n^(2δ)` to `n^δ`; the peeling ceiling

### 47.1 (a) is right — the product is exact

M45 bounded the two half-products *separately* by `n^δ`, losing a factor `n^δ`.  But

```text
∏_{small} p^(δ e) · ∏_{large} p^(δ e) = ∏_{all} p^(δ e) = n^δ      (exact identity)
```

so keeping the products until the very end gives the sharper bound.  Verified:

```lean
theorem card_divisors_le_const_mul_rpow_pow (n : ℕ) (δ : ℝ) (hδ : 0 < δ) (hn : 0 < n) :
  (n.divisors.card : ℝ) ≤
    (max (2/(δ log 2)) 1) ^ (Nat.ceil (2^(1/δ))) * (n : ℝ) ^ δ        -- was ^(2δ)

theorem card_divisors_le_rpow_eventually_pow (ε : ℝ) (hε : 0 < ε) :
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n.divisors.card : ℝ) ≤ (n : ℝ) ^ ε      -- δ = ε/2, not ε/4
```

`δ = ε/2` now suffices (the threshold is `⌈B_(ε/2)^(2/ε)⌉ + 1` instead of
`⌈B_(ε/4)^(2/ε)⌉ + 1`).  Both earlier versions are kept; the `_pow` ones are the sharp ones.

### 47.2 (b) is right — the peeling has hit its ceiling

`integral_bot_norm_sq_le` carries `hV : lowCut n * V ≤ n`, i.e. `V ≤ n / B₁`.  With
`B₁ = n^(1/4)` this is `V < n^(3/4)`, so `V = n^(3/4−δ)` is **the optimum of this
mechanism**, and M46 already attains it.

Cost/benefit of M43–M46 (≈ 300 lines): `V` moved from `n^(5/8)` to `n^(3/4)`, i.e. `n^(1/8)`.
The divisor bound is a reusable Mathlib-grade lemma, but for b1-b1 the marginal return of
this line is exhausted.  Recorded and closed.

### 47.3 What the next idea is *not*

The proposed prime-power sparsity

```text
#{p^k ≤ n^(15/16) : k ≥ 2} = O(n^(15/32) log n)
```

is **not** `d(n) = n^o(1)`.  It is a *counting* statement over an interval, proved
elementarily (for each `k`, `#{p : p^k ≤ X} ≤ X^(1/k)`, summed over `k ≤ log₂ X`), and it
does not use the divisor bound at all.  Conversely the divisor bound says nothing about how
many perfect powers lie below `X`.

Where `d(n) = n^o(1)` *does* enter that argument is the value bound
`|τ^Top(m)| ≤ d(m)·log m = n^o(1)`, which turns the *count* of surviving integers
(`≤ B₁ · n^(15/32) = n^(23/32)`) into an `L²` bound `n^(23/32+o(1)) = o(n)`.

Mathlib has **no** prime-power counting lemma (only `IsPrimePow` + field-cardinality facts),
so it would be built from scratch — the 50–80 line estimate is right.

Dossier: 3297 -> 3441 lines, 119 theorems / 24 defs / 9 lemmas, no `sorry`.

## Milestone 48: prime-power sparsity

Independent of the divisor bound (see M47.3): a counting statement.

```lean
/-- Every higher power lies in the `biUnion` of the `k`-th power images. -/
theorem higherPower_mem_biUnion (X m : ℕ) (hmX : m ≤ X)
    (hm : ∃ p k : ℕ, Nat.Prime p ∧ 2 ≤ k ∧ m = p ^ k) :
  m ∈ (Finset.Icc 2 (Nat.log 2 X)).biUnion
        (fun k => (Finset.range (Nat.sqrt X + 1)).image (fun p => p ^ k))

/-- **Prime-power sparsity**: at most `(log₂ X + 1)·(√X + 1)` higher powers below `X`. -/
theorem card_biUnion_powers_le (X : ℕ) :
  ((Finset.Icc 2 (Nat.log 2 X)).biUnion
      (fun k => (Finset.range (Nat.sqrt X + 1)).image (fun p => p ^ k))).card
    ≤ (Nat.log 2 X + 1) * (Nat.sqrt X + 1)
```

So `#{p^k ≤ X : p prime, k ≥ 2} = O(√X log X)` — with `X = n^(15/16)` this is
`O(n^(15/32) log n)`, and the surviving `m = a·p^k` with `a ≤ B₁ = n^(1/4)` number at most
`n^(23/32+o(1))`.

### Landmine: unbounded existentials are not decidable

The natural statement `(range (X+1)).filter (fun m => ∃ p k, …)` **does not elaborate**:
`∃ p ∈ s, P p` is `Exists (fun p => p ∈ s ∧ P p)`, an unbounded quantifier over `ℕ`, so
`DecidablePred` fails.  Splitting into (i) a membership lemma for a `biUnion` and (ii) a
cardinality bound on that `biUnion` keeps every quantified statement finite and therefore
decidable.  (A `Set.ncard` restatement of the `filter` form would also work; not needed.)

Also: `Finset.card_Icc` is not the name in this Mathlib — use
`Finset.card_le_card` with `Icc 2 K ⊆ range (K+1)`.

Dossier: 3441 -> 3500 lines, 119 theorems / 24 defs / 9 lemmas, no `sorry`.

## Milestone 49: support size of the higher-prime-power part

M48 counted the higher powers `p^k ≤ X`.  The `τ₁` cut needs `m = a·p^k` with `a ≤ B₁`, so
the relevant count is over products.  Verified:

```lean
/-- Membership: `a·p^k` lies in the finite `biUnion` of `k`-th power images. -/
theorem higherPower_product_mem (B X m a p k : ℕ) (ha : a ≤ B) (hpp : Nat.Prime p)
    (hk2 : 2 ≤ k) (hpk : p ^ k ≤ X) (hm : m = a * p ^ k) :
  m ∈ (Finset.Icc 2 (Nat.log 2 X)).biUnion (fun k' =>
        (Finset.range (B + 1)).biUnion (fun a' =>
          (Finset.range (Nat.sqrt X + 1)).image (fun p' => a' * p' ^ k')))

/-- **Support size**: `≤ (log₂X + 1)(B + 1)(√X + 1)`. -/
theorem card_higherPower_products_le (B X : ℕ) :
  ((Finset.Icc 2 (Nat.log 2 X)).biUnion (fun k =>
      (Finset.range (B + 1)).biUnion (fun a =>
        (Finset.range (Nat.sqrt X + 1)).image (fun p => a * p ^ k)))).card
    ≤ (Nat.log 2 X + 1) * (B + 1) * (Nat.sqrt X + 1)
```

### The arithmetic on the `τ₁` cut

`τ₁^Top`'s higher-prime-power part has `a ∈ (n^(1/16), n^(1/4)]` and cofactor
`m/a = p^k`, `k ≥ 2`, with `n^(3/4−δ) < p^k ≤ n/U = n^(15/16)`.  So `X = n^(15/16)`,
`B = B₁ = n^(1/4)`, and

```text
#support  ≤ (log n) · n^(1/4) · n^(1/2 · 15/16)
          = n^(1/4 + 15/32) · log n
          = n^(23/32) · log n .                                     ← matches the estimate
```

With `|τ₁(m)| ≤ d(m)·log m = n^o(1)` (M45 is exactly where the divisor bound enters), the
`L²` mass of that part is

```text
∑ |τ^hp(m)|²  ≤  #support · sup|τ|²  =  n^(23/32+o(1))  =  o(n) .
```

### What is verified here and what is not

* **Verified**: the counting (both lemmas above).  This is the new content; it needed the
  `biUnion`-instead-of-`filter` trick (M48's decidability landmine) applied twice.
* **Not done**: an actual `τ₁^Top`-higher-power coefficient definition plus the `L²`
  assembly.  That needs a `Finset.filter` over `∃ p k, …`, which is again undecidable, so it
  must be phrased as "supported in the M49 set" — i.e. a support hypothesis, not a
  definition.  It is glue (~30 lines), not mathematics.

### Where this leaves the object

After M42–M49 the surviving part of `τ₁^Top` is

```text
a ∈ (n^(1/16), n^(1/4)] ,   m/a > n^(3/4−δ) ,   m/a a PRIME (not a higher power)
```

— literally "small divisor × large prime".  That is a Type-I object.  The repo's Type-I
machinery (`vinogradov-local/type1_bound.lean`) currently reaches `U = n^(1/16)`; `n^(1/4)`
needs a new residue argument.  So the structural reduction is complete, the analytic input
is not.

Dossier: 3500 -> 3573 lines, 121 theorems / 24 defs / 9 lemmas, no `sorry`.

## Milestone 50 (branch `research/b1b1-h33`): the `h33` / `b3-b3-parity` reduction

The parity cell asks for `Re Jdeep ≥ −εn`.  The reduction turns it into an `L²` statement
about the **imaginary part** of a half-shifted polynomial, with no trigonometry:

```text
S = ∑ τ₃(m) e(mt),   T = S · e(−(n/2)t),   hence T² = S² e(−nt)  (the deep integrand)

Re(T²) = (Re T)² − (Im T)²  ≥  −(Im T)² ,
(Im T)² = (‖T‖² − Re T²)/2                    (pointwise algebra)
∫₀¹‖T‖² = ∫₀¹‖S‖² = ∑ τ₃(m)²                  (Parseval)
Re ∫₀¹T² = D₃                                 (diagonal identity)
```

### Verified

```lean
def tauThreeC (n) : ℕ → ℂ
theorem plainPolynomial_sq_phase_expand_gen (n) (c) (t)     -- general frequency expansion
def diagonalSumOf (n) (c) : ℂ
theorem integral_sq_phase_eq_diagonalOf (n) (c)             -- ∫₀¹ S²e(−n·) = D, any c
def halfShift (n) (t) : ℂ
theorem halfShift_sq / T_sq                                 -- T² = S²e(−n·)
theorem norm_halfShift / im_sq_eq                           -- ‖T‖ = ‖S‖; (Im z)² = (‖z‖²−Re z²)/2
theorem intervalIntegrable_indicator_real
theorem integral_imT_sq_eq (n) (c) :
  ∫₀¹ (Im T)² = (∑‖c m‖² − ∫₀¹ Re(S²e(−n·))) / 2

def deepIntegralThree (n) : ℂ
theorem re_deepIntegral3_ge_neg_im_sq (n) :
  −(∫_{Aᶜ} (Im T)²) ≤ ∫_{Aᶜ} Re(S² e(−n·))
```

So **the `h33` floor is equivalent to an `L²` bound on `Im T`** — a `1`-parameter object
instead of the quadruple sum.  This is the cut worth having if `goldbach` decomposes the
task later.

### Now also verified (the three pieces that were missing)

```lean
theorem im_phase (θ) : (phase θ).im = Real.sin (2 * Real.pi * θ)
theorem imT_eq_sin_sum (n) (c) (hc : ∀ m, (c m).im = 0) (t) :
  (Im T) = ∑_{m ≤ n} c(m).re * Real.sin (2 * Real.pi * ((m:ℝ) − n/2) * t)
theorem intervalIntegral_re_eq (f) (hf : Continuous f) :
  ∫₀¹ (f t).re = (∫₀¹ f t).re
/-- **`∫₀¹(Im T)² = ½(∑τ₃² − D₃)`** -/
theorem integral_imT_sq_eq_diagonal (n) (c) (hc : ∀ m, (c m).im = 0) :
  ∫₀¹ (Im T)² = ((∑_{m ≤ n} (c m).re ^ 2) − (diagonalSumOf n c).re) / 2
```

Note: `integral_re` is **unqualified** (root namespace) in this Mathlib —
`MeasureTheory.integral_re` and `RCLike.integral_re` are both unknown.  `(f x).re` versus
`RCLike.re (f x)` also needs a `rfl`-bridge before the rewrite.

### The antisymmetric-difference form — verified

Using `Finset.sum_range_reflect` (reflection `m ↦ n − m`) and
`sin(2π(n/2 − m)t) = −sin(2π(m − n/2)t)`:

```lean
theorem imT_two_mul_eq (n) (c) (hc : ∀ m, (c m).im = 0) (t) :
  2 * (Im T)
    = ∑ m ∈ Finset.range (n+1),
        ((c m).re - (c (n - m)).re) * Real.sin (2 * Real.pi * ((m:ℝ) - n/2) * t)
```

This is the antisymmetric difference made explicit: the summand
`((c m).re − (c(n−m)).re)·sin(2π(m − n/2)t)` is **symmetric about `m = n/2`**, so for even
`n` the whole thing is twice the `k = 1..n/2` sum of
`((c(n/2+k)).re − (c(n/2−k)).re)·sin(2πkt)`.

Sign check (this cost one compile): reflection gives
`∑ c(m).re·sin(m−n/2) = −∑ c(n−m).re·sin(m−n/2)`, i.e. `hstep` carries a **minus**; the
doubling step is `2Σf = Σf − Σg`, not `Σf + Σg`.

### The last cosmetic step (not done)

The `Icc 1 (n/2)` form needs the symmetric-range split
`∑_{m ≤ 2a} g m = 2∑_{k=1}^{a} g(a+k) + g(a)` (with `g(n−m) = g(m)` and `g(a) = 0`),
i.e. `range (2a+1) = {a} ⊔ {a+k} ⊔ {a−k}`.  Pure `Finset` bookkeeping; the mathematical
content is entirely in `imT_two_mul_eq` above.

### Landmines

* `Complex.sq_abs` does not exist; use `← Complex.normSq_eq_norm_sq` + `Complex.normSq_apply`.
* `indicator_intervalIntegrable` is `ℂ`-valued, so it coerces real-valued functions; wrote
  `intervalIntegrable_indicator_real`.
* `set`-defined functions print as `(fun x => …) x` and `simp only`/`dsimp only` do not always
  beta-reduce; writing the raw lambdas avoids it entirely.
* `Finset.card_Icc` is absent in this Mathlib.

Dossier: 3573 → 3889 lines, no `sorry`.

## Milestone 51: the actual prime-cofactor reduction of `τ₁^Top`

M49 counted products `a·p^k` but left the coefficient-level split and its `L²` estimate
undone.  These are now supplied using only the decidable test `Nat.Prime (m/a)`:

```lean
def lowBandCoefficientTopPrime (n V : ℕ) : ℕ → ℝ
def lowBandCoefficientTopProper (n V : ℕ) : ℕ → ℝ

theorem lowBandCoefficientTop_eq_prime_add_proper (n V m) :
  Top n V m = TopPrime n V m + TopProper n V m

theorem lowBandCoefficientTopProper_abs_le :
  ‖(TopProper n V m : ℂ)‖ ≤ T * Real.log m

theorem lowBandCoefficientTopProper_mem_cover (hmn : m ≤ n)
    (hm : TopProper n V m ≠ 0) :
  m ∈ {a · p^k | a ≤ B₁, p prime, 2 ≤ k, p^k ≤ n}

theorem sum_topProper_norm_sq_le :
  ∑_{m ≤ n} ‖TopProper n V m‖²
    ≤ T² · (log n)² · #(M49 product cover with X = n)

theorem integral_topProper_norm_sq_le_divisor_explicit (ε > 0) :
  ∃ N, ∫₀¹ ‖S_{TopProper}‖²
    ≤ (max N (B₁ n)^ε)² · (log n)²
        · (log₂ n + 1)(B₁ n + 1)(√n + 1)
```

Using `X = n` instead of the sharper `X = n/U` is deliberate: it avoids all cutoff
positivity and natural-division side conditions, and is already sufficient.  The support
count is `O(B₁ √n log n) = O(n^(3/4) log n)`.  Once `N ≤ (B₁ n)^ε`, the displayed `L²`
bound has scale

```text
n^(3/4 + ε/2) · (log n)³ = o(n)       for ε < 1/2 .
```

The M40 Cauchy–Schwarz bounds therefore discard both the proper-power self term and its
cross term with the prime part.  Together with M46's low-cofactor peeling, the only
surviving coefficient is

```text
a ∈ (n^(1/16), n^(1/4)] ,   m/a > V ,   m/a prime ,
```

up to two unconditional `L²`-small errors.  This is the actual "small divisor × large
prime" reduction anticipated in M49, rather than only a support-counting statement.  The
signed deep-minor estimate for that prime-cofactor part remains open; no pointwise,
Parseval, or absolute-value estimate in this dossier closes it.

Dossier: 3889 → 4090 lines, no `sorry`.  The complete file passes `lake env lean` with
Lean 4.36.0 and the locked Mathlib cache at the original 4,000,000-heartbeat limit.

## Milestone 52: the remaining term is a sum of dilated prime sums

The prime-cofactor coefficient now has the exact expansion

```lean
theorem plainPolynomial_topPrime (n V) (hUV : cutoffU n ≤ V) (t) :
  S_{TopPrime n V} t =
    ∑ a ∈ Icc (U+1) B₁, c_U(a) * primeWave a V (n/a) t
```

and, whenever `V ≤ n/a` throughout the divisor band,

```lean
theorem plainPolynomial_topPrime_dilated :
  S_{TopPrime n V} t =
    ∑ a ∈ Icc (U+1) B₁, c_U(a) *
      (primeSum (n/a) (a·t) - primeSum V (a·t)) .
```

The proof reindexes `(m,a) ↔ (a,m/a)` on the finite divisor support.  The hypothesis
`U ≤ V` is necessary: the original coefficient has both lower bounds on its cofactor.
It holds for all intended peeling thresholds.  The second identity is the existing
`primeWave_eq_dilated` applied atom by atom.

This is the endpoint of the structural reduction.  Squaring the displayed sum gives the
actual remaining object: signed, fixed-target correlations of pairs of dilated prime sums.
A pointwise `o(n)` estimate for each `primeSum` is **not** enough for this binary integral;
the absolute-value route still hits the usual `L²` barrier.  Summing the old Type-I estimate
separately over `a` also retains the previously computed `n^(5/24)` excess.  A further step
must therefore be joint in `(a,b)`, or use the fixed-target reciprocal-residue cancellation,
rather than another per-atom pointwise bound.  No such new estimate is claimed here.

Dossier after M52: 4213 lines, no `sorry`; full Lean 4.36.0 check passes at the original
heartbeat limit.

## Milestones 53–54: verified fixed-target and distant-prime reduction

New file: `fixed_target.lean`.  It is deliberately separate from `b1b1_port.lean`:
`Type2FixedTargetReciprocalError` and the b1-b4 module currently duplicate
`DyadicMixedB4Fourier.mode` and related definitions, so Lean rejects importing both.  The
new module imports only the fixed-target library.

**Single-file discipline.**  An earlier draft de-privatised four declarations in
`Type2FixedTargetReciprocalError.lean` (`rowIndices`, `rowCoeff`, `rowIndex`,
`divisor_envelope`).  A proof PR may only *add* the one task file, so that edit has been
reverted and the dependencies handled locally instead:

* `divisor_envelope` is reproved inside `fixed_target.lean` from the **already public**
  `divisorPower 128` (same statement, same proof);
* `rowIndices` / `rowCoeff` / `rowIndex` are plain defs, so the `unfold` step was dropped
  and the following `change` closes the gap by definitional equality.

Verified against `goldback-work`'s **pristine** library (private names intact): compiles
clean.  No existing module is modified.

### 53. Prime-cofactor replacement and prime rows

With the first-band parameters `L = U`, `B = B₁`, the square-root cut satisfies

```lean
topPrime_sqrt_eq_core : topPrime n n.sqrt = core n U U B₁
fullCell_primeCell_error :
  ∃ K > 0, ∀ n ≥ 1, ‖fullCell n - primeCell n‖ ≤ K · n^(124/128)
fullCell_iff_primeCell : smallEven fullCell ↔ smallEven primeCell
primeCell_eq_full_sub_wide : primeCell = fullPrimePairs - widePrimePairs
```

The first error is the library's `transition_power_saving`; the asymptotic conversion to
`smallEven` is proved, not just asserted.

### 54. Close-pair removal and inverse residues

Only the **full-circle** term is restricted to distant pairs; the wide-arc term still
contains all prime pairs.  The first version used `D = B₁`; M56 below strengthens the
current definitions to `D = ⌊n^(2/3)⌋`.  With the original cutoff,

```lean
primeCell - distantResidual = closePrimeFull
closePrimeFull_bound :
  ‖closePrimeFull n‖ ≤ B₁² · (2B₁+1) · (C n^(1/128) log n)²
closePrimeFull_eventually : ∀ e > 0, ∀ᶠ n, ‖closePrimeFull n‖ ≤ e n
```

The bound has scale `n^(49/64) (log n)^2`; the formal eventual proof absorbs the
logarithms and obtains the simpler power `n^(25/32)`.  Hence

```lean
fullCell_iff_distantResidual : smallEven fullCell ↔ smallEven distantResidual .
```

On a distant pair, `p ≠ q` and `B₁ < q`.  The congruence `a p + b q = n` therefore forces

```text
a = (n p⁻¹ mod q).val ,   b = (n - a p)/q .
```

This is verified by `rowMass_eq_inversePair` and assembled as

```lean
distantPrimeFull_eq_inverseTotal :
  distantPrimeFull = distantInverseTotal
distantResidual_eq_inverse_sub_wide :
  distantResidual = distantInverseTotal - widePrimePairs .
```

The final frozen-statement comparison is definitional:

```lean
theorem frozen_iff_inverseResidual :
  (the exact L-goldbach-frontier-type2-b1-b1 statement) ↔ smallEven inverseResidual .
```

Thus the remaining mathematical task is precisely the `o(n)` cancellation of the
inverse-residue sum over prime pairs `p,q > √n` beyond the current distance cutoff,
against the wide-arc integral
of **all** prime pairs.  This is a signed fixed-target estimate; no new unconditional bound
for it is claimed.  The verified contribution here is the complete reduction with explicit
sublinear errors, not a solution of that residual.

Both `fixed_target.lean` and the pristine fixed-target library pass Lean 4.36.0 with the
locked Mathlib cache; no `sorry` is used.

## Milestone 55: symmetric reciprocal-residue residual

The asymmetric `partnerFactor` has now been eliminated.  For distant prime pairs, write

```text
a = (n p⁻¹ mod q).val ,   b = (n q⁻¹ mod p).val .
```

The existing `inverse_reciprocity` gives `a p + b q ≡ n (mod p q)`.  If both residues are
at most `B₁`, the sum is `< p q` while `n < p q`; hence the congruence is an equality.  This
proves the symmetric form of `inversePair`.  The cutoff lemma used here is
`twice_cutoffL_le_sqrt` for `n ≥ 16`.

The new normal form is

```lean
def reciprocalTotal (n) :=
  ∑ pq ∈ farPairs (bigPrimes n) D,
    c pq.1 (inverseResidue n pq.1 pq.2) *
    c pq.2 (inverseResidue n pq.2 pq.1)

def reciprocalResidual := reciprocalTotal - widePrimePairs

distantInverseTotal_eq_reciprocal (n ≥ 16) :
  distantInverseTotal = reciprocalTotal

fullCell_iff_reciprocalResidual :
  smallEven fullCell ↔ smallEven reciprocalResidual
```

So b1-b1 is reduced to signed cancellation between this fully symmetric reciprocal sum and
the same prime-row family on the wide arcs.  Any further analytic step must act jointly on
the two primes and their two inverse residues.  Re-expanding into divisor sums or applying
per-prime absolute-value estimates would only return to the previously quantified barriers.

`fixed_target.lean` passes the full Lean 4.36.0 check after M55, with no `sorry`.

## Milestone 56: the distance cutoff increases from `n^(1/4)` to `n^(2/3)`

The original close-pair estimate used only `representation_card_near`, whose count is
`B²(2D+1)`.  The strengthened argument separates `p = q` and, off the diagonal, writes

```text
s = a+b ,   r = |n-s p| = b·|q-p| ≠ 0 ,   r ≤ B D ,   b ∣ r .
```

Once `s` and `p` are fixed, `b` is a divisor of `r`, and then `a,q` are forced.  Consequently
the off-diagonal count is at most `2B(2D+1)T`, where `T` bounds the divisor function up to
`BD`.  This is the argument from the Apache-2.0 reference proof in PR 3790, adapted here as
`close_factors`, `offDiagonal_card`, `divisor_near_card`, `weighted_near`, and
`near_fullCircle`.

The current residual now uses

```lean
def distanceCut (n) := ⌊(n:ℝ)^(2/3:ℝ)⌋₊
```

throughout `distantPrimeFull`, `closePrimeFull`, `distantInverseTotal`, and
`reciprocalTotal`.  For the asymptotic estimate put `X = n^(1/384)`.  Then

```text
B₁ ≤ X^96 ,  D ≤ X^256 ,  d(m) ≤ C X³ ,  log n ≤ 384X ,
#close representations ≤ (1+6C) X^355 ,
row weight ≤ 384 C X^4 .
```

Therefore

```text
‖closePrimeFull n‖ ≤ (1+6C)(384C)² X^363
                    = C' n^(121/128) = o(n) .
```

This is fully formalized in `closePrimeFull_eventually`; all downstream `smallEven`
equivalences and `frozen_iff_inverseResidual` still compile with the stronger cutoff.
The remaining reciprocal sum now ranges over `p,q > √n` with `|p-q| > ⌊n^(2/3)⌋`.
The wide-arc term remains unrestricted.  No estimate for the final signed residual is
claimed.

## Milestone 58: the strong-prime reciprocal residual is complete

The strong-prime set and its product support are

```lean
strongPrimes n = {p ≤ n | D < p ∧ p.Prime}
strongRowSupport = {(p,a) | p strong, a ≤ B₁, U < a, U < p, a·p ≤ n} .
```

The product map `(p,a) ↦ a·p` is injective on this support: the existing large-prime
cofactor uniqueness applies because `√n ≤ D`.  Reindexing the divisor sum over this support
gives `topPrime_strong_rows`, and hence `strongPrimeCellOn_arcRows` for every measurable arc
set.

The strong full circle then splits into close and distant pairs.  The old asymptotic
close-pair proof was generalized to `closeFull_eventually`, parameterized by the prime set
and row coefficients; both the original and strong close masses use it.  Therefore

```lean
strongPrimeCell_iff_distantResidual :
  smallEven strongPrimeCell ↔ smallEven strongDistantResidual .
```

For distant strong pairs, `B₁ < q`, so `rowMass_eq_inversePair` applies.  Moreover
`2B₁ < p,q` and `n < p·q`, so `inversePair_symmetric` replaces both short factors by inverse
residues.  This yields

```lean
strongDistantPrimeFull_eq_inverseTotal
strongDistantInverseTotal_eq_reciprocal
fullCell_iff_strongReciprocalResidual :
  smallEven fullCell ↔ smallEven strongReciprocalResidual .
```

Finally, the exact frozen catalogue statement is definitionally equivalent to
`smallEven strongReciprocalResidual` (`frozen_iff_strongReciprocalResidual`).  Explicitly,
the remaining full-circle sum ranges over

```text
D < p,q ≤ n ,  p,q prime ,  |p-q| > D ,  D = ⌊n^(2/3)⌋ ,
```

with both short factors given by `(n p⁻¹ mod q).val` and `(n q⁻¹ mod p).val`; the strong
wide-arc prime-pair integral is subtracted unchanged.  This is the strongest current normal
form.  The signed estimate itself remains open.

The complete `fixed_target.lean` passes Lean 4.36.0 after M58, with no `sorry`.

## Milestone 59: exact Fourier/CRT expansion and zero-mode extraction

The row coefficient is lifted to a residue ring by

```lean
rowLift n p q a = primeRowCoeff n U U B₁ p a.val .
```

Its normalized transform `rowMode` uses `ZMod.dft`, with a zero-modulus branch so the
definition is total.  `rowLift_expand` proves DFT inversion after converting the sum over
`ZMod q` to `range q` via `ZMod.finEquiv`.  Consequently
`primeRowCoeff_inverse_expand` expands the coefficient at `(n p⁻¹ mod q).val` into additive
characters.

The elementary identity

```text
e_q(a) · e_p(b) = e_(pq)(a p + b q)
```

is `crt_char`.  Substituting the two inverse residues gives `inverse_char_mul_eq_crtPhase`,
where `crtPhase` is the explicit exponential of `(a p + b q)/(p q)`.  Then

```lean
strongReciprocalTotal_eq_fourier :
  strongReciprocalTotal n =
    ∑ pq ∈ farPairs (strongPrimes n) D,
      ∑ u ∈ range pq.2, ∑ v ∈ range pq.1,
        rowMode n pq.1 pq.2 u * rowMode n pq.2 pq.1 v * crtPhase n pq.1 pq.2 u v .
```

This preserves the varying moduli, prime restrictions, distant-pair cutoff, and all
coefficient supports.  It is not asserted to be a standard fixed-modulus Kloosterman sum.

The zero mode is

```lean
strongZeroMode n = ∑ pq ∈ farPairs ..., rowMode ... 0 * rowMode ... 0 ,
```

and `strongNonzeroMode` is defined as the exact remainder `strongReciprocalTotal −
strongZeroMode`.  The split `strongReciprocalTotal = strongZeroMode + strongNonzeroMode`
and the residual formula `(zero + nonzero) − strongWidePrimePairs` are proved.  The wide-arc
term is untouched.  No cancellation estimate for the nonzero modes is claimed.

`fixed_target.lean` passes the full Lean 4.36.0 check after M59, with no `sorry`.

## Milestone 57: the prime lower cutoff can also be raised to `n^(2/3)`

The merge did not add a directly applicable fixed-target theorem.  In particular, the B13
inverse-frequency bounds concern additive-character sums over inverse fibres, not this
fixed-target prime-pair discrepancy, so they are not used.

There is nevertheless a stronger prime-cofactor reduction.  Define

```lean
strongPrimeCell n := pairIntegral (deep n) n
  (topPrime n (distanceCut n)) (topPrime n (distanceCut n)) .
```

The removed coefficient is supported on products `a·p` with `a ≤ B₁` and
`√n < p ≤ D = n^(2/3)`, hence on `m ≤ B₁D`.  The general band bound and Parseval give

```text
middle energy ≤ (B₁D+1) · (C² n^(1/64) log n)² ,
full prime-row energy ≤ (n+1) · (C² n^(1/64) log n)² .
```

With `X = n^(1/384)`, these are respectively `O(X^366)` and `O(X^398)` after absorbing
logarithms.  The existing scaled-Young pair-integral estimate at scale `n^(1/24) = X^16`
therefore balances both terms at `X^382`.  The verified conclusion is

```lean
primeCell_strongPrimeCell_error :
  ∃ K > 0, ∀ n ≥ 1,
    ‖primeCell n - strongPrimeCell n‖ ≤ K · n^(191/192)

fullCell_iff_strongPrimeCell :
  smallEven fullCell ↔ smallEven strongPrimeCell .
```

The necessary cutoff ordering `√n ≤ D` is proved from the natural-floor formula for the
real square root.  No `sorry` is used.

**Scope at M57.**  This strengthens the prime cell itself.  The reciprocal residual in
M55–M56 still used the earlier row support based on `bigPrimes n` (`p > √n`).  M58 below
supplies the new row-support reindexing and removes this limitation.

## Milestone 60: the zero Fourier mode has power saving

The zero mode extracted in M59 can now be discarded unconditionally.  For `B = cutoffL n`
and `B < q`, `ZMod.dft_apply_zero` and the short-row support give

```lean
rowMode_zero :
  rowMode n p q 0 = (q : ℂ)⁻¹ *
    ∑ a ∈ range (B+1), primeRowCoeff n U U B p a .
```

The existing coefficient envelope therefore yields

```text
‖rowMode n p q 0‖ ≤ (B+1) · M / q ,
M = C n^(1/128) log n .
```

Every strong prime lies in `Icc 1 n`, so its reciprocal sum is at most `harmonic n`.
Extending the nonnegative norm sum from distant pairs to all ordered strong-prime pairs
and factoring the double sum gives

```lean
strongZeroMode_norm_le_squared :
  ‖strongZeroMode n‖ ≤ (((B+1) * M) * harmonic n)^2 .
```

Put `X = n^(1/128)`.  Then

```text
B+1 ≤ 2X^32 ,   M ≤ 128C X^2 ,   harmonic n ≤ 1 + log n ≤ 129X .
```

Consequently the verified explicit estimate is

```lean
strongZeroMode_power_saving :
  ∃ K > 0, ∀ n ≥ 1, ‖strongZeroMode n‖ ≤ K * n^(35/64) .
```

Here `X^70 = n^(35/64)`; the exponent is strictly below `1`.  The usual negative-power
limit converts this to `strongZeroMode_eventually` and `smallEven_strongZeroMode`.

Define

```lean
strongOscillatoryResidual n = strongNonzeroMode n - strongWidePrimePairs n .
```

The old and new residuals differ exactly by `strongZeroMode n`.  Two applications of
`smallEven_transfer` therefore prove

```lean
fullCell_iff_strongOscillatoryResidual :
  smallEven fullCell ↔ smallEven strongOscillatoryResidual

frozen_iff_strongOscillatoryResidual :
  (the exact L-goldbach-frontier-type2-b1-b1 statement) ↔
    smallEven strongOscillatoryResidual .
```

The wide-arc term is unchanged, including all strong-prime pairs.  M60 removes only the
`(u,v) = (0,0)` component; it does **not** estimate the nonzero modes.  The remaining task
is still the signed cancellation between `strongNonzeroMode` and `strongWidePrimePairs`,
now without any separate zero-mode contribution.  No solution of that residual is claimed.

`fixed_target.lean` passes the full Lean 4.36.0 check after M60, with no `sorry`.

## Milestone 61: a two-input major-arc bridge and denominator-wise diagnostics

M60 leaves a signed analytic problem.  M61 isolates the same problem in the original
arc coordinates, without choosing a model in advance or taking absolute values over
moduli.

### 61.1 The exact Lean interface

For an arbitrary local model `model n q a β`, `b1b1_port.lean` now defines

```lean
actualShiftedArcSum n
modeledShiftedArcSum n model
EvenSmall f                         -- ‖f n‖ = o(n) on sufficiently large even n
MajorArcDiscrepancy model :
  EvenSmall (fun n => actualShiftedArcSum n - modeledShiftedArcSum n model)
ModelMainTerm model :
  EvenSmall (fun n => diagonalSum n - modeledShiftedArcSum n model)
```

The M33 decomposition is identified with `actualShiftedArcSum` by
`deepIntegral_eq_diagonal_sub_actualShiftedArcSum`.  Pointwise algebra gives

```text
Jdeep = (D - W_model) - (W_actual - W_model) .
```

Consequently the verified bridge is

```lean
evenSmall_deepIntegral_of_majorArc_model
  (hdecomp : HasShiftedArcDecomposition)
  (herr : MajorArcDiscrepancy model)
  (hmain : ModelMainTerm model) :
  EvenSmall deepIntegral .
```

The proof allocates `e/2` to each signed error.  `HasShiftedArcDecomposition` is the
eventual packaging of M33's arc-disjointness and interior-arc side conditions; it is
bookkeeping, not one of the two analytic inputs.  Neither `MajorArcDiscrepancy` nor
`ModelMainTerm` is asserted unconditionally.

### 61.2 Candidate small-modulus model

Write

```text
v_N(θ) = ∑_{1≤m≤N} e(mθ) ,   g = gcd(a,q) ,   r = q/g .
```

Reducing the dilated rational center gives `a h/q = (a/g)h/r` in lowest terms.  The
usual reduced-class prime model therefore suggests

```text
M_{n,q,h}(β) =
  ∑_{a∈(U,B₁]} c_U(a) · μ(r)/φ(r) · (v_(n/a)(aβ) - v_U(aβ)) .
```

The two Dirichlet kernels are the `n/a` main sum and the short `U` truncation from
`primeWave_eq_dilated`.  Prime powers remain a separate correction.  At `q = 1` the
local factor is `1`, as required.  At a general small `q`, the factor is the Ramanujan
value `μ(r)/φ(r)`, not `μ(q)/φ(q)` unless `a` is coprime to `q`.

For polylogarithmically bounded `q`, the existing Siegel–Walfisz machinery is the
appropriate input: its exponential logarithmic saving can absorb the short-divisor
sum.  For `q` growing like a power of `n`, neither summing per-arc errors nor summing
per-`a` errors meets the `o(n)` budget.  The required large-modulus input remains a
joint signed average over `q,h` and the gcd fibres, as isolated by
`MajorArcDiscrepancy`.

The model-main-term computation must retain the moving cutoff in `c_U` and in both
Dirichlet kernels.  Replacing it immediately by a fixed limit density would discard
precisely the slowly growing main term seen in the `D` numerics.

### 61.3 Exact arc-contribution numerics

New script: `arc_numerics.py`.  If

```text
d(k) = ∑_{m₁+m₂=n+k} τ₁(m₁)τ₁(m₂) ,   ρ_q = H/(qn) ,
```

then the formal contribution of denominator `q` is computed without arc quadrature as

```text
A_q = ∑_k d(k) · c_q(k) · 2ρ_q · sinc(2kρ_q) ,
```

where `c_q(k)` is Ramanujan's sum and `sinc(x) = sin(πx)/(πx)`.  The convolution is
computed directly at small sizes and by FFT at larger sizes.  The report groups both
`Σ A_q` and `Σ |A_q|` by dyadic denominator range, so signed cancellation and the
triangle-inequality loss are visible separately.

Checks performed:

* At `n = 10^4`, the script gives `D/n = 3.68811375`, matching `theta_numerics.py`.
* The closed Ramanujan formula was checked against direct character sums for every
  `q ≤ 30` and `|k| ≤ 8`.

The audit also gives a **negative methodological result**.  At these computable sizes
the actual height is far from the arc-disjoint asymptotic regime:

```text
n = 10^3 : Q₁ = 10 , ρ₁ = H/n = 207.36
n = 10^4 : Q₁ = 21 , ρ₁ = H/n = 90.8544
```

M33's sufficient disjointness certificate is false in both cases.  The resulting formal
arc sums are huge and overlapping; they say nothing reliable about which denominators
survive asymptotically.  Accordingly **no large-`q` conclusion is drawn from these
runs**.  A meaningful future audit must either reach the localized regime with a more
scalable implementation or use an explicitly labelled reduced-height surrogate.

The immediate mathematical target is now precise: instantiate the small-modulus model,
prove its signed discrepancy on the small-`q` initial segment, and determine the large-`q`
contribution without splitting the signed denominator sum.  This is still an analytic
research problem; M61 supplies the checked interface and prevents a lossy assembly.

## Milestones 62–63: concrete dilated model and reduced-center Siegel–Walfisz input

### 62.1 The model is now instantiated

`b1b1_port.lean` defines

```lean
dilatedModulus q a = q / gcd(a,q)
dilatedNumerator q a h = (a / gcd(a,q)) * h
dilatedLocalMean q a h =
  GoldbachMajorArc.unitMean (dilatedModulus q a) (dilatedNumerator q a h)
```

The candidate `dilatedPrimeModel` is the sum over `a ∈ (U,B₁]` of `c_U(a)` times the
difference of the two modeled prime sums at lengths `n/a` and `U`, using the existing
`GoldbachMajorArc.kernel`.  Thus it uses exactly the same normalization and endpoints as
the library's Abel-summation theorem.

The following are verified:

```lean
dilatedModulus_pos_dvd
coprime_dilatedNumerator
dilated_center
primeSum_eq_goldbachMajorArc
dilated_primeSum_model_error
dilatedLocalMean_one                    -- the q = 1 local factor is exactly 1
```

In particular `dilated_center` proves

```text
a · (h/q + β) = (dilatedNumerator q a h)/(dilatedModulus q a) + aβ .
```

After this identity, `dilated_primeSum_model_error` is literally the library's
`GoldbachMajorArc.shifted_sum_error`; no new progression estimate is hidden in the
reduction.

### 62.2 Exact small/large modulus split

The signed arc sum now has an arbitrary denominator filter and an exact partition
`q ≤ R`, `R < q`:

```lean
shiftedArcSum_eq_small_add_large
SmallMajorArcDiscrepancy
LargeMajorArcDiscrepancy
majorArcDiscrepancy_of_small_large
evenSmall_deepIntegral_of_small_large_model
```

Only one triangle inequality is used, between the two total signed errors.  There is no
triangle inequality over the individual denominators.  The final bridge therefore has
three analytic inputs: small-modulus discrepancy, large-modulus discrepancy, and the
model-main-term identity.

### 63.1 Uniform Siegel–Walfisz envelope at all reduced atom centers

Choose

```lean
smallModulusCutoff n = GoldbachMajorArc.Polylog.cutoff 1 n .
```

The library theorem `uniform_prefix_error 1 K` applies to the reduced modulus and
numerator.  Since `n/a ≤ n`, `BulkCircle.pref_mono` gives
`prefixError (n/a) ≤ prefixError n`; consequently the endpoint-`n` envelope dominates
all atom lengths without a separate threshold argument for `n/a`.  Verified:

```lean
dilated_prefixError_uniform (K : ℕ)
dilated_primeSum_model_error_uniform (K : ℕ)
```

For every `q ≤ smallModulusCutoff n` and every positive `a`, the atom error is bounded by

```text
(dilatedModulus q a) · errorEnvelope 1 K M n ·
  (1 + 2π · (n/a) · |aβ|) .
```

This is a genuine unconditional analytic input at the reduced dilated centers.

### 63.2 Quantitative obstruction: do not integrate this bound over the full wide arc

Before attempting `SmallMajorArcDiscrepancy` directly, the arc-width budget must be
observed.  On an arc, `|β| ≤ H/(qn)`, so for `N = n/a`,

```text
N · |aβ| ≤ H/q .
```

After summing the weighted atoms, the Abel/Siegel–Walfisz linear-error bound has scale
`H n log^(-K+O(1))`.  The actual and modeled sums themselves have scale `n log^O(1)`.
Multiplying the linear and square-error bounds, integrating over the arc width
`H/(qn)`, and summing over the arc numerators leaves scale

```text
H² · n · log^(-K+O(1))
```

per small-modulus range, up to further polylogarithmic factors.  The actual wide-arc
height `H = 256 Q₁ Q` has order `n^(1/3)` times logarithms, so this becomes

```text
n^(5/3) · log^(-K+O(1)) .
```

Increasing the Siegel–Walfisz exponent `K` cannot repair a positive power of `n`.
This does **not** disprove the signed discrepancy; it shows that the naive per-atom
Abel estimate followed by absolute-value integration over the full wide arc is not a
viable proof.

The same calculation explains the correct next decomposition.  If the height is instead
polylogarithmic, `H₀ = log^O(1)n`, then the displayed budget is
`n log^(-K+O(1))`, which is `o(n)` after choosing `K` large enough.  Therefore:

1. use the M63 estimate only on a polylogarithmic **inner arc**;
2. on the remaining small-`q` **skirt**, retain the signed Ramanujan/archimedean sum and
   use oscillation or a joint averaged estimate—Abel summation with the growing factor
   `1+N|aβ|` is too lossy;
3. leave the power-of-`n` denominator range as the separate
   `LargeMajorArcDiscrepancy` input.

Accordingly M63 stops at the uniform centerwise estimate.  No unconditional
`SmallMajorArcDiscrepancy` on the original full-width arcs is claimed.  The next exact
formal step is an inner/skirt radius split, followed by the polylogarithmic inner-arc
square-error assembly.

## Milestone 64: exact inner/skirt split and the specialized four-input bridge

For a natural inner height `H₀`, define

```lean
innerArcRadius n q H₀ = min (H₀/(q*n)) (cutoffH n/(q*n)) .
```

Thus the inner radius is nonnegative and never exceeds the original wide radius.  For a
continuous local integrand, `intervalIntegral_eq_inner_add_skirt` proves that the full
integral on `[-ρ,ρ]` is exactly the sum of

* the inner integral on `[-ρ₀,ρ₀]`;
* the left skirt integral on `[-ρ,-ρ₀]`;
* the right skirt integral on `[ρ₀,ρ]`.

The proof uses only adjacent-interval integration, with all integrability supplied by
continuity.  Summing over the small-modulus arcs gives

```lean
smallShiftedArcSum_eq_inner_add_skirt
innerSmallShiftedArcSum
skirtSmallShiftedArcSum .
```

The skirt remains a **two-sided signed integral**; it has not been replaced by an absolute
value or by two independent arc models.

The new analytic predicates are

```lean
InnerMajorArcDiscrepancy model R H₀
SkirtMajorArcDiscrepancy model R H₀ .
```

Under continuity of the model, `smallMajorArcDiscrepancy_of_inner_skirt` allocates `e/2`
to each total signed error and recovers `SmallMajorArcDiscrepancy`.  Combining this with
the large-modulus and main-term inputs yields

```lean
evenSmall_deepIntegral_of_inner_skirt_large_model .
```

The actual local integrand is continuous by `continuous_actualArcIntegrand`.  More
importantly, the candidate model is also continuous:

```lean
continuous_dilatedPrimeModel .
```

Therefore all model side conditions are discharged in the specialized theorem

```lean
evenSmall_deepIntegral_of_inner_skirt_large_dilatedPrimeModel
  (hdecomp : HasShiftedArcDecomposition)
  (hinner : InnerMajorArcDiscrepancy dilatedPrimeModel R H₀)
  (hskirt : SkirtMajorArcDiscrepancy dilatedPrimeModel R H₀)
  (hlarge : LargeMajorArcDiscrepancy dilatedPrimeModel R)
  (hmain : ModelMainTerm dilatedPrimeModel) :
  EvenSmall deepIntegral .
```

These four inputs remain explicit assumptions; M64 proves only their checked assembly.
The next inner-arc step is now purely quantitative.  On each inner interval use

```text
F² - G² = (F-G)(F+G)
```

to reduce the squared-model error to a linear-error bound times an amplitude cap.  After
integration, summing over numerators and denominators should produce a factor `C·E`
times the total inner-arc length.  That length is at most `2 H₀ R/n` up to the harmless
denominator truncation, which is precisely the budget needed for the M63 estimate when
`H₀` and `R` are polylogarithmic.  The remaining formal work is to prove this generic
square-error/arc-length lemma and instantiate its two caps, including the separate
prime-power correction.  The skirt and large-modulus inputs remain research-level and
are not claimed by M64.

## Milestone 65: generic inner square-error bound and explicit arc-length budget

M65 introduces `innerSmallShiftedArcDifference`, in which the integrand is directly
`(F²-G²)e(-nβ)`.  For continuous amplitudes,
`innerSmallShiftedArcDifference_eq_sub` identifies this with the difference of the two
inner arc sums.  The proof uses interval integrability and `integral_sub`; in particular
it compares `innerSum F²` with `innerSum G²`, not `innerSum F` with `innerSum G`.

On one inner interval, the pointwise identity

```text
F²-G² = (F-G)(F+G)
```

and `intervalIntegral.norm_integral_le_of_norm_le_const` give the generic estimate

```lean
innerSmallShiftedArcDifference_norm_le :
  ‖innerSmallShiftedArcDifference n R H₀ F G‖ ≤
    C * E * totalInnerArcLength n R H₀
```

under the two `uIoc` hypotheses

```text
‖F‖+‖G‖ ≤ C ,   ‖F-G‖ ≤ E .
```

`innerSmallShiftedArcSum_sub_norm_le` gives the equivalent difference-of-sums form.
No modulus triangle inequality has been introduced beyond the total norm bound already
used for this inner segment.

For the length, `innerArcRadius ≤ H₀/(qn)`.  There are at most `q` reduced numerators, so
the total inner length attached to a denominator is at most `2H₀/n`.  At most `R`
denominators pass the small-modulus filter.  The verified result is exactly

```lean
totalInnerArcLength_le (hn : 0 < n) :
  totalInnerArcLength n R H₀ ≤ 2 * H₀ * R / n .
```

Combining the two estimates yields `innerSmallShiftedArcSum_sub_norm_le_budget`:

```text
‖innerSum F²-innerSum G²‖ ≤ C*E*(2H₀R/n) .
```

Finally, `dilatedPrimeModel_inner_error_le_budget` specializes this interface to the
actual `τ₁` polynomial and `dilatedPrimeModel`.  Its remaining hypotheses are precisely
the amplitude cap and linear-error cap on every inner interval; continuity is discharged
by the existing `continuous_actualArcAmplitude` and `continuous_dilatedPrimeModel`.

### The next cap assembly (M66)

Three inputs remain before `InnerMajorArcDiscrepancy` can be proved by this route:

1. **Amplitude cap.**  For the actual polynomial use `tauCoeff_abs_le` and the finite
   frequency sum.  For the model combine `‖unitMean‖ ≤ 1`, the Dirichlet-kernel bound
   `‖kernel N‖ ≤ N+1`, and a weighted short-divisor sum.
2. **Linear-error split.**  Separate the prime-part error from the prime-power correction.
   The M63 estimate handles the long atom `n/a`; the short truncation `U` needs the same
   uniform envelope through `prefixError U ≤ prefixError n`.  The correction can then be
   bounded independently using proper-prime-power mass.
3. **Logarithmic budget.**  Substitute the caps into `C*E*(2H₀R/n)`.  With `H₀` and `R`
   polylogarithmic and the actual/model amplitudes of size `n log^O(1)n`, the M63 envelope
   supplies `n log^(-K+O(1))` in `E`; choosing `K` large enough should give `o(n)` once the
   precise weighted sums are bounded.

M65 proves the generic and specialized inequalities, not these caps and not yet an
unconditional `InnerMajorArcDiscrepancy`.  The skirt, large-modulus, and main-term inputs
remain separate exactly as in M64.

## Milestone 66: amplitude caps, short endpoints, and prime-power decomposition

### 66.1 Actual and modeled amplitudes

The actual polynomial now has the pointwise bound

```lean
plainPolynomial_tauCoeff_norm_le :
  ‖plainPolynomial n (tauCoeff n) t‖ ≤ (n+1) * T * log n
```

under the usual coefficient bound `|c_U(a)| ≤ T`.  For the model,
`goldbachMajorArc_kernel_norm_le` gives `‖kernel N β‖ ≤ N+1`, and
`BulkCircle.unitMean_norm` gives `‖unitMean‖ ≤ 1`.  Their weighted assembly is

```lean
dilatedModelAmplitudeCap n T =
  ∑_{a∈(U,B₁]} T * ((n/a+1) + (U+1))

dilatedPrimeModel_norm_le_cap :
  ‖dilatedPrimeModel n q h β‖ ≤ dilatedModelAmplitudeCap n T .
```

The total cap is

```lean
dilatedInnerAmplitudeCap n T =
  (n+1)*T*log n + dilatedModelAmplitudeCap n T
```

and `dilatedPrimeModel_amplitude_sum_le_cap` proves exactly the `‖F‖+‖G‖ ≤ C`
hypothesis required by M65.  Nonnegativity is proved by
`dilatedInnerAmplitudeCap_nonneg`.

### 66.2 The short truncation is covered by the same progression estimate

`dilated_primeSum_model_error_uniform_of_le` generalizes M63 from `N = n/a` to every
`N ≤ n`.  The proof again uses `BulkCircle.pref_mono` and the endpoint-`n` uniform
prefix estimate.  Thus both terms in

```text
primeSum (n/a) - primeSum U
```

have the same reduced-center Siegel–Walfisz envelope, with no additional progression
input for the short cutoff.

### 66.3 Exact prime/prime-power split

The definitions

```lean
dilatedPrimePart
dilatedPrimePowerPart
```

separate the two prime-indicator atom sums from the proper-prime-power correction.
Under the standard endpoint hypothesis `U ≤ n/a`,
`plainPolynomial_tauCoeff_eq_primePart_add_power` proves the exact decomposition, and
`actual_sub_dilatedPrimeModel_norm_le` bounds the linear error by

```text
‖dilatedPrimePart-dilatedPrimeModel‖ + ‖dilatedPrimePowerPart‖ .
```

The correction is not left symbolic: `dilatedPrimePowerCap` is its weighted proper-power
mass, and `dilatedPrimePowerPart_norm_le_cap` proves the corresponding norm bound.

### 66.4 Inner Abel amplification

For `N*a ≤ n`, `inner_atom_amplification_le` proves that on every inner interval

```text
1 + 2π N |aβ| ≤ 1 + 2π H₀ .
```

The calculation uses `N*a|β| ≤ N*a*H₀/(qn) ≤ H₀/q ≤ H₀`.  It applies to the long atom
because `(n/a)*a ≤ n`, and to the short atom when `U ≤ n/a`.  Consequently the Abel
factor is uniformly polylogarithmic whenever `H₀` is.

M66 therefore supplies the amplitude cap and all object-specific linear-error pieces.
The remaining M67 work is scalar assembly: sum the two reduced-center atom errors over
`a`, add `dilatedPrimePowerCap`, simplify that proper-power mass by the existing
`properWeight_sum_le`/hyperbola estimates, and then choose `K` so that M65's
`C*E*(2H₀R/n)` is `o(n)`.  Until that assembly is complete, no unconditional
`InnerMajorArcDiscrepancy` is claimed.

## Milestone 67: the coarse scalar cap was discarded

A first scalar assembly bounded every atom by the endpoint-`n` envelope and then replaced
the short-divisor sum by `B₁+1` terms.  This was both heartbeat-heavy and quantitatively
too weak for the target: the long atom needs an `n/a` envelope and a harmonic/weighted
sum, while the short atom should be handled by its small size rather than by another
Siegel–Walfisz application.  The coarse declarations were removed before acceptance and
are not claimed as verified results.

## Milestone 68: long-endpoint threshold and the sharper long/short cap

The threshold theorem is now verified:

```lean
eventually_n_div_lowCut_ge (N₀ : ℕ) :
  ∀ᶠ n, N₀ ≤ n / lowCut n .
```

Indeed `lowCut n ≤ n^(1/4)`, so `n/lowCut n ≥ n^(3/4)`, which tends to infinity.
Consequently the library's eventual prefix estimate can be applied at `N = n/a`, not
merely at the coarse endpoint `n`.  With

```lean
longModulusCutoff n = Nat.log 2 (n / lowCut n) ,
```

`dilated_primeSum_long_model_error_uniform` bounds the long-atom error by
`errorEnvelope (n/a)` at its actual length.

The error now splits exactly as

```lean
dilatedPrimePart_sub_model_eq_long_sub_short :
  primePart-model = (longPart-longModel) - (shortPart-shortModel) .
```

The long cap preserves the weighted sum without replacing it by a divisor count:

```lean
dilatedLongModelErrorCap n R H₀ K M T =
  T * R * (1+2πH₀) * ∑_{a∈(U,B₁]} errorEnvelope 1 K M (n/a) .
```

`dilatedLongPrimePart_sub_model_norm_le_cap` proves the corresponding bound on inner
arcs, using `inner_atom_amplification_le`.

The short part uses only `primeSum_norm_le_theta` and `θ(U) ≤ log(4)·U`.  Its scalar cap
is

```lean
dilatedShortModelErrorCap n T =
  (B₁+1) * T * (log 4 + 1) * (U+1) ,
```

proved by `dilatedShortPrimePart_sub_model_norm_le_cap`.  No progression estimate is
used for the short part.  These assemble through
`dilatedPrimePart_sub_model_norm_le_sharp_cap` and
`actual_sub_dilatedPrimeModel_norm_le_sharp_cap`, with
`dilatedSharpLinearErrorCap_eventually_nonneg` providing nonnegativity once `2 ≤ n/a`
throughout the band.

## Milestone 69: proper-prime-power mass is bounded by `2√N log N`

The nonprime von Mangoldt weight is now isolated as `properPrimePowerWeight`.  Its
nonnegativity and the estimate

```lean
sum_properPrimePowerWeight_le (N : ℕ) (hn : 1 ≤ N) :
  ∑ b ∈ Icc 1 N, properPrimePowerWeight b ≤ 2 * √N * log N
```

are verified by identifying the sum with `ψ(N)-θ(N)` and applying
`Chebyshev.psi_sub_theta_le`.  `dilatedPrimePowerCap_le_coarse` then proves

```lean
dilatedPrimePowerCap n T ≤
  2*T*(B₁+1)*√n*log n
```

with the lower-cutoff sum embedded in `Icc 1 N` and the usual `n/a = 0` case handled
separately.  The coarse cap is nonnegative by `dilatedPrimePowerCap_nonneg`.

M68–M69 therefore provide a sharper linear-error cap compatible with the eventual
logarithmic budget, rather than the discarded `B₁`-loss form.  The next work is the
asymptotic assembly itself: bound the long-envelope sum and the amplitude cap, then
substitute everything into M65's `C*E*(2H₀R/n)`.  No unconditional
`InnerMajorArcDiscrepancy`, skirt estimate, large-modulus estimate, or model-main-term
identity is claimed yet.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M68–M69, with no `sorry`.

## Milestone 70: explicit amplitude and long-envelope bounds

The reciprocal sum over `(U,B₁]` is bounded by `harmonic B₁`.  Consequently the
model amplitude obeys

```lean
dilatedModelAmplitudeCap_le_six (hn : 3 ≤ n) :
  dilatedModelAmplitudeCap n T ≤ 6*T*n*log n
```

and `dilatedInnerAmplitudeCap_le_eight` gives the corresponding `8*T*n*log n`
bound for actual plus model.  These proofs use `B₁² ≤ n`; they do not introduce
another `B₁` factor.

The long-envelope sum is now bounded by the explicit `longEnvelopeCap`:

```text
M*2^(K+1)*n*harmonic(B₁)*log(n/B₁)^(-(K+1))
  + B₁*(8*log²n + 2*√n*log n + 1 + (log 4+1)*(√n+1)).
```

`longEnvelopeSum_le` proves this eventually.  Its main term preserves the `n/a`
scale, uses `log(n/a) ≥ log(n/B₁)`, and sums `1/a` harmonically.  The secondary
terms use only `n/a ≤ n` and the band cardinality.

### Why the fixed-power `T` assembly is not sufficient

M70 is a finite-estimate milestone, not an inner-discrepancy proof.  In particular,
substituting a fixed power `T = n^δ` into M65 does **not** prove `o(n)`: after the
arc-length cancellation, the long main term still has the shape

```text
n * T² * R² * H₀² * log²n / log(n/B₁)^(K+1).
```

Dividing by the target `n` leaves a positive power `n^(2δ)`, which fixed
logarithmic savings cannot overcome.  The next correction is therefore to keep
`|c_U(a)| ≤ d(a)` weighted inside the amplitude and envelope sums, using
`∑ d(a)/a ≤ harmonic(B₁)²`, rather than to assign a uniform power-sized `T`.
No unconditional `InnerMajorArcDiscrepancy`, skirt estimate, large-modulus
estimate, or model-main-term identity is claimed.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M70, with no `sorry`.

## Milestone 71: divisor-weighted caps and the finite inner estimate

M71 removes the uniform power-sized coefficient cap from the analytic budget.  The
elementary bounds now include

```text
∑_{a≤B} d(a)/a   ≤ H(B)²,
∑_{a≤B} d(a)     ≤ B²,
∑_{a≤B} d(a)/√a  ≤ B√B.
```

The third estimate follows from `d(a)/√a ≤ √a`.  There is also a pointwise identity
moving `√(n/a)` onto this weight, which is essential for the proper-power and long
secondary errors.

### Weighted amplitudes and errors

`dilatedDivisorModelAmplitudeCap`, `dilatedDivisorActualAmplitudeCap`, and
`dilatedDivisorInnerAmplitudeCap` retain `d(a)` inside the band sums.  Their pointwise
norm bounds use only `|c_U(a)| ≤ d(a)`.  The explicit total-amplitude estimate is

```text
(log 4+2)*n*H(B₁)² + B₁²*(log 4*U)
  + B₁²*(U+1) + B₁²*(2√n log n).
```

`dilatedDivisorInnerAmplitudeCap_le_thirtyTwo` coarsens this to `32*n*log²n` for
`n ≥ 16`.

The long progression error has the divisor-weighted cap
`dilatedDivisorLongModelErrorCap`.  Its envelope sum is bounded by
`divisorLongEnvelopeCap`, with main term

```text
M*2^(K+1)*n*H(B₁)²*log(n/B₁)^(-(K+1)).
```

The non-root secondary term carries `B₁²`; the root secondary term carries
`B₁√B₁*√n`, not the lossy `B₁²√n`.  Similarly, the sharp proper-power estimate is

```text
dilatedDivisorPrimePowerCap ≤ B₁√B₁*(2√n log n).
```

Thus these error components have scales `n^(1/2+o(1))` and `n^(7/8+o(1))`, while the
short term is `n^(3/4+o(1))`.  `dilatedDivisorLinearErrorBudget` assembles them with
the long main term.

### M65 interface and finite conclusion

The generic M65 pointwise hypotheses are now restricted to the denominator and
numerator filters that actually occur in the signed arc sums.  This is necessary
because Siegel–Walfisz is available only for `q ≤ R`; the inequality itself and the
signed sums are unchanged.

With `R = H₀ = longModulusCutoff n`, the verified finite conclusion is

```lean
dilatedPrimeModel_inner_error_le_divisorBudget (K : ℕ) :
  ∃ M > 0, ∀ᶠ n,
    ‖innerActual-innerModel‖ ≤
      dilatedDivisorInnerAmplitudeCap n *
      dilatedDivisorLinearErrorBudget n R R K M *
      (2*R*R/n) .
```

The helper estimates include `U*B₁ ≤ n`, `Nat.log 2 N ≤ 2 log N`, and
`log(n/B₁) ≥ (1/4) log n` for `n ≥ 16`.  Consequently the displayed finite bound has
the expected `o(n)` scale after choosing `K` large enough: its long main term has
arbitrary fixed logarithmic savings, while every other term has a positive polynomial
power saving.  The final scalar asymptotic packaging into `EvenSmall`, and hence the
actual `InnerMajorArcDiscrepancy` declaration, is not yet claimed.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M71, with no `sorry`.

## Milestone 72: the inner discrepancy is proved

The scalar assembly is now complete.  With `K = 12`, the five contributions to the
finite inner bound are estimated separately:

* the Siegel–Walfisz main term is `O(n/log²n)`;
* the non-root secondary term is `O(n^(15/16))`;
* the root secondary term is `O(n^(15/16))`;
* the short term is `O(n^(15/16))`;
* the proper-prime-power term is `O(n^(15/16))`.

The main calculation uses `log(n/B₁) ≥ (log n)/4`, while all four secondary
calculations use the eventual absorption `log^12 n ≤ n^(1/16)`.  The resulting theorem
is

```lean
dilatedPrimeModel_inner_error_le_asymptotic :
  ∃ D₀ D₁ > 0, ∀ᶠ n,
    ‖innerActual-innerModel‖ ≤
      D₀*n*(log n)^(-2) + D₁*n^(15/16) .
```

Choosing the logarithmic and `n^(1/16)` thresholds according to `e` closes the
`EvenSmall` predicate.  Thus the following is now verified without additional
hypotheses:

```lean
innerMajorArcDiscrepancy_dilatedPrimeModel :
  InnerMajorArcDiscrepancy dilatedPrimeModel
    longModulusCutoff longModulusCutoff .
```

This proves the inner input only.  The two-sided skirt, large-modulus discrepancy,
and model main term remain separate inputs to the four-part bridge; full b1-b1 is not
claimed yet.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M72, with no `sorry`.

## Milestone 73: the signed skirt energy interface

A survey of the existing minor-arc and skirt machinery found no directly applicable
dilated estimate.  Full-width Siegel–Walfisz/Abel summation is quantitatively
insufficient: replacing the inner height by `cutoffH n ≈ n^(1/3+o(1))` leaves a positive
power in the integrated square-error bound.  The Vaughan minor-arc estimates also have
a different arc-complement geometry.

M73 therefore ports the signed square-difference route without changing the target.
The new declarations are

```lean
skirtSmallShiftedArcDifference
skirtSmallShiftedArcDifference_eq_sub
skirtErrorEnergy
skirtModelEnergy
skirtSmallShiftedArcSum_sub_norm_le_energy
skirtMajorArcDiscrepancy_of_energy
```

The exact difference theorem preserves the two intervals, all arc phases, and the
signed denominator/numerator sums.  For `η > 0`, the pointwise inequality

```text
‖z²-w²‖ ≤ (1+1/η)*‖z-w‖² + η*‖w‖²
```

is integrated over those same two skirt intervals.  The resulting upper bound for the
original signed expression is

```text
‖skirtActual-skirtModel‖ ≤ (1+1/η)*errorEnergy + η*modelEnergy .
```

This is not a replacement by an unrelated `L²` problem: it is an upper bound for the
same signed discrepancy.  `skirtMajorArcDiscrepancy_of_energy` proves
`SkirtMajorArcDiscrepancy model R H₀` from the two still-separate analytic inputs

1. error energy is `o(n)` at every fixed linear scale;
2. model energy is `O(n)`.

The proof chooses `η = e/(2(C+1))` and the error-energy scale accordingly.  Neither
energy input is proved for the dilated model yet, so no unconditional skirt result is
claimed.  In particular, the existing short-progression estimate does not directly
rescale over the whole `a ≤ n^(1/4)` band; its window-scale hypothesis fails near the
largest atoms.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M73, with no `sorry`.

## Milestone 74: exact shifted-arc decomposition without hypotheses

The cutoff arithmetic for the existing exact decomposition is now discharged.
`eventually_arc_cutoff_bound` proves

```text
512 * cutoffB n ^ 2 * logSq n < n
```

eventually, using `cutoffB n ≤ n^(1/3)`, `logSq n ≤ 16 log²n`, and
`log²n = o(n^(1/3))`.  This single bound implies the radius estimate
`cutoffH n/n < 1` and the strict containment of every arc in `(0,1)`.
Consequently,

```lean
hasShiftedArcDecomposition : HasShiftedArcDecomposition
```

is proved with no additional hypotheses.

The specialized bridge is now

```lean
evenSmall_deepIntegral_of_skirt_large_model_dilatedPrimeModel
  (hskirt : SkirtMajorArcDiscrepancy ...)
  (hlarge : LargeMajorArcDiscrepancy ...)
  (hmain : ModelMainTerm ...) :
  EvenSmall deepIntegral
```

so exactly three inputs remain: the signed skirt discrepancy, the large-modulus
discrepancy, and the model main term.  The exact decomposition and inner discrepancy
are no longer assumptions.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M74, with no `sorry`.

## Milestone 75: signed large-modulus energy interface

The large-modulus work begins with the same exact signed square difference, now on the
full wide-arc interval and only for `R < q ≤ cutoffB n`.  The declarations

```lean
largeShiftedArcDifference_eq_sub
largeErrorEnergy
largeModelEnergy
largeShiftedArcSum_sub_norm_le_energy
largeMajorArcDiscrepancy_of_energy
```

preserve all denominator, numerator, and phase sums.  The exact signed discrepancy is
bounded by

```text
(1+1/η)*largeErrorEnergy + η*largeModelEnergy .
```

Consequently `LargeMajorArcDiscrepancy model R` follows from

1. `largeErrorEnergy = o(n)` at every fixed linear scale;
2. `largeModelEnergy = O(n)`.

The first is the required large-sieve/dispersion input for the dilated actual-minus-model
linear error; the second is a deterministic Dirichlet-kernel energy estimate.  Neither
is claimed yet.  In particular, no uniform amplitude times arc-length bound is used:
that route loses a positive power and cannot establish the target.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M75, with no `sorry`.

## Milestone 76: reduced local means and exact large-arc modes

The reduced local model now has the familiar modulus-only normalization.  The new
Ramanujan computation

```lean
goldbachRam_one_eq_moebius
```

and the previously proved coprimality of the dilated numerator give

```lean
dilatedLocalMean_eq_moebius (hq : 0 < q) (hh : h.Coprime q) :
  dilatedLocalMean q a h = μ(dilatedModulus q a) / φ(dilatedModulus q a) .
```

Thus subsequent gcd-fibre estimates need no longer carry the arc numerator in the local
mean.

For the archimedean side, `wideArcModeKernel n q m` is `2ρ_q` at `m=0` and the usual
symmetric sinc quotient otherwise.  `shiftedWideArc_eq_fourier_modes` expands one
shifted arc exactly into coefficient pairs and these kernels.  Summing over reduced
numerators proves

```lean
largeActualShiftedArcSum_eq_fourier :
  largeActualShiftedArcSum n R = largeActualFourierSum n R .
```

Here `largeActualFourierSum` contains the signed sum of `τ(m)τ(m')`, the Ramanujan sum at
`m+m'-n`, and `wideArcModeKernel`.  This is the exact zero/nonzero-mode form needed for a
signed dispersion treatment and for comparison with the M75 energy route.

No large-sieve analytic estimate is claimed by M76.  The remaining large-modulus inputs
are still the maximal-prefix error energy and dilated model energy, or alternatively a
joint nonzero-mode dispersion estimate plus exact zero-mode matching.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M76, with no `sorry`.

## Milestone 77: exponential-polynomial form of the dilated model

The model now has a finite exponential-polynomial representation.  The index set
`dilatedModelIndexSet` contains the atom, a long/short tag, and the kernel index;
`dilatedModelCoeff` supplies the opposite signs of the two truncations, and
`dilatedModelFrequency` is the integer product of atom and kernel index.  The verified
identity is

```lean
dilatedPrimeModel_eq_exponentialPolynomial (hn : 0 < n) :
  dilatedPrimeModel n q h β =
    exponentialPolynomial (dilatedModelIndexSet n)
      (dilatedModelCoeff n q h) dilatedModelFrequency β .
```

A generic theorem `exponentialPolynomial_sq_shiftedArc` expands the square of any such
polynomial on a shifted wide arc into coefficient pairs and `wideArcModeKernel`.
Specializing it gives

```lean
shiftedWideArc_model_eq_fourier_modes (hn : 0 < n) :
  phase * ∫ dilatedPrimeModel² * phase =
    ∑ i,j, coeff i * coeff j * phase *
      wideArcModeKernel (frequency i + frequency j - n) .
```

Thus actual and model large arcs now have matching exact coefficient-pair/sinc forms.
This avoids a fourfold long-long/long-short/short-short expansion and exposes the model
zero mode and gcd fibres uniformly.  The analytic large-sieve/maximal-prefix estimates
remain open; M77 is an exact algebraic milestone only.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M77, with no `sorry`.

## Milestones 78–79: numerator collapse and exact zero/nonzero split

Since the reduced local mean is independent of the coprime numerator,
`dilatedModelScalar` evaluates it once and for all.  The identity
`dilatedModelCoeff_eq_scalar` leads to the numerator-collapsed model expansion

```lean
largeModeledShiftedArcSum_eq_fourier :
  largeModeledShiftedArcSum n R dilatedPrimeModel = largeModelFourierSum n R .
```

Both actual and model large arcs now use `ramanujanPhase` and `wideArcModeKernel`.

M79 splits each sum at exactly zero frequency:

```text
largeActualFourierSum = largeActualZeroFourierSum + largeActualNonzeroFourierSum
largeModelFourierSum  = largeModelZeroFourierSum  + largeModelNonzeroFourierSum .
```

Consequently the signed large discrepancy is exactly

```text
(actualZero-modelZero) + (actualNonzero-modelNonzero).
```

`LargeZeroModeDiscrepancy`, `LargeNonzeroModeDiscrepancy`, and
`largeMajorArcDiscrepancy_of_zero_nonzero` package this as a two-input bridge.  This
provides an alternative to M75's stronger energy hypotheses.

The actual zero mode has also been evaluated explicitly.  Using
`ramanujanPhase_zero = φ(q)`, it factors as

```lean
largeActualZeroFourierSum_eq_diagonal_mul_weight :
  largeActualZeroFourierSum n R = diagonalSum n * largeActualZeroWeight n R
```

where the modulus weight is the sum of `2Hφ(q)/(qn)` over `R < q ≤ cutoffB n`.
The remaining signed inputs are therefore model-zero comparison and nonzero-mode
dispersion; neither is claimed yet.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M78–M79, with no `sorry`.

## Milestone 80: one-dimensional zero-mode tail

The negative-target Ramanujan phase is identified with the conjugate library Ramanujan
sum:

```lean
ramanujanPhase_neg_nat_eq_conj_ram :
  ramanujanPhase q (-(n : ℝ)) = conj (GoldbachMajorArc.ram q n) .
```

The model's zero-frequency coefficient pairs are packaged as
`dilatedModelZeroCoefficient n q`.  The model zero mode is then exactly one sum over
moduli, and combining it with the actual diagonal formula gives

```lean
largeZeroModeDifference_eq_modulusSum :
  actualZero-modelZero =
    ∑ q in largeModuli, (2*H/(q*n) : ℂ) *
      (diagonalSum n * φ(q) - dilatedModelZeroCoefficient n q * ramanujanPhase q (-n)) .
```

Thus zero-mode matching is now a one-dimensional signed modulus tail, with no remaining
archimedean integrals or reduced-numerator sums.  The nonzero-mode error remains
separate in `LargeNonzeroModeDiscrepancy`.  Neither the local model-zero comparison nor
the nonzero dispersion estimate is proved yet.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M80, with no `sorry`.

## Milestone 81: quantitative Ramanujan and sinc bounds

The nonzero-mode analysis now has its two basic archimedean estimates:

```lean
wideArcModeKernel_norm_le_two_radius :
  ‖wideArcModeKernel n q m‖ ≤ 2*H/(q*n)

wideArcModeKernel_norm_le_inv (hm : m ≠ 0) :
  ‖wideArcModeKernel n q m‖ ≤ 1/(π*|m|) .
```

The first uses `|sin x| ≤ |x|`; the second uses `|sin x| ≤ 1`.  Together with
`ramanujanPhase_norm_le`, they give the combined bound
`ramanujanPhase_mul_wideArcModeKernel_norm_le`:

```text
‖c_q(x)*K_q(m)‖ ≤ 2H/n,
‖c_q(x)*K_q(m)‖ ≤ q/(π*|m|)  for m ≠ 0.
```

These are the exact caps needed for a subsequent low/high-frequency split: the radius
cap near zero and the oscillatory cap in dyadic nonzero ranges.  No joint coefficient
dispersion estimate is asserted by M81.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M81, with no `sorry`.

## Milestones 82–83: low/high modes and the actual zero tail

M82 splits every nonzero mode by `Int.natAbs` at a moving cutoff `Z n`.  The actual and
model sums each have exact low/high decompositions, and

```lean
largeNonzeroModeDiscrepancy_of_low_high
```

reduces `LargeNonzeroModeDiscrepancy` to `LargeLowNonzeroModeDiscrepancy` and
`LargeHighNonzeroModeDiscrepancy`.  The M81 radius cap is available on low modes and
the oscillatory `q/(π|z|)` cap on high modes.

M83 proves the actual zero tail.  First,

```lean
tauCoeff_norm_le_divisors_log :
  ‖tauCoeff n m‖ ≤ d(m) * log m .
```

Divisor mean square then gives `tauCoeff_l2_le_polylog`, and a diagonal Young inequality
gives `diagonalSum_norm_le_two_l2`.  The resulting explicit bound is

```lean
diagonalSum_norm_le_sixteen (hn : 3 ≤ n) :
  ‖diagonalSum n‖ ≤ 16*n*log⁵n .
```

The explicit actual zero weight is at most `2HB/n`, so
`largeActualZeroFourierSum_norm_le` gives `32HB log⁵n`.  Cutoff arithmetic upgrades this
to `O(n^(2/3) log⁷n)`, proving unconditionally

```lean
largeActualZeroFourierSum_small (R : ℕ → ℕ) :
  EvenSmall (fun n => largeActualZeroFourierSum n (R n)) .
```

Thus the actual half of the signed zero-mode input is finished, for every lower modulus
cutoff.  The model zero tail remains to be estimated; the low/high nonzero dispersion
inputs also remain separate.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M82–M83, with no `sorry`.

## Milestone 84: zero-mode input is just the model zero tail

Because M83 proves the actual zero mode small for every lower cutoff, no local
actual/model zero comparison is needed.  The new equivalence is

```lean
largeZeroModeDiscrepancy_iff_model_small (R : ℕ → ℕ) :
  LargeZeroModeDiscrepancy R ↔
    EvenSmall (fun n => largeModelZeroFourierSum n (R n)) .
```

The forward direction writes the model as actual minus the signed zero discrepancy;
the reverse direction uses the triangle inequality on actual minus model.  Therefore
the zero-mode part of large moduli now has exactly one remaining analytic target:
`largeModelZeroFourierSum = o(n)`.  Once that is proved, the complete large-modulus
problem reduces to the M82 low/high nonzero-mode inputs.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M84, with no `sorry`.

## Milestone 85: the complete zero-mode input is proved

The model zero coefficient is reindexed by natural-frequency fibres.  The generic
`sum_zero_pairs_eq_natFrequencyCoeff` turns zero pairs into a diagonal quadratic form,
and `diagonalConvolution_norm_le_two_energy` bounds it by twice the frequency energy.

For active model indices, the fibre estimates are

```text
‖F₀‖ ≤ 2*B₁²,
‖F_k‖ ≤ 2*d(k)²  for k > 0.
```

The positive-fibre proof uses at most one kernel index per atom and at most `d(k)` atom
divisors.  The eventual divisor estimate with exponent `1/32` then yields
`dilatedModelZeroCoefficient_norm_le`, with scale

```text
‖dilatedModelZeroCoefficient n q‖ ≤ C_N*n^(9/8)
```

uniformly in `q`.  Summing the explicit modulus tail gives
`largeModelZeroFourierSum_norm_le`, and cutoff arithmetic proves

```lean
largeModelZeroFourierSum_small (R : ℕ → ℕ) :
  EvenSmall (fun n => largeModelZeroFourierSum n (R n))
```

with intermediate scale `O(n^(19/24) log²n)`.  Together with M84 this proves
unconditionally

```lean
largeZeroModeDiscrepancy (R : ℕ → ℕ) : LargeZeroModeDiscrepancy R .
```

The new bridge `largeMajorArcDiscrepancy_of_nonzero` therefore leaves exactly the
nonzero-mode input.  Using M82, that input is further split into the low and high
`Int.natAbs` ranges; those are the only remaining large-modulus estimates.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M85, with no `sorry`.

## Milestone 86: actual nonzero modes grouped by offset

The actual pair polynomial is reindexed by `z = m+m'-n`.  The new definitions are

```lean
actualPairCoeff n z
largeActualModeKernel n R z
largeActualGroupedFourierSum
largeActualGroupedNonzeroFourierSum
```

and the exact identities are

```lean
largeActualFourierSum_eq_grouped
largeActualNonzeroFourierSum_eq_grouped .
```

Thus the actual nonzero contribution is a sum over nonzero `z ∈ [-n,n]` of
`actualPairCoeff n z` times a single signed sum over large `q` of
`ramanujanPhase q z * wideArcModeKernel n q z`.  This is the joint `(q,z)` form needed
for dyadic dispersion, rather than an absolute bound over individual coefficient pairs.

The zero-offset formulas `actualPairCoeff_zero` and
`largeActualGrouped_zero_term` identify the removed term exactly with the zero mode
already handled in M85.  No new analytic dispersion estimate is claimed by M86.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M86, with no `sorry`.

## Milestone 87: model grouping and the final grouped-nonzero input

The model now has the same offset grouping as the actual arcs.  Using active frequency
indices, `modelPairCoeff n q z` collects model coefficient pairs at offset `z`.  The new
identities are

```lean
largeModelFourierSum_eq_grouped
largeModelNonzeroFourierSum_eq_grouped
modelPairCoeff_zero .
```

The last identifies the grouped zero term with `dilatedModelZeroCoefficient`, so the
M85 zero-mode results remain exactly consistent with the grouped decomposition.

Finally, `LargeGroupedNonzeroModeDiscrepancy` is the signed difference of the actual and
model nonzero sums over `q` and `z`, and

```lean
largeNonzeroModeDiscrepancy_of_grouped
```

shows that it implies the original nonzero-mode input.  Large moduli therefore have one
remaining analytic target: the joint signed `(q,z)` grouped-nonzero discrepancy.  Zero
modes are completely finished.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M87, with no `sorry`.

## Milestone 88: sharp Ramanujan and gcd-harmonic bounds

The trivial Ramanujan estimate has now been sharpened.  The new results are

```lean
goldbachRam_norm_le_gcd :
  ‖GoldbachMajorArc.ram q m‖ ≤ gcd q m

ramanujanPhase_int_norm_le_gcd :
  ‖ramanujanPhase q z‖ ≤ gcd q z.natAbs .
```

The proof is multiplicative over prime powers and coprime moduli.  For the averaged
modulus cost, `sum_gcd_div_le` proves for `d > 0`

```text
∑ q≤B, gcd(q,d)/q ≤ d(d)*(1+log B).
```

Its proof expands the gcd as a sum of totients over common divisors, swaps the sums,
and uses the harmonic sum over multiples.  Combining these estimates with the radius
cap gives `largeActualModeKernel_norm_le`:

```text
‖largeActualModeKernel n R z‖ ≤
  (2H/n)*d(z.natAbs)*(1+log B)   for z ≠ 0.
```

This is the correct per-offset quantitative input for signed grouped dispersion.  A
purely absolute Cauchy estimate over arbitrary convolution coefficients is not in
general strong enough, so M88 does not claim the nonzero discrepancy; signed offset or
additional arithmetic energy cancellation remains necessary.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M88, with no `sorry`.

## Milestone 89: high-offset cap and grouped low/high split

The nonreciprocal gcd sum is bounded by `sum_gcd_le`, with one extra logarithmic factor.
Together with the sharp Ramanujan estimate and the inverse sinc cap, this proves
`largeActualModeKernel_norm_le_high` for `z ≠ 0`:

```text
‖largeActualModeKernel n R z‖ ≤
  (B*(1+log B)/π) * d(z.natAbs) / |z| .
```

Thus low offsets have the M88 `2H/n` radius cap, while high offsets have an explicit
`1/|z|` oscillatory cap.

The grouped actual nonzero sum is now split at an arbitrary `natAbs` cutoff:

```lean
largeActualGroupedLowNonzeroFourierSum
largeActualGroupedHighNonzeroFourierSum
largeActualGroupedNonzeroFourierSum_eq_low_add_high .
```

These are the exact forms for subsequent dyadic signed offset estimates.  No such
dispersion estimate is claimed by M89.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M89, with no `sorry`.

## Milestone 90: joint grouped low/high nonzero interface

The model nonzero sum now has the same exact low/high `natAbs` decomposition as the
actual sum.  The joint inputs are

```lean
LargeGroupedLowNonzeroModeDiscrepancy
LargeGroupedHighNonzeroModeDiscrepancy
```

and `largeGroupedNonzeroModeDiscrepancy_of_low_high` assembles them into the grouped
nonzero discrepancy.  Combining M85, M87, and M90 gives the simplified final bridge

```lean
largeMajorArcDiscrepancy_of_grouped_low_high (R Z : ℕ → ℕ)
  (hlow : LargeGroupedLowNonzeroModeDiscrepancy R Z)
  (hhigh : LargeGroupedHighNonzeroModeDiscrepancy R Z) :
  LargeMajorArcDiscrepancy dilatedPrimeModel R .
```

Thus zero modes, exact decomposition, and all algebraic reindexing are finished.  The
large-modulus problem now consists precisely of joint signed low/high `(q,z)` estimates;
M88–M89 supply the radius and oscillatory kernel caps for those estimates.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M90, with no `sorry`.

## Milestone 91: dyadic high-offset shells

High offsets are now partitioned by `Nat.log 2 z.natAbs`.  The new definitions
`highOffsetShell`, `largeActualGroupedHighShell`, and `largeModelGroupedHighShell`
retain the signed coefficients and kernels within each shell.  The exact identities

```lean
largeActualGroupedHigh_eq_sum_shells
largeModelGroupedHigh_eq_sum_shells
largeGroupedHighDifference_eq_sum_shells
```

show that only finitely many shells occur (`j ≤ log₂n`) and that the joint high
discrepancy is their sum.  Within a shell, the M89 oscillatory kernel cap has a uniform
`2^j` denominator.  This is the appropriate scale for a uniform dyadic large-sieve or
dispersion estimate; that analytic estimate remains open.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M91, with no `sorry`.

## Milestone 92: explicit dyadic shell scales

The shell arithmetic is now explicit.  `natAbs_bounds_of_mem_highOffsetShell` proves

```text
2^j ≤ |z| < 2^(j+1)
```

on shell `j`, and `two_pow_le_abs_of_mem_highOffsetShell` provides the corresponding
real inequality.  `largeActualModeKernel_norm_le_shell` specializes the oscillatory cap
to

```text
‖largeActualModeKernel n R z‖ ≤
  (B*(1+log B)/π) * d(z.natAbs) / 2^j .
```

Thus every dyadic shell now has its precise geometric scale and kernel envelope.  The
remaining high-frequency input is a signed coefficient estimate against these shell
envelopes.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M92, with no `sorry`.

## Milestone 93: scalar high-shell envelopes

The complex exponentials have now been removed from the per-shell bounds.  The scalar
envelopes are

```lean
actualHighShellEnvelope
modelHighShellEnvelope
```

The actual envelope sums `‖actualPairCoeff n z‖*d(z.natAbs)` over the shell; the model
envelope sums `gcd(q,n)*‖modelPairCoeff n q z‖`.  The verified estimates are

```lean
largeActualGroupedHighShell_norm_le
largeModelGroupedHighShell_norm_le .
```

They bound the actual and model shell norms by their scalar envelopes times explicit
constants with denominator `π*2^j`.  Thus the remaining high-frequency analysis can be
stated entirely in terms of real coefficient envelopes and dyadic summation.  The signed
input is retained until these proved upper bounds; the necessary envelope summation is
still open.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M93, with no `sorry`.

## Milestone 94: unified signed `(q,z)` summand

Actual and model terms are now combined before estimation.  The new
`groupedNonzeroSummand` is

```text
(actualPairCoeff n z*c_q(z) - modelPairCoeff n q z*c_q(-n))*K_q(z).
```

The exact identities

```lean
largeGroupedNonzeroDifference_eq_doubleSum
largeGroupedHighShellDifference_eq_doubleSum
```

identify both the full grouped nonzero discrepancy and each dyadic high shell with the
corresponding double sum of this single signed summand.  This avoids prematurely
bounding actual and model envelopes separately and is the appropriate object for a
primitive-character or dispersion expansion.  The analytic estimate for the unified
summand remains open.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M94, with no `sorry`.

## Milestone 95: unified low-offset double sum

`largeGroupedLowDoubleSum` restricts the unified M94 summand to low nonzero offsets.
The exact identity

```lean
largeGroupedLowDifference_eq_doubleSum
```

shows that the joint low discrepancy is precisely this double sum.  Together with M94,
both remaining low and high inputs now have the same signed `(q,z)` form; only the
offset range differs.  This completes the common algebraic framework for a shared
primitive-character or dispersion analysis.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M95, with no `sorry`.

## Milestone 96: coprime and noncoprime offset split

The unified double sum is now partitioned by `gcd(z,q)`.  The predicate
`offsetCoprime q z` is `Nat.Coprime z.natAbs q`, with a decidable instance.  The exact
decomposition is

```lean
largeGroupedNonzeroDoubleSum_eq_coprime_add_noncoprime .
```

On the coprime part, `ramanujanPhase_int_of_coprime` proves that the actual Ramanujan
factor is simply `μ(q)`, and `groupedNonzeroSummand_of_coprime` simplifies the unified
summand accordingly.  The noncoprime part remains available for gcd-based primitive
character dispersion.  No analytic estimate for either part is claimed yet.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M96, with no `sorry`.

## Milestone 97: progression endpoint and proper-power decomposition

For a possible BV argument, the progression error now has an exact endpoint form.
`classMass_eq_residuePrefix` identifies the prime class mass with the prime-indicator
`residuePrefix (m-1)`, including the upper-endpoint correction.  The pointwise identity

```lean
primeWeight_add_properPrimePowerWeight
```

and the finite-sum calculation in `classError_eq_mangoldt_sub_proper` give

```text
classError m q b =
  (residuePrefix Λ (m-1) q b - mainMean) -
  residuePrefix properPrimePowerWeight (m-1) q b .
```

Thus a later reduced-center BV estimate can be combined with the existing sparse
proper-prime-power estimates, rather than re-proving prime-indicator bookkeeping.
The BV theorem itself is not yet imported into this file, and no maximal-prefix estimate
is claimed by M97.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M97, with no `sorry`.

## BV import via a small deduplicated inner-arc module (trusted files untouched)

The trusted `RoughFifthMass.lean` and `BulkDensityOne.lean` are kept **unchanged**.  Both
define the same 210 public `OAI.LargePrimeGaps` declarations (`SiegelWalfisz`,
`primeCharacterPrefix`, `primeCharacterError`, …), so importing both into one file fails
with a duplicate-declaration error (verified: `environment already contains
'OAI.LargePrimeGaps.productCharacter'`).  The dossier needs `RoughFifthMass` for BV
(`roughFifthBVSubHalf`, large sieve, Vaughan) and `BulkDensityOne` for the inner-arc lemmas
(`GoldbachMajorArc.Polylog`, `BulkCircle`); these unique parts are disjoint.

The deduplication is done on the **small** module.  In `BulkDensityOne` the entire shared
OAI block is the contiguous prefix (lines 1–3905, all 212 declarations also present in
`RoughFifthMass`, none unique); the inner-arc lemmas start at line 3906.  Our own module
`Conjectures.Goldbach.BulkDensityOneDup` is that inner-arc tail (≈6,500 lines, 0.29 MiB)
with `import Conjectures.Goldbach.RoughFifthMass` supplying the OAI material.  The dossier
imports `RoughFifthMass` + `BulkDensityOneDup` (never `BulkDensityOne`), so there is no
duplicate.  Verified: the four-import combination compiles, BV and the inner-arc lemmas are
accessible, and both depend only on `propext, Classical.choice, Quot.sound`.

Because `BulkDensityOneDup` is small, a single-file submission can **inline it** into the
proof file: dossier (0.54 MiB) + `BulkDensityOneDup` (0.29 MiB) ≈ **0.83 MiB < 2 MiB**, with
`RoughFifthMass`, `FrontierType2B1B4`, `BilinearExpansion` kept as trusted imports (community
closure 3).  No separate duplicate module needs to be published.  The earlier
`RoughFifthMassDedup` (dedup of the large module, 1.70 MiB) is superseded by this approach.

## Milestone 98: class errors bounded by BV plus proper powers

The deduplicated BV import is now used analytically.
`residuePrefix_properPrimePowerWeight_le` gives every residue-prefix proper-power mass
the global `2√N log N` cap.  Then `classError_abs_le_bv` proves for `b < q` and
`b.Coprime q`

```text
|classError m q b| ≤
  endpointError (m-1) q + 1/φ(q) + 2√(m-1) log(m-1) .
```

The proof combines M97's exact decomposition with the library's
`endpointClassError_le`, handling the zero endpoint separately and the natural/real
predecessor cast explicitly.  This is the pointwise bridge from the current progression
errors to the proved BV theorem.  Summing it into a maximal-prefix large-modulus
estimate, including the proper-power contribution without overcounting residue classes,
remains open.

## Milestone 99: summed class errors and weighted BV

The coprime progression errors now have a summed interface.  The definitions are

```lean
coprimeClassErrorEnergy
properResidueMass
weightedEndpointError
```

and `coprimeClassErrorEnergy_le` proves

```text
coprimeClassErrorEnergy m Q ≤
  weightedEndpointError m Q + Q + properResidueMass m Q .
```

The totient weight is necessary: each modulus has `φ(q)` coprime classes.  The sharp
`classError_abs_le_bv_exact` retains the proper-power residue mass rather than replacing
it by the coarser M98 cap, so no residue-class overcount is hidden.

Finally, `endpointError_sum_bv` gives BV at every sufficiently large endpoint and every
cutoff below its chosen power, and `weightedEndpointError_bv` supplies the corresponding
totient-weighted estimate with the cutoff as an explicit factor.  The remaining analytic
work is to estimate `properResidueMass` and transport these bounds through the
maximal-prefix large-modulus energy.

## Milestone 100: proper residue mass without class overcounting

The separate proper-power term is now bounded.  For each modulus,
`sum_coprime_residuePrefix_proper_le` proves that the sum over coprime residue classes
is at most the uncut global proper-prime-power mass: `k % q` determines at most one
class.  Summing over moduli gives

```lean
properResidueMass_le :
  properResidueMass m Q ≤ Q * (2*√(m-1)*log(m-1)) .
```

Thus the proper-power term in M99 has an explicit bound with no `φ(q)` overcount.
The next step is to use weighted BV on the endpoint term and transport the combined
class estimate into the large-modulus energy.

## Milestones 101–104: BV class estimates and maximal-prefix energy

M101 combines weighted BV, the endpoint correction, and M100 into
`coprimeClassErrorEnergy_bv`, with all terms explicit.

M102 splits full class energy exactly into coprime and noncoprime parts.  The
noncoprime side uses unique residue classes and the library's
`vonMangoldt_noncoprime_sum_le`, giving `noncoprimeClassErrorEnergy_le` at only a
logarithmic sparse-support cost.  The full split is
`fullClassErrorEnergy_eq_coprime_add_noncoprime`.

M103 defines `prefixClassEnergy N Q` as the sum of full class energies over all prefixes
and proves

```lean
prefixError_le_prefixClassEnergy
```

for every reduced center with `q ≤ Q`.  Thus the maximal-prefix error is now controlled
by an explicit sum over prefix class energies.  M104's `fullClassErrorEnergy_bv` combines
BV, proper powers, and sparse noncoprime support into the single-prefix estimate needed
for that sum.  Summing these estimates with uniform cutoff arithmetic remains the next
analytic step.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M101–M104, with no `sorry`.

## Milestone 105: small/large prefix split for BV

Prefix energy is now split by BV eligibility.  `largePrefixSet` contains precisely the
prefixes satisfying the threshold and power-cutoff conditions; `smallPrefixSet` is its
complement.  The exact decomposition is

```lean
prefixClassEnergy_eq_small_add_large .
```

For the large part, `largePrefixClassEnergy_bv` applies `fullClassErrorEnergy_bv`
pointwise and sums the explicit BV/proper-power/noncoprime bound.  The threshold ordering
`N ≤ N₀` is stated explicitly so the eventual BV hypothesis is used correctly.  The
small-prefix trivial-support bound and the final summation/asymptotics remain to be done.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M105, with no `sorry`.

## Milestones 106–107: explicit small-prefix logarithmic bound

The complementary trivial estimate is now proved.  Unique residue classes give
`sum_residuePrefix_primeWeight_le_psi`, and the coprime means sum to `m`, yielding

```text
fullClassErrorEnergy m Q ≤ Q*(ψ(m-1)+m) .
```

Using `Chebyshev.psi_le`, `fullClassErrorEnergy_le_log` converts this to an explicit
bound involving `(log 4+1)*m` and `2√(m-1) log(m-1)`.  `smallPrefixClassEnergy_le_log`
sums exactly that bound over the small-prefix set.  Thus both halves of M105 now have
proved estimates: BV on large prefixes and this elementary logarithmic bound on small
prefixes.  The remaining work is the final cutoff-dependent asymptotic summation and
transport into large-modulus energy.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M106–M107, with no `sorry`.

## Milestone 108: uniform maximal-prefix interface

The prefix-sum interface is now supplemented by the sharper
`prefixError_le_of_uniform_fullClassErrorEnergy`: if every prefix satisfies
`fullClassErrorEnergy m Q ≤ E`, then `prefixError ≤ E` directly.  No summation over
prefixes is needed.  This avoids an unnecessary factor of `N` and is the correct way to
use uniform BV or trivial-support estimates at all prefixes.

The next step is to combine the M104 BV-eligible bound and the M107 logarithmic bound
into such a uniform estimate, then transport it to the large-modulus energy.

## Milestones 109–120: dilated skirt atoms and the Beaumont short-window route

The skirt investigation now uses `BeaumontOneSidedHoleCluster`, including its proved
short-progression/Fourier estimates.  The work is atomwise; no total skirt discrepancy is
claimed.

M109 defines `dilatedAtomError`, retaining both the long endpoint `n/a` and the short
truncation `cutoffU n`.  The exact signed identities
`dilatedPrimePart_sub_model_eq_sum_atomError` and
`actual_sub_dilatedPrimeModel_eq_atomErrors_add_power` preserve the Möbius weights and the
separate proper-prime-power part.  A sharp finite Cauchy--Schwarz lemma then bounds the
pointwise squared error by the weighted atom energies plus the proper-power energy.

M110 defines `dilatedShortWindow n q a`, asymptotically `q*n/(12*a*cutoffH n)`, and proves
the dilated low-frequency condition `6*h*(a*ρ) ≤ 1`.  M111 proves the exact adapters to
`GoldbachGRHAnalytic.errorCoeff`: the reduced dilated center, root `GoldbachMajorArc` unit
mean, prime sum, and geometric kernel are all identified explicitly.

M112 transports one long atom to the Beaumont denominator errors.  After the necessary
change of variables `y=aβ`, the correct scaled statement is

```text
a * (full symmetric arc energy of atom a)
  ≤ denominatorError (q/gcd(a,q)) (n/a) (a*H/n) .
```

M113 aggregates this over original centers, allowing a crude `R²` collision/count factor:

```text
a * dilatedLongAtomArcEnergy n R a
  ≤ R² * totalError (n/a) R (a*H/n) .
```

The original paper-scale route requiring roughly `h ≥ N^(5/8)` does fail near the largest
atoms.  The Beaumont route instead requires `Q²*N^(4/9) ≤ h`, and this condition is now
proved uniformly over the whole band.  Its real-variable core is
`beaumont_atom_scale_key`; at `a ≤ n^(1/4)` it retains a polynomial `n^(1/12)` margin after
fixed logarithmic losses.  Floor bounds for `n/a` and the short window, the explicit height
envelope `H ≤ 4096*n^(1/3)*log²n`, and global lower bounds for both `h` and `H` are proved.

M114 generalizes the Beaumont numerical budget from its fixed `log⁻⁴` conclusion to any
fixed logarithmic exponent (`energy_charge_pow` and `totalError_small_pow`).  M118 packages
all basic size, positivity, radius, and Gallagher conditions; M119 proves the endpoint and
diagonal budgets uniformly.  The final per-atom theorem is

```lean
dilatedLongAtomArcEnergy_small_pow (B : ℕ)
```

which gives, eventually and uniformly in the atom band,

```text
a * dilatedLongAtomArcEnergy n (longModulusCutoff n) a
  ≤ (longModulusCutoff n)² * ((n/a) / log(n/a)^B) .
```

This is a genuine arbitrary-logarithmic-saving analytic estimate for every long atom.

**Remaining obstruction.**  This per-atom theorem does not by itself prove
`skirtErrorEnergy = o(n)`.  Summing the displayed estimates after the pointwise Cauchy step
introduces positive powers of the atom count.  Arbitrary logarithmic saving cannot absorb a
fixed positive power.  A joint variance/dispersion estimate, additional cancellation between
atoms, or a sharper structural summation is still required.  The short-truncation energy,
proper-prime-power energy, and dilated model energy must also remain separate.  Thus no
unconditional `SkirtMajorArcDiscrepancy` is claimed after M120.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M109–M120, with no `sorry`.

## Milestones 121–125: Parseval and the short-truncation skirt energy

The short component can be treated independently of the long-atom joint variance problem.
M121 proves full-circle dilation invariance and Parseval for arbitrary finite exponential
polynomials (`integral_poly_norm_sq_mul_nat_eq` and
`integral_poly_norm_sq_mul_nat_parseval`).  Translation invariance of prime-sum energy is
proved directly by Parseval: translation multiplies each coefficient by a unit-modulus phase.

M122 gives the elementary full-circle endpoint-error bound

```text
∫ ‖dilated endpoint error‖² ≤ 2*(N+1)*(log²N+1),
```

using the proved prime-sum energy estimate, kernel Parseval, and the unit-mean norm bound.
M123 defines the exact short atom error and proves the signed weighted-sum identity.  Summing
the sharp pointwise Cauchy estimate over centers gives a full-circle short-error bound in
terms of the atom divisor-square sum.

The existing divisor mean-square theorem controls that sum by `A*(1+log A)³`.  Since the short
length is `U = cutoffU n ≈ n^(1/16)`, the resulting full-circle estimate is

```text
dilatedShortErrorFullCircleEnergy_small
```

with an explicit intermediate scale `256*n^(9/16)*log⁷n`, hence `o(n)`.

Finally M125 proves `interval_skirt_energy_le_period` by adjacent-interval integration and
periodicity, and establishes

```lean
dilatedShortErrorSkirtEnergy_small
```

on the exact two-sided skirt used by `SkirtMajorArcDiscrepancy`.  The required geometric
condition `cutoffH n/n ≤ 1/2` is proved eventually from the existing arc-cutoff estimate.

Thus the short-truncation contribution is now proved.  Still open are the joint long-atom
error, the proper-prime-power contribution, and the dilated model energy.  The per-atom
Beaumont theorem does not by itself close the long sum: a naive atomwise Cauchy summation
leaves a positive atom-count power, which logarithmic saving cannot absorb.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M121–M125, with no `sorry`.

## Milestone 126: model main term after removing the zero mode

The modeled wide arcs are exactly the zero-cutoff case of the existing large-model Fourier
expansion.  `modeledShiftedArcSum_eq_large_zero` proves this identification for an arbitrary
model, and `modeledShiftedArcSum_eq_largeModelFourierSum` specializes the existing exact
Fourier/sinc expansion to `dilatedPrimeModel`.

Consequently the full model main-term error has the exact identity

```text
diagonalSum - modeledWide
  = (diagonalSum - largeModelNonzeroFourierSum n 0)
    - largeModelZeroFourierSum n 0 .
```

The new predicate `NonzeroModelMainTerm` isolates the first residual.  Since
`largeModelZeroFourierSum_small` applies at the constant zero cutoff,
`modelMainTerm_dilatedPrimeModel_of_nonzero` proves that this residual implies
`ModelMainTerm dilatedPrimeModel`.

This eliminates the complete model zero mode without using any skirt or large-modulus
assumption.  The remaining signed nonzero model-to-diagonal evaluation, including its
singular-series and archimedean content, is still unproved; no unconditional main-term
result is claimed.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M126, with no `sorry`.

## Milestone 127: exact diagonal atom quadruple

`diagonalSum_eq_dilated_quadruple` applies full-circle orthogonality to the already-proved
weighted phase-quadruple expansion.  It identifies `diagonalSum n` with the signed sum over
atoms `a,a'`, long endpoints `j,k`, Möbius weights, and von Mangoldt weights, retaining exactly
the diagonal condition

```text
a*j + a'*k = n .
```

Thus the nonzero model residual from M126 now has an explicit arithmetic target: its signed
model coefficients and sinc kernels must reproduce this atom quadruple.  This step is exact
algebra and integration only.  It does not yet evaluate the model's singular series or prove
the remaining nonzero model-to-diagonal estimate.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M127, with no `sorry`.

## Milestone 128: nonzero model in the diagonal atom variables

M128 removes the abstract indices `i,j : dilatedModelIndexSet` from the nonzero model.  The new
`dilatedModelAtomScalar n q a j` combines the old long and short branches into the explicit
signed difference of their two supported coefficients.  The lemmas
`sum_dilatedModelScalar_branches`, `sum_dilatedModelScalar_pair`, and
`largeModelNonzeroBranchSum_eq_atom` handle the branch summation separately, avoiding a costly
whole-expression elaboration.

The main identity is

```lean
largeModelNonzeroFourierSum_eq_atomQuadruple
```

for an arbitrary denominator cutoff, hence in particular for `largeModelNonzeroFourierSum n 0`.
It uses atoms `a,a'` and frequencies `j,k`, exactly the variable names and frequency condition
`a*j+a'*k-n` of M127.  The reduced-modulus local means, truncated Möbius weights, Ramanujan
phase, sinc kernel, and nonzero sign condition are all retained.  No absolute value or norm is
introduced.

M126–M128 therefore give an exact common framework for the remaining main-term comparison:
M127's diagonal atom quadruple versus M128's signed nonzero model quadruple.  The singular-series
and archimedean evaluation remains unproved.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M128, with no `sorry`.

## Milestone 129: explicit singular kernels for the nonzero model

Following the model-transfer picture, M129 separates arithmetic, support, and archimedean
factors.  `dilatedModelSupport` is the signed long-minus-short indicator,
`dilatedModelLocalFactor` is the Möbius/totient factor at the reduced modulus, and
`dilatedModelAtomScalar_eq_factor` proves the resulting factorization of the M128 atom
coefficient.

The denominator sum is now packaged as `dilatedModelSingularKernel`: a product of the two
reduced local factors and their truncated Möbius weights, multiplied by the signed Ramanujan
phase and the wide-arc sinc kernel.  The exact identity

```lean
largeModelNonzeroFourierSum_eq_singularKernel
```

moves the denominator sum inside the atom quadruple.  At cutoff zero it covers all modeled wide
arcs and leaves the nonzero frequency condition intact.

This is the form on which the BandTail/GoldbachGRHSignedModel prefix, factorization, and tail
machinery can be tested.  That machinery is written for the standard coefficient
`GoldbachExplicitModeledMajor.coefficient q n`; the present dilated atom-pair coefficients have
two potentially different reduced moduli, so no direct application or main-term estimate is
claimed yet.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M129, with no `sorry`.

## Milestone 130: local arithmetic bounds for the singular kernel

Three quantitative controls are now proved for the M129 factorization:

* `dilatedModelSupport_norm_le`: every signed long-minus-short support factor has norm at most
  one;
* `dilatedModelLocalFactor_norm_le`: the local Möbius/totient factor at a positive original
  modulus is bounded by the reciprocal totient of its reduced modulus;
* `dilatedModelArithmeticPair_norm_le`: the full atom-pair arithmetic factor is bounded by the
  product of the two absolute truncated-Möbius weights divided by the two reduced totients,
  times the sharp factor `gcd(q,n)` from the Ramanujan phase.

These bounds preserve the reduced-modulus dependence needed for subsequent prefix and tail
estimates.  They are local caps only: no summation over denominators or frequencies and no
nonzero model-to-diagonal estimate is claimed yet.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M130, with no `sorry`.

## Milestone 131: classical coefficient on atom-coprime moduli

`goldbachExplicit_ram_eq` identifies the separately defined Ramanujan sums in
`GoldbachExplicitModeledMajor` and `GoldbachMajorArc`.  Using that bridge,
`dilatedModelArithmeticPair_eq_coefficient_of_coprime` proves that when both atoms are coprime to
`q`, the M129 arithmetic pair is exactly

```text
lowMoebiusWeight(a) * lowMoebiusWeight(a') * coefficient q n .
```

The real-valued companion `dilatedModelArithmeticPair_re_of_coprime` identifies its real part
with the same real weight times `BandTail.F n q / q` on positive moduli.

Thus the standard coefficient bounds, factorization, and signed harmonic suffix machinery now
apply directly on the atom-coprime regime.  General moduli still have two independently reduced
moduli, and the nonzero sinc weight remains in the singular kernel.  No full residual estimate is
claimed.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M131, with no `sorry`.

## Milestone 132: multiplicativity of the weight-free reduced pair

M132 proves the coprime-modulus arithmetic needed for an Euler-factor treatment:

* `dilatedModulus_mul_of_coprime` gives
  `dilatedModulus (q*r) a = dilatedModulus q a * dilatedModulus r a`;
* `dilatedModelLocalFactor_mul_of_coprime` proves multiplicativity of the reduced
  Möbius/totient factor;
* `ramanujanPhase_neg_nat_mul_of_coprime` proves multiplicativity of the target Ramanujan phase.

The new `dilatedModelReducedPair` deliberately omits the fixed truncated-Möbius weights.
`dilatedModelReducedPair_mul_of_coprime` proves that it is multiplicative, while
`dilatedModelArithmeticPair_eq_weights_mul_reducedPair` restores the weights exactly once.
This avoids the erroneous weight squaring that a naive multiplicativity statement for the full
arithmetic pair would produce.

The next task is the Euler-factor evaluation and comparison with M127's diagonal quadruple.
That calculation, including the atom-noncoprime prime-power regimes and sinc summation, remains
open.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M132, with no `sorry`.

## Milestone 133: generic prime factors and their finite products

`dilatedModelArithmeticPair_prime_of_not_dvd` evaluates a prime factor when `p ∤ a` and
`p ∤ a'`: the arithmetic pair is the fixed truncated-Möbius weight product times the classical
`localCoefficient p n`.

Its finite-product version, `dilatedModelArithmeticPair_prod_primes_of_not_dvd`, gives the exact
formula

```text
arithmeticPair at ∏p
  = (weight a * weight a') * ∏ localCoefficient p n
```

for a finite set of primes dividing neither atom.  The proof combines the M131 classical bridge
with the proved `coefficient_prime_product`; the fixed weights remain outside the Euler product.

This completes the generic Euler-factor evaluation.  The exceptional factors with `p ∣ a` or
`p ∣ a'`, their assembly with the generic product, and the subsequent sinc/diagonal comparison
remain to be proved.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M133, with no `sorry`.

## Milestone 134: complete prime-local classification

M134 evaluates the exceptional prime factors omitted by M133:

* `dilatedModelLocalFactor_prime_of_dvd`: if `p ∣ a`, the reduced local factor is `1`;
* `dilatedModelLocalFactor_prime_of_not_dvd`: otherwise it is `-1/(p-1)`;
* `ramanujanPhase_prime`: the phase is `p-1` when `p ∣ n`, and `-1` otherwise.

The new real `dilatedModelPrimeFactor` covers all divisibility cases.  If exactly one atom is
divisible by `p`, it is `-1` when `p ∣ n` and `1/(p-1)` otherwise.  If both atoms are divisible,
it is `p-1` when `p ∣ n` and `-1` otherwise.  If neither is divisible, it is the classical
`localCoefficient p n`.

`dilatedModelArithmeticPair_prime` proves the unified formula with the fixed Möbius-weight
product outside.  Thus every prime-local factor is now explicit.  Still open are assembly of
these local factors over general moduli, their summation with the nonzero sinc kernel, and the
final comparison with the diagonal quadruple.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M134, with no `sorry`.

## Milestone 135: squarefree Euler-product assembly

M135 assembles the prime-local classification over general squarefree moduli.
`dilatedModelReducedPair_prime` removes the fixed Möbius weights from the prime-local formula,
and `dilatedModelReducedPair_prod_primes` proves finite-product multiplicativity using M132.
After reindexing `q` as the product of its prime factors,
`dilatedModelReducedPair_primeFactors` identifies the reduced pair with the product of the
explicit `dilatedModelPrimeFactor` values.

The final identity is

```lean
dilatedModelArithmeticPair_of_squarefree
```

which writes the arithmetic pair on every squarefree `q` as the fixed Möbius-weight product times
the finite Euler product over `q.primeFactors`.  The fixed weights occur exactly once.

The next obstruction is global rather than local: this Euler product must be summed with the
nonzero sinc kernel and compared with the diagonal atom quadruple.  No main-term asymptotic is
claimed yet.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M135, with no `sorry`.

## Milestone 136: squarefree and higher-prime-power singular kernels

M136 transports the squarefree arithmetic formula into the global kernel.
`dilatedModelSquarefreeSingularKernel` and `dilatedModelHigherPowerSingularKernel` restrict the
denominator sum to squarefree and non-squarefree moduli respectively, and
`dilatedModelSingularKernel_eq_squarefree_add_higherPower` proves their exact sum decomposition.

The squarefree part is further evaluated by
`dilatedModelSquarefreeSingularKernel_eq_eulerSum`: every summand is the fixed Möbius-weight
product times the finite product of `dilatedModelPrimeFactor` over `q.primeFactors`, multiplied
by the original signed sinc kernel.

This makes the remaining global task explicit: evaluate or control the squarefree Euler sum and
the separate higher-prime-power sum, then compare their combination with M127's diagonal atom
quadruple.  Neither global sum has been estimated yet.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M136, with no `sorry`.

## Milestone 137: the atom-coprime singular kernel is entirely squarefree

M137 closes the arithmetic regime in which both atoms are coprime to the denominator.
`dilatedModelCoprimeHigherPowerSingularKernel_eq_zero` uses the M131 classical bridge and the
proved vanishing of the standard coefficient on non-squarefree moduli to show that the
higher-prime-power contribution is zero.  Consequently
`dilatedModelCoprimeSingularKernel_eq_squarefree` identifies the complete atom-coprime kernel
with its squarefree part.

This is exactly the regime covered by the classical coefficient bounds, factorization, and
BandTail harmonic suffix machinery.  The genuinely dilated noncoprime contribution remains
outside this result.  No estimate of the full nonzero residual or diagonal match is claimed.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M137, with no `sorry`.

## Milestone 138: coprime and exceptional global singular kernels

M138 turns the local arithmetic classification into an exact partition of the complete denominator
sum.  Three kernel components are now defined separately:

* `dilatedModelCoprimeSquarefreeSingularKernel`, for squarefree moduli coprime to both atoms;
* `dilatedModelExceptionalSquarefreeSingularKernel`, for squarefree moduli meeting either atom;
* `dilatedModelExceptionalHigherPowerSingularKernel`, for the remaining non-squarefree moduli.

The M137 vanishing theorem identifies the first component with the complete atom-coprime kernel
(`dilatedModelCoprimeSquarefreeSingularKernel_eq_coprime`).  The exceptional squarefree component
retains the explicit finite Euler product from M135 through
`dilatedModelExceptionalSquarefreeSingularKernel_eq_eulerSum`.

Finally,

```lean
dilatedModelSingularKernel_eq_coprimeSquarefree_add_exceptional
```

proves that these three components sum exactly to the original singular kernel.  Thus all
non-squarefree coprime moduli have been removed, while every genuinely dilated noncoprime
contribution is preserved without an estimate or a triangle-inequality step.

The next task is to factor the exceptional moduli into their prime part meeting the atoms and a
coprime classical part, and to evaluate the coprime singular series with its signed sinc kernel.
No global main-term estimate or diagonal comparison is claimed yet.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M138, with no `sorry`.

## Milestone 139: exceptional prime support times a classical coprime cofactor

M139 gives the canonical factorization for every positive denominator, including higher prime
powers.  `dilatedModelExceptionalPart q a a'` collects each full prime power in `q` whose prime
divides `a*a'`; `dilatedModelGenericPart q a a'` collects the complementary prime powers.

The reconstruction identity

```lean
dilatedModelExceptionalPart_mul_genericPart
```

proves that their product is exactly `q`.  Both factors are positive and coprime to each other,
and the generic factor is coprime to each atom.  Every prime divisor of the exceptional factor is
proved to divide `a*a'`, so no exceptional prime can leak into the generic cofactor.

On a modulus coprime to both atoms, the new
`dilatedModelReducedPair_eq_coefficient_of_coprime` identifies the weight-free arithmetic pair
with the classical major-arc coefficient.  Combining this with multiplicativity gives the global
pointwise formula

```lean
dilatedModelReducedPair_eq_exceptional_mul_classical
```

and its weighted companion

```lean
dilatedModelArithmeticPair_eq_exceptional_mul_classical
```

Thus every denominator arithmetic pair is exactly:

```text
fixed Möbius-weight product
  * reduced pair on the atom-exceptional prime powers
  * classical coefficient on the generic coprime prime powers.
```

The fixed weights occur exactly once.  The identity applies both to exceptional squarefree moduli
and to exceptional higher-power moduli, without a non-squarefree coefficient incorrectly appearing
on the exceptional factor.  Global reindexing, singular-series tails, and sinc/diagonal estimates
remain open.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M139, with no `sorry`.

## Milestone 140: the coprime singular series in classical harmonic form

M140 evaluates the complete atom-coprime squarefree arithmetic in the standard notation used by
BandTail.  First,

```lean
dilatedModelCoprimeSquarefreeSingularKernel_eq_classicalCoefficient
```

writes every summand as the fixed Möbius-weight product, the classical
`GoldbachExplicitModeledMajor.coefficient q n`, and the original complex signed sinc kernel.

The new `dilatedModelCoefficient_eq_harmonic` proves that this coefficient is real and equals
`BandTail.F n q / q`.  Consequently
`dilatedModelCoprimeSquarefreeSingularKernel_eq_harmonic` gives the full complex identity

```text
coprime squarefree kernel
  = ∑q complex(real weight product * F n q / q) * wideArcModeKernel(q,h).
```

Finally `dilatedModelCoprimeSquarefreeSingularKernel_re` and
`dilatedModelCoprimeSquarefreeSingularKernel_im` pull the fixed real weights outside the denominator
sum and identify the real and imaginary parts with `F n q / q` times respectively the real and
imaginary parts of the signed sinc kernel.  The complete complex kernel is retained throughout;
no absolute-value replacement or unweighted main-term claim is made.

This is exactly the interface required for the existing harmonic prefix/suffix estimates.  Those
estimates must still be combined with the exceptional-prime correction from M139 and with the
quadruple sinc summation.  No full residual estimate or diagonal match is claimed yet.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M140, with no `sorry`.

## Milestone 141: moving-cutoff prefix and suffix for the coprime kernel

M141 introduces `dilatedModelCoprimeSquarefreePrefixKernel` and
`dilatedModelCoprimeSquarefreeSuffixKernel` at an arbitrary cutoff `K`; specializing `K` to a
function of `n` therefore gives the required moving-cutoff decomposition without changing the
interface.

The exact identity

```lean
dilatedModelCoprimeSquarefreeKernel_eq_prefix_add_suffix
```

partitions the original denominator set by `q ≤ K` and `K < q`.  Both pieces retain their complete
complex signed sinc kernels.  The companion results

```lean
dilatedModelCoprimeSquarefreePrefixKernel_eq_harmonic
dilatedModelCoprimeSquarefreeSuffixKernel_eq_harmonic
```

write each piece with the classical real harmonic coefficient `BandTail.F n q / q` and the fixed
Möbius-weight product.

Finally

```lean
dilatedModelSingularKernel_eq_coprimePrefix_add_coprimeSuffix_add_exceptional
```

combines this split with M138, leaving exactly four signed components: coprime prefix, coprime
suffix, exceptional squarefree, and exceptional higher power.  In particular, applying a harmonic
prefix or suffix estimate cannot silently discard the atom-coprime restriction or either
exceptional correction.

The remaining task is to control the sinc-weighted harmonic prefix/suffix and then sum these four
components over the atom quadruple.  No such global estimate is claimed yet.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M141, with no `sorry`.

## Milestone 142: real sinc kernels and real coprime prefix/suffix sums

The archimedean transform is real, so M142 removes the unnecessary complex analytic degree of
freedom.  `wideArcModeRealKernel` is the real zero-mode/sine formula, and
`wideArcModeKernel_eq_real` proves that its coercion is exactly the original complex kernel.  The
real and imaginary projections are identified by `wideArcModeKernel_re` and
`wideArcModeKernel_im`.

The existing two quantitative caps are transported to the real formula:

```lean
wideArcModeRealKernel_abs_le_two_radius
wideArcModeRealKernel_abs_le_inv
```

Thus nonzero modes retain both the zero-mode-height cap and the oscillatory `1/(π|m|)` cap.

Using the harmonic formulas from M141,
`dilatedModelCoprimeSquarefreePrefixKernel_im` and
`dilatedModelCoprimeSquarefreeSuffixKernel_im` prove that both moving-cutoff pieces are real.
Consequently `dilatedModelCoprimeSquarefreeSingularKernel_im_eq_zero` proves reality of the full
coprime squarefree kernel.  The new real-part formulas

```lean
dilatedModelCoprimeSquarefreePrefixKernel_re
dilatedModelCoprimeSquarefreeSuffixKernel_re
```

leave only a real harmonic coefficient times `wideArcModeRealKernel`, with the fixed Möbius weights
outside the denominator sum.

This reduces the next analytic task to real signed sinc-weighted harmonic sums; no norm or global
smallness estimate is claimed yet.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M142, with no `sorry`.

## Milestone 143: logarithmic reciprocal-totient caps for real harmonic sinc sums

M143 supplies the first actual analytic bounds for the M142 real sums.
`dilatedModelHarmonicCoeff_abs_le` bounds `|BandTail.F n q / q|` by `1/φ(q)`.  A self-contained
divisor-antidiagonal argument then proves

```lean
dilatedModelSum_inv_totient_le :
  ∑ q ≤ Q, 1/φ(q) ≤ (1 + log Q)^2.
```

Combining this with the two real sinc caps gives, for an arbitrary finite denominator set below
`B`, both

```lean
dilatedModelHarmonicSincSum_abs_le_inv
dilatedModelHarmonicSincSum_abs_le_radius
```

with respective archimedean factors `1/(π|m|)` and `2H/n`, and common arithmetic factor
`(1+log B)^2`.

These bounds are specialized to the actual moving-cutoff pieces by

```lean
dilatedModelCoprimeSquarefreePrefixKernel_re_abs_le_inv
dilatedModelCoprimeSquarefreeSuffixKernel_re_abs_le_inv
dilatedModelCoprimeSquarefreePrefixKernel_re_abs_le_radius
dilatedModelCoprimeSquarefreeSuffixKernel_re_abs_le_radius
```

with the absolute Möbius-weight product retained outside.  The estimates apply to signed sums;
they do not replace them by an unrelated energy statement.  They are still only finite caps:
after quadruple summation the logarithmic and frequency losses must be controlled, and signed
cancellation may still be necessary.  No `o(n)` conclusion is claimed.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M143, with no `sorry`.

## Milestone 144: exact model numerics reject naive quadruple use of the M143 caps

The new executable diagnostic `dilated_model_numerics.py` evaluates the finite dilated model in
exact atom arithmetic (apart from floating-point roundoff).  For each denominator it forms the
dilated atom wave, convolves it once, and applies the signed target Ramanujan phase and real sinc
kernel.  Repeating the construction with only atom-coprime waves gives the coprime component;
subtraction preserves the complete exceptional contribution.  The model waves use the same unit
Dirichlet-kernel coefficients as `dilatedModelAtomScalar`, not the actual `Λ`-weighted atom waves.
A separate direct unit-kernel quadruple-loop check at `n = 100` and `n = 200` agrees with both the
nonzero and zero convolution totals.

Selected normalized values are:

| n | coprime nonzero/n | exceptional squarefree/n | exceptional higher-power/n | M143 oscillatory quadruple cap/n |
|---:|---:|---:|---:|---:|
| 1000 | -0.384 | 0.373 | -0.055 | 70.8 |
| 5000 | 0.627 | 0.593 | 0.143 | 216 |
| 10000 | -1.684 | -2.356 | -0.260 | 330 |
| 20000 | -2.219 | 0.691 | -0.233 | 443 |
| 50000 | -1.011 | 0.663 | -0.133 | 689 |

The radius cap is vastly larger (already about `7.4*10^6` after division by `n` at `n=1000`).
Thus summing either M143 cap over the atom quadruple does not approach the required `o(n)` budget.
The exceptional squarefree contribution is of the same visible order as the coprime contribution;
the higher-power contribution is smaller in these samples but remains signed and nonzero.  There
is no numerical basis for discarding either as individually small.

All tested `n` are far inside the pre-asymptotic overlapping-arc regime, and the zero mode is very
large there.  Consequently these data are not asymptotic evidence about the truth of the main-term
identity.  They are a negative result about a proof strategy: the next argument must retain joint
`q,h` convolution or dyadic signed cancellation rather than sum per-atom caps.  No Lean theorem or
asymptotic estimate is asserted on the basis of these numerics.

## Milestone 145: joint denominator-frequency modes

M145 changes the formal organization in the direction indicated by M144.
`dilatedModelJointMode n q m` collects every atom quadruple with frequency exactly `m`, before any
norm estimate.  Thus it is the finite arithmetic convolution at one denominator and frequency;
the target Ramanujan phase and real sinc kernel remain outside this convolution.

The finite envelope `dilatedModelFrequencyEnvelope n = n*(lowCut n+1)` is proved to contain every
possible quadruple frequency.  The exact identity

```lean
largeModelNonzeroFourierSum_eq_jointMode
```

then writes the full nonzero model as a sum first over denominators and then over nonzero integer
frequencies in that envelope.  Each summand is the joint atom mode times the original Ramanujan
phase and archimedean kernel.  No atomwise triangle inequality is used, and no exceptional
contribution is discarded.

This is the required interface for dyadic `|m|` shells and joint signed estimates.  The M143 caps
remain available locally, but the global problem is now expressed without their lossy quadruple
summation.  No dyadic smallness estimate is claimed yet.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M145, with no `sorry`.

## Milestone 146: exact dyadic shells for joint nonzero frequencies

M146 partitions the M145 frequency envelope without losing any signed term.
`dilatedModelNonzeroFrequencySet` is the nonzero integer envelope, and
`dilatedModelFrequencyShell n ℓ` selects frequencies with `Nat.log 2 |m| = ℓ`.  The characterization

```lean
mem_dilatedModelFrequencyShell
```

proves that this is exactly the conventional condition `2^ℓ ≤ |m| < 2^(ℓ+1)` inside the envelope.

`dilatedModelFrequencyShellCount` gives a finite cover by `log₂(2X)+1` shells.  A fiberwise-sum
argument proves

```lean
dilatedModelNonzeroFrequencySum_eq_dyadic
```

for every denominator.  The joint contribution of one shell is packaged as
`dilatedModelJointDyadicBlock`, and finally

```lean
largeModelNonzeroFourierSum_eq_dyadic
```

writes the complete nonzero model as the exact finite sum over denominators and dyadic blocks.
The Ramanujan phase, joint atom convolution, and sinc kernel all remain intact.  No absolute-value
or energy substitute is introduced.  The next task is a signed estimate for individual blocks and
for their sum over `ℓ`; no such estimate is claimed yet.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M146, with no `sorry`.

## Milestone 147: geometrically weighted joint-mode mass bounds

M147 gives the first estimates of the exact M146 blocks.  `dilatedModelJointDyadicMass n q ℓ`
sums the norms of the joint atom modes times their target Ramanujan phases inside one shell; it
does not expand the joint mode into an absolute atom quadruple.

The oscillatory sinc bound and the lower endpoint `|m| ≥ 2^ℓ` yield

```lean
dilatedModelJointDyadicBlock_norm_le_inv
```

with the explicit factor `1/(π*2^ℓ)`.  Summing over shells gives
`dilatedModelJointDyadicSum_norm_le`, and one further denominator sum proves

```lean
largeModelNonzeroFourierSum_norm_le_jointDyadicMass
```

for the complete nonzero model.  Its right-hand side is the sum of joint shell masses divided by
`π*2^ℓ`, so high-frequency shells have an explicit geometric discount.

This is still a cap rather than an `o(n)` estimate: the joint masses must now be bounded without
returning to the lossy atomwise quadruple sum.  The exact signed convolution inside each mass is
preserved for that purpose.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M147, with no `sorry`.

## Milestone 148: total joint mass and the geometric shell sum

M148 introduces `dilatedModelJointTotalMass`, the sum of joint mode masses over the entire nonzero
frequency envelope.  Every shell mass is bounded by this total through
`dilatedModelJointDyadicMass_le_total`.

The geometric series estimate `∑ 2^(-ℓ) ≤ 2` then proves

```lean
dilatedModelJointDyadicWeightedMass_le
```

and consequently

```lean
largeModelNonzeroFourierSum_norm_le_two_div_pi_jointTotalMass
```

which bounds the full nonzero model by `(2/π) * totalJointMass` at each denominator.  This closes
the geometric part of the M147 estimate and makes the remaining analytic quantity completely
explicit: the total joint mode mass, not an expanded atom quadruple.

No smallness of that total mass is claimed.  It must be estimated by joint dispersion or by the
classical coefficient structure; merely taking absolute values inside the atom quadruple would
return to the loss already rejected by M144.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M148, with no `sorry`.

## Milestone 149: numerical audit rejects the absolute joint-mass route

The diagnostic now computes the exact M148 quantities as well as signed model contributions.
For each denominator, `totalJointMass` is the absolute target phase times the sum of absolute joint
convolution coefficients at nonzero frequencies.  The M147 weighted mass applies the factor
`1/(π*2^ℓ)` in each shell.  Independent direct quadruple checks at `n=100,200` confirm both
masses: frequencies are grouped **before** taking absolute values, exactly as in Lean.

| n | signed nonzero model/n | totalJointMass/n | M147 weighted mass/n |
|---:|---:|---:|---:|
| 1000 | -0.066 | 3771 | 19.1 |
| 5000 | 1.363 | 30998 | 40.4 |
| 10000 | -4.301 | 77363 | 55.5 |
| 20000 | -1.762 | 163086 | 63.8 |
| 50000 | -0.481 | 501330 | 86.8 |

The total mass grows far faster than `n`, while the signed nonzero model remains comparatively
small.  Thus there is very strong cancellation **inside** the joint convolutions before absolute
values are taken.  The M147 geometrically weighted mass also increases through this range rather
than approaching an `o(n)` budget, and its largest shell masses remain spread over many dyadic
scales.

Consequently the M148 absolute-mass cap is not a viable route to `NonzeroModelMainTerm`.  This is
not evidence against the signed identity itself, especially since all samples are pre-asymptotic.
It is a precise negative result about absolute-value estimation.  The next formal step is an exact
comparison of the diagonal and model in the same joint frequency coordinates, not another bound
on total joint mass.

`dilated_model_numerics.py` compiles under Python 3 and all signed and mass quadruple checks pass.

## Milestone 150: diagonal and model in the same joint frequency coordinates

M150 introduces `dilatedDiagonalJointMode`, the actual `Λ`-weighted atom convolution at an integer
frequency.  Its zero mode is proved to be exactly `diagonalSum` by
`dilatedDiagonalJointMode_zero`.  The off-diagonal actual modes remain available; no false claim
that they vanish is made.

`dilatedModelJointResidual` is then the zero actual diagonal mode minus the sum of all nonzero
model joint modes with their Ramanujan phases and real sinc kernels.  The exact identity

```lean
dilatedModelJointResidual_eq
```

identifies this expression with `diagonalSum - largeModelNonzeroFourierSum`.  Moreover,

```lean
evenSmall_jointResidual_iff
nonzeroModelMainTerm_iff_jointResidual
```

show that the remaining main-term predicate is exactly `o(n)` smallness of this signed joint
residual.  Thus the next analysis must match or cancel the joint model coefficients against the
zero actual diagonal mode; the rejected total-mass bound is no longer part of the interface.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M150, with no `sorry`.

## Milestone 151: coprime and exceptional joint modes against the zero diagonal mode

M151 factors the joint model convolution itself, rather than only a denominator-wise kernel.
`dilatedModelCoprimeUnitJointMode` is the unit Dirichlet-kernel convolution on atoms coprime to the
modulus.  `dilatedModelCoprimeJointMode` carries the actual dilated model scalars, and
`dilatedModelExceptionalJointMode` is the exact remaining correction.

The common reduced factor on atom-coprime moduli gives

```lean
dilatedModelCoprimeJointMode_eq_local_sq
```

and absorption of the target Ramanujan phase gives

```lean
dilatedModelCoprimeJointMode_mul_phase
```

Thus the coprime joint mode is exactly the classical singular coefficient times the unit atom
convolution.  The full mode partition is certified by
`dilatedModelJointMode_eq_coprime_add_exceptional`.

Finally

```lean
dilatedModelJointResidual_eq_coprime_exceptional
```

rewrites the signed main-term residual against the zero actual diagonal mode with the classical
coprime term and the exceptional phase/kernel term separated at every `(q,m)`.  This is the exact
signed interface for subsequent singular-series comparison; no smallness of either component is
asserted.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M151, with no `sorry`.

## Milestone 155: target and non-target factors of the classical singular coefficient

M155 makes the classical singular-series factor explicit.  On squarefree `q`,
`dilatedModelTargetPart q n` collects primes dividing the target, and
`dilatedModelNonTargetPart q n` collects the complementary primes.  They are positive, coprime,
reconstruct `q`, and the target factor divides `n`.

The main identity

```lean
dilatedModelCoefficient_eq_targetFactors
```

evaluates the classical coefficient as

```text
μ(nonTarget) / (φ(target) * φ(nonTarget)^2).
```

This is the canonical form of the existing `BandTail.good_product` and `bad_product` evaluations.
It is transported to the joint convolution by
`dilatedModelCoprimeJointMode_mul_phase_eq_targetFactors`, preserving the unit atom convolution and
its signed frequency.

The next step is to sum this factor over denominators and compare the resulting singular series
with the zero actual diagonal mode.  The exceptional squarefree and higher-power corrections remain
separate, and no global asymptotic is claimed yet.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M155, with no `sorry`.

## Milestone 156: global singular series as a target/non-target double sum

M156 reindexes the entire atom-coprime squarefree singular kernel, rather than only evaluating one
coefficient.  Stability lemmas prove that multiplying by a coprime non-target factor leaves the
target part unchanged, and vice versa.

The main identity

```lean
dilatedModelCoprimeSquarefreeSingularKernel_eq_targetDoubleSum
```

writes the complete kernel as a finite sum first over `d ∣ n`, then over positive non-target `m`
coprime to `n`, subject to the original denominator bounds, atom-coprimality, and squarefree
conditions.  Every summand is

```text
weight(a)*weight(a') * μ(m)/(φ(d)φ(m)^2) * wideArcModeKernel(d*m,h).
```

The proof constructs the inverse bijection `q ↔ (targetPart q n, nonTargetPart q n)` and retains
every original modulus and signed sinc factor.  Thus the global singular-series sum is now in the
coordinates needed for a target-factor/denominator-tail analysis.  The exceptional squarefree and
higher-power corrections remain outside this identity, and no comparison with the zero actual
diagonal mode is claimed yet.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M156, with no `sorry`.

## Milestone 157: separate prime-correlation and unit singular-series residuals

M157 splits the actual zero diagonal mode into a zero/one combinatorial mode and a prime-correlation
error.  `dilatedDiagonalUnitJointMode` counts the same supported atom solutions with coefficient
one, while `dilatedDiagonalPrimeErrorJointMode` carries the signed error `Λ(j)Λ(k)-1`.

The exact pointwise identity

```lean
dilatedDiagonalJointMode_eq_unit_add_primeError
```

is transported to the main-term residual by defining `dilatedModelUnitSingularResidual`.  Then

```lean
dilatedModelJointResidual_eq_primeError_add_unit
```

proves that the full residual is exactly the prime-correlation error plus the unit singular-series
residual.  Finally `nonzeroModelMainTerm_of_primeError_unit` shows that proving both components
`o(n)` is sufficient for `NonzeroModelMainTerm`.

This identifies two genuinely different remaining tasks: the `ΛΛ-1` correlation component and the
unit singular-series comparison.  Neither is claimed small, and the decomposition preserves all
signs and exceptional model contributions.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M157, with no `sorry`.

## Milestone 158: principal unit convolution and denominator tail

M158 isolates the principal modulus in the unit singular-series residual.
`dilatedModelFullUnitJointMode` is the unrestricted unit atom convolution, and
`dilatedModelJointMode_one` identifies the model at `q=1` with this convolution exactly.

`dilatedModelPrincipalUnitSum` collects its nonzero frequencies with the principal real sinc kernel;
`dilatedModelDenominatorTail` retains every denominator `2 ≤ q ≤ B` with its original joint modes,
Ramanujan phases, and kernels.  For positive `B`,

```lean
dilatedModelUnitSingularResidual_eq_principal_tail
```

writes the unit residual as

```text
(unit diagonal zero mode − principal unit sum) − denominator tail.
```

This separates the principal-arc matching problem from the nonprincipal singular-series tail.  No
smallness of either piece is asserted, and the prime-correlation component from M157 remains
separate.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M158, with no `sorry`.

## Milestone 159: principal/tail numerics preserve joint cancellation

The diagnostic now evaluates the exact M158 principal/tail quantities as well.  It computes the
unit zero diagonal mode from the principal unit convolution, subtracts the principal nonzero sum,
and identifies the denominator tail by subtracting the principal contribution from the total.

| n | unit diagonal/n | principal residual/n | denominator tail/n | unit residual/n |
|---:|---:|---:|---:|---:|
| 1000 | 2.361 | 2.337 | -0.090 | 2.427 |
| 10000 | 5.338 | 7.533 | -2.107 | 9.639 |
| 50000 | 7.007 | 8.295 | 0.807 | 7.488 |
| 100000 | 1.135 | 0.295 | 0.840 | -0.544 |
| 200000 | 1.294 | 1.173 | -1.288 | 2.460 |

The denominator tail is signed and non-negligible in these samples, so it cannot be discarded
before the principal comparison.  The unit diagonal and principal residual also vary strongly with
the moving `U` cutoff; in particular, the atom range changes when `n^(1/16)` crosses an integer.
These are exact finite computations up to floating-point roundoff, not asymptotic evidence about
whether the residual is eventually small.

The next principal argument must therefore retain the tail and the moving-cutoff dependence.  A
proof that treats the principal bracket and denominator tail as independently `o(n)` is not
justified by these data.  No new smallness theorem is asserted.

`dilated_model_numerics.py` compiles under Python 3 and the earlier direct quadruple checks remain
valid.

## Milestone 160: exact arcwise energy in frequency-difference form

M160 supplies the generic analytic identity needed to move beyond pointwise arc-length caps.
For any real coefficient sequence `c`,

```lean
interval_plainPolynomial_norm_sq_expand
```

writes the energy of its exponential polynomial on a symmetric wide arc as the double sum

```text
∑m,l c(m)c(l) * wideArcModeRealKernel(m-l).
```

Thus the diagonal term and every signed frequency-difference term are retained exactly.  The proof
expands `P * conj(P)`, integrates each phase, and uses the real sinc formula from M142.

This identity applies to the proper-prime-power polynomial through M152 and to deterministic model
polynomials.  It is the appropriate interface for sparse-support and reciprocal-frequency estimates;
no absolute quadruple bound or skirt smallness is claimed yet.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M160, with no `sorry`.

## Milestone 161: translated complex arcwise energy and the proper-power interface

M161 generalizes M160 to arbitrary complex coefficients and an arbitrary translated arc center.
The identity

```lean
interval_plainPolynomial_norm_sq_expand_complex
```

retains the coefficient phases `c(m)conj(c(l))`, the translation phase at `m-l`, and the real
frequency-difference sinc kernel.  The real energy is the real part of this exact double sum.

Specializing through M152 gives

```lean
dilatedPrimePowerPart_interval_energy_expand
```

for the actual proper-prime-power correction.  Thus every proper-power arc integral is now expressed
in its sparse coefficients, translation phases, and frequency differences, rather than by the lossy
pointwise mass cap from M154.

This is the interface for a diagonal/off-diagonal sparse-support estimate on the skirt.  No such
estimate is claimed yet.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M161, with no `sorry`.

## Milestone 162: diagonal and off-diagonal arc energy

M162 separates the exact arc energy into its zero-frequency diagonal and genuine frequency
differences.  The new quantities are `plainPolynomialArcDiagonalEnergy` and
`plainPolynomialArcOffDiagonalEnergy`; the latter retains only `l ≠ m` terms with their translation
phases and real sinc kernels.

The generic identity

```lean
interval_plainPolynomial_norm_sq_eq_diagonal_add_offDiagonal
```

is specialized by

```lean
dilatedPrimePowerPart_interval_energy_eq_diagonal_add_offDiagonal
```

to the proper-prime-power correction.  The diagonal can now be controlled by the sparse `L²` mass
and arc width, while the off-diagonal part retains the reciprocal-frequency structure needed for a
separate estimate.  No smallness of either part is asserted yet.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M162, with no `sorry`.

## Milestone 163: sparse diagonal proper-power energy on the skirt

M163 evaluates the zero mode by `wideArcModeRealKernel_zero` and proves
`plainPolynomialArcDiagonalEnergy_eq`: diagonal energy is exactly squared coefficient mass times
the symmetric arc width.

`dilatedPrimePowerDiagonalSkirtEnergy` sums this diagonal contribution over the actual denominators
and reduced numerators.  Its uniform finite cap is given by

```lean
dilatedPrimePowerDiagonalSkirtEnergy_le_cap
```

with the sparse `L²` cap from M152, the common factor `2H/n`, and the denominator-count factor
`R+1`.  This is substantially sharper than applying the pointwise mass bound to every arc.  It
isolates the remaining off-diagonal proper-power term as the only non-elementary energy component.

The eventual sublinear diagonal estimate and the off-diagonal estimate are still separate tasks;
neither is asserted by the finite cap.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M163, with no `sorry`.

## Milestone 164: eventual smallness of the sparse diagonal skirt energy

M164 first proves `dilatedPrimePowerMassCap_eventually_le`, bounding the explicit proper-power mass
cap by `12*n^(15/16)` eventually.  Combining this with the wide-arc height envelope and the
logarithmic bound for `longModulusCutoff` yields

```lean
dilatedPrimePowerDiagonalSkirtEnergy_small
```

on the exact moving small-modulus skirt.  The intermediate scale is
`O(n^(13/48) log³n)`, followed by logarithmic saving against `n^(35/48)`.

Thus the diagonal proper-prime-power contribution is now proved `o(n)`.  By M162, only the signed
off-diagonal proper-power frequency-difference contribution remained for the proper-power skirt
component at this stage.  No off-diagonal estimate was claimed in M164; M171 later closed the full
proper-power skirt by the independent periodic Parseval transport.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M164, with no `sorry`.

## Milestone 165: numerator collapse for off-diagonal arc energy

M165 prevents the loss of Ramanujan cancellation when summing off-diagonal energy over reduced
numerators.  `plainPolynomialArcOffDiagonalRamanujanEnergy` replaces each translation-phase
numerator sum by the signed `ramanujanPhase q (m-l)` while preserving the coefficient products and
frequency-difference sinc kernel.

The exact identity

```lean
sum_plainPolynomialArcOffDiagonalEnergy_eq_ramanujan
```

proves this collapse, and

```lean
dilatedPrimePowerPart_numerator_offDiagonal_eq_ramanujan
```

specializes it to proper prime powers.  Thus no triangle inequality is taken over the reduced
numerators.  The remaining proper-power task is now a signed Ramanujan/frequency-difference
estimate, rather than an absolute off-diagonal quadruple sum.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M165, with no `sorry`.

## Milestone 166: gcd-weighted Ramanujan summands

M166 gives the local arithmetic/archimedean cap needed for the next signed frequency analysis.
For any coefficient sequence and indices `m,l`,

```lean
plainPolynomialArcOffDiagonalRamanujanTerm_norm_le
```

bounds the corresponding summand by

```text
‖c(m)c(l)‖ * gcd(q,|m-l|) * |wideArcModeRealKernel(m-l)|.
```

The Ramanujan gcd estimate and the real frequency-difference kernel are therefore retained exactly.
This is only a pointwise summand bound, not a global off-diagonal estimate; the next summation must
use the proper-power support and gcd structure rather than repeat the rejected atom-count losses.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M166, with no `sorry`.

## Milestone 152: the proper-prime-power correction in coefficient form

Rather than add another wrapper around the unresolved main-term residual, M152 starts the
independent proper-power skirt component identified by the fallback plan.

The exact identity

```lean
dilatedPrimePowerPart_eq_topProper
```

writes `dilatedPrimePowerPart` as the polynomial whose coefficients are
`lowBandCoefficientTopProper n (cutoffU n)`.  The proof gives the explicit bijection between the
atom/cofactor indices `(a,r)` and the coefficient/divisor indices `(m,a)`, preserving the full
prime-power correction and its signed Möbius weights.

This connects the correction directly to the previously proved sparse-support `L²` estimate.  The
new `dilatedPrimePowerPart_fullCircle_cap` bounds its full-circle energy by

```text
max(N,B₁^ε)^2 * log²n * ((Nat.log 2 n+1)*(B₁+1)*(sqrt n+1)).
```

For fixed small `ε`, this has the expected sublinear `n^(3/4+o(1))` scale.  The remaining formal
work is the eventual asymptotic estimate and transport from the full circle to the actual skirt;
neither is asserted by the finite cap alone.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M152, with no `sorry`.

## Milestones 153–154: full-circle smallness and a finite proper-power skirt cap

M153 strengthens the finite cap to a uniform threshold and proves

```lean
dilatedPrimePowerPart_fullCircle_small
```

so the proper-prime-power correction has `o(n)` full-circle energy.  The proof uses the explicit
support count, divisor-bound domination, and logarithmic power savings.  Its intermediate scale is
`O(n^(7/8) log²n)` before the final logarithmic saving.

M154 defines `dilatedPrimePowerSkirtEnergy` on the exact two-sided skirt and proves

```lean
dilatedPrimePowerSkirtEnergy_le_cap
```

by bounding each integral by the squared pointwise mass cap and summing the resulting arc lengths.
The explicit bound is

```text
dilatedDivisorPrimePowerCap(n)^2 * (2H/n) * (R+1).
```

This is a genuine finite estimate of the actual skirt energy, but it does **not** by itself prove
`o(n)`: the pointwise mass and total-length losses are too large.  The remaining proper-power task
therefore requires oscillation or a more global Parseval treatment rather than summing this cap
naively.  The full-circle result and the finite skirt interface are both unconditional and proved;
final skirt smallness remained open at M154.  M171 subsequently supplied the periodic full-circle
transport with only a logarithmic arc-cell loss and closed this exact skirt estimate.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M153–M154, with no `sorry`.

## Milestone 167: the global gcd-weighted Ramanujan cap

M167 adds reusable finite-sum interfaces

```lean
abs_re_sum_le
abs_re_nestedSum_le
```

and defines `plainPolynomialArcOffDiagonalRamanujanCap`.  The global estimate

```lean
plainPolynomialArcOffDiagonalRamanujanEnergy_le_cap
dilatedPrimePowerPart_offDiagonal_le_cap
```

now bounds the exact signed off-diagonal Ramanujan energy by the finite sum of the M166
gcd/kernel caps.  The proof keeps the original integer-frequency cast in the Ramanujan phase;
this also removes the elaboration mismatch that caused the earlier monolithic attempt to time out.

This is an exact finite interface, not an asymptotic off-diagonal estimate.  The next step is to
restrict and regroup the cap using proper-power sparsity and frequency differences, and to reject
it if the resulting absolute-value loss cannot give `o(n)`.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M167, with no `sorry`.

## Milestone 168: exact localization to the proper-power support cover

M168 defines the cap on an arbitrary frequency cover,

```lean
plainPolynomialArcOffDiagonalRamanujanCapOn
```

and proves `plainPolynomialArcOffDiagonalRamanujanCap_eq_on`: if every coefficient outside the
cover vanishes, both ordered-pair sums can be restricted to that cover without any inequality or
loss.  For the actual correction, `topProperSupportCover` is the filtered range contained in
`higherPowerProducts (lowCut n) n`.  The new support vanishing lemma and the identities

```lean
plainPolynomialArcOffDiagonalRamanujanCap_topProper_eq_support
dilatedPrimePowerPart_offDiagonal_le_support_cap
```

therefore retain the signed-energy estimate while localizing its majorant exactly to the proved
sparse proper-power cover.

This is still a finite majorant, not an off-diagonal `o(n)` theorem.  It is now possible to test
the support-cardinality bound directly; if squaring the cover cardinality is too expensive, the
next equality must regroup the localized pairs by signed frequency difference instead.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M168, with no `sorry`.

## Milestone 169: the direct support-cardinality estimate

The support-localized cap now has the finite bounds

```lean
plainPolynomialArcOffDiagonalRamanujanCapOn_le_card
topProperSupportCap_le_card
topProperSupportCap_le_card_simplified
topProperSupportCap_le_explicit
```

For positive `n,q`, the gcd factor `q` cancels against the zero-mode arc height.  The resulting
proper-power majorant is bounded by

```text
(2H/n) * (T log n)^2 * |proper-power cover|^2,
```

with the explicit `(log n + 1)(B₁+1)(sqrt n+1)` cover bound available in the final theorem.
This remains a valid standalone route to signed off-diagonal estimates, although it is not used
in the shorter skirt closure below.

## Milestones 170–171: the exact proper-power skirt is closed by periodic Parseval transport

M170 proves continuity, `1`-periodicity, and arbitrary-translation invariance of the proper-power
full-circle energy.  The key finite theorem is

```lean
dilatedPrimePowerSkirtEnergy_le_fullCircle
```

which bounds the **actual two-sided skirt** by `(R+1)^2` copies of the full-circle integral.  The
proof uses the M125 interval transport and an explicit full-circle change of variables; the latter
is needed because a translated full-circle integral is not definitionally the untranslated one.

M171 combines this transport with M153's quantitative Parseval cap.  The full-circle cap is
eventually at most `12 n^(15/16)`, while the arc-cell factor `(R+1)^2` is only logarithmic.
Consequently

```lean
dilatedPrimePowerSkirtEnergy_small
```

proves that the proper-prime-power correction has `o(n)` energy on the exact small-modulus skirt
at `R = H₀ = longModulusCutoff n`.  This closes the proper-power skirt blocker directly; the
Ramanujan off-diagonal smallness theorem is not needed for that conclusion.  It does not by itself
close the prime, model, long-atom, or large-modulus components.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M171, with no `sorry`.

## Milestone 172: M171 is connected to the parent b1-b1 reduction

M172 defines `dilatedLongErrorSkirtEnergy` on the exact same two-sided arcs and proves the finite
parent inequality

```lean
skirtErrorEnergy_dilatedPrimeModel_le_three
```

with right-hand side

```text
3 * long-error energy + 3 * short-error energy + 3 * proper-power energy.
```

The proof uses the exact prime/prime-power and long/short decompositions, a three-term squared-norm
inequality, and explicit interval integration; it does not discard any signed atom error by
atomwise absolute summation.

The endpoint theorem

```lean
skirtMajorArcDiscrepancy_dilatedPrimeModel_of_longErrorEnergy
```

now consumes M125 and M171 to discharge the short and proper-power components.  Its only skirt
inputs are joint long-error energy `o(n)` and dilated model energy `O(n)`.  The further corollary

```lean
evenSmall_deepIntegral_of_longErrorEnergy_modelEnergy
```

states the resulting top-level b1-b1 reduction with large-modulus discrepancy and model main term
still separate.  No unconditional skirt or full b1-b1 claim is made: joint long-error energy,
model energy, large nonzero modes, and the signed model main term remain open.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M172, with no `sorry`.

## Milestone 173: exact reduced-model Parseval and a polylogarithmic skirt cap

M173 regroups the reduced dilated model by natural frequency before applying Parseval:

```lean
exponentialPolynomial_natFrequency_eq_plainPolynomial
dilatedPrimeModel_eq_active_natFrequency
integral_dilatedPrimeModel_norm_sq_reduced
```

Thus the full-circle model energy is exactly the squared mass of the active frequency coefficients,
and is independent of the reduced numerator.  This avoids any atom-count Cauchy factor.

A short elementary fourth divisor moment is ported locally rather than importing a large unrelated
module.  Together with the existing active-fibre bounds it gives

```lean
integral_dilatedPrimeModel_norm_sq_le_divisorFourth
integral_dilatedPrimeModel_norm_sq_le_log
```

with cap `4 B₁^4 + 4 n (1+log n)^15`.  Periodicity then yields the exact-skirt estimate

```lean
skirtModelEnergy_dilatedPrimeModel_le_fullCircle_cap
skirtModelEnergy_dilatedPrimeModel_eventually_polylog
```

with eventual bound `1200000 * n * (log n)^17`.

This is **not** the constant-`C` `O(n)` premise required by M172: full-circle transport discards the
inner radius and introduces centre-count and divisor-moment logarithms.  The next structurally
necessary step is an arbitrary-radius annulus Parseval identity, subtracting the inner and outer
frequency-difference kernels while retaining `H₀`.  No uniform model-energy bound or unconditional
skirt discrepancy is claimed.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M173, with no `sorry`.

## Milestone 174: exact annulus-localized model energy

M174 introduces arbitrary-radius and outer-minus-inner sinc kernels,

```lean
symmetricArcModeRealKernel
annulusArcModeRealKernel
```

and proves the arbitrary-radius complex-coefficient expansion followed by

```lean
interval_plainPolynomial_annulus_norm_sq_expand_complex
```

for the exact two-sided annulus.  Specializing to the regrouped reduced-model coefficients gives

```lean
dilatedPrimeModel_skirt_cell_eq_reducedAnnulus
skirtModelEnergy_dilatedPrimeModel_eq_annulus
```

The latter identifies `skirtModelEnergy` with a denominator sum of numerator-cardinality-weighted
quadratic forms in `dilatedModelReducedFrequencyCoeff`, with the kernel

```text
K(m; outer radius) - K(m; innerArcRadius n q H₀).
```

Thus the inner radius `H₀` is now retained exactly, unlike in M173's full-circle transport.  This is
the correct finite object for a uniform `O(n)` attempt.  The remaining work is quantitative:
control the zero-frequency skirt-width contribution and the signed off-diagonal annulus kernels,
then sum their coefficient quadratic forms over `q`.  M172's model-energy premise remains open.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M174, with no `sorry`.

## Milestone 175: diagonal model energy is linear; only signed off-diagonal energy remains

M175 gives the zero, sine-difference, and product-to-sum formulas for the annulus kernel and splits
every reduced-model annulus quadratic form exactly into

```lean
plainPolynomialAnnulusDiagonalEnergy
plainPolynomialAnnulusOffDiagonalEnergy
```

After numerator and denominator summation,

```lean
skirtModelEnergy_dilatedPrimeModel_eq_annulus_diagonal_add_offDiagonal
```

identifies the complete model skirt energy as diagonal plus signed off-diagonal energy.

The zero mode is exactly the two-sided skirt width.  Combining this with the reduced coefficient
`L²` cap proves

```lean
dilatedModelDiagonalAnnulusEnergy_le_cap
dilatedModelDiagonalAnnulusEnergy_eventually_linear
```

so the diagonal contribution is uniformly at most `3221400000 * n` eventually.  Consequently

```lean
skirtModelEnergy_dilatedPrimeModel_O_of_offDiagonal
skirtMajorArcDiscrepancy_dilatedPrimeModel_of_longErrorEnergy_offDiagonal
```

reduce the model-energy premise and the signed skirt discrepancy to the single remaining model
input: a constant-linear bound on `dilatedModelOffDiagonalAnnulusEnergy`.  Joint long-error energy,
large nonzero modes, and the signed model main term remain separate.  No off-diagonal estimate is
claimed yet.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M175, with no `sorry`.

## Milestone 176: signed off-diagonal autocorrelation and the principal unit coefficient

M176 first proves exact-width and reciprocal-frequency bounds for the annulus kernel.  It then
regroups off-diagonal energy into signed autocorrelation modes:

```lean
plainPolynomialAnnulusOffDiagonalEnergy_eq_autocorrelation
dilatedModelOffDiagonalAnnulusEnergy_eq_autocorrelation
```

with an exact low/high frequency-difference split.  These interfaces preserve the signed annulus
kernel; no absolute pairwise cap is asserted to give `O(n)`.

The principal modulus is then simplified explicitly.  Dirichlet-kernel subtraction and the finite
divisor hyperbola give the untwisted unit atom expansion.  A coefficient-recovery lemma yields

```lean
dilatedModelReducedFrequencyCoeff_one
dilatedModelReducedAutocorrelation_one
dilatedModelReducedOffDiagonalEnergy_one_eq_unit
```

where `dilatedUnitFrequencyCoeff` is the explicit Möbius-weighted divisor coefficient.  Finally,

```lean
dilatedModelOffDiagonalAnnulusEnergy_eq_principal_add_higher
```

separates `q = 1` from denominators at least two.  The next estimates must treat the principal
signed autocorrelation with truncated-Hilbert or dyadic annulus arguments, while the higher-modulus
part should retain its coprime/exceptional split and reciprocal-totient decay.  Improving the
fourth-divisor-moment cap alone cannot prove the required linear bound.  No off-diagonal asymptotic
is claimed yet.

`b1b1_port.lean` passes the full Lean 4.36.0 check after M176, with no `sorry`.

## Milestone 177: the Dirichlet-kernel closed form, and a corrected `θ` heuristic

New script: `skirt_model_numerics.py`.  New verified declarations at the end of
`b1b1_port.lean`.

### 177.0 What this milestone does and does not establish

**Proved in Lean (no `sorry`, axioms `[propext, Classical.choice, Quot.sound]`):**

```text
goldbachMajorArc_phase_eq        phase_sub_one_eq        phase_pow
kernel_closed_form_nat / kernel_closed_form
kernel_dilated_closed_form       dilatedPrimeModel_eq_coherent
dilatedModelCotangentSum         dilatedModelLocalDensitySum
dilatedModelCotangentSum_eq_localDensity_add_error
```

i.e. the exact closed form of the library Dirichlet kernel, its termwise application to
the model, and the splitting of the cotangent sum into `θ_q/(πβ)` plus an explicit error.

**Not proved — and not claimed — by this milestone:**

* no bound on `skirtModelEnergy`, so the M172 `hmod` and M175 `hoff` premises **remain
  open**;
* no bound on `θ_q`, no local-density law;
* no bound on `D`, hence no `D = o(n)`;
* no estimate of the coherence error, and no estimate of the off-diagonal annulus term.

Everything in §177.2–§177.4 below is therefore **numerical observation plus heuristic**,
not a theorem.  In particular the earlier phrasing of this section — "`hmod`/`hoff` are
true", "the model skirt energy is `Θ(n)θ²`", "`D = o(n)`", "main-term matching is no
longer required" — was an overstatement and is retracted here.

### 177.1 The exact identity for `θ`, and the correction of M5

With `c_U(a) = lowMoebiusWeight U a = ∑_{d|a, d>U} μ(d)` and `U = cutoffU n`,
`B₁ = lowCut n`, the divisor hyperbola gives the **exact** identity

```text
θ  =  ∑_{a ∈ (U,B₁]} c_U(a)/a  =  ∑_{d>U} μ(d)/d · H_{⌊B₁/d⌋} ,
```

`H_m = ∑_{k≤m} 1/k`.  Checked to machine precision (`10^-16`) at eight `(U,B₁)` pairs;
this identity is **not** formalised in Lean.  Writing `H_x = log x + γ + ε_x` and
`M(x) = ∑_{d≤x} μ(d)/d`, `Mlog(x) = ∑_{d≤x} μ(d) log d/d`:

```text
θ  =  −M(U)·(log B₁ + γ)  +  1 + Mlog(U)  +  (error) .
```

Numerically this is accurate to 4–5 digits already at `U = 17, B₁ = 10^5`
(`−0.019836` against `−0.01984`).  The `(error)` term is **not** bounded here.

**M5's stated support for `c_U` is incorrect, and its asymptotic is not supported by the
numerics.**  M5 says `c(a) = −1` exactly on odd prime powers (for `U = 2`); in fact
`c_U(a) = −σ(s(a))` with `s(a)` the `U`-smooth part of `a` and `σ(s) = ∑_{d|s, d≤U} μ(d)`,
so for `U = 2` one has `c_U(a) = −1` on **every** odd `a > 1`, not only on prime powers.
M5's formula `θ ≈ −log B₁·(log log B₁ + O(1))` is the prime-power-only value and does not
match the computed `θ`.  The corrected table:

| n | U | B₁ | θ | `∑|c_U(a)|/a` |
|---|---|---|---|---|
| 10⁴ | 1 | 10 | −1.92897 | 1.92897 |
| 10⁶ | 2 | 31 | −1.36813 | 1.36813 |
| 10⁸ | 3 | 100 | −0.57484 | 1.70175 |
| 10¹² | 5 | 1000 | +0.21550 | 3.08338 |
| 10¹⁶ | 10 | 10⁴ | −0.66928 | 2.70506 |
| 10²⁰ | 17 | 10⁵ | −0.01984 | 3.77466 |

At the canonical point `B₁ = U⁴` one has `|θ| ≤ 0.7` for `U ≥ 10`, and `θ` tracks
`−M(U)(log B₁+γ) + 1 + Mlog(U)` (e.g. `U = 17`: `−0.01984` vs `−0.01984`; `U = 10`:
`−0.66928` vs `−0.66931`).  The **fixed-`U` heuristic `θ ≈ −ρ_U·log B₁` with
`ρ_U = ∏_{p≤U}(1−1/p)` is rejected** — it assumes `∑_s σ(s)/s = 1` whereas the correct
value is `M(U)/ρ_U`, and it predicts `−2.08` at `U = 17` against the computed `−0.02`.
An earlier draft of `skirt_model_numerics.py` conflated the two regimes; its docstring
is now corrected.

Since `log B₁ = 4 log U`, the M-form *suggests* `θ → 0` **if** `M(U) → 0` and
`Mlog(U) → −1`.  Both are PNT-equivalent, neither is formalised anywhere in the tree,
and the `(error)` term in the displayed formula is not bounded.  So **`θ → 0` is not
established here** — it is a heuristic supported by the numerics.

### 177.2 Consequence *if* `D = Θ(nθ²)`: main-term matching would not be needed

The M5 numerics give three ratios near `2`:

| n | θ² | D/n | D/(nθ²) |
|---|---|---|---|
| 10⁵ | 1.1677 | 2.3603 | 2.021 |
| 10⁶ | 1.8718 | 3.5500 | 1.897 |
| 10⁷ | 2.7155 | 5.3212 | 1.960 |

Three data points do **not** establish `D = Θ(nθ²)`; that relation is a numerical
conjecture.  Consequently the following is a **conditional** statement, not a result:

```text
IF  D = Θ(nθ²)  AND  θ = o(1)   THEN   D = o(n) ,
and then Jdeep = D − W = o(n)  reduces to  D = o(n)  ∧  W = o(n) ,
so no singular-series main-term matching would be required.
```

Neither premise is proved.  The M5 claim `D = Θ(n log log² n)` and the strategic verdict
built on it (M10/M11/M34/M35: "b1-b1 is a main-term matching statement, no path") should
therefore be read as **unverified**, not retracted: the numerics suggest it is wrong, and
the corrected `θ` heuristic is the reason, but nothing here settles it.  The unconditional
bound available without PNT is only `D = O(n log⁴n)` from `|θ| ≤ H_U·log B₁`.

```text
Jdeep = D − W = o(n)   ⟸   D = o(n)   ∧   W = o(n) ,
W = ∫_{wide arcs} S² e(−n·) = ∫_{arcs} model² e(−n·) + ∫_{arcs} (S² − model²) e(−n·) ,
```

so *conditionally* b1-b1 would reduce to three smallness statements: `D = o(n)`, the
major-arc discrepancy `= o(n)`, and `∫_{wide arcs} |model|² = o(n)` — the third being an
`L²` bound rather than a singular-series computation.  **This is a conditional
reduction, not a result**: it needs `D = Θ(nθ²)` and `θ = o(1)`, and no main-term
estimate has been replaced.

### 177.3 The Dirichlet-kernel mechanism (identity verified; coherence not exact)

For `sin (π a β) ≠ 0`, the closed form of the library Dirichlet kernel is

```lean
kernel_dilated_closed_form (N a : ℕ) (β : ℝ) (hsin : Real.sin (Real.pi * (a:ℝ) * β) ≠ 0) :
    GoldbachMajorArc.kernel N ((a : ℝ) * β) =
      phase ((N : ℝ) * (a : ℝ) * β / 2) *
        (Real.sin (Real.pi * (N : ℝ) * (a : ℝ) * β) * Real.cot (Real.pi * (a : ℝ) * β)
          + Real.cos (Real.pi * (N : ℝ) * (a : ℝ) * β))
```

proved from `phase_sub_one_eq`, `phase_pow` and `geom_sum_eq` (via the helper
`kernel_closed_form_nat`, see the landmines).  Applied termwise it gives the exact
Dirichlet-kernel form of the model:

```lean
dilatedPrimeModel_eq_coherent
dilatedModelCotangentSum            -- ∑_a w_a · cot (π a β)
dilatedModelLocalDensitySum         -- θ_q = ∑_a w_a / a
dilatedModelCotangentSum_eq_localDensity_add_error
```

**The factor is not literally independent of `a`.**  With `N = n / a` (natural
division) and `n = a·(n/a) + n % a`, the sine factor is `sin (π (n − n%a) β)` and the
phase is `phase ((n − n%a) β / 2)`, so consecutive atoms differ by `(n%a)·β ≤ aβ`.
Coherence is therefore only *approximate*, valid when `aβ → 0`, and **the resulting
error is not estimated** — not in Lean, and not in the script.  What the numerics
support is the heuristic

```text
P_q(β) ≈ phase(nβ/2) · sin(π n β) · θ_q / (π β) ,
```

checked pointwise at `n = 10⁵`: `|P₁(β)| / (|θ||sin(πnβ)|/(π|β|)) = 1 ± 0.22` over the
whole surrogate skirt.  The `±0.22` is exactly the unestimated part.

### 177.4 The per-`q` skirt energy law (numerical); the `θ_q` law is rejected

With `R = H₀ = longModulusCutoff n`, the script checks

with the **true** `θ_q` inserted; at `n = 10⁴` (surrogate `H_sur = n/(20 B₁)`, `R = H₀ = 9`)
the exact/predicted ratios per `q` are

```text
0.818  0.822  0.820  0.889  0.735  0.837  0.935  0.883  0.780
total exact/n = 0.11551     total predicted/n = 0.13761
```

The atom-diagonal (`a = a'`) part is only **14.8 %** of the total, so the cross terms
dominate — which is why an atomwise absolute-value estimate cannot reach this object.

**The simplification `θ_q ≈ μ(q)θ/q` is rejected by the script's own output**, even in
sign:

| q | `θ_q` (computed) | `μ(q)θ/q` |
|---|---|---|
| 3 | +0.04782 | −0.64299 |
| 4 | +0.39167 | −0.48224 |
| 6 | +0.59385 | −0.32149 |

So the closed form `E_skirt ≈ (θ²/π²)·n·∑_{q≤R} μ(q)²φ(q)/q = Θ(n)θ²` is **unsupported**,
and the earlier claim "`hmod`/`hoff` are true" is withdrawn: at this single `n` the total
is `0.1155 n`, which is consistent with `O(n)` but proves nothing about the constant, and
nothing at all about `n → ∞`.  The M172 `hmod` and M175 `hoff` premises **remain open**.

What the numerics do support is only:

* the per-`q` law in terms of the true `θ_q` (ratios `0.73–0.94` at one `n`);
* the fact that the atom-diagonal part is a small fraction, so an absolute-value
  atomwise argument is structurally too lossy;
* a heuristic that a local-density bound of the shape `|θ_q| ≲ 1/q` would give
  `E_skirt = O(n)` — but the computed `θ_q` do **not** obey `μ(q)θ/q`, so the actual
  local-density law (including the non-coprime / exceptional atoms) must be found and
  proved before any energy asymptotic can be derived.

### 177.5 The missing analytic ingredient (unchanged, and now only one of several)

The `θ` heuristic reduces to

```text
M(U) = ∑_{d ≤ U} μ(d)/d  =  o(1 / log U)        (a quantitative PNT for the Möbius function)
```

which is **not** in the tree (no bound on `∑_{d≤x} μ(d)/d` or `∑_{d≤x} μ(d)` exists in
`Conjectures/Goldbach`).  The available Siegel–Walfisz input
(`GoldbachMajorArc.Polylog.uniform_prefix_error`, unconditional — it bottoms out at
`theorem siegelWalfisz : SiegelWalfisz` in `RoughFifthMass.lean`) implies PNT, so the route
would be `SW ⟹ M(x) = o(x) ⟹ M(U) log B₁ → 0`; the classical `Λ = μ * log` bridge
already partially present in M97 is the natural formal path.

This input would settle the `θ` question and hence the `D = Θ(nθ²)`-conditional chain of
§177.2.  It does **not** by itself settle the skirt: that additionally needs the
coherence-error estimate (§177.3) and a local-density law for `θ_q` (§177.4), neither of
which is proved.

### 177.6 Status of the three open problems (corrected)

| problem | status after M177 |
|---|---|
| skirt | **still open.**  M172 `hmod` / M175 `hoff` are *not* established.  M177 adds the exact Dirichlet-kernel form of the model and the cotangent-sum splitting; the coherence error, the `θ_q` law, and the energy bound are all unproved.  The joint long-atom error energy is unchanged. |
| large moduli | unchanged (`LargeGroupedLow/HighNonzeroModeDiscrepancy`) |
| main term | **still open.**  M126–M158's singular-series programme stands.  The suggestion that it could be replaced by `D = o(n)` plus an `L²` bound is conditional on two unproved premises (§177.2) and must not be used as a plan. |

### Landmines

* `GoldbachMajorArc.phase` and `DyadicMixedB4Geometric.phase` have identical bodies, so
  `goldbachMajorArc_phase_eq` is `rfl`, but `rw` still needs it to see the library side.
* The closed form needs `phase θ ≠ 1`; derive it from `phase_sub_one_eq` and
  `sin (πθ) ≠ 0`, not from `θ ∉ ℤ`.
* **`ring` cannot unify `↑(N + 1 : ℕ)` with `(N : ℝ) + 1`.**  The first version of
  `kernel_closed_form` failed for exactly this reason (`ring_nf` normalizes the statement
  side to `↑N * θ * π + θ * π` and the proof side to `θ * π * ↑(N + 1)`).  The fix is to
  prove `kernel_closed_form_nat` with the natural-number endpoint on both sides, then
  derive the readable statement by a single `rw [harg]`.
* Hypothesis associativity: `kernel_closed_form N (↑a * β)` expects
  `Real.sin (Real.pi * (↑a * β)) ≠ 0`, while the dilated lemma states
  `Real.sin (Real.pi * ↑a * β) ≠ 0`; bridge with a `ring` rewrite, not `exact`.
* In `kernel_dilated_closed_form`, `field_simp` closes the goal **only** when the
  `Complex.sin`-nonvanishing fact `hsinC2` is in the context (it uses it as a discharger).
  Without it, `field_simp` leaves `sin · sin⁻¹` and a plain `ring` fails; with it, the
  trailing `all_goals (rw [hcancel]; ring)` is never executed and only triggers the
  unused-tactic linter.  Keep both — the redundancy is what makes it robust.
* `dilatedModelCotangentSum_eq_localDensity_add_error` is stated with the error denominator
  `1 / ((a : ℂ) * ((Real.pi * β : ℝ) : ℂ))`; with `1 / ↑(π a β)` the `ring` step fails on the
  cast mismatch.  With this shape the proof is `simp only [div_eq_mul_inv]; ring`, and no
  `β ≠ 0` hypothesis is needed.
* Surrogate heights are unavoidable: the true `cutoffH n` exceeds `n/B₁` for every
  computable `n`, so `B₁·H/n → 0` is unreachable numerically; `H_sur = n/(20 B₁)` is used
  and labelled.

## Milestone 178: exact convolution identities for the Möbius transfer

M177 reduced the `θ` question to three targets.  This milestone proves the exact
finite identities that any transfer from a `ψ`-estimate to those targets must pass
through, and records the two analytic targets as definitions.

```lean
moebiusHarmonicSum          -- m(x) = ∑_{d≤x} μ(d)/d
moebiusLogHarmonicSum       -- L(x) = ∑_{d≤x} μ(d) log d / d

sum_moebius_mul_floor       -- ∑_{d≤x} μ(d)·⌊x/d⌋ = 1                (x ≥ 1)
sum_vonMangoldt_eq_sum_moebius_mul_log
                            -- ∑_{n≤x} Λ(n) = ∑_{d≤x} μ(d)·∑_{k≤x/d} log k
mul_moebiusHarmonicSum_eq   -- x·m(x) = 1 + ∑_{d≤x} μ(d)·{x/d}

MoebiusHarmonicSumSmall     -- (T1)  |m(x)| = o(1/log x)          NOT proved
MoebiusLogHarmonicSumLimit  -- (T2)  L(x) → −1                   NOT proved
```

### 178.1 What is and is not established

**Proved** (all four identities, no `sorry`): the two convolution identities are the
classical ones.  `sum_moebius_mul_floor` is Möbius inversion of the constant `1` over
`Finset.Icc 1 x`, obtained from `sum_moebius_divisors_real` (M5) through
`DyadicMixedB4Arithmetic.finite_divisor_hyperbola`.
`sum_vonMangoldt_eq_sum_moebius_mul_log` is `Λ = μ * log` in divisor form, from Mathlib's
`ArithmeticFunction.moebius_mul_log_eq_vonMangoldt` — **not** from M97, which is about
prime versus proper-prime-power weights.  `mul_moebiusHarmonicSum_eq` is the classical
floor-fraction form of `m(x)`.

**Not proved**: (T1), (T2), and (T3).  No asymptotic estimate is claimed, and the
M172 `hmod` / M175 `hoff` premises remain open exactly as in the M177 correction.

### 178.2 The elementary barrier

The immediate next lemma is `|(x:ℝ)/(d:ℝ) − ↑(x/d)| ≤ 1`, which turns
`mul_moebiusHarmonicSum_eq` into

```text
|m(x)| ≤ 1 + 1/x   =   O(1) .
```

That `O(1)` bound is the barrier recorded in the M177 review: neither Möbius inversion
of `1` nor partial summation reaches `o(1/log x)`.  Reaching (T1) needs either the tail
formulation together with `∑_{d=1}^∞ μ(d)/d = 0`, or a Perron/contour argument — and the
exponent losses in any transfer from a `ψ`-estimate must be computed, not assumed.

### 178.3 Available inputs for the transfer

* **Unconditional Siegel–Walfisz** in the tree: `RoughFifthMass.siegelWalfisz` →
  `all_class_error` → `GoldbachMajorArc.Polylog.uniform_prefix_error`.  At `q = 1` the
  `all_class_error` instance reads
  `|ψ(N) − (N+1)| ≤ M_A·N·(log N)^(−A) + 2√N·log N + 1`, i.e. a `ψ`-estimate with
  arbitrary fixed logarithmic saving plus a `√N log N` floor.  This is the natural first
  source for (T1)/(T2).
* **GRH**, proved in the tree (`Migrated/lsernau/grh-lean/grh_show_term`, five conclusions,
  axiom-clean), and — verified this session — importable from the main project, whose
  lakefile builds the GRH sources *"so a judged proof can import Main, Statements, Lib.*
  and New.\*"*.  The GRH-conditional module `Conjectures.Goldbach.GrhProgressionError`
  (3906 lines, sorry-free, containing the smoothed Mellin/Perron toolkit) then instantiates
  to an **unconditional** uniform-in-`q` progression bound:

  ```lean
  theorem unconditional_progression_error :
      ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
        |∑ k ∈ Finset.range (X + 1) with k % q = a % q, Λ k − X / (Nat.totient q : ℝ)| ≤
          C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 :=
    Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  ```

  Verified with `lake env lean` (exit 0) and `#print axioms` →
  `[propext, Classical.choice, Quot.sound]`.  This is strictly stronger than the
  unconditional Siegel–Walfisz above (uniform in **all** `q`, `√X` error), and it is
  plausibly more useful for the large-modulus and `θ_q` inputs than for `θ` itself.
  **It is not imported by `b1b1_port.lean`**: adding `Main` and
  `Conjectures.Goldbach.GrhProgressionError` changes the port's dependency closure, which
  has proof-PR implications (community closure limit, `gap.imports`) and is a maintainer
  decision.  The probe file is `/tmp/opencode/grh_progression_probe.lean`.

### Landmines

* `ArithmeticFunction.mul_apply` produces a sum over `n.divisorsAntidiagonal`, not
  `n.divisors`.  `rw [Nat.sum_divisorsAntidiagonal] at h` fails (higher-order pattern
  `?f i.1 i.2` is not instantiated); state the conversion as an explicit `have` and
  `rw` with it.
* `Finset.card_Icc` does not exist in this Mathlib; `Nat.card_Icc` does, and
  `Finset.sum_const` + `nsmul_eq_mul` + `Nat.card_Icc` + `Nat.add_sub_cancel` + `mul_comm`
  turns `∑ _k ∈ Icc 1 n, c` into `c * n`.
* `ArithmeticFunction.abs_moebius_le_one` (Mathlib) is the `|μ d| ≤ 1` input needed for
  the `O(1)` bound of §178.2.

## Milestone 179: the weighted Cauchy–Schwarz, and the removal of the M120 obstruction

Two commits, both touching only `b1b1_port.lean`:
`918246546` (part 1) and `133202e99` (part 2).  `b1b1_port.lean` is now 19,156 lines,
no `sorry`, and compiles clean (`lake env lean`, exit 0, 0 errors).

**`hlong` is still not closed.**  What M179 does is remove the structural obstruction
that M120 recorded against it.

### 179.0 What this milestone does and does not establish

**Proved** (no `sorry`; the M177 declarations were checked with `#print axioms` and the
same three standard axioms apply):

```lean
sq_sum_norm_mul_le                          -- part 1
dilatedLongPrimePart_sub_model_eq_sum_atom  -- part 1
continuous_dilatedLongAtomError             -- part 2
norm_dilatedLongPrimePart_sub_model_sq_le   -- part 2
dilatedLongErrorSkirtEnergy_le_weighted     -- part 2  ← the point of the milestone
```

**Not proved:** `hlong` itself.  The scalar estimate of §179.3 is outstanding, and with it
the `∀ δ > 0, ∀ᶠ n, dilatedLongErrorSkirtEnergy n R R ≤ δ·n` statement that
`evenSmall_deepIntegral_of_longErrorEnergy_modelEnergy` consumes.  Nothing about `hmod`,
`hoff`, the large moduli, or the main term is touched.

### 179.1 (part 1) The obstruction was an artifact of the weight

M120 recorded the per-atom estimate

```text
a · dilatedLongAtomArcEnergy n R a  ≤  R² · (n/a) / log(n/a)^B        (arbitrary B)
```

and concluded:

> Summing the displayed estimates after the pointwise Cauchy step introduces positive
> powers of the atom count. Arbitrary logarithmic saving cannot absorb a fixed positive
> power. A joint variance/dispersion estimate, additional cancellation between atoms, or
> a sharper structural summation is still required.

That conclusion assumes the **unweighted** Cauchy–Schwarz
`(∑_a c_U(a)²)(∑_a E_a²)`, whose first factor is `∑_a c_U(a)² ≈ n^{1/4}` — a genuine
positive power that no logarithmic saving can absorb.  The estimate is correct; the
weight is wrong.

With `w_a = a`, the two Cauchy–Schwarz factors *both* become `∑_a |c_U(a)| / a`:

```lean
theorem sq_sum_norm_mul_le {ι : Type*} (s : Finset ι) (c e : ι → ℂ) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) :
    (∑ i ∈ s, ‖c i‖ * ‖e i‖) ^ 2 ≤
      (∑ i ∈ s, ‖c i‖ / w i) * (∑ i ∈ s, w i * ‖c i‖ * ‖e i‖ ^ 2)
```

proved from `Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul` with `r = ‖c‖‖e‖`,
`f = ‖c‖/w`, `g = w‖c‖‖e‖²` — **no square roots**, and no `w i = 0` problem, because the
hypothesis is only `0 < w i`.

The point of the weight `a` is that it is *exactly* the factor M120 already put on the
left of its per-atom bound: `a · E_a ≤ …` is consumed as
`∑_a a|c_U(a)|E_a ≤ R²∑_a|c_U(a)|(n/a)/log^B(n/a)`, and the other factor
`∑_a|c_U(a)|/a` is already bounded in the tree by `H(B₁)²`
(`sum_band_card_divisors_div_le_harmonic_sq`, M71, together with
`abs_lowMoebiusWeight_le`).

The decomposition that makes the pointwise step possible is trivial, because the
integrand of `dilatedLongAtomArcEnergy` **is** the long atom error:

```lean
theorem dilatedLongPrimePart_sub_model_eq_sum_atom (n q h : ℕ) (β : ℝ) :
    dilatedLongPrimePart n ((h : ℝ) / (q : ℝ) + β) - dilatedLongPrimeModel n q h β =
      ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        (lowMoebiusWeight (cutoffU n) a : ℂ) *
          (primeSum (n / a) ((a : ℝ) * ((h : ℝ) / (q : ℝ) + β)) -
            dilatedLocalMean q a h * GoldbachMajorArc.kernel (n / a) ((a : ℝ) * β))
```

(`Finset.sum_sub_distrib` + `ring`; compare the definitions at `b1b1_port.lean:5204-5211`
with the integrand at `:12003-12008`.)

### 179.2 (part 2) The weighted assembly

```lean
theorem dilatedLongErrorSkirtEnergy_le_weighted (n R H₀ : ℕ) (hR : R ≤ cutoffB n) :
    dilatedLongErrorSkirtEnergy n R H₀ ≤
      (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        ‖(lowMoebiusWeight (cutoffU n) a : ℂ)‖ / (a : ℝ)) *
      (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        (a : ℝ) * ‖(lowMoebiusWeight (cutoffU n) a : ℂ)‖ *
          dilatedLongAtomArcEnergy n R a)
```

So the joint long-error skirt energy is bounded by the weighted sum of the per-atom
**full-arc** energies.  The proof is: the pointwise weighted bound
(`norm_dilatedLongPrimePart_sub_model_sq_le`), `intervalIntegral.integral_mono_on` on each
of the two skirt intervals, termwise integration of the majorant, `Finset` swapping of the
`a`-sum outside the `(q,h)` sums, and `interval_skirt_energy_le_full` for
`∫_{skirt} ≤ ∫_{full arc}`.  The hypothesis `hR` identifies the two index sets,
`(Icc 1 (cutoffB n)).filter (· ≤ R) = Icc 1 R`.

### 179.3 What is left: the scalar estimate (the content of M180)

Substituting M120 into the assembly gives

```text
dilatedLongErrorSkirtEnergy n R R
  ≤ (∑_a |c_U(a)|/a) · R² · ∑_a |c_U(a)| (n/a) / log^B(n/a)
  ≤ (∑_a |c_U(a)|/a)² · R² · n · (4 / log n)^B
```

using `log(n/a) ≥ log(n/B₁) ≥ (1/4) log n`.  With
`∑_a|c_U(a)|/a ≤ H(B₁)² ≲ log⁴n` and `R = longModulusCutoff n ≤ 2 log n`, the scale is

```text
≲  4^B · n · log⁶ n / log^B n  =  4^B · n / log^{B−6} n  =  o(n)   for B ≥ 8 .
```

The four missing lemmas are all small:

1. instantiate `sum_band_card_divisors_div_le_harmonic_sq` (M71) at the band, with
   `abs_lowMoebiusWeight_le`;
2. `log(n/a) ≥ (1/4) log n` for `a ≤ lowCut n` — already in the tree from M71;
3. `longModulusCutoff n ≤ 2 log n`;
4. `longModulusCutoff n ≤ cutoffB n` (the `hR` hypothesis of §179.2).

Then the `∀ᶠ` packaging against `δ`.  **`hlong` is one routine milestone away**, not a
research problem.

### 179.4 The GRH instantiation (recorded here; it is in no Lean file)

Verified this session, in the main project environment:

```lean
import Conjectures.Goldbach.GrhProgressionError
import Main

theorem unconditional_progression_error :
    ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |∑ k ∈ Finset.range (X + 1) with k % q = a % q, Λ k − X / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 :=
  Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
```

`lake env lean` exit 0, `#print axioms` → `[propext, Classical.choice, Quot.sound]`.

Facts worth keeping:

* the main project's `lakefile.toml` builds the GRH sources deliberately, with the
  comment *"built as modules of this package so a judged proof can import Main,
  Statements, Lib.\* and New.\*"*, and `Main.olean` is present in
  `.lake/build/lib/lean/`;
* `GrhProgressionError` (3906 lines, sorry-free) carries the smoothed Mellin/Perron
  toolkit (`triangle_hasMellin`, `cutoff_hasMellin`, `mellinInv_kernel_eq`,
  `cutoff_tsum_eq_vertical`, vertical/rectangle contour errors, log-derivative control),
  so the "Perron machinery is missing" worry of §178 is partly misplaced — the toolkit
  exists, the Möbius *bound* does not;
* the resulting estimate is uniform in **all** `q` with `√X` error, strictly stronger than
  the tree's unconditional Siegel–Walfisz (`M·N·(log N)^{-A}` for `q ≤ (log N)^B`);
* it is **not** imported by `b1b1_port.lean`: adding `Main` and
  `Conjectures.Goldbach.GrhProgressionError` changes the port's dependency closure, which
  has proof-PR implications (community closure limit, `gap.imports`) and is a maintainer
  decision.  The probe file is `/tmp/opencode/grh_progression_probe.lean`.

It is plausibly more useful for the large-modulus and `θ_q` inputs than for `θ` itself.

### 179.5 Status of the four top-level inputs

Top-level bridge: `evenSmall_deepIntegral_of_longErrorEnergy_modelEnergy`
(`b1b1_port.lean:17262`).

| input | status after M179 |
|---|---|
| `hlong` — joint long-error skirt energy `= o(n)` | **CLOSED** — see M180 (`dilatedLongErrorSkirtEnergy_small`).  M179 removed the M120 atom-count obstruction; M180 supplied the scalar estimate |
| `hmod` / `hoff` — skirt model energy `= O(n)` | open.  Needs the `θ_q` local-density law (the `μ(q)θ/q` guess is refuted, §177.4) and the `(n%a)β` coherence error (§177.3) |
| `hlarge` — `LargeGroupedLow/HighNonzeroModeDiscrepancy` | open.  Needs a joint signed `(q,z)` dispersion argument; the §179.4 progression bound is a promising input |
| `hmain` — `NonzeroModelMainTerm` | open.  Needs M178's (T1)/(T2), `D = Θ(nθ²)` (numerical only), and the model `L²` bound |

### Landmines

* `intervalIntegral.integral_mono_on` takes `(hab : a ≤ b) (hf) (hg) (h)` **positionally**,
  and the measure is an implicit section variable: `(μ := volume)` is **not** a named
  argument.  Pin the measure by annotating the `IntervalIntegrable` terms in a `have`.
* `Continuous.intervalIntegrable` takes only `(a b)`; the measure is implicit, so a bare
  `.intervalIntegrable _ _` inside `integral_mono_on` leaves `IsLocallyFiniteMeasure ?m`
  stuck.
* `intervalIntegral.integral_finsetSum` needs its `IntervalIntegrable` hypothesis supplied
  explicitly.
* This Mathlib has no `continuous_finset_sum`; use unfold + `fun_prop`, as the rest of the
  file does (`continuous_dilated_long_error_energy` is the model).
* `Finset.card_Icc` does not exist; `Nat.card_Icc` does.
* `field_simp` may close a goal by itself once a nonvanishing fact is in context — use
  `field_simp` alone, or `field_simp; all_goals ring`, and expect the linter to flag the
  redundant branch.

## Milestone 180: `hlong` **closed** — the joint long-error skirt energy is `o(n)`

Two commits, both touching only `b1b1_port.lean`: `36c5985e0` (part 1) and `c2233346a`
(part 2).  `b1b1_port.lean` is now 19,459 lines, no `sorry`, clean build
(`lake env lean`, exit 0, 0 errors).

This is **the first of the four top-level inputs to fall.**

### 180.0 What this milestone does and does not establish

**Proved:**

```lean
sum_band_norm_lowMoebiusWeight_div_le          -- part 1
sum_band_norm_lowMoebiusWeight_div_le_two_log_sq -- part 1
dilatedLongErrorSkirtEnergy_le_scalar          -- part 2
dilatedLongErrorSkirtEnergy_small              -- part 2  ← hlong as a theorem
evenSmall_deepIntegral_of_modelEnergy_large_main -- part 2  ← the capstone
```

**Not proved:** `hmod`/`hoff` (skirt model energy), `hlarge` (large-modulus low/high
nonzero modes), `hmain` (model main term).  All three remain open exactly as in §177.5.

### 180.1 (part 1) Removing the last hypothesis from the assembly

§179.2's assembly carried `(hR : R ≤ cutoffB n)` only to identify the two index sets,
`(Icc 1 (cutoffB n)).filter (· ≤ R) = Icc 1 R`.  That hypothesis is now gone: the skirt
index set is contained in `Icc 1 R` and every summand is nonnegative, so the step is

```text
∑_{q ∈ T} g q  ≤  ∑_{q ∈ T} g q + ∑_{q ∈ Icc 1 R \ T} g q  =  ∑_{q ∈ Icc 1 R} g q
```

via `Finset.sum_sdiff`.  This removed the only scalar lemma that was actually missing
(`longModulusCutoff n ≤ cutoffB n`).

The two harmonic bounds are

```lean
theorem sum_band_norm_lowMoebiusWeight_div_le (n : ℕ) :
    (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      ‖(lowMoebiusWeight (cutoffU n) a : ℂ)‖ / (a : ℝ)) ≤
    (∑ a ∈ Finset.Icc 1 (lowCut n), (a : ℝ)⁻¹) ^ 2

theorem sum_band_norm_lowMoebiusWeight_div_le_two_log_sq (n : ℕ) (hn : 3 ≤ n) :
    (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      ‖(lowMoebiusWeight (cutoffU n) a : ℂ)‖ / (a : ℝ)) ≤ (2 * Real.log n) ^ 2
```

from `abs_lowMoebiusWeight_le`, `sum_band_card_divisors_div_le_harmonic_sq` (M71),
`harmonic_eq_sum_Icc`, `harmonic_le_one_add_log`, and `log(lowCut n) ≤ log n`.

### 180.2 (part 2) The scalar estimate

```lean
theorem dilatedLongErrorSkirtEnergy_le_scalar (B : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      dilatedLongErrorSkirtEnergy n (longModulusCutoff n) (longModulusCutoff n) ≤
        (∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          ‖(lowMoebiusWeight (cutoffU n) a : ℂ)‖ / (a : ℝ)) ^ 2 *
        (longModulusCutoff n : ℝ) ^ 2 * (n : ℝ) * (4 / Real.log n) ^ B
```

The chain is: the M179 assembly, then M120's per-atom bound
`a · E_a ≤ R²(n/a)/log^B(n/a)` consumed with the weight `a`, then
`log(n/a) ≥ (1/4) log n` (from `log_n_div_lowCut_ge_quarter` plus
`n/lowCut n ≤ n/a`) to replace `1/log^B(n/a)` by `(4/log n)^B`.

Substituting the two harmonic bounds and `longModulusCutoff n ≤ 2 log n` gives the
scale actually used in the proof:

```text
(2 log n)⁴ · (2 log n)² · n · 4⁸/log⁸ n  =  64 · 4⁸ · n / log² n  =  o(n) ,
```

so with `B = 8`:

```lean
theorem dilatedLongErrorSkirtEnergy_small :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop,
      dilatedLongErrorSkirtEnergy n (longModulusCutoff n) (longModulusCutoff n) ≤
        δ * (n : ℝ)
```

The threshold comes from `√(64·4⁸/δ) ≤ log n`, eventually by
`Real.tendsto_log_atTop`.  **This is exactly the `hlong` hypothesis of
`evenSmall_deepIntegral_of_longErrorEnergy_modelEnergy`.**

### 180.3 The capstone: three hypotheses remain

```lean
theorem evenSmall_deepIntegral_of_modelEnergy_large_main
    (hmod : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      skirtModelEnergy n (longModulusCutoff n) (longModulusCutoff n)
        (dilatedPrimeModel n) ≤ C * (n : ℝ))
    (hlarge : LargeMajorArcDiscrepancy dilatedPrimeModel longModulusCutoff)
    (hmain : ModelMainTerm dilatedPrimeModel) :
    EvenSmall deepIntegral
```

So the b1-b1 target `EvenSmall deepIntegral` now has **three** hypotheses instead of
four.

### 180.4 Status of the four top-level inputs (updated)

| input | status after M180 |
|---|---|
| `hlong` — joint long-error skirt energy `= o(n)` | **CLOSED** (`dilatedLongErrorSkirtEnergy_small`) |
| `hmod` / `hoff` — skirt model energy `= O(n)` | open.  Needs the `θ_q` local-density law (the `μ(q)θ/q` guess is refuted, §177.4) and the `(n%a)β` coherence error (§177.3).  M177's numerics put the object at `≈ 0.12 n` at `n = 10⁴`, but nothing bounds it |
| `hlarge` — `LargeGroupedLow/HighNonzeroModeDiscrepancy` | open.  Needs a joint signed `(q,z)` dispersion argument; the §179.4 unconditional uniform-in-`q` `√X` progression bound is a promising input |
| `hmain` — `NonzeroModelMainTerm` | open.  Needs M178's (T1)/(T2), `D = Θ(nθ²)` (numerical only), and the model `L²` bound |

### Landmines

* `Finset.sum_le_sum_of_subset` needs `[CanonicallyOrderedAdd ℝ]`, which `ℝ` lacks — it
  is the `@[to_additive]` shadow of `prod_le_prod_of_subset`, whose proof goes through
  `CanonicallyOrderedMul.toIsOrderedMonoid`.  Use `Finset.sum_sdiff` together with a
  nonnegativity argument for the index step instead.
  **Correction (M180 review):** an earlier version of this note also claimed that
  `intervalIntegral.integral_nonneg` needs `[CanonicallyOrderedAdd ℝ]`.  That is
  **wrong**: its signature is
  `integral_nonneg (hab : a ≤ b) (hf : ∀ u, u ∈ Icc a b → 0 ≤ f u)`, with no such
  requirement, and it is used six times in this file on `ℝ` (e.g. M170, line 16944).
  The `rw [← intervalIntegral.integral_zero]` + `intervalIntegral.integral_mono` route
  against the constant-`0` integrand in `dilatedLongErrorSkirtEnergy_le_weighted` is
  therefore a valid but **unnecessary** alternative.
* `intervalIntegral.integral_mono` (the `f ≤ g` version) wants a **pointwise function
  inequality** `(fun _ => 0) ≤ E q h a`, not a membership-guarded one.
* `Finset.sum_sdiff` has the orientation `∑_{s₁\s₂} + ∑_{s₂} = ∑_{s₁}`, so the addition
  must be commuted first.
* `field_simp` cannot clear a denominator with a **variable exponent**
  (`1 / ((1/4)·L)^B`); route through `one_div_pow` and prove the exponent-free equality
  separately.
* `Nat.div_pos` needs positivity of the **divisor** (`0 < lowCut n`), not the numerator.
* `positivity` does not always see a `0 < Real.log n` hypothesis in context; use
  `pow_pos (mul_pos _ hlogpos) B`.
* `Real.sqrt_nonneg` gives `0 ≤ √x`; strictness needs `Real.sqrt_pos`.
* `E` is a `set` binding for `‖…‖²`, so `0 ≤ E q h a β` needs `dsimp only [E]` before
  `sq_nonneg _`.

## Milestone 181: route assessment for `hmain`, `hmod`/`hoff`, and the Möbius transfer

**No new Lean.**  This is a verified assessment of the remaining routes, incorporating
three rounds of review.  It records what is available, what is not, and the recommended
order of attack.

### 181.1 The alternative reduction for `hmain` is valid

`ModelMainTerm` does **not** require singular-series *matching*.  The verified chain is

```text
ModelMainTerm dilatedPrimeModel
  ← NonzeroModelMainTerm                                    (M126)
  = EvenSmall (diagonalSum − largeModelNonzeroFourierSum n 0)
  ← diagonalSum = o(n)  ∧  ‖largeModelNonzeroFourierSum n 0‖ = o(n)
  ← diagonalSum = o(n)  ∧  modeled wide-arc energy = o(n)
```

The last step uses `‖modeled − zeroMode‖ ≤ ‖modeled‖ + ‖zeroMode‖` together with M85's
`largeModelZeroFourierSum_small`, and `|∫ model² e(−nβ)| ≤ ∫ |model|²`.  So the
M126–M158 programme becomes a **fallback**, not a requirement.  This is a genuine
simplification and it is correct.

### 181.2 `D = o(n)` is a separate signed-correlation problem

The optimistic reading — "use the GRH progression estimate to control the prime-correlation
part" — does not work, for three reasons.

**(a) The progression estimate does not control the correlation.**  With
`D = Σ_{a,a'} c(a)c(a')·T(a,a')` and `T(a,a') = Σ_{j,k : aj+a'k=n} Λ(j)Λ(k)`, the inner
sum is a **binary correlation of `Λ` along two linear forms**, not a sum of `Λ` over a
progression.  `|Σ_{k≤X,k≡a mod q}Λ(k) − X/φ(q)| ≤ C√X log²(2qX)` bounds the latter only.

**(b) Expanding `Λ` does not rescue it.**  Writing
`Λ((n−aj)/a') = Σ_{d | (n−aj)/a'} μ(d) log(…)` reduces the inner sum to `Λ`-sums over
progressions of modulus `~a'd`, which GRH does bound — but the errors then sum over
`d ≤ n/a'` to roughly `n^{3/2}·(Σ_a|c(a)|/√a)(Σ_{a'}|c(a')|/a') ≈ n^{13/8}`
(estimate, not a theorem).  Too large.

**(c) Absolute values fail for a structural reason.**  The smallness of `D` comes from
**cancellation in `c_U`**, and `Σ_a|c_U(a)|/a` is *not* small:

| n | `θ = Σ_a c_U(a)/a` | `Σ_a \|c_U(a)\|/a` |
|---|---|---|
| 10⁴ | −1.929 | 1.929 |
| 10⁸ | −0.575 | 1.702 |
| 10¹² | +0.216 | 3.083 |
| 10²⁰ | −0.020 | 3.775 |

So `D = o(n)` needs a **signed** local-density bound — the
`Σ_g (1/g)(Σ_{g|a}c(a)/a)²` structure with signs, or `|D| ≲ nθ²·C` — which is
singular-series-type control *with cancellation*.  The alternative route does not
eliminate the M126–M158 work for `D`; it only removes the need to *match* `W` against it.

### 181.3 Modeled wide-arc energy is the right next target

Bounding the modeled wide-arc energy by `o(n)` would discharge **both** `hmod`/`hoff`
(the skirt model energy is a part of it) **and** the modeled half of `hmain`.  Its inputs
are exactly the ones M177 already isolated:

* an explicit `(n % a)·β` coherence-error bound (§177.3);
* a proved local-density law for `θ_q` — the `μ(q)θ/q` guess is refuted by the script's
  own output (§177.4);
* annulus / off-diagonal energy control.

### 181.4 Available inputs, verified

**The GRH progression instantiation** (§179.4): `Conjectures.Goldbach.GrhProgressionError`
is sorry-free, takes `hGRH` in the form of `DirichletLZerosOnLine`, and instantiates with
the GRH module's `LFunction_eq_zero_re` to an **unconditional** uniform-in-`q` bound with
`√X` error.  Verified by `lake env lean`, `#print axioms` → `[propext, Classical.choice,
Quot.sound]`.

**Schoenfeld's explicit `ψ` bound, unconditional after an adapter.**  `RhSchoenfeldPsi`
(15,498 lines, sorry-free) proves

```lean
theorem Conjectures.Goldbach.RhSchoenfeldPsi :
    ((∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) →
      ∀ x : ℝ, 73.2 ≤ x → |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) − x|
        ≤ Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi))
```

Its premise is the **half-plane nonvanishing** form, whereas Mathlib's
`RiemannHypothesis` is the **zero-location** form

```lean
def RiemannHypothesis : Prop :=
  ∀ (s : ℂ) (_ : riemannZeta s = 0) (_ : ¬∃ n : ℕ, s = -2 * (n + 1)) (_ : s ≠ 1), s.re = 1 / 2
```

so `RhSchoenfeldPsi riemannHypothesis` does **not** typecheck.  The adapter already exists,
at `Conjectures/Goldbach/MertensMidRangeUpper.lean:2194`:

```lean
private lemma zeta_ne_zero_of_rh :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hre hs1 hzero
  have hntriv : ¬∃ n : ℕ, s = -2 * (↑n + 1) := by
    rintro ⟨n, rfl⟩
    have hre' : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hhalf := riemannHypothesis s hzero hntriv hs1
  linarith
```

and it is consumed unconditionally immediately afterwards by `schoenfeld_psi_all`, giving
`|Chebyshev.psi t − t| ≤ √t (log t)²/(8π)` for `t ≥ 73.2`.

**The accurate comparison.**  Neither `ψ`-input should displace the other universally:

| | error | character |
|---|---|---|
| Schoenfeld (unconditional via `zeta_ne_zero_of_rh`) | `√t (log t)²/(8π)`, `t ≥ 73.2` | much stronger rate, explicit constant and threshold |
| Siegel–Walfisz (`RoughFifthMass.siegelWalfisz` → `all_class_error`) | `M_A·N (log N)^{−A} + 2√N log N + 1`, `q ≤ (log N)^B` | possibly more convenient for polylogarithmic transfer arguments and the existing band interfaces |

### 181.5 Module assessment (corrected)

| module | lines | `sorry` | relevance | assessment |
|---|---|---|---|---|
| `RhSchoenfeldPsi` | 15,498 | 0 | explicit `ψ` bound | **most relevant**; unconditional after the `zeta_ne_zero_of_rh` adapter, not as a one-term application |
| `ExplicitPsiSubTheta` | 113 | 0 | `ψ − θ` | useful companion; does not bound Möbius |
| `ZetaTruncatedExplicitPsi` | 875 | 0 | truncated explicit formula | only if choosing a contour-based Möbius proof; does not address `1/ζ` or reciprocal Möbius |
| `MobiusComplementaryCutoffs` | 83 | 0 | exact truncated-divisor identities | algebraic support for the transfer and coherence errors; supplies no rate |
| `Type2CornerMoebiusTruncation` | 12 | 0 | complementary cutoff for `c_U` | **redundant** — it is exactly M5's `lowMoebiusWeight_eq_neg_small` (`b1b1_port.lean:442`) |
| `MertensAbelBridge` | 235 | 0 | reciprocal-prime sums from a `θ(t)` bound | about primes, not Möbius; not a route to `M(U) = o(1/log U)` |
| `MertensSmallRangeCert` | 2,985 | 0 | explicit finite-range prime reciprocals | not useful for the asymptotic Möbius targets |

**None of the seven proves M178's (T1) or (T2).**  Verified by grep across all seven.

### 181.6 What M178 still needs beyond a `ψ`-input

Neither Schoenfeld nor Siegel–Walfisz performs the `Λ → μ` conversion.  M178 needs, in
order:

1. the convolution `Λ = μ * log` — **done**: `sum_vonMangoldt_eq_sum_moebius_mul_log`;
2. the transfer from a `ψ`-error to a rate for `M(x) = Σ_{n≤x}μ(n)` — **not done**;
3. `Σ_{d=1}^∞ μ(d)/d = 0` — **not done** (PNT-equivalent; not supplied by either
   `ψ`-estimate);
4. the reciprocal-tail step `Σ_{d≤x}μ(d)/d = −Σ_{d>x}μ(d)/d` — **not done**.

Items 2–4 are the pitfall recorded in the M177 review: naive partial summation from `1`
gives only `O(1)` for `Σ_{d≤x}μ(d)/d`, because `∫₁ˣ M(t)/t² dt` converges to a non-zero
constant.  So a `ψ`-estimate is an **input to** the transfer, not the transfer.
`MoebiusHarmonicSumSmall` (T1) and `MoebiusLogHarmonicSumLimit` (T2) remain **defined, not
proved**.

### 181.7 Recommended order

1. **Modeled wide-arc energy** (`o(n)`): advances `hmod`/`hoff` *and* the modeled half of
   `hmain`; inputs already isolated in M177 (§181.3).
2. **`D = o(n)`** as a separate signed-correlation problem; the M126–M158 machinery
   remains relevant for it (§181.2).
3. **The Möbius transfer** (items 2–4 of §181.6) for `θ`, hence for `D` and the
   θ-dependent parts of the model energy.  Schoenfeld is the more attractive `ψ`-input;
   that is a convenience judgement, not a theorem, and it removes none of items 2–4.

### Landmines

* Mathlib's `RiemannHypothesis` is the zero-location form, while `RhSchoenfeldPsi`'s
  premise is the half-plane nonvanishing form.  They are logically equivalent but **not
  definitionally equal**, so `RhSchoenfeldPsi riemannHypothesis` fails to typecheck.
  Use the `zeta_ne_zero_of_rh` adapter (or copy its ten lines).
* Do not describe a `ψ`-estimate as closing the Möbius transfer: it does not perform
  `Λ → μ`, and it does not supply `Σ_{d=1}^∞ μ(d)/d = 0`.
* `Σ_a|c_U(a)|/a` is *not* small (it grows through the numerics) while `θ` is; any
  absolute-value route to `D = o(n)` is therefore dead on arrival.

## Milestone 183: PNT is in the repo — and exactly what it does and does not buy

**No new Lean.**  A verified survey of the newly found Möbius/PNT material, with the
corrected §181.6 status, the `θ`-rate derivation, and the dependency-closure arithmetic.

### 183.1 What is available, unconditionally

`Conjectures/Cuts/Task24493166608cc9fd082eccfc.lean` (35,718 lines, **0 `sorry`,
0 `axiom`**, all 17 closure modules in the live trusted index) contains, in namespace
`GoldbachGrahamMoebius`:

```lean
theorem hc_moebius_aux_mu_littleO :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ)) / N) atTop (nhds 0)

theorem hc_moebius_aux_axer
    (h : Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ)) / N)
          atTop (nhds 0)) :
    Tendsto (fun N : ℕ => (Finset.Icc 1 N).sum (fun n => (moebius n : ℝ) / n))
      atTop (nhds 0)

theorem tendsto_logMoebiusSum_one :
    Tendsto logMoebiusSum atTop (nhds 1)
    -- logMoebiusSum x = ∑ n ∈ Icc 1 ⌊x⌋₊, (μ n / n) · log (x / n)

theorem abs_sum_moebius_div_le {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Icc 1 ⌊x⌋₊, (moebius d : ℝ) / (d : ℝ)| ≤ 2

theorem abs_sum_moebius_log_le {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Icc 1 ⌊x⌋₊, ((moebius d : ℝ) / (d : ℝ)) · Real.log (x / (d : ℝ))| ≤ 5
```

`hc_moebius_aux_mu_littleO` is `M(N)/N → 0`, i.e. **PNT** (Mertens little-o).  Its proof
applies Mathlib's `WienerIkehara.tendsto_sum_range_div`
(`Mathlib/NumberTheory/LSeries/WienerIkehara.lean:693`) to `1 + μ(n)` with

```text
G(s) = (ζ(s) − 1/(s−1)) + (ζ(s))⁻¹
```

using Mathlib's zero-free line `riemannZeta_ne_zero_of_one_le_re`.  No GRH, no hypothesis.
The same results exist in `Archive/Cuts/Task3fe22b398cec493dec634cae__haor.lean`, but the
`Conjectures/Cuts` copy is the one in the trusted index.

### 183.2 Corrected status of §181.6

| §181.6 item | status after M183 |
|---|---|
| 1. the convolution `Λ = μ * log` | **done** — `sum_vonMangoldt_eq_sum_moebius_mul_log` |
| 2. transfer from a `ψ`-error to a rate for `M(x)` | **qualitatively available** (`M(x) = o(x)`), **rate missing** |
| 3. `Σ_{d=1}^∞ μ(d)/d = 0` | **AVAILABLE** — `hc_moebius_aux_axer` |
| 4. the reciprocal-tail step | routine once item 3 is in hand |
| 5. harmonic-floor and other `θ`-error terms | open (§183.3) |

So PNT removes the O(1) barrier of §178.2 and settles item 3, but **supplies no rate**:
(T1) `M(x) = o(1/log x)` and (T2) `L(x) = Σμ(n)log n/n → −1` remain open.  They are
equivalent given the verified identity

```text
logMoebiusSum x  =  log x · M(x) − L(x)   →   1 ,
```

so `log x·M(x) → 0 ⟺ L(x) → −1`.

### 183.3 Why PNT does not give `θ → 0`

From M177.1's exact identity (checked to `10^-16`) and `H_m = log m + γ + ε_m`:

```text
θ  =  ∑_{U<d≤B₁} (μ(d)/d) · log(B₁/d)  +  γ · (M(B₁) − M(U))  +  E
   =  logMoebiusSum(B₁) − logMoebiusSum(U) − log(B₁/U) · M(U)
        + γ · (M(B₁) − M(U))  +  E
```

where `E = ∑_{U<d≤B₁} (μ(d)/d) · ε_{⌊B₁/d⌋}`.  Since `logMoebiusSum → 1` and `M → 0`, and
`log(B₁/U) = log B₁ − log U = 3 log U`:

```text
θ  =  −3 log U · M(U)  +  o(1)  +  E .
```

So `θ → 0` needs **two** things, neither of which PNT supplies:

1. the rate `log U · M(U) → 0` — this is (T1), and PNT gives only `M(U) = o(1)`;
2. `E → 0`.  The crude absolute-value bound gives only `|E| ≲ 1`: with
   `0 < ε_m < 1/(2m)` and `⌊B₁/d⌋ ≥ B₁/(2d)` one gets
   `|(μ(d)/d)·ε_{⌊B₁/d⌋}| ≤ 1/B₁`, and there are `B₁ − U` terms.  **Cancellation in
   `Σμ(d)/d·ε_{⌊B₁/d⌋}` is required** — this is §181.6 item 5.

### 183.4 The wide-arc-energy criterion, and why it also needs a rate

With M78's numerator-independence the model is `h`-independent, so the `h`-sum is a factor
`φ(q)`, and the coherent approximation `|P_q(β)| ≈ |θ_q|·min(n, 1/(π|β|))` gives

```text
∫_{-Δ}^{Δ}|P_q|²  ≈  2 θ_q² n (1 + 1/π²)  ≈  2.20 θ_q² n ,

wideArcModelEnergy  ≈  2.20 n · Σ_{q ≤ Q₁} φ(q) θ_q² ,
```

so **`wideArcModelEnergy = o(n)` ⟺ `Σ_{q ≤ Q₁} φ(q) θ_q² = o(1)`**, `Q₁ = ⌊n^{1/3}⌋`.

Exact `θ_q` values (no approximation) give, for `q ≤ 60`:

| n | θ | θ² | `Σ_{q≤60}φ(q)θ_q²` | ratio | `(6/π²)log 60` |
|---|---|---|---|---|---|
| 10⁴ | −1.9290 | 3.7209 | 7.3154 | 1.97 | 2.49 |
| 10⁵ | −1.0806 | 1.1677 | 3.9971 | 3.42 | 2.49 |
| 10⁶ | −1.3681 | 1.8718 | 5.2103 | 2.78 | 2.49 |

Two consequences, pointing in opposite directions:

* the **individual** `θ_q` are refuted (`q=3`: `+0.048` vs `−0.643`; `q=4`: `+0.392` vs
  `−0.482`; `q=6`: `+0.594` vs `−0.321`), so §177.4's closed form is unsupported;
* the **aggregate** is *not* refuted — `Σφ(q)θ_q²/θ²` is within a factor `≈ 1.3` of the
  guess's `(6/π²)log Q₁`.  So the criterion is plausibly `θ²·c·log Q₁ = o(1)`, i.e.
  `θ² log n → 0` — **stronger** than (T1).

**Caveat.** At feasible `n` the coherent approximation is invalid: at `n = 10⁴`,
`H/n = 90.85`, so the wide arcs are wider than the circle and overlap.  The table is a
statement about `θ_q` (exact finite sums), **not** a measurement of `wideArcModelEnergy`,
and cannot be used as evidence in either direction about the limit.

### 183.5 Dependency closure: the import is not admissible

Verified against the live trusted index (6,678 entries) and the local import graph:

| | closure | in the trusted index | not indexed |
|---|---|---|---|
| port | 10 | 9 | 1 — `Conjectures.Goldbach.BulkDensityOneDup` |
| `Conjectures.Cuts.Task24493166608cc9fd082eccfc` | 17 | **17** | 0 |
| union | 26 | 25 | 1 |

AGENTS.md caps community modules (direct + indirect) at **16**, so a direct import is not
admissible.  Two refinements:

* the port's single non-indexed module is `BulkDensityOneDup`, our own deduplicated
  inner-arc module, which the dossier already planned to *inline* (`≈ 0.83 MiB < 2 MiB`);
  so the port's *indexed* closure is 9 and the union of indexed modules is 25.
* the README's earlier note counted the port's community closure as **3** (treating
  `RoughFifthMass`, `FrontierType2B1B4`, `BilinearExpansion` as trusted).  Under that
  convention the union count differs.  **The classification is a maintainer question.**

### 183.6 The cheapest way to use the PNT material

The PNT chain lives **inside Task244 itself** (namespace `GoldbachGrahamMoebius`, roughly
lines 11681–11780 for `abs_sum_moebius_*` and 16106–16900 for
`hc_moebius_aux_mu_littleO` / `hc_moebius_aux_axer` / `tendsto_logMoebiusSum_one`).  None
of the other 16 closure modules declares it, and its only external analytic input is
Mathlib's Wiener–Ikehara plus the zero-free line — both already available to the port.

So of the three options (extract a smaller importable module; port the proofs with
attribution; maintainer-approved restructuring), **port with attribution is the cheapest**
and does not touch the port's import set: a few hundred to ~900 lines whose external
dependency is Mathlib only.

### 183.7 The next mathematical milestone

Unchanged by M183, and now sharply delimited:

1. the **quantitative `Λ → μ` transfer** from Schoenfeld's unconditional
   `|ψ(x) − x| ≤ √x (log x)²/(8π)` (§181.4), giving `M(x) = O(√x log^C x)` and hence
   (T1) `Σ_{n≤x}μ(n)/n = O(x^{-1/2}log^C x) = o(1/log x)`;
2. the harmonic-floor error `E → 0` (§183.3), which needs cancellation;
3. a proved `θ_q` law, or a direct estimate of `Σ_{q≤Q₁}φ(q)θ_q² = o(1)` (§183.4);
4. `D = o(n)` as a separate signed-correlation problem (§181.2).

### Landmines

* `Conjectures.Cuts.Task24493166608cc9fd082eccfc` is in the trusted index, but importing
  it into the port is **not** admissible under the 16-module community-closure cap
  (union 25 indexed).  Do not add the import and assume the proof-PR rules permit it.
* PNT in this repo gives `M(x) = o(x)` and `Σ_{d=1}^∞μ(d)/d = 0`, but **no rate**.  Do not
  describe it as proving (T1), (T2), or `θ → 0`.
* The crude bound on the harmonic-floor error `E` is only `|E| ≲ 1`; `θ → 0` needs
  cancellation there, not just the Möbius rate.

## Milestone 184: the skirt model-energy criterion — a conditional heuristic, and a redirection

Two commits, both touching only `b1b1_port.lean`: `7686a4b02` (part 1) and `502491e99`
(part 2).  `b1b1_port.lean` is now 19,898 lines, no `sorry`, clean build
(`lake env lean`, exit 0, 0 errors).

### 184.0 Status, stated correctly

**This is a conditional negative heuristic, not a refutation.**  Nothing here proves that
`wideArcModelEnergy = o(n)` is false, that `hmod` is false, or that any route is dead.
The arithmetic computations are exact; the *implication* to the model energy uses the
coherent approximation `|P_q(β)| ≈ |θ_q|·min(n, 1/(π|β|))`, whose error is **not**
controlled — the `(n % a)β`, cotangent, and annulus errors remain part of the proof
obligation.

### 184.1 The criterion

With M78's numerator-independence the model is `h`-independent, so the `h`-sum is a factor
`φ(q)`, and the coherent approximation gives

```text
∫_{-Δ}^{Δ}|P_q|²  ≈  2 θ_q² n (1 + 1/π²)  ≈  2.20 θ_q² n ,

wideArcModelEnergy  ≈  2.20 n · Σ_{q ≤ Q₁} φ(q) θ_q² ,        Q₁ = ⌊n^{1/3}⌋ ,
```

so `wideArcModelEnergy = o(n)` ⟺ `Σ_{q ≤ Q₁} φ(q) θ_q² = o(1)` — conditional on the
approximation.

### 184.2 The arithmetic growth is real and reproducible

Exact `θ_q` values (finite sums, no approximation), `S(Q) = Σ_{q≤Q}φ(q)θ_q²`:

| n | U | B₁ | θ | θ² | `S(Q₁)` |
|---|---|---|---|---|---|
| 10⁴ | 1 | 10 | −1.9290 | 3.7209 | 7.3154 |
| 10⁵ | 2 | 17 | −1.0806 | 1.1677 | 3.9971 |
| 10⁶ | 2 | 31 | −1.3681 | 1.8718 | 6.1795 |
| 10⁷ | 2 | 56 | −1.6479 | 2.7155 | 9.1735 |
| 10⁸ | 3 | 100 | −0.5748 | 0.3304 | 9.9700 |
| 10⁹ | 3 | 177 | −0.6717 | 0.4511 | 13.5470 |
| 10¹⁰ | 4 | 316 | −0.7677 | 0.5894 | 17.7301 |
| 10¹¹ | 4 | 562 | −0.8639 | 0.7464 | 22.6013 |
| 10¹² | 5 | 1000 | +0.2155 | 0.0464 | 32.4971 |

`S(n)` **grows**.  The growth is logarithmic in `Q`: at `n = 10⁸`, `S(Q)/log Q` is
`1.92, 1.61, 1.57, 1.67, 1.68` for `Q = 30, 100, 300, 1000, 3000`, while `S(Q)/(log Q)²`
falls (`0.56, 0.35, 0.28, 0.24, 0.21`).  And `q·φ(q)θ_q²` is `O(1)` with spikes, so
`φ(q)θ_q² ≍ 1/q` on average.

**But the coefficient is not an invariant.**  At `Q = 3000`:

| n | 10⁸ | 10¹⁰ | 10¹² | 10¹⁴ | 10¹⁶ |
|---|---|---|---|---|---|
| `S(3000)/log 3000` | 1.6826 | 2.3191 | 3.4931 | 3.1993 | 2.9797 |

It varies by a factor `≈ 2` and is **non-monotone** (peaks at `10¹²`, falls to `10¹⁶`).
Since `U` and `B₁` move with `n`, the arithmetic inputs are not fixed either.  So the
"structural constant" is a numerical conjecture; only the logarithmic *growth* is
established.

### 184.3 The `θ_q` do not vanish with `θ`

| n | `θ_1 = θ` | `θ_2` | `θ_3` |
|---|---|---|---|
| 10⁸ | −0.575 | **+1.702** | **+1.133** |
| 10¹⁰ | −0.768 | **+2.280** | **+1.518** |

The `q ≥ 2` local densities are *larger* than `θ` and do not shrink.  A structural
observation: `θ_q = 0` exactly whenever no `a ∈ (U,B₁]` gives `q/gcd(a,q)` squarefree —
e.g. at `n = 10⁸` one has `θ_q = 0` for `q = 128, 256, 384, 512, 768, 1024, 2048`.

### 184.4 `hmod` versus `hoff`

A total-energy argument bears on `hmod` (the **full** model energy) directly.  It does
**not** by itself bear on `hoff`, which is the **signed off-diagonal** annulus energy
after the diagonal is subtracted: a lower bound on the total does not refute a one-sided
bound on the off-diagonal part.

That gap is now closed, because part 1 proves the diagonal is `o(n)`:

```lean
theorem dilatedModelDiagonalAnnulusEnergy_le_pow_log :
    ∀ᶠ n, dilatedModelDiagonalAnnulusEnergy n R R ≤
      3221323776 * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 18

theorem dilatedModelDiagonalAnnulusEnergy_eventually_small :
    ∀ δ > 0, ∀ᶠ n, dilatedModelDiagonalAnnulusEnergy n R R ≤ δ * (n : ℝ)
```

M175 had only `≤ 3221400000 · n`; the proof actually reaches `n^{1/3}(log n)^{18}` and
coarsens at the last step.  With `skirtModelEnergy = diagonal + offDiagonal` (M175), the
heuristic `total ≍ n log log n` now transfers to `offDiagonal` — still conditionally on
the coherent approximation, but no longer blocked by the diagonal.

### 184.5 The redirection: `n · o(log²n)`, not `O(n)`

M73's inequality needs `(1 + 1/η)·errorEnergy + η·modelEnergy ≤ e·n`, and **η may depend
on n** — that was never exploited.  M180's proof actually gives an error *rate*, not
merely `o(n)`:

```lean
theorem dilatedLongErrorSkirtEnergy_le_log_rate :
    ∀ᶠ n, dilatedLongErrorSkirtEnergy n R R ≤ 64 * (4 : ℝ) ^ 8 * (n : ℝ) / (Real.log n) ^ 2
```

With that rate and model energy `C·n·g n` where `g n = o((log n)²)`, the choice
`η = e/(2(C+1)(g n + 1))` closes the skirt, because `(log log n)^k ≪ log²n`:

```lean
theorem skirtMajorArcDiscrepancy_of_errorRate_and_modelGrowth
    (model : ℕ → ℕ → ℕ → ℝ → ℂ) (R H₀ : ℕ → ℕ)
    (hmodel : ∀ n q h, Continuous (model n q h))
    (herr : ∃ K ≥ 0, ∀ᶠ n, skirtErrorEnergy n (R n) (H₀ n) … (model n) ≤ K * n / (log n) ^ 2)
    (hmod : ∃ C ≥ 0, ∃ g, (∀ᶠ n, 0 ≤ g n) ∧ (∀ δ > 0, ∀ᶠ n, g n ≤ δ * (log n) ^ 2) ∧
                   ∀ᶠ n, skirtModelEnergy n (R n) (H₀ n) (model n) ≤ C * n * g n) :
    SkirtMajorArcDiscrepancy model R H₀
```

So the target for the skirt model energy is **`n · o((log n)²)`** — for instance
`n · log log n`, which is exactly the order §184.2's heuristic says is *true* — and **not**
`O(n)`, which it says is doubtful.  The `O(n)` target was the wrong target.

That weaker target is plausibly reachable by the **absolute-value** route, which is not a
signed problem: M177's coherent mechanism gives

```text
skirtModelEnergy  ≲  n · θ_abs² · log R ,     θ_abs = Σ_a |c_U(a)| / a ,  R ≈ log n ,
```

so `log R ≈ log log n`, and the only missing input is a bound on `θ_abs`.  The numerics
put `θ_abs` at `1.93, 1.37, 1.70, 3.08, 2.71, 3.77` for `n = 10⁴ … 10²⁰`, versus the crude
`θ_abs ≤ Σ_a d(a)/a ≤ log²B₁`.

### 184.6 The skirt's remaining inputs

1. `skirtErrorEnergy ≤ K n/(log n)²` — **discharged for the long part** by
   `dilatedLongErrorSkirtEnergy_le_log_rate`.  The short and proper-prime-power
   components (M125, M171) are proved `o(n)` but their *rates* have not been extracted.
2. `skirtModelEnergy ≤ C·n·g n` with `g = o(log²n)` — the new target; reduces to a
   magnitude bound on `θ_abs` plus the absolute-value coherent estimate with the
   `(n % a)β` error controlled.

Neither is a signed problem.  The strategic consequence is that the skirt is **not**
blocked: M126–M158 remains the primary route for `hmain` (the M181 alternative route is
doubtful), but the skirt itself has a route that does not require singular-series
machinery.

### Landmines

* Do **not** record §184.2 as a refutation.  It is a conditional heuristic: the
  implication to `wideArcModelEnergy` uses the unproved coherent approximation.
* The coefficient `S(Q)/log Q` is **not** an invariant across `n` (1.68 … 3.49,
  non-monotone).  An earlier draft generalised from two values of `n` and was wrong.
  Any claim about a "structural constant" must be checked across the whole range where
  `U` and `B₁` change, and the spread reported rather than averaged away.
* `θ_q = 0` exactly for many `q` (those with no `a ≤ B₁` making `q/gcd(a,q)` squarefree),
  so partial sums over `q` are spiky; do not read a smooth decay law off a few terms.
* At feasible `n` the coherent approximation is invalid (`H/n = 90.85` at `n = 10⁴`), so
  the tables measure `θ_q` — exact finite sums — and **not** `wideArcModelEnergy` or
  `skirtModelEnergy`.  This is the M144/M159 caveat again.
* A total-energy heuristic does not address `hoff` (the signed off-diagonal part) until
  the diagonal is separately bounded; §184.4 supplies that bound.

## Milestone 185: the complete skirt error rate — the skirt now rests on one input

One commit, touching only `b1b1_port.lean`.  **No new analytic input**: M171 and M125
already proved the two remaining error components `o(n)`, but their proofs coarsen at the
last step.  M185 keeps the sharp exponents and reads the rates off.  That is enough,
because M184's criterion needs a *rate*, not merely `o(n)`.

### 185.1 The proper-prime-power rate

M171's proof reaches `108·n^{15/16}·(log n)²` and only then absorbs it into `ε·n`.  Keeping
the sharp form:

```lean
theorem dilatedPrimePowerSkirtEnergy_le_pow_log :
    ∀ᶠ n, dilatedPrimePowerSkirtEnergy n R R ≤ 108 * n ^ (15/16 : ℝ) * (Real.log n) ^ 2

theorem dilatedPrimePowerSkirtEnergy_le_log_rate :
    ∀ᶠ n, dilatedPrimePowerSkirtEnergy n R R ≤ (n : ℝ) / (Real.log n) ^ 2
```

The second follows because `108·n^{15/16}·(log n)² ≤ n/(log n)²` is exactly
`108·(log n)⁴ ≤ n^{1/16}`, i.e. `log⁴ n = o(n^{1/16})`.

### 185.2 The short-error rate

Likewise M125's full-circle short-error bound reaches `256·n^{9/16}·(log n)⁷`:

```lean
theorem dilatedShortErrorFullCircleEnergy_le_pow_log :
    ∀ᶠ n, dilatedShortErrorFullCircleEnergy n R ≤ 256 * n ^ (9/16 : ℝ) * (Real.log n) ^ 7

theorem dilatedShortErrorSkirtEnergy_le_log_rate :
    ∀ᶠ n, dilatedShortErrorSkirtEnergy n R R ≤ (n : ℝ) / (Real.log n) ^ 2
```

The reduction from full circle to the two skirt intervals is M125's periodicity argument
(`dilatedShortErrorSkirtEnergy_le_fullCircle`), unchanged.  The rate follows because
`256·n^{9/16}·(log n)⁷ ≤ n/(log n)²` is `256·(log n)⁹ ≤ n^{7/16}`.

### 185.3 The assembly

With M180's long rate `64·4⁸·n/(log n)²` and M172's three-term inequality:

```lean
theorem skirtErrorEnergy_dilatedPrimeModel_le_log_rate :
    ∀ᶠ n, skirtErrorEnergy n R R
        (fun q h β => plainPolynomial n (tauCoeff n) ((h : ℝ) / (q : ℝ) + β))
        (dilatedPrimeModel n) ≤ (3 * (64 * (4 : ℝ) ^ 8 + 2)) * n / (Real.log n) ^ 2
```

The constant is `3·(4194304 + 2) = 12 582 918`.  It is not optimised — it is whatever the
three component rates give — and nothing downstream depends on its size.

This discharges the `herr` hypothesis of `skirtMajorArcDiscrepancy_of_errorRate_and_modelGrowth`
for the actual `dilatedPrimeModel`.

### 185.4 The skirt is reduced to one input, and the top-level bridge improves

```lean
theorem skirtMajorArcDiscrepancy_dilatedPrimeModel_of_modelGrowth
    (hmod : ∃ C ≥ 0, ∃ g, (∀ᶠ n, 0 ≤ g n) ∧ (∀ δ > 0, ∀ᶠ n, g n ≤ δ * (log n) ^ 2) ∧
                   (∀ᶠ n, skirtModelEnergy n R R (dilatedPrimeModel n) ≤ C * n * g n)) :
    SkirtMajorArcDiscrepancy dilatedPrimeModel longModulusCutoff longModulusCutoff
```

So `hlong` is **no longer a hypothesis anywhere** — M180 closed it and M185 gave it the rate
the variable-`η` argument needs.  And `hmod` is weakened from `O(n)` to `n · o(log²n)`.

The top-level bridge improves correspondingly:

```lean
theorem evenSmall_deepIntegral_of_modelGrowth
    (hmod : … model energy ≤ C * n * g n,  g n = o((log n)²))
    (hlarge : LargeMajorArcDiscrepancy dilatedPrimeModel longModulusCutoff)
    (hmain : ModelMainTerm dilatedPrimeModel) :
    EvenSmall deepIntegral
```

This **strictly dominates** the previous top-level bridge
`evenSmall_deepIntegral_of_longErrorEnergy_modelEnergy`, and the domination is not merely
claimed — it is a proved Lean theorem:

```lean
theorem evenSmall_deepIntegral_of_longErrorEnergy_modelEnergy'
    (hmod : ∃ C ≥ 0, ∀ᶠ n, skirtModelEnergy … ≤ C * n)      -- the OLD O(n) input
    (hlarge …) (hmain …) : EvenSmall deepIntegral           -- recovered with g = 1
```

Any `O(n)` model bound instantiates the new bridge with `g = 1`, since `1 = o(log²n)`.

### 185.5 What remains

The three top-level inputs are now:

| input | status |
|---|---|
| skirt error energy | **closed** (M180 + M185), with rate `12 582 918 · n/(log n)²` |
| skirt model energy | **open** — needs `≤ C·n·g n` with `g = o(log²n)` (M184 target) |
| `hlarge` | **open** — `LargeGroupedLow/HighNonzeroModeDiscrepancy`, joint signed `(q,z)` dispersion |
| `hmain` | **open** — `D = o(n)` and/or the M126–M158 singular-series route |

M186 is the model-energy estimate.  Per §184.5 the route is the **absolute-value** coherent
estimate, not a signed one:

```text
skirtModelEnergy  ≲  n · θ_abs² · log R ,     θ_abs = Σ_a |c_U(a)| / a ,  R ≈ log n ,
```

so `log R ≈ log log n` and the missing inputs are (a) a magnitude bound on `θ_abs`
(numerics: `1.93 … 3.77`; crude bound `≤ Σ_a d(a)/a ≤ log²B₁`), and (b) control of the
`(n % a)β` and cotangent errors in the coherent approximation.

### 185.6 Landmines

* M185 adds **no analytic content**.  Do not describe it as a new estimate; it is rate
  extraction from M125 and M171, whose sharp exponents were already in the proofs.
* The `O(n)` model-energy statement is **not** refuted and is **not** abandoned.
  `evenSmall_deepIntegral_of_longErrorEnergy_modelEnergy'` recovers it verbatim from the
  new bridge; the new bridge is simply weaker-input, hence preferable.
* The constants are unoptimised bookkeeping.  `12 582 918` carries the `3×` from M172's
  three-term majorant and the `64·4⁸` from M180's `B = 8` choice; neither was tuned.
* `EvenSmall` is **even-`n` only**, while `hmod`/`hlarge`/`hmain` are stated for all `n`.
  That mismatch (recorded in M182) is unchanged by M185.
* The `herr` rate is `n/(log n)²`, so the model-energy target really is `n·o(log²n)` and not
  better — a model bound of the form `n·log²n` would **not** close the skirt through this
  theorem.  Do not round the exponent down.

## Milestone 186: the absolute-value coherent tail estimate — the skirt without coherence

One commit, touching only `b1b1_port.lean`.  **This milestone corrects M184's framing.**  The
M184 heuristic reached the skirt model energy through the *coherent* approximation
`|P_q(β)| ≈ |θ_q|·min(n, 1/(π|β|))`, whose `(n % a)β`, cotangent and annulus errors were never
controlled.  M186 replaces it with an **absolute-value** estimate that needs no coherence at
all, and proves the complete analytic reduction.

### 186.1 The mechanism: two exact inequalities

```lean
theorem kernel_norm_le_inv_abs_sin (N : ℕ) (θ : ℝ) (hsin : Real.sin (Real.pi * θ) ≠ 0) :
    ‖GoldbachMajorArc.kernel N θ‖ ≤ 1 / |Real.sin (Real.pi * θ)|

theorem two_abs_le_abs_sin_pi {x : ℝ} (hx : |x| ≤ 1 / 2) :
    2 * |x| ≤ |Real.sin (Real.pi * x)|
```

The first is M177's closed form `kernel N θ = phase(Nθ/2)·sin(π(N+1)θ)/sin(πθ)` with
`|sin(π(N+1)θ)| ≤ 1` — **exact**, no approximation.  The second is Jordan's inequality.

Combining them, each atom contributes at most `|w(a)|·‖L(q,a)‖/(a|β|)` on the skirt.  The
`(n % a)β` discrepancy **never enters**: the bound is on `‖kernel (n/a) (aβ)‖` directly, and
`sin(π(n/a)aβ)` is discarded rather than approximated.  The reason this is legitimate is that
the skirt annulus starts at `R/(qn) ≫ 1/n` — far outside the coherent main lobe, whose
half-width is `≈ 1/n`.  So the tail, not the peak, is what the skirt sees.

The regime condition is `(lowCut n)·(cutoffH n) ≤ n/2`, which holds eventually:

```lean
theorem eventually_lowCut_mul_cutoffH_le :
    ∀ᶠ n, (lowCut n : ℝ) * (cutoffH n : ℝ) ≤ (n : ℝ) / 2
```

proved from `cutoffH ≤ 4096·n^{1/3}·(log n)²` (M-existing) and `log²n = o(n^{5/12})`.

### 186.2 The tail density, and the load-bearing `1/φ` factor

```lean
def dilatedModelTailDensity (n q : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
    |lowMoebiusWeight (cutoffU n) a| * ‖dilatedLocalMean q a 1‖ / (a : ℝ)
```

This is the `θ_abs` of §184.5 made exact.  It is `h`-independent
(`dilatedLocalMean_norm_eq_of_coprime`), and by the **pre-existing**
`dilatedLocalMean_eq_moebius`,

```text
‖dilatedLocalMean q a h‖ = |μ(q/gcd(a,q))| / φ(q/gcd(a,q)) .
```

**That `1/φ` factor is load-bearing, and this is the single most important point in M186.**
Without it — using only `‖unitMean‖ ≤ 1` — the reduction below would give

```text
(2n/R) · Θ₀² · Σ_{q ≤ R} q φ(q)  ≍  (2n/R)·Θ₀²·R³/3  ≍  n·Θ₀²·(log n)² ,
```

which is `n·log²n` and therefore **misses the M184/M185 target by exactly the margin that
matters**.  Any future simplification of this step that drops the Möbius evaluation of the
local mean destroys the result.

### 186.3 The reduction

```lean
theorem dilatedPrimeModel_norm_le_tailDensity … :
    ‖dilatedPrimeModel n q h β‖ ≤ dilatedModelTailDensity n q / |β|

theorem annulus_energy_le_tailDensity … :
    (∫ β in (-ρ)..(-ρ₀), ‖dilatedPrimeModel n q h β‖ ^ 2) +
      (∫ β in ρ₀..ρ, ‖dilatedPrimeModel n q h β‖ ^ 2) ≤
      2 * dilatedModelTailDensity n q ^ 2 / ρ₀

theorem skirtModelEnergy_dilatedPrimeModel_le_tailDensity (n : ℕ) (hn : 0 < n)
    (hR : 0 < longModulusCutoff n) (hH : longModulusCutoff n ≤ cutoffH n)
    (hsmall : (lowCut n : ℝ) * (cutoffH n : ℝ) ≤ (n : ℝ) / 2) :
    skirtModelEnergy n (longModulusCutoff n) (longModulusCutoff n) (dilatedPrimeModel n) ≤
      (2 * (n : ℝ) / (longModulusCutoff n : ℝ)) *
        ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ longModulusCutoff n),
          (q : ℝ) * (((Finset.range q).filter (fun h => h.Coprime q)).card : ℝ) *
            dilatedModelTailDensity n q ^ 2
```

The annulus step uses the exact reciprocal-square integral
`∫_{ρ₀}^{ρ} dβ/β² = 1/ρ₀ − 1/ρ ≤ 1/ρ₀` (`intervalIntegral_inv_sq`).  The sharp value
matters: the crude `1/β² ≤ 1/ρ₀²` would cost a factor `(cutoffH − R)/R ≈ n^{2/3}/log n` and
lose the theorem, and the intermediate `1/β² ≤ 1/(ρ₀β)` would cost a `log(ρ/ρ₀) ≈ log n`.

### 186.4 Exact numerics for the new quantity

All sums are exact finite sums (`research/b1b1-port/tail_density.py`); no approximation is
used anywhere.  `S(n) = Σ_{q≤R} q φ(q) Θ(n,q)²`.

| n | U | B₁ | R | `Θ(n,1)` | `S(n)` | `S/R` | `S/(R log²n)` |
|---|---|---|---|---|---|---|---|
| 10⁴ | 1 | 10 | 9 | 1.9290 | 80.32 | 8.92 | 0.10520 |
| 10⁵ | 2 | 17 | 12 | 1.0806 | 41.12 | 3.43 | 0.02585 |
| 10⁶ | 2 | 31 | 14 | 1.3681 | 79.49 | 5.68 | 0.02975 |
| 10⁷ | 2 | 56 | 17 | 1.6479 | 152.35 | 8.96 | 0.03449 |
| 10⁸ | 3 | 100 | 19 | 1.7018 | 192.45 | 10.13 | 0.02985 |
| 10⁹ | 3 | 177 | 22 | 1.9922 | 331.36 | 15.06 | 0.03507 |
| 10¹⁰ | 4 | 316 | 24 | 2.2804 | 473.07 | 19.71 | 0.03718 |
| 10¹¹ | 4 | 562 | 27 | 2.5690 | 679.12 | 25.15 | 0.03921 |
| 10¹² | 5 | 1000 | 29 | 3.0834 | 1346.38 | 46.43 | 0.06081 |

`Θ(n,1) = Σ_a |w(a)|/a` matches §184.5's `θ_abs` exactly (1.7018 at `10⁸`, 3.0834 at `10¹²`),
which is a useful cross-check on the definition.

Per-`q` detail at `n = 10⁸` shows the `1/φ` structure clearly — `Θ(q)·φ(q)` stays in a narrow
band while `Θ(q)` itself falls by a factor `11`:

| q | φ(q) | `Θ(n,q)` | `q φ(q) Θ²` | `Θ·φ` |
|---|---|---|---|---|
| 1 | 1 | 1.70175 | 2.896 | 1.702 |
| 2 | 1 | 1.70175 | 5.792 | 1.702 |
| 3 | 2 | 1.13260 | 7.697 | 2.265 |
| 5 | 4 | 0.71459 | 10.213 | 2.858 |
| 7 | 6 | 0.49323 | 10.218 | 2.959 |
| 16 | 8 | 0.08681 | 0.965 | 0.694 |
| 19 | 18 | 0.15419 | 8.131 | 2.775 |

### 186.5 What the numerics do and do not say

`S/R` is `46.43` at `n = 10¹²` against `log²(10¹²) = 763`, so the M184/M185 requirement
`S/R = o(log²n)` is *numerically* satisfied with a factor `16` to spare.  The observed
`S/R ≈ c² log R` with `c ≈ Θ(n,1)` is consistent with

```text
skirtModelEnergy  ≲  (2n/R)·c² R log R  =  2c² n log R  ≈  2c² n log log n ,
```

which is exactly the `n · log log n` order §184.2's heuristic predicted.

**But `S/(R log²n)` is flat-to-slowly-rising over this range, not decreasing** (0.026 at
`10⁵` → 0.061 at `10¹²`).  The reason is that `Θ(n,1)` is itself growing — `1.08 → 3.08` —
and `Θ(n,1)²` grows by a factor `8` over the range, which cancels the `log R/log²n` decay.
So the arithmetic that matters is the growth rate of `Θ(n,1) = Σ_{a ∈ (U,B₁]} |w(a)|/a`, and
**nine data points do not establish a rate.**  If `Θ(n,1) = O(1)` the skirt closes with
`n log log n`; if `Θ(n,1) ≍ (log n)^{1/2}` the reduction gives `n log n log log n`, which does
**not** meet the target.  Do not record the table as evidence for `O(1)`.

### 186.6 The remaining input, and the final interface

```lean
theorem skirtMajorArcDiscrepancy_dilatedPrimeModel_of_tailDensitySum
    (hsum : ∃ K ≥ 0, ∃ g, (∀ᶠ n, 0 ≤ g n) ∧ (∀ δ > 0, ∀ᶠ n, g n ≤ δ (log n)²) ∧
      (∀ᶠ n, (2n/R) · Σ_{q ≤ R} q φ(q) Θ(n,q)² ≤ K · n · g n)) :
    SkirtMajorArcDiscrepancy dilatedPrimeModel longModulusCutoff longModulusCutoff
```

The skirt is now reduced to **one arithmetic inequality**, with the analytic side completely
discharged.  `hlarge` and `hmain` are unchanged.

M187's targets, in order of accessibility:

1. `Θ(n,q) ≤ C·Θ(n,1)/φ(q)` — needs a divisor-sum estimate on
   `W_g(X) = Σ_{a' ≤ X} |w(g a')|/a'`, since
   `Θ(n,q) ≤ Σ_{g|q} W_g(B₁/g)/(g φ(q/g))`.  The `g = 1` term is `Θ(n,1)/φ(q)`; the
   `g > 1` terms are the difficulty.
2. `Θ(n,1) = Σ_{a ∈ (U,B₁]} |w(a)|/a = o(log n)` — the `θ_abs` magnitude question.  Note
   `w(a) = Σ_{d|a, d>U} μ(d) = −Σ_{d|a, d≤U} μ(d)`, so this is a magnitude question about a
   truncated Möbius divisor sum.  Crude: `|w(a)| ≤ d(a)` gives `Θ(n,1) ≤ log²B₁`, which is
   **not** good enough — this is the same obstruction recorded in §184.5.

### Landmines

* **M186 does not refute or supersede the M184 heuristic.**  M184 used the coherent
  approximation to estimate `wideArcModelEnergy` — a sharper, different quantity.  M186 shows
  that for the *skirt* model energy an absolute-value bound suffices.  Do not write "the
  coherent route was unnecessary" as a general statement; write "the skirt does not need it".
* The `1/φ(q/gcd(a,q))` factor from `dilatedLocalMean_eq_moebius` is load-bearing (§186.2).
  A proof that bounds `‖unitMean‖ ≤ 1` instead loses the theorem by exactly the margin
  between `n·log²n` and `n·o(log²n)`.
* The sharp reciprocal-square integral is load-bearing (§186.3).  Both crude replacements
  lose the theorem.
* The regime `|aβ| ≤ 1/2` must be checked for **every** atom `a ≤ lowCut n`, not just
  `a = 1`.  `eventually_lowCut_mul_cutoffH_le` is what supplies it.
* §186.4's table is exact, but §186.5's *extrapolation* is a heuristic.  `Θ(n,1)` is
  non-monotone (`1.93, 1.08, 1.37, 1.65, 1.70, 1.99, 2.28, 2.57, 3.08`) and no rate is
  established.  Do not average the values or read a growth law off them.
* `Θ(n,1)` is a sum of **absolute values** of a truncated Möbius divisor sum.  Bounding it
  needs cancellation *inside* `w(a)`, not a bound on `|w(a)|` term by term.

## Milestone 187: the structural reduction of the tail density — and a measured obstruction

One commit, touching `b1b1_port.lean`, `README.md`, and adding `m187_constants.py`.
**The headline is negative and is stated first, in §187.4.**  The reduction itself is
proved and correct; what it reduces to is not achievable.

### 187.1 The divisor decomposition

Group `Θ(n,q)` by `d = q/gcd(a,q)`, so `g = q/d` divides `a`:

```text
Θ(n,q)  =  Σ_{d | q} (1/φ(d)) · Σ_{a ∈ (U,B₁], q/d | a, gcd(a/(q/d),d)=1} |w(a)|/a
        ≤  Σ_{d | q} W_{q/d}(n) / φ(d) ,      W_g(n) = Σ_{a ∈ (U,B₁], g|a} |w(a)|/a .
```

```lean
def dilatedModelTailDivisorSum (n g : ℕ) : ℝ :=
  ∑ a ∈ (Finset.Icc (cutoffU n + 1) (lowCut n)).filter (fun a => g ∣ a),
    |lowMoebiusWeight (cutoffU n) a| / (a : ℝ)

def dilatedModelTailDivisorFactor (q : ℕ) : ℝ :=
  ∑ d ∈ q.divisors, 1 / (((q / d : ℕ) : ℝ) * ((d.totient : ℕ) : ℝ))

theorem dilatedModelTailDensity_le_divisorSum (n q : ℕ) (hq : 0 < q) :
    dilatedModelTailDensity n q ≤
      ∑ d ∈ q.divisors, dilatedModelTailDivisorSum n (q / d) / ((d.totient : ℕ) : ℝ)

theorem dilatedModelTailDivisorSum_one (n : ℕ) :
    dilatedModelTailDivisorSum n 1 = dilatedModelTailDensity n 1

theorem dilatedModelTailDensity_le_of_divisorSum … :
    dilatedModelTailDensity n q ≤
      C * dilatedModelTailDensity n 1 * dilatedModelTailDivisorFactor q
```

The `d = q` fibre is `W_1/φ(q) = Θ₀/φ(q)` — that is where M186's load-bearing `1/φ(q)` comes
from.  The `d < q` fibres are the difficulty.

### 187.2 The four named arithmetic inputs

```lean
theorem skirtMajorArcDiscrepancy_dilatedPrimeModel_of_divisorSum
    (D : ℕ → ℝ) (hD : ∀ᶠ n, 0 ≤ D n)
    (hF : ∀ᶠ n, ∀ q, 1 ≤ q → q ≤ R → dilatedModelTailDivisorFactor q ≤ D n / (q.totient : ℝ))
    (hW : ∃ C ≥ 0, ∀ᶠ n, ∀ q ≤ R, ∀ d ∈ q.divisors, W_{q/d}(n)·(q/d) ≤ C · Θ₀(n))
    (hS : ∃ E ≥ 0, ∀ᶠ n, Σ_{q ≤ R} q/φ(q) ≤ E · R)
    (hΘ : ∃ F ≥ 0, ∃ g, (∀ᶠ n, 0 ≤ g n) ∧ (∀ δ > 0, ∀ᶠ n, g n ≤ δ (log n)²) ∧
                   (∀ᶠ n, Θ₀(n)² · D n² ≤ F · g n)) :
    SkirtMajorArcDiscrepancy dilatedPrimeModel longModulusCutoff longModulusCutoff
```

With all four, `skirtModelEnergy ≤ 2C²EF · n · g(n)`, and M185's variable-`η` criterion
closes the skirt.

**`D` cannot be a constant, and this was found by checking, not assumed.**  At `q = p^e`,

```text
Factor(p^e) · φ(p^e)  =  (p − 1)/p + e
```

exactly (`m187_constants.py` verifies this to four decimals for `p = 2, 3, 5` and
`e = 1 … 20`).  So the ratio is unbounded in `e`, and `D` must depend on `n`.  Since
`q ≤ R ≈ 2 log n`, the right scale is `D(n) ≍ log₂R ≍ log log n`; the measured values are
`3.50, 4.17, 4.17, 4.50, 4.50, 4.50, 5.83, 5.83, 5.83` for `n = 10⁴ … 10¹²`.  The theorem
therefore takes `D` as an explicit function parameter and lets `hΘ` absorb `D(n)²`.

By contrast `hS` **is** uniform: `q/φ(q) = Σ_{d | rad(q)} 1/φ(d)`, so
`Σ_{q≤R} q/φ(q) ≤ R · Π_p(1 + 1/(p(p−1)))`.  Measured ratios `Σ_{q≤R} q/φ(q) / R`:
`1.7130, 1.8119, 1.8347, 1.8978, 1.9174, 1.9287, 1.9366, 1.9397, 1.9414` for
`R = 9, 19, 29, 50, 100, 200, 500, 1000, 2000`, converging to `1.9436`.

### 187.3 The measured constants

| n | R | `Θ₀` | `C` (`hW`) | `D` (`hF`) | `E` (`hS`) | `Θ₀²D²` | `log²n` | ratio |
|---|---|---|---|---|---|---|---|---|
| 10⁴ | 9 | 1.9290 | 1.1837 | 3.5000 | 1.7130 | 45.58 | 84.83 | 0.537 |
| 10⁵ | 12 | 1.0806 | 1.4189 | 4.1667 | 1.8347 | 20.27 | 132.55 | 0.153 |
| 10⁶ | 14 | 1.3681 | 1.3064 | 4.1667 | 1.8167 | 32.50 | 190.87 | 0.170 |
| 10⁷ | 17 | 1.6479 | 1.2626 | 4.5000 | 1.7865 | 54.99 | 259.79 | 0.212 |
| 10⁸ | 19 | 1.7018 | 1.9866 | 4.5000 | 1.8119 | 58.64 | 339.32 | 0.173 |
| 10⁹ | 22 | 1.9922 | 1.9886 | 4.5000 | 1.8580 | 80.37 | 429.45 | 0.187 |
| 10¹⁰ | 24 | 2.2804 | 1.9900 | 5.8333 | 1.8717 | 176.96 | 530.19 | 0.334 |
| 10¹¹ | 27 | 2.5690 | 1.9911 | 5.8333 | 1.8459 | 224.57 | 641.53 | 0.350 |
| 10¹² | 29 | 3.0834 | 2.2115 | 5.8333 | 1.8347 | 323.51 | 763.47 | 0.424 |

`C` is bounded (`1.18 … 2.21`) and `E` is bounded (`1.71 … 1.87`).  **`Θ₀²D² / log²n` is not
falling** — it runs `0.537, 0.153, 0.170, 0.212, 0.173, 0.187, 0.334, 0.350, 0.424`.

### 187.4 The obstruction: `Θ₀` is linear in `log B₁`

Isolating the dependence on `B₁` at **fixed** `U` removes the moving-cutoff noise:

| X | `Θ₀(X)`, U=1 | `/log X` | `Θ₀(X)`, U=3 | `/log X` | `Θ₀(X)`, U=10 | `/log X` |
|---|---|---|---|---|---|---|
| 10 | 1.9290 | 0.838 | 0.5095 | 0.221 | 0.0000 | — |
| 100 | 4.1874 | 0.909 | 1.7018 | 0.370 | 1.0061 | 0.218 |
| 1000 | 6.4855 | 0.939 | 2.8575 | 0.414 | 1.8597 | 0.269 |
| 10⁴ | 8.7876 | 0.954 | 4.0093 | 0.435 | 2.7051 | 0.294 |
| 3·10⁴ | 9.8862 | 0.959 | 4.5586 | 0.442 | 3.1080 | 0.301 |

**`Θ₀(X) / log X` converges at every fixed `U`** (`→ 1.0` at `U = 1`, `→ ≈0.5` at `U = 3`,
`→ ≈0.35` at `U = 10`).  So `Θ₀(X) ≍ c(U)·log X`, and with `X = B₁ = ⌊n^{1/4}⌋`,

```text
Θ₀(n)  ≍  (c(U)/4) · log n ,        c(U) ∈ [0.35, 1] .
```

This is consistent with `|w(a)|` having a **positive mean**: `Σ_{a ≤ X} |w(a)|/a` is then
`mean(|w|)·log X`, not `o(log X)`.  And `Θ₀ = o(log n)` is exactly what `hΘ` needs.

**Consequence.**  M186's unconditional reduction gives

```text
skirtModelEnergy  ≤  (2n/R) · Σ_{q ≤ R} q φ(q) Θ(n,q)²  ≲  2C²E · n · Θ₀(n)²  ≍  n · Θ(log²n) ,
```

which is **`n·Θ(log²n)`, not the `n·o(log²n)` that M184/M185 need.**  The absolute-value tail
route is therefore **self-limiting**: it cannot close the skirt at the M184 target, because
taking absolute values of `w(a)` costs exactly the factor `log B₁` that the target cannot
afford.

Measured over `n = 10⁸ … 10¹⁶`, the actual `S(n)/(R log²n)` **oscillates without trend** —
`0.0299, 0.0372, 0.0608, 0.0276, 0.0470, 0.0532, 0.0279` — which is what `S/R ≍ c log²n`
with a small, noisy `c` looks like.  At feasible `n` the numerical value is small
(`S/R ≈ 10 … 63`, so `skirtModelEnergy ≲ 126 n`), which is why the earlier tables looked
like `O(n)`; the asymptotic growth is what matters.

### 187.5 What this does and does not establish

* **Established (proved):** the divisor decomposition, the four-input reduction, and that
  `hS` is uniform while `hF` is not.
* **Established (measured, exact finite sums):** `C ≤ 2.21`, `E ≤ 1.87`,
  `Factor(p^e)φ(p^e) = (p−1)/p + e`, and `Θ₀(X)/log X` converging at fixed `U`.
* **NOT established:** that `Θ₀(X) ≍ c·log X` is the true asymptotic.  The measurement is
  exact but finite; the convergence of `Θ₀(X)/log X` is a numerical observation over
  `X ≤ 3·10⁴`, not a proof.  Do not record `Θ₀ ≍ c log n` as a theorem.
* **NOT established:** that the skirt is impossible.  What is established is that *this
  route* — absolute values on `w(a)` — cannot reach `n·o(log²n)`.

### 187.6 Strategic consequence

Closing the skirt below `n·log²n` requires cancellation in `w(a)` across `a`, i.e. the
**signed** object

```text
θ_q  =  Σ_{a ∈ (U,B₁]} w(a) · μ(q/gcd(a,q)) / (a · φ(q/gcd(a,q)))
```

of M184/M126–M158, not its absolute-value majorant.  The signed sum
`Σ_a w(a)/a` is the M178 target (T1)/(T2), which is expected to be `o(1)`; the absolute-value
sum `Σ_a |w(a)|/a` is `Θ(log B₁)`.  **That gap is the whole obstruction, and it is a
cancellation problem, not an estimate problem.**

This is a redirection, not a refutation: M186's absolute-value bound remains a valid and
useful unconditional upper bound, and it is the right tool wherever `n·O(log²n)` suffices.
It is simply not the tool for the `n·o(log²n)` target.

### Landmines

* Do **not** state `hF` with a constant `D`.  `Factor(p^e)φ(p^e) = (p−1)/p + e` is unbounded;
  `D(n) ≍ log log n` is the right scale.  An earlier draft of this milestone had a constant
  `D` and was wrong.
* Do **not** read `S(n)/(R log²n) ≈ 0.03 … 0.06` as evidence for `o(log²n)`.  The ratio
  oscillates; the correct reading is `S/R ≍ c·log²n` with small noisy `c`.
* Do **not** read the feasible-`n` values `S/R ≈ 10 … 63` as `O(1)`.  `Θ₀(X)/log X` converges
  at fixed `U`, so `Θ₀` is not bounded.
* `Θ₀(X)/log X` was measured at **fixed `U`**.  At moving `U = ⌊n^{1/16}⌋` the constant `c(U)`
  drifts, so the `n`-table in §187.3 mixes two effects.  The fixed-`U` table in §187.4 is the
  one that isolates the `log X` growth.
* The four-input theorem is a *reduction*.  None of `hW`, `hF`, `hS`, `hΘ` is proved, and
  `hΘ` is now expected to be **false** in the form stated.

## Milestone 188: the signed coherent decomposition

One commit, touching `b1b1_port.lean` and `README.md`, adding `theta_signed.py`.
This milestone builds the route M187's obstruction points to: keep `w(a)` **signed**.

### 188.0 Why this is the right response to M187

M187 found `Θ₀(n) = Σ_a |w(a)|/a ≍ c·log n`, so the absolute-value route gives
`skirtModelEnergy ≲ n·Θ(log²n)`.  The obstruction is *specific to the absolute values*: the
signed sum `Σ_a w(a)/a` is the M178 target (T1)/(T2), expected `o(1)`.  So the fix is not a
better estimate of `Θ₀` — it is to stop majorising `w(a)`.

### 188.1 The exact decomposition

```lean
def dilatedModelCoherentFactor (n : ℕ) (β : ℝ) : ℂ :=
  phase ((n : ℝ) * β / 2) * (Real.sin (Real.pi * (n : ℝ) * β) : ℂ)

theorem dilatedPrimeModel_eq_coherent_add_errors (n q h : ℕ) (β : ℝ)
    (hsin : ∀ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
      Real.sin (Real.pi * (a : ℝ) * β) ≠ 0) :
    dilatedPrimeModel n q h β =
      dilatedModelCoherentFactor n β * dilatedModelLocalDensitySum n q h /
          ((Real.pi * β : ℝ) : ℂ) +
        dilatedModelCoherentFactor n β * dilatedModelCotangentError n q h β +
        dilatedModelCoherentError n q h β +
        dilatedModelCosineError n q h β
```

The main term carries the **signed** density `θ_q = dilatedModelLocalDensitySum n q 1`,
which is `h`-independent (`dilatedModelLocalDensitySum_eq_of_coprime`).  The three error terms
are named and explicit:

| term | definition | size on the skirt (heuristic) |
|---|---|---|
| `dilatedModelCotangentError` | `Σ_a w(a)L(q,a)(cot(πaβ) − 1/(πaβ))` | `O(β·B₁^{5/2})` |
| `dilatedModelCoherentError` | `Σ_a w(a)L(q,a)(S_a − S'_a − A)·cot(πaβ)` | `O((2+U)·B₁·log B₁)` |
| `dilatedModelCosineError` | `Σ_a w(a)L(q,a)·(C_a − C'_a)` | `O(B₁·log B₁)` |

The decomposition is **exact** — it is M177's `kernel_dilated_closed_form` applied atom by
atom, with no approximation.  In particular M177's `(n % a)β` discrepancy is now inside
`dilatedModelCoherentError` rather than being an unquantified caveat.

### 188.2 The pointwise and annulus bounds

```lean
theorem dilatedPrimeModel_norm_sq_le_coherent … :
    ‖dilatedPrimeModel n q h β‖ ^ 2 ≤
      4 * ‖dilatedModelLocalDensitySum n q 1‖ ^ 2 / (Real.pi ^ 2 * β ^ 2) +
        4 * ‖dilatedModelCoherentFactor n β * dilatedModelCotangentError n q h β‖ ^ 2 +
        4 * ‖dilatedModelCoherentError n q h β‖ ^ 2 +
        4 * ‖dilatedModelCosineError n q h β‖ ^ 2

theorem annulus_energy_pos_le_coherent … :
    ∫ β in ρ₀..ρ, ‖dilatedPrimeModel n q h β‖ ^ 2 ≤
      4 * ‖dilatedModelLocalDensitySum n q 1‖ ^ 2 / (Real.pi ^ 2 * ρ₀) +
        4 * (∫ β in ρ₀..ρ, ‖A β · E₁ β‖ ^ 2) +
        4 * (∫ β in ρ₀..ρ, ‖E₂ β‖ ^ 2) +
        4 * (∫ β in ρ₀..ρ, ‖E₃ β‖ ^ 2)
```

The main term uses `‖dilatedModelCoherentFactor n β‖² = sin²(πnβ) ≤ 1`
(`dilatedModelCoherentFactor_norm_sq_le`) and M186's sharp `∫ dβ/β² = 1/ρ₀ − 1/ρ ≤ 1/ρ₀`.
The four-term majorant is `norm_sq_add_four`.

**Two things are not theorems, and both are labelled in the file.**

* `annulus_energy_pos_le_coherent` takes the three error integrands' `IntervalIntegrable` as
  hypotheses.  The key regularity fact **is** proved — `continuousOn_cot_of_annulus`, from
  `continuous_cot_at` — but the `ContinuousOn`-plumbing for the finite sums is not, so
  integrability is stated rather than derived.
* The **two-sided** version (`… ≤ 8Θ_q²/(π²ρ₀) + dilatedModelTotalErrorEnergy …`) is stated as
  a documented remark, not a theorem.  The negative interval is the positive one after
  `intervalIntegral.integral_comp_neg`, and the reflected error integrands satisfy the same
  hypothesis; but assembling both halves in one proof term exceeded the 4 000 000-heartbeat
  budget, because the four error integrals are large expressions.  The positive half carries
  all the content and is proved.

### 188.3 Numerics: the signed sum does not grow

`T(n) = Σ_{q≤R} q φ(q) θ_q²`, against the absolute-value `S(n) = Σ_{q≤R} q φ(q) Θ(n,q)²`:

| n | R | `θ₁` | `T(n)` | `T/R` | `S/R` (M187) |
|---|---|---|---|---|---|
| 10⁴ | 9 | −1.92897 | 12.223 | **1.358** | 8.92 |
| 10⁵ | 12 | −1.08062 | 5.106 | **0.426** | 3.43 |
| 10⁶ | 14 | −1.36813 | 7.118 | **0.508** | 5.68 |
| 10⁷ | 17 | −1.64788 | 11.659 | **0.686** | 8.96 |
| 10⁸ | 19 | −0.57484 | 19.014 | **1.001** | 10.13 |
| 10⁹ | 22 | −0.67167 | 24.287 | **1.104** | 15.06 |
| 10¹⁰ | 24 | −0.76774 | 30.796 | **1.283** | 19.71 |
| 10¹¹ | 27 | −0.86393 | 38.239 | **1.416** | 25.15 |
| 10¹² | 29 | +0.21550 | 72.997 | **2.517** | 46.43 |
| 10¹³ | 32 | −0.81101 | 62.135 | **1.942** | — |
| 10¹⁴ | 34 | +0.06819 | 103.690 | **3.050** | — |

`T/R` stays in `0.43 … 3.05` over ten decades, against `3.4 … 46.4` for `S/R`.  The signed
sum is an order of magnitude smaller **and** it does not grow the way the absolute-value sum
does.  `θ₁` changes sign (`−1.93 … +0.22`) and its magnitude is not monotone, which is the
signature of a genuine signed sum rather than a majorant.

**If `T(n) = O(R)` and the three errors are `o(n)`, then**
`skirtModelEnergy ≤ (8/π²)(n/R)·T(n) + o(n) = O(n)` — which is the **original** `hmod` target
of M172, not merely M184's `n·o(log²n)` weakening.  That is the upside of the signed route.

### 188.4 The error sizes (heuristic, not proved)

With `|w(a)| ≤ d(a)`, `|L(q,a)| ≤ 1`, `|cot(πx) − 1/(πx)| ≤ C|x|` for `|x| ≤ 1/2`, and
`|A_a − A| ≤ π·a·β·(2+U)` (from `|phase(x) − phase(y)| ≤ 2π|x−y|` and
`|sin x − sin y| ≤ |x−y|`), the three error energies on the annulus are roughly

```text
cosine   :  O(n^{1/6} (log n)^5)
coherent :  O(n^{7/24} (log n)^5)
cotangent:  O(n^{-1/4} (log n)^6)
```

all `o(n)`.  **These are estimates, not theorems.**  Proving them requires the Lipschitz
bounds above, a `Σ_{a≤X} d(a)` estimate, and the annulus integrations — none of which is in
the file.  Do not record them as bounds.

### 188.5 What remains

The skirt now has a route with two inputs, both about **signed** objects:

1. `Σ_{q≤R} q φ(q) ‖θ_q‖² ≤ K·R` — the signed local densities.  Numerically `K ≈ 3`.
   `θ_q` is the M184/M126–M158 object, and controlling it needs the M178 (T1)/(T2) transfer
   plus its twisted variants.
2. The three error energies are `o(n)` — heuristically `O(n^{7/24}(log n)^5)`.

Compare with M186–M187's absolute-value route, which needs `Θ₀ = o(log n)` and is expected to
be **false**.  The signed route's first input is numerically `O(1)` with no growth, which is
the better bet.

`hlarge` and `hmain` are unchanged.

### Landmines

* The decomposition is exact, but **no error bound is proved**.  §188.4's sizes are
  estimates.  Do not write "`skirtModelEnergy = O(n)`" as a result.
* `annulus_energy_le_coherent` takes the error integrands' `IntervalIntegrable` as
  hypotheses.  `continuousOn_cot_of_annulus` proves the key regularity fact; the
  `ContinuousOn`-plumbing for the finite sums is not done.  This is stated in the theorem's
  docstring, not hidden.
* `θ_q` is a **signed** sum.  Do not bound it by `Σ_a |w(a)|/(aφ(q/gcd(a,q)))` — that is
  M187's `Θ(n,q)`, and it is `Θ(log B₁)` larger.  Replacing `θ_q` by its absolute-value
  majorant returns the M187 obstruction exactly.
* `θ₁` changes sign and is non-monotone in `n`; `max|θ_q|` occurs at `q = 2` for large `n`
  (`1.70 … 2.72`), not at `q = 1`.  Do not read a decay law off `θ₁` alone.
* `T/R` is not monotone (`1.36, 0.43, 0.51, 0.69, 1.00, 1.10, 1.28, 1.42, 2.52, 1.94, 3.05`).
  The claim is `O(1)` over the observed range, not convergence to a limit.
* The signed route does **not** refute the M184 coherent heuristic; it is the rigorous
  version of it.  M184's `wideArcModelEnergy` estimate and M188's decomposition concern the
  same mechanism at different levels of rigour.

## Milestone 189: the cosine error is `o(n)` — proved

One commit, touching `b1b1_port.lean` and `README.md`.

### 189.1 What is proved

M188 named three error terms with heuristic sizes.  The **cosine** one is now proved `o(n)`,
and it is the most self-contained of the three: it needs no cotangent estimate at all.

```lean
theorem dilatedModelAtomCosineRemainder_norm_le (n a : ℕ) (β : ℝ) :
    ‖dilatedModelAtomCosineRemainder n a β‖ ≤ 2

theorem dilatedLocalMean_norm_le_one {q h : ℕ} (hq : 0 < q) (hh : h.Coprime q) (a : ℕ) :
    ‖dilatedLocalMean q a h‖ ≤ 1

theorem dilatedModelCosineError_norm_le (n q h : ℕ) (hq : 0 < q) (hh : h.Coprime q) (β : ℝ) :
    ‖dilatedModelCosineError n q h β‖ ≤
      2 * ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n), |lowMoebiusWeight (cutoffU n) a|

theorem sum_abs_lowMoebiusWeight_le (n : ℕ) :
    ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n), |lowMoebiusWeight (cutoffU n) a| ≤
      (lowCut n : ℝ) ^ 2

theorem cosineErrorAnnulusEnergy_le (n q h : ℕ) (hq : 0 < q) (hh : h.Coprime q)
    {ρ₀ ρ : ℝ} (hρ₀ρ : ρ₀ ≤ ρ) :
    (∫ β in (-ρ)..(-ρ₀), ‖dilatedModelCosineError n q h β‖ ^ 2) +
      (∫ β in ρ₀..ρ, ‖dilatedModelCosineError n q h β‖ ^ 2) ≤
      8 * (lowCut n : ℝ) ^ 4 * (ρ - ρ₀)

theorem dilatedModelCosineErrorSkirtEnergy_le_pow_log :
    ∀ᶠ n, dilatedModelCosineErrorSkirtEnergy n ≤ 65536 * n ^ (1/3 : ℝ) * (Real.log n) ^ 3

theorem dilatedModelCosineErrorSkirtEnergy_small (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n, dilatedModelCosineErrorSkirtEnergy n ≤ δ * (n : ℝ)
```

### 189.2 The chain, and where the slack is

```text
‖E₃(β)‖  ≤  2 · Σ_{a ∈ (U,B₁]} |w(a)|          [‖cosine remainder‖ ≤ 2, ‖local mean‖ ≤ 1]
         ≤  2 · Σ_{a ≤ B₁} d(a)                  [|w(a)| ≤ d(a)]
         ≤  2 · Σ_{a ≤ B₁} a  ≤  2 B₁²           [d(a) ≤ a — deliberately crude]
```

so `‖E₃‖² ≤ 4B₁⁴`, and the two-sided annulus energy is `≤ 8B₁⁴(ρ − ρ₀)`.  With
`ρ − ρ₀ ≤ cutoffH/(qn)`, summing over `h` coprime to `q` and `q ≤ R` gives

```text
8 B₁⁴ · cutoffH/n · Σ_{q ≤ R} φ(q)/q  ≤  8 B₁⁴ · cutoffH · R / n
                                       ≤  8 · n · 4096 n^{1/3}(log n)² · 2 log n / n
                                       =  65536 · n^{1/3} (log n)³  =  o(n) .
```

The divisor bound `d(a) ≤ a` is far cruder than `d(a) ≤ 2√a` or `Σ_{a≤X}d(a) ≲ X log X`, but
it is already enough: the cosine error only has to be `o(n)`, and `B₁⁴ = n` is the only place
it enters.  **This is worth noting for the other two errors** — a crude divisor bound is
often enough, because the annulus factor `cutoffH/n ≈ n^{-2/3}` is so small.

### 189.3 What this does not cover

The other two errors of M188 remain unproved:

| term | what it needs |
|---|---|
| `dilatedModelCotangentError` | `\|cot(πx) − 1/(πx)\| ≤ C\|x\|` for `\|x\| ≤ 1/2`, then `Σ_a \|w(a)\|·a` |
| `dilatedModelCoherentError` | `\|A_a − A\| ≤ π·a·β·(2+U)` — the Lipschitz bounds `\|phase(x) − phase(y)\| ≤ 2π\|x−y\|` and `\|sin x − sin y\| ≤ \|x−y\|` — then `Σ_a \|w(a)\|` |

Both reduce to the *same* shape as the cosine error: a pointwise bound on the atom factor,
times `Σ_a |w(a)|` or `Σ_a |w(a)|·a`, integrated over an annulus of length `≈ cutoffH/(qn)`.
So the cosine proof is a template.  §188.4's heuristic sizes (`O(n^{-1/4}log⁶n)` and
`O(n^{7/24}log⁵n)`) suggest both are also `o(n)`, but neither is proved.

### 189.4 Landmines

* The cosine error is `o(n)`; the other two are **not** proved.  Do not write "the errors are
  `o(n)`" — write "the cosine error is `o(n)` and the other two are unproved".
* `sum_abs_lowMoebiusWeight_le` uses `d(a) ≤ a`, which is much weaker than the truth.  Its
  statement is `Σ_a |w(a)| ≤ lowCut²`, and the constant `8 B₁⁴` in `cosineErrorAnnulusEnergy_le`
  is correspondingly loose.  This is intentional and is recorded here so the constant is not
  mistaken for a sharp one.
* The `o(n)` conclusion uses `n^{1/3}(log n)³ = o(n)`, i.e. `(log n)³ = o(n^{2/3})`, via
  `GoldbachGRHBudget.eventually_log_pow_le 3 (2/3) (δ/65536)`.  The constant `65536` is
  `8 · 4096 · 2` from `cutoffH ≤ 4096 n^{1/3}(log n)²` and `R ≤ 2 log n`.
* The `h`-independence of `θ_q` (`dilatedModelLocalDensitySum_eq_of_coprime`) is **not** used
  here: `cosineErrorAnnulusEnergy_le` is stated for arbitrary `h` coprime to `q`, because the
  cosine error genuinely depends on `h` through `dilatedLocalMean q a h`.  Only the *main*
  term is `h`-independent.
* Do not conflate `dilatedModelCosineErrorSkirtEnergy` (this milestone's `q,h`-summed energy
  with the explicit cutoff radii) with the `dilatedModelTotalErrorEnergy` of M188, which uses
  `innerArcRadius` and is stated per `(q,h)` as a hypothesis-bearing quantity.

## Milestone 190: the cotangent estimate — proved; the assembly is not

One commit, touching `b1b1_port.lean` and `README.md`.  **Partial**: the hard analytic
inequality is proved, the bookkeeping assembly is not, and the reason is an elaboration
budget rather than a mathematical gap.  Both facts are stated here.

### 190.1 What is proved

The one-variable inequality the cotangent error needs:

```lean
theorem abs_cot_sub_inv_le {x : ℝ} (hx0 : 0 < |x|) (hx1 : |x| ≤ 1 / 2) :
    |Real.cot (Real.pi * x) - 1 / (Real.pi * x)| ≤ (Real.pi ^ 2 / 6) * |x|
```

Its supporting machinery, all proved:

```lean
theorem hasDerivAt_mul_cos_sub_sin (t : ℝ) :
    HasDerivAt (fun s : ℝ => s * Real.cos s - Real.sin s) (-t * Real.sin t) t

theorem integral_mul_cos_sub_sin {y : ℝ} (hy : 0 ≤ y) :
    ∫ t in (0 : ℝ)..y, (-t * Real.sin t) = y * Real.cos y - Real.sin y

theorem intervalIntegral_sq (ρ₀ ρ : ℝ) :
    ∫ β in ρ₀..ρ, β ^ 2 = (ρ ^ 3 - ρ₀ ^ 3) / 3

theorem abs_mul_cos_sub_sin_le_of_nonneg {y : ℝ} (hy : 0 ≤ y) :
    |y * Real.cos y - Real.sin y| ≤ y ^ 3 / 3

theorem abs_mul_cos_sub_sin_le (y : ℝ) :
    |y * Real.cos y - Real.sin y| ≤ |y| ^ 3 / 3

theorem abs_sin_pos_of_abs_le_pi_div_two {y : ℝ} (hy0 : 0 < |y|) (hy1 : |y| ≤ Real.pi / 2) :
    0 < |Real.sin y|

theorem sum_abs_lowMoebiusWeight_mul_le (n : ℕ) :
    ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        |lowMoebiusWeight (cutoffU n) a| * (a : ℝ) ≤ (lowCut n : ℝ) ^ 3
```

The route: `y cos y − sin y = ∫₀^y (−t sin t) dt`, then `|t sin t| ≤ t²`, so
`|y cos y − sin y| ≤ y³/3`; and `cot y − 1/y = (y cos y − sin y)/(y sin y)` with Jordan's
`sin y ≥ 2y/π` on `[0, π/2]` giving `y sin y ≥ 2y²/π`.  Dividing gives
`|cot y − 1/y| ≤ (π/6)|y|`, i.e. `(π²/6)|x|` at `y = πx`.  The constant `π²/6` is the natural
one.

### 190.2 What is not proved, and why

`cotangentErrorAssembly_note` records the missing step in the file itself.  Combining
`abs_cot_sub_inv_le` with `sum_abs_lowMoebiusWeight_mul_le` and `‖dilatedLocalMean‖ ≤ 1` gives

```text
‖E₁(q,h,β)‖  ≤  (π²/6)·|β|·B₁³      ⟹   ‖A·E₁‖² ≤ (π⁴/36)·B₁⁶·β²
```

and integrating over the two annulus intervals and summing over `h` and `q ≤ R` gives

```text
(π⁴/54)·B₁⁶·Σ_{q≤R} φ(q)·ρ_q³  ≤  (π⁴/27)·4096³·n^{-1/2}·(log n)⁷  =  o(1) ,
```

so the cotangent error energy would be not merely `o(n)` but `o(1)`.

**The three declarations that would carry this were written and each exceeded the
4 000 000-heartbeat budget** during `whnf`/`isDefEq` on the `Real.cot`-containing norm
expressions.  Splitting them into separate declarations did not help; replacing `push_cast`
by explicit `Complex.ofReal_sub`/`ofReal_div`/`ofReal_one` rewrites did not help.  The
obstruction is elaboration cost on `Real.cot` inside `‖·‖`, not a mathematical gap — every
ingredient is proved.

The suggested fix, recorded in the note: prove the **real-valued** bound
`|cot(πaβ) − 1/(πaβ)| ≤ (π²/6)|aβ|` first and transport it through `Complex.norm_real`
once, rather than re-elaborating `Real.cot` inside a complex norm.

### 190.3 Landmines

* The cotangent **estimate** is proved; the cotangent **error energy is not**.  Do not write
  "the cotangent error is `o(n)`".  Write "`abs_cot_sub_inv_le` is proved and the cotangent
  error energy follows by an assembly that exceeds the heartbeat budget".
* `cotangentErrorAssembly_note : True` is a **placeholder marking an unfinished step**, like
  M188's `annulus_energy_le_coherent_two_sided_note`.  It is not a theorem about the error.
* The `π²/6` constant comes from `y³/3` divided by `2y²/π`.  It is not optimised and nothing
  depends on it.
* `abs_mul_cos_sub_sin_le` uses oddness (`(−y)cos(−y) − sin(−y) = −(y cos y − sin y)`), and
  `abs_sin_pos_of_abs_le_pi_div_two` uses `|sin y| = sin|y|` via `Real.sin_neg` and `abs_neg`.
  The expression `|Real.sin |y||` must be written `|Real.sin (|y|)|` — the bare `||` parses
  as boolean `or`.
* `set y := Real.pi * x` inside `abs_cot_sub_inv_le` means `rw [abs_mul]` unfolds `y`; use
  `abs_mul Real.pi x` with explicit arguments.

## Milestone 191: the coherent-factor Lipschitz bounds — proved; the assembly is not

One commit, touching `b1b1_port.lean` and `README.md`.  **Partial**, like M190: the Lipschitz
machinery is proved, the assembly is not, and again the reason is elaboration cost.

### 191.1 What is proved

```lean
theorem phase_sub_eq (x y : ℝ) :
    phase x - phase y =
      phase ((x + y) / 2) * (2 * Complex.I * (Real.sin (Real.pi * (x - y)) : ℂ))

theorem norm_phase_sub_le (x y : ℝ) : ‖phase x - phase y‖ ≤ 2 * Real.pi * |x - y|

theorem norm_phase_mul_sin_sub_le (x x' y y' : ℝ) :
    ‖phase x * (Real.sin (Real.pi * x') : ℂ) - phase y * (Real.sin (Real.pi * y') : ℂ)‖ ≤
      2 * Real.pi * |x - y| + Real.pi * |x' - y'|

theorem dilatedModelAtomShortSineFactor_norm_le (n a : ℕ) (β : ℝ) :
    ‖dilatedModelAtomShortSineFactor n a β‖ ≤ Real.pi * (cutoffU n : ℝ) * (a : ℝ) * |β|

theorem abs_cot_le_inv_two_abs {x : ℝ} (hx0 : 0 < |x|) (hx1 : |x| ≤ 1 / 2) :
    |Real.cot (Real.pi * x)| ≤ 1 / (2 * |x|)
```

`norm_phase_sub_le` is the `2π`-Lipschitz bound for the phase, proved from the exact identity
`phase x − phase y = phase((x+y)/2)·2i·sin(π(x−y))` and `|sin t| ≤ |t|`.
`norm_phase_mul_sin_sub_le` is the product form, using `Real.abs_sin_sub_sin_le` and
`‖phase‖ = 1`.  `abs_cot_le_inv_two_abs` is stated **real-valued** deliberately: M190 showed
that `Real.cot` inside a complex norm is what blows the heartbeat budget.

### 191.2 What is not proved, and why

`coherentErrorAssembly_note` records the missing step in the file.  Instantiating
`norm_phase_mul_sin_sub_le` at `x₁ = (n/a)aβ/2`, `x₂ = (n/a)aβ`, `y₁ = nβ/2`, `y₂ = nβ` and
using `(n/a)·a = n − n%a`, `n%a ≤ a` gives

```text
‖S_a − A‖ ≤ 2π(n%a)|β|/2 + π(n%a)|β| = 2π(n%a)|β| ≤ 2πa|β| ,
```

so with `dilatedModelAtomShortSineFactor_norm_le`,

```text
‖S_a − S'_a − A‖ ≤ π·a·|β|·(2 + U) .
```

Then `abs_cot_le_inv_two_abs` makes the `a·β` **cancel**:

```text
‖(S_a − S'_a − A)·cot(πaβ)‖ ≤ π(2 + U)/2 ,
```

so `‖E₂‖ ≤ (π/2)(2+U)·B₁²` and `‖E₂‖² ≤ (π²/4)(2+U)²B₁⁴`.  Integrating over the annulus and
summing over `h` and `q ≤ R`:

```text
(π²/2)(2+U)²·B₁⁴·cutoffH·R/n  ≤  4096·π²·n^{11/24}·(log n)³  =  o(n) ,
```

using `U ≤ n^{1/16}` so `(2+U)² ≤ 4n^{1/8}`, and `B₁⁴ ≤ n`.

`dilatedModelAtomSineFactor_sub_coherent_norm_le` was written and exceeded the
4 000 000-heartbeat budget at `whnf` on the instantiated `norm_phase_mul_sin_sub_le`, whose
four real arguments are large expressions.  Every ingredient is proved.  The suggested fix,
recorded in the note: instantiate through `let`-bound abbreviations for `x₁, x₂, y₁, y₂` so
that `whnf` never sees the unfolded `(n/a)·a·β/2`.

### 191.3 The `a·β` cancellation is the point

The reason the coherent-factor error is `o(n)` despite the `(n % a)β` discrepancy is that the
discrepancy contributes a factor `a·β` and the cotangent contributes `1/(2|aβ|)`.  **They
cancel exactly.**  This is why M177's caveat — "coherence is only approximate, with
discrepancy `(n % a)β ≤ aβ`, and the resulting error is not estimated here" — turns out not to
be an obstruction: the error is `O(1)` per atom after the cotangent, not `O(aβ)`.

### 191.4 Landmines

* The Lipschitz **bounds** are proved; the coherent-factor **error energy is not**.  Do not
  write "the coherent-factor error is `o(n)`".
* `coherentErrorAssembly_note : True` is a placeholder marking an unfinished step, like
  M188's `annulus_energy_le_coherent_two_sided_note` and M190's `cotangentErrorAssembly_note`.
* `abs_cot_le_inv_two_abs` is deliberately **real-valued**.  Do not restate it as a complex
  norm bound — that is the M190 landmine.
* `norm_phase_mul_sin_sub_le` has four real arguments; instantiating it with large expressions
  is what exceeded the budget.  Use `let`-bound abbreviations.
* The constant `4096·π²` in §191.2 comes from `cutoffH ≤ 4096 n^{1/3}(log n)²` and is not
  optimised.

## Milestone 192: the cotangent assembly — done; two integrations still blocked

One commit, touching `b1b1_port.lean` and `README.md`.  **The cotangent error is now assembled
down to the annulus integral.**  The technique that unblocked it was the one M190's failure
pointed at: keep `Real.cot` out of complex norms entirely.

### 192.1 The unblocking technique

M190's assembly timed out because `Real.cot` was being re-elaborated inside `‖·‖`.  The fix is a
single generic bridge with no `cot` in it:

```lean
theorem ofReal_sub_inv_mul (x y z : ℝ) :
    (x : ℂ) - 1 / ((y : ℂ) * (z : ℂ)) = ((x - 1 / (y * z) : ℝ) : ℂ) := by
  rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul]
```

Every `cot` bound is then stated **real-valued**, and `ℝ → ℂ` happens exactly once.

### 192.2 What is now proved

```lean
theorem abs_atom_cotangentError_le {a : ℕ} (ha0 : 0 < a) {β : ℝ} (hβ : 0 < |β|)
    (hsmall : |(a : ℝ) * β| ≤ 1 / 2) :
    |Real.cot (Real.pi * (a : ℝ) * β) - 1 / ((a : ℝ) * (Real.pi * β))| ≤
      (Real.pi ^ 2 / 6) * |(a : ℝ) * β|

theorem atom_cotangentError_norm_le …          -- the same, as a complex norm
theorem dilatedModelCotangentError_norm_le …   -- ‖E₁‖ ≤ (π²/6)|β|·Σ_a|w(a)|·a
theorem sum_abs_lowMoebiusWeight_mul_le (n : ℕ) :
    ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        |lowMoebiusWeight (cutoffU n) a| * (a : ℝ) ≤ (lowCut n : ℝ) ^ 3
theorem dilatedModelCotangentError_pointwise_le … :
    ‖dilatedModelCoherentFactor n β * dilatedModelCotangentError n q h β‖ ^ 2 ≤
      (Real.pi ^ 4 / 36) * (lowCut n : ℝ) ^ 6 * β ^ 2
```

`sum_abs_lowMoebiusWeight_mul_le` had been lost in M190's cleanup and is restored here — §190.1
listed it as proved, and that is true again.

The chain is now complete down to the integral: M190's `abs_cot_sub_inv_le` → the real-valued
atom bound → the complex-norm atom bound → the summed `‖E₁‖` bound → the `B₁³` divisor bound →
`‖A·E₁‖² ≤ (π⁴/36)·B₁⁶·β²`.

### 192.3 What is still blocked, with a sharper diagnosis

Two pieces remain, and both now have a **specific** identified cause rather than "elaboration
is expensive".

**The cotangent annulus integration.**  `cotangentErrorAnnulusEnergy_note` records that
`cotangentErrorAnnulusEnergy_le` was written three ways — with `let K`, with the constant
inlined, and with the `integral_mono_on` argument factored — and each exceeded the
4 000 000-heartbeat budget.  The cost is the repeated
`rw [abs_of_pos (lt_of_lt_of_le hρ₀ …)]` inside the two `integral_mono_on` bounds, which forces
`whnf` on `‖A(β)·E₁(β)‖²` at every `β`.  **Next attempt:** prove the two monotonicity facts as
a standalone lemma about an abstract `f : ℝ → ℝ` with `f β ≤ C·β²` on `[ρ₀,ρ]` and
`f (−β) ≤ C·β²`, so `phase`/`cot` never enter the integral-monotonicity proof.

**The coherent atom lemma.**  `coherentErrorAssembly_note` records that
`atomSineFactor_sub_coherent_le` was written in **four** shapes — `let`-bound abbreviations,
a type ascription on `hkey`, a `calc` chain, and a separate unfolded lemma — and every one
timed out on the *same* step: rewriting `habs1`/`habs2` into a goal or hypothesis containing
`phase(...)` and `Real.sin (Real.pi * …)`.  **The cost is the unification of
`norm_phase_mul_sin_sub_le`'s four real arguments against those terms, not the `unfold`** —
which corrects M191's guess.  **Next attempt:** state the four-argument bound once for abstract
`x₁ x₂ y₁ y₂ : ℝ` with `|x₁ − y₁| = m|β|/2` and `|x₂ − y₂| = m|β|` as *parameters*, so no
rewriting of a `phase`-containing term is ever needed.

### 192.4 Landmines

* The cotangent **pointwise** bound is proved; the cotangent **annulus energy** is not.  Do not
  write "the cotangent error is `o(n)`".
* `cotangentErrorAnnulusEnergy_note` and `coherentErrorAssembly_note` are placeholders marking
  unfinished steps, like M188's `annulus_energy_le_coherent_two_sided_note`.
* `ofReal_sub_inv_mul` is the load-bearing bridge.  Its statement must stay `cot`-free; adding
  `Real.cot` to it reintroduces the M190 cost.
* `sum_abs_lowMoebiusWeight_mul_le` is the crude `d(a) ≤ a` bound, so `B₁³` is loose.  That is
  intentional (M189's §189.2 note applies).
* Both diagnoses in §192.3 are now specific enough to act on; they supersede M190's and M191's
  vaguer "elaboration cost" explanations.

## Milestone 193: both blocks cleared

One commit, touching `b1b1_port.lean` and `README.md`.  **Both assemblies blocked in M192 are
now proved**, and the technique was exactly the one §192.3's diagnoses pointed to: abstract the
`phase`/`cot` terms out of the expensive tactic positions.

### 193.1 The abstract integration lemma

`integral_mono_on` on `‖A(β)·E₁(β)‖²` was the M192 bottleneck.  Abstracting the integrand
removes it entirely:

```lean
theorem intervalIntegrable_neg {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x => f (-x)) volume (-b) (-a)

theorem annulus_energy_le_of_sq_bound {f : ℝ → ℝ} {C : ℝ} {ρ₀ ρ : ℝ}
    (hρ₀ρ : ρ₀ ≤ ρ)
    (hIpos : IntervalIntegrable f volume ρ₀ ρ)
    (hIneg : IntervalIntegrable f volume (-ρ) (-ρ₀))
    (hb : ∀ β, ρ₀ ≤ β → β ≤ ρ → f β ≤ C * β ^ 2)
    (hb' : ∀ β, ρ₀ ≤ β → β ≤ ρ → f (-β) ≤ C * β ^ 2) :
    (∫ β in (-ρ)..(-ρ₀), f β) + (∫ β in ρ₀..ρ, f β) ≤ 2 * C * (ρ ^ 3 - ρ₀ ^ 3) / 3
```

The proof contains no `phase` and no `cot`, so it elaborates instantly.  This is the lemma
§192.3 asked for, and it serves **both** remaining errors.

### 193.2 The cotangent annulus bound — proved

```lean
theorem cotangentErrorAnnulusEnergy_le (n q h : ℕ) (hq : 0 < q) (hh : h.Coprime q)
    {ρ₀ ρ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀ρ : ρ₀ ≤ ρ)
    (hsmall : (lowCut n : ℝ) * ρ ≤ 1 / 2)
    (hIpos : IntervalIntegrable (…) volume ρ₀ ρ)
    (hIneg : IntervalIntegrable (…) volume (-ρ) (-ρ₀)) :
    (∫ β in (-ρ)..(-ρ₀), ‖A·E₁‖²) + (∫ β in ρ₀..ρ, ‖A·E₁‖²) ≤
      (Real.pi ^ 4 / 54) * (lowCut n : ℝ) ^ 6 * (ρ ^ 3 - ρ₀ ^ 3)
```

This is `annulus_energy_le_of_sq_bound` applied to M192's
`dilatedModelCotangentError_pointwise_le`.  **The cotangent error is now assembled down to the
`q,h`-sum**, which with `B₁⁶ ≤ n^{3/2}`, `cutoffH ≤ 4096 n^{1/3}(log n)²` and `R ≤ 2 log n`
gives `(π⁴/27)·4096³·n^{-1/2}·(log n)⁷ = o(1)`.

### 193.3 The coherent atom lemma — proved

`rw [habs1, habs2] at hkey` was the second M192 bottleneck.  Passing the identities as
**parameters** of an abstract lemma removes the rewrite entirely:

```lean
theorem norm_phase_mul_sin_sub_le_of_abs (x x' y y' m M b : ℝ)
    (h1 : |x - y| = m * b / 2) (h2 : |x' - y'| = m * b)
    (hm : m ≤ M) (hb : 0 ≤ b) :
    ‖phase x * (Real.sin (Real.pi * x') : ℂ) - phase y * (Real.sin (Real.pi * y') : ℂ)‖ ≤
      2 * Real.pi * M * b

theorem atomSineFactor_sub_coherent_le (n a : ℕ) (ha0 : 0 < a) (β : ℝ) :
    ‖phase (((n / a : ℕ) : ℝ) * (a : ℝ) * β / 2) * (Real.sin (Real.pi * (((n / a : ℕ) : ℝ) * (a : ℝ) * β)) : ℂ) −
      phase ((n : ℝ) * β / 2) * (Real.sin (Real.pi * ((n : ℝ) * β)) : ℂ)‖ ≤
      2 * Real.pi * (a : ℝ) * |β|

theorem dilatedModelAtomSineFactor_sub_coherent_norm_le (n a : ℕ) (ha0 : 0 < a) (β : ℝ) :
    ‖dilatedModelAtomSineFactor n a β - dilatedModelCoherentFactor n β‖ ≤
      2 * Real.pi * (a : ℝ) * |β|
```

**This quantifies M177's `(n % a)β` discrepancy, which had stood as an unestimated caveat
since M177.**  With `dilatedModelAtomShortSineFactor_norm_le` (M191) and
`abs_cot_le_inv_two_abs` (M191), the `a·β` cancels and `‖E₂‖ ≤ (π/2)(2+U)·B₁²`.

### 193.4 What remains

| error term | pointwise | annulus | skirt |
|---|---|---|---|
| cosine | ✓ | ✓ | **`o(n)` proved** (M189) |
| cotangent | ✓ (M192) | ✓ (M193) | `q,h`-sum pending |
| coherent-factor | atom ✓ (M193) | `‖E₂‖` bound pending | — |

The remaining pieces are the `‖E₂‖ ≤ (π/2)(2+U)·B₁²` sum estimate, the two `q,h`-sums, the
two-sided M188 annulus theorem, and the error-integrability facts.  **None of them is a new
mathematical idea** — they are the same `norm_sum_le` + `mul_le_mul` + `annulus_energy_le_of_sq_bound`
pattern already used twice.

### 193.5 Landmines

* The `q,h`-sums are **not** done, so do not write "the cotangent error is `o(n)`" or "the
  coherent error is `o(n)`".  Write "assembled down to the `q,h`-sum".
* `annulus_energy_le_of_sq_bound` requires **both** integrability hypotheses.  The negative one
  is `volume (-ρ) (-ρ₀)`, not `volume ρ₀ ρ`; `intervalIntegrable_neg` converts.
* `norm_phase_mul_sin_sub_le_of_abs` must be applied with the identities as *arguments*, never
  by rewriting into a `phase`-containing goal.  That was the M192 bottleneck.
* `atomSineFactor_sub_coherent_le`'s statement uses `Real.pi * (↑(n/a) * ↑a * β)` with
  explicit parentheses, matching `hkey`.  The wrapper
  `dilatedModelAtomSineFactor_sub_coherent_norm_le` needs `simp only [mul_assoc]` to bridge to
  the definition's left-associated form — a bare `exact` times out.

## Milestone 194: the coherent assembly — done, and a correction to M191's record

One commit, touching `b1b1_port.lean` and `README.md`.

### 194.0 A correction: two M191 lemmas were never committed

**`dilatedModelAtomShortSineFactor_norm_le` and `abs_cot_le_inv_two_abs` were absent from
every commit, although §191.1 lists them as proved.**  They were lost during an M191/M192 block
cleanup, and `git show cfcea2774:…` confirms they are in none of `cfcea2774`, `ee4bceccd` or
`b771db8e3`.  This is exactly what blocked the coherent assembly: the proof's second line,
`have h2 := dilatedModelAtomShortSineFactor_norm_le n a β`, referenced a non-existent constant,
which is why every attempt reported "unsolved goals" with only the *first* hypothesis in
context.  The diagnosis in §192.3 — "the cost is the unification of
`norm_phase_mul_sin_sub_le`'s four arguments" — was **wrong**; the real cause was a missing
declaration.

Both are now restored and proved:

```lean
theorem dilatedModelAtomShortSineFactor_norm_le (n a : ℕ) (β : ℝ) :
    ‖dilatedModelAtomShortSineFactor n a β‖ ≤ Real.pi * (cutoffU n : ℝ) * (a : ℝ) * |β|

theorem abs_cot_le_inv_two_abs {x : ℝ} (hx0 : 0 < |x|) (hx1 : |x| ≤ 1 / 2) :
    |Real.cot (Real.pi * x)| ≤ 1 / (2 * |x|)
```

**Lesson for the record:** a lemma can be silently lost by a text-block splice.  Every
milestone should `grep -c "^theorem <name>"` for each lemma it claims, before committing.

### 194.1 The coherent assembly — proved

```lean
theorem annulus_energy_le_of_const_bound {f : ℝ → ℝ} {C : ℝ} {ρ₀ ρ : ℝ}
    (hρ₀ρ : ρ₀ ≤ ρ)
    (hIpos : IntervalIntegrable f volume ρ₀ ρ)
    (hIneg : IntervalIntegrable f volume (-ρ) (-ρ₀))
    (hb : ∀ β, ρ₀ ≤ β → β ≤ ρ → f β ≤ C)
    (hb' : ∀ β, ρ₀ ≤ β → β ≤ ρ → f (-β) ≤ C) :
    (∫ β in (-ρ)..(-ρ₀), f β) + (∫ β in ρ₀..ρ, f β) ≤ 2 * C * (ρ - ρ₀)

theorem atom_coherentError_factor_norm_le (n a : ℕ) (ha0 : 0 < a) {β : ℝ} (hβ : 0 < |β|)
    (hsmall : |(a : ℝ) * β| ≤ 1 / 2) :
    ‖(S_a − S'_a − A) · cot(πaβ)‖ ≤ (Real.pi / 2) * (2 + (cutoffU n : ℝ))

theorem dilatedModelCoherentError_norm_le … :
    ‖dilatedModelCoherentError n q h β‖ ≤
      (Real.pi / 2) * (2 + (cutoffU n : ℝ)) * Σ_a |lowMoebiusWeight (cutoffU n) a|

theorem dilatedModelCoherentError_pointwise_le … :
    ‖dilatedModelCoherentError n q h β‖ ^ 2 ≤
      (Real.pi ^ 2 / 4) * (2 + (cutoffU n : ℝ)) ^ 2 * (lowCut n : ℝ) ^ 4

theorem coherentErrorAnnulusEnergy_le … :
    (∫ β in (-ρ)..(-ρ₀), ‖E₂‖²) + (∫ β in ρ₀..ρ, ‖E₂‖²) ≤
      (Real.pi ^ 2 / 2) * (2 + (cutoffU n : ℝ)) ^ 2 * (lowCut n : ℝ) ^ 4 * (ρ - ρ₀)
```

`annulus_energy_le_of_const_bound` is the constant-majorant companion of M193's
`annulus_energy_le_of_sq_bound` — the coherent error has a *constant* pointwise bound, not
`C·β²`.

### 194.2 State of the error side

| error term | pointwise | annulus | skirt |
|---|---|---|---|
| cosine | ✓ | ✓ | **`o(n)` proved** (M189) |
| cotangent | ✓ (M192) | ✓ (M193) | `q,h`-sum pending |
| coherent-factor | ✓ (M194) | ✓ (M194) | `q,h`-sum pending |

All three error terms now have their pointwise **and** annulus bounds proved.  What remains is
the two `q,h`-sums, the two-sided M188 annulus theorem, and the error-integrability facts —
none of which is a new mathematical idea.

### 194.3 Landmines

* The two restored M191 lemmas must be present for the coherent assembly to elaborate.  If a
  future block-splice removes them again, the coherent lemmas will fail with the misleading
  "unsolved goals with one hypothesis in context" symptom.
* `annulus_energy_le_of_const_bound` requires **both** integrability hypotheses, with the
  negative one at `volume (-ρ) (-ρ₀)`.
* The `a·β` cancellation in `atom_coherentError_factor_norm_le` uses
  `|(a:ℝ)*β| = (a:ℝ)*|β|` explicitly; a bare `rw [abs_mul]` picks the wrong `|·|`.
* Declaration **order** matters: the coherent lemmas depend on
  `dilatedModelAtomSineFactor_sub_coherent_norm_le` and `annulus_energy_le_of_const_bound`, so
  they must come after them.  An out-of-order insert produces "unsolved goals" rather than an
  unknown-identifier error.

## Milestone 195: error integrability — done; the two-sided theorem still blocked

### 195.1 Step 1 — the three error integrability lemmas (proved)

The three error integrands of M188's decomposition are now `IntervalIntegrable` on the skirt
annulus, so the `hI1`/`hI2`/`hI3` hypotheses of `annulus_energy_pos_le_coherent`,
`cotangentErrorAnnulusEnergy_le` and `coherentErrorAnnulusEnergy_le` are dischargeable:

```lean
theorem intervalIntegrable_cotangentError_integrand (n q h : ℕ) {ρ₀ ρ : ℝ}
    (hρ₀ : 0 < ρ₀) (hρ₀ρ : ρ₀ ≤ ρ) (hsmall : (lowCut n : ℝ) * ρ ≤ 1 / 2) :
    IntervalIntegrable (fun β : ℝ =>
        ‖dilatedModelCoherentFactor n β * dilatedModelCotangentError n q h β‖ ^ 2)
        volume ρ₀ ρ

theorem intervalIntegrable_coherentError_integrand …   -- ‖E₂‖²
theorem intervalIntegrable_cosineError_integrand …     -- ‖E₃‖², no hypotheses
```

Supporting regularity:

```lean
continuousOn_finset_sum'      -- by Finset.induction; Mathlib has no continuousOn_finset_sum
annulus_mem_pos               -- β > 0 on a positive annulus
continuousOn_ofReal'          -- ContinuousOn transports a real function into ℂ
continuousOn_exp_ofReal_mul_I' / continuousOn_phase_comp / continuousOn_ofReal_sin_comp
continuousOn_cot_atom         -- via M188's continuousOn_cot_of_annulus
continuousOn_cotangentError / continuousOn_coherentError
continuous_atomSineFactor / continuous_atomShortSineFactor / continuous_coherentFactor
```

Two techniques were needed:

1. **Mathlib has no `continuousOn_finset_sum`, `ContinuousWithinAt.finset_sum` or
   `ContinuousOn.finset_sum`**, so `continuousOn_finset_sum'` is proved by
   `Finset.induction_on`.
2. Building `ContinuousOn` for the atom sine factors by hand **timed out at `whnf`** on the
   `ContinuousOn.comp` chains.  They contain no `cot`, so they are globally `Continuous` and
   `fun_prop` discharges them; the `ContinuousOn` wrappers are then one-liners.  This is the
   M193 abstraction lesson applied to regularity.

### 195.2 Step 2 — the two-sided theorem: still blocked, with a concrete route

`annulus_energy_le_coherent` (replacing M188's placeholder) was written and exceeded the
4 000 000-heartbeat budget at `whnf` on the same step M188 identified:
`rw [hsym, hs1, hs2, hs3] at hnegpos ⊢`, which rewrites four large integral expressions
simultaneously in a hypothesis and in the goal.

**The concrete route, and why it should work:** M193's `annulus_energy_le_of_sq_bound` and
M194's `annulus_energy_le_of_const_bound` succeeded precisely because they integrate an
*abstract* `f`.  The two-sided assembly should be stated the same way — a four-term abstract
lemma

```text
annulus_energy_le_of_four {f g₁ g₂ g₃ : ℝ → ℝ} {C : ℝ} {ρ₀ ρ : ℝ}
    (hIf : IntervalIntegrable f volume ρ₀ ρ) (hIg₁ …) (hIg₂ …) (hIg₃ …)
    (hb  : ∀ β ∈ [ρ₀,ρ], f β  ≤ C/β² + g₁ β  + g₂ β  + g₃ β)
    (hb' : ∀ β ∈ [ρ₀,ρ], f (−β) ≤ C/β² + g₁ (−β) + g₂ (−β) + g₃ (−β)) :
    (∫_{−ρ}^{−ρ₀} f) + (∫_{ρ₀}^{ρ} f) ≤ 2C/ρ₀ + Σᵢ ((∫_{−ρ}^{−ρ₀} gᵢ) + (∫_{ρ₀}^{ρ} gᵢ))
```

whose proof contains no `phase`, `cot` or `dilatedPrimeModel`, and which is then applied to
`f = ‖M‖²`, `g₁ = ‖A·E₁‖²`, `g₂ = ‖E₂‖²`, `g₃ = ‖E₃‖²`.  The four `integral_comp_neg`
identifications become separate `have`s about abstract `gᵢ`, which is cheap.

**Everything else in the two-sided statement is already proved**: the positive half
(`annulus_energy_pos_le_coherent`, M188), the reflected integrability (§195.1), the negative
`hsmall` (`(lowCut n)·(−ρ₀) ≤ 1/2`, immediate from `ρ₀ > 0`), and `dilatedModelTotalErrorEnergy`'s
grouped form.

### 195.3 Landmines

* `ContinuousOn.comp` takes a `Set.MapsTo` argument, so the third argument must be
  `fun _ _ => Set.mem_univ _`, **not** `trivial`.
* `Real.continuous_cot` **does not exist**.  The cotangent's continuity comes only from M188's
  `continuousOn_cot_of_annulus`, which needs `0 < a` and `(a : ℝ)·ρ ≤ 1/2`.
* `intervalIntegrable_…_integrand` at `(ρ₀ := -ρ) (ρ := -ρ₀)` needs `0 < -ρ`, which is false;
  the reflected integrability instead comes from `.comp_sub_left 0` applied to the integrability
  on `volume (-ρ) (-ρ₀)`.  Do not try to instantiate the positive-annulus lemma at negative
  radii.
* Declaration order again: `annulus_energy_le_coherent` must come **after** the three
  `intervalIntegrable_…_integrand` lemmas.

## Milestone 196: the negative annulus, and the two-sided signed annulus theorem

### 196.0 Correction to M195's record

M195's section heading claimed "error integrability — done".  **That was too strong.**  The three
lemmas of §195.1 prove integrability on `ρ₀..ρ` only, while

```lean
theorem cotangentErrorAnnulusEnergy_le  … (hIneg : IntervalIntegrable … volume (-ρ) (-ρ₀))
theorem coherentErrorAnnulusEnergy_le   … (hIneg : IntervalIntegrable … volume (-ρ) (-ρ₀))
```

also demand the **negative** interval.  Reflection does not close this: `comp_sub_left 0` turns
integrability of `f` on `ρ₀..ρ` into integrability of `β ↦ f (−β)` on `(−ρ)..(−ρ₀)`, which is a
*different* function.  The cosine error is exempt (its integrand is globally continuous), but the
cotangent and coherent errors were genuinely open.

Three further corrections to §195.2's proposed abstraction, all now implemented:

| §195.2 as written | corrected here |
|---|---|
| no `0 ≤ C` hypothesis | `0 ≤ C` is required: it is what makes `C·(1/ρ₀ − 1/ρ) ≤ C/ρ₀` valid |
| `gᵢ` = the unscaled squared norms | `dilatedPrimeModel_norm_sq_le_coherent` has `4·‖·‖²`, so the weight must be carried; the lemma now takes a parameter `k` and the instantiation uses the **unscaled** norms with `k = 4` — no `integral_const_mul` rewriting of large integrals |
| `hsmall` on the negative side as `(lowCut n)·(−ρ₀) ≤ 1/2` | the needed condition is `(lowCut n)·ρ ≤ 1/2` throughout: for `β ∈ [−ρ, −ρ₀]` one uses `|β| ≤ ρ`, so `|aβ| ≤ lowCut·ρ` |

### 196.1 Negative-annulus continuity (proved)

The clean route is continuity *directly* on the negative annulus rather than reflection.  One
`cot`-regularity lemma, stated for an arbitrary set, covers both sides:

```lean
theorem continuousOn_cot_of_ball {a : ℕ} (ha0 : 0 < a) {ρ₀ ρ : ℝ} (hρ₀ : 0 < ρ₀)
    (hsmall : (a : ℝ) * ρ ≤ 1 / 2) {S : Set ℝ}
    (hlo : ∀ β ∈ S, ρ₀ ≤ |β|) (hhi : ∀ β ∈ S, |β| ≤ ρ) :
    ContinuousOn (fun β : ℝ => Real.cot (Real.pi * (a : ℝ) * β)) S
```

`S = Set.uIcc ρ₀ ρ` recovers M188's `continuousOn_cot_of_annulus`; `S = Set.uIcc (-ρ) (-ρ₀)` is the
new case.  The two membership facts feeding `hlo`/`hhi` are

```lean
theorem annulus_mem_abs_neg (hρ₀ : 0 < ρ₀) (hρ₀ρ : ρ₀ ≤ ρ) (hβ : β ∈ Set.uIcc (-ρ) (-ρ₀)) :
    ρ₀ ≤ |β| ∧ |β| ≤ ρ
theorem annulus_mem_abs_pos (hρ₀ : 0 < ρ₀) (hρ₀ρ : ρ₀ ≤ ρ) (hβ : β ∈ Set.uIcc ρ₀ ρ) :
    ρ₀ ≤ |β| ∧ |β| ≤ ρ
```

and the two error-continuity lemmas are restated for arbitrary `S`:

```lean
theorem continuousOn_cotangentError_of_ball (n q h : ℕ) … {S : Set ℝ} (hlo …) (hhi …) :
    ContinuousOn (dilatedModelCotangentError n q h) S
theorem continuousOn_coherentError_of_ball  (n q h : ℕ) … {S : Set ℝ} (hlo …) (hhi …) :
    ContinuousOn (dilatedModelCoherentError n q h) S
```

Only the `cot` and reciprocal factors need the annulus hypothesis; the atom sine factors and the
coherent factor are globally continuous (M195's `fun_prop` lemmas), so they are fed in as
`.continuousOn` at any `S`.

This closes the gap, with no integrability hypotheses left to discharge:

```lean
theorem intervalIntegrable_cotangentError_integrand_neg (n q h : ℕ) {ρ₀ ρ : ℝ}
    (hρ₀ : 0 < ρ₀) (hρ₀ρ : ρ₀ ≤ ρ) (hsmall : (lowCut n : ℝ) * ρ ≤ 1 / 2) :
    IntervalIntegrable (fun β : ℝ =>
        ‖dilatedModelCoherentFactor n β * dilatedModelCotangentError n q h β‖ ^ 2)
        volume (-ρ) (-ρ₀)

theorem intervalIntegrable_coherentError_integrand_neg (n q h : ℕ) {ρ₀ ρ : ℝ}
    (hρ₀ : 0 < ρ₀) (hρ₀ρ : ρ₀ ≤ ρ) (hsmall : (lowCut n : ℝ) * ρ ≤ 1 / 2) :
    IntervalIntegrable (fun β : ℝ => ‖dilatedModelCoherentError n q h β‖ ^ 2)
        volume (-ρ) (-ρ₀)
```

### 196.2 The abstract four-term lemma (proved)

Stated and proved entirely for abstract `f g₁ g₂ g₃ : ℝ → ℝ`, so the proof contains no `phase`,
`cot` or `dilatedPrimeModel` — the M193/M194 lesson.  Three small helpers first:

```lean
theorem continuousOn_div_sq_annulus (c : ℝ) {ρ₀ ρ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀ρ : ρ₀ ≤ ρ) :
    ContinuousOn (fun β : ℝ => c / β ^ 2) (Set.uIcc ρ₀ ρ)

theorem integral_add_four {f₁ f₂ f₃ f₄ : ℝ → ℝ} {a b : ℝ} (h₁ …) (h₂ …) (h₃ …) (h₄ …) :
    ∫ x in a..b, (f₁ x + f₂ x + f₃ x + f₄ x) =
      (∫ x in a..b, f₁ x) + (∫ x in a..b, f₂ x) + (∫ x in a..b, f₃ x) + (∫ x in a..b, f₄ x)

theorem integral_inv_sq_le (C : ℝ) {ρ₀ ρ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀ρ : ρ₀ ≤ ρ) (hC : 0 ≤ C) :
    ∫ β in ρ₀..ρ, C / β ^ 2 ≤ C / ρ₀
```

`integral_inv_sq_le` is exactly where `0 ≤ C` is consumed.

The one-sided version:

```lean
theorem annulus_energy_le_of_four_pos {f g₁ g₂ g₃ : ℝ → ℝ} {C k : ℝ} {ρ₀ ρ : ℝ}
    (hρ₀ : 0 < ρ₀) (hρ₀ρ : ρ₀ ≤ ρ) (hC : 0 ≤ C)
    (hIf : IntervalIntegrable f volume ρ₀ ρ)
    (hIg₁ : IntervalIntegrable g₁ volume ρ₀ ρ)
    (hIg₂ : IntervalIntegrable g₂ volume ρ₀ ρ)
    (hIg₃ : IntervalIntegrable g₃ volume ρ₀ ρ)
    (hb : ∀ β, ρ₀ ≤ β → β ≤ ρ → f β ≤ C / β ^ 2 + k * g₁ β + k * g₂ β + k * g₃ β) :
    ∫ β in ρ₀..ρ, f β ≤ C / ρ₀ +
      k * (∫ β in ρ₀..ρ, g₁ β) + k * (∫ β in ρ₀..ρ, g₂ β) + k * (∫ β in ρ₀..ρ, g₃ β)
```

and the two-sided version, which applies it once to `f` and once to `β ↦ f (−β)`:

```lean
theorem annulus_energy_le_of_four {f g₁ g₂ g₃ : ℝ → ℝ} {C k : ℝ} {ρ₀ ρ : ℝ}
    (hρ₀ : 0 < ρ₀) (hρ₀ρ : ρ₀ ≤ ρ) (hC : 0 ≤ C)
    (hIf : IntervalIntegrable f volume ρ₀ ρ) (hIf' : IntervalIntegrable f volume (-ρ) (-ρ₀))
    (hIg₁ : …) (hIg₁' : …) (hIg₂ : …) (hIg₂' : …) (hIg₃ : …) (hIg₃' : …)
    (hb : ∀ β, ρ₀ ≤ β → β ≤ ρ → f β ≤ C / β ^ 2 + k * g₁ β + k * g₂ β + k * g₃ β)
    (hb' : ∀ β, ρ₀ ≤ β → β ≤ ρ →
      f (-β) ≤ C / β ^ 2 + k * g₁ (-β) + k * g₂ (-β) + k * g₃ (-β)) :
    (∫ β in (-ρ)..(-ρ₀), f β) + (∫ β in ρ₀..ρ, f β) ≤
      2 * (C / ρ₀) +
        k * ((∫ β in (-ρ)..(-ρ₀), g₁ β) + (∫ β in ρ₀..ρ, g₁ β)) +
        k * ((∫ β in (-ρ)..(-ρ₀), g₂ β) + (∫ β in ρ₀..ρ, g₂ β)) +
        k * ((∫ β in (-ρ)..(-ρ₀), g₃ β) + (∫ β in ρ₀..ρ, g₃ β))
```

The four `integral_comp_neg` identifications are separate `have`s about abstract functions
(`hs0 … hs3`), which is cheap; the reflected integrabilities come from `intervalIntegrable_neg`
applied to the negative-side hypotheses.

**The proof cannot end in `linarith` on the grouped form.**  `k * (A + B)` with `k` a *variable* is
nonlinear, so `linarith` sees it as one opaque atom that does not match `hp`'s `k * A` and `k * B`.
The proof therefore goes through an intermediate distributed inequality and then `ring`s it into
the grouped form:

```lean
  have hsum : … ≤ 2 * (C / ρ₀) +
        (k * (∫ β in (-ρ)..(-ρ₀), g₁ β) + k * (∫ β in ρ₀..ρ, g₁ β)) + … := by
    rw [hs0, hs1, hs2, hs3]
    linarith
  calc … ≤ 2 * (C / ρ₀) + (k * (∫neg g₁) + k * (∫pos g₁)) + … := hsum
    _ = 2 * (C / ρ₀) + k * ((∫neg g₁) + (∫pos g₁)) + … := by ring
```

This was the only failure in the whole milestone, and it is worth recording: `linarith` handles
`2 * (C / ρ₀)` fine (numeral × atom) but not `k * (A + B)` (variable × sum).

### 196.3 The two-sided signed annulus theorem (proved)

```lean
theorem annulus_energy_le_coherent (n q h : ℕ) (hq : 0 < q) (hh : h.Coprime q)
    {ρ₀ ρ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀ρ : ρ₀ ≤ ρ)
    (hsmall : (lowCut n : ℝ) * ρ ≤ 1 / 2) :
    (∫ β in (-ρ)..(-ρ₀), ‖dilatedPrimeModel n q h β‖ ^ 2) +
      (∫ β in ρ₀..ρ, ‖dilatedPrimeModel n q h β‖ ^ 2) ≤
      8 * ‖dilatedModelLocalDensitySum n q 1‖ ^ 2 / (Real.pi ^ 2 * ρ₀) +
        dilatedModelTotalErrorEnergy n q h ρ₀ ρ
```

Instantiation: `C := 4Θ_q²/π²` (so `hC` is `div_nonneg` of two squares), `k := 4`, and `gᵢ` the
**unscaled** squared error norms.  The main term matches because

```text
2 · (4Θ_q²/π²)/ρ₀  =  8Θ_q²/(π²ρ₀)
```

and the error group matches `dilatedModelTotalErrorEnergy`'s definition term by term, so
`dilatedModelTotalErrorEnergy` is unfolded only at the final `linarith`.  **No `hI1`/`hI2`/`hI3`
hypotheses remain.**

This is the theorem M188 recorded as the placeholder
`annulus_energy_le_coherent_two_sided_note : True := trivial`, and the step M188 and M195 both
reported as exceeding the 4 000 000-heartbeat budget.  The fix was not a heartbeat bump: it was
the abstraction plus the weight `k`, which removed every `rw` on a large integral expression.

### 196.4 Landmines

* `simp only [div_eq_mul_inv, mul_inv]; ring` is the reliable way to prove
  `4X/π²/β² = 4X/(π²β²)`.  Plain `ring` fails (it does not know `(ab)⁻¹ = a⁻¹b⁻¹`), and `field_simp`
  often closes the goal outright, so a following `ring` then errors "No goals to be solved".
* The abstract lemma's conclusion is written `2 * (C / ρ₀)`, **not** `2 * C / ρ₀`, so that
  `linarith` sees `C/ρ₀ + C/ρ₀` and `2 * (C/ρ₀)` as the same linear combination.
* `linarith` cannot close the **grouped** error form `k * (A + B)` when `k` is a variable: it is
  nonlinear.  Prove the distributed form, then `ring` into the grouped form (see §196.2).
* `‖dilatedPrimeModel n q h β‖ ^ 2` is globally continuous; `fun_prop` is applied to the
  `Continuous` goal and `hcM.intervalIntegrable _ _` then gives integrability on **both**
  intervals from one proof.  `fun_prop` is not asked to prove `IntervalIntegrable` directly.
* `|cot|-free` mistakes to avoid on the negative side: `abs_mul` before `abs_neg` when
  reducing `|(a:ℝ) * (−β)|`, and remember `Real.pi_pos.ne'` for the reciprocal's nonvanishing.
* `hC` is `div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)` rather than
  `positivity`, which does not know about `‖·‖` in general.

## Milestone 197: the cotangent and coherent skirt energies

### 197.1 What is proved

M189 proved the **cosine** error's skirt energy is `o(n)`.  This milestone does the same for the
other two errors of M188's signed decomposition, so the **error side is now closed**:

```lean
theorem dilatedModelCotangentErrorSkirtEnergy_le_pow_log :
    ∀ᶠ n : ℕ in Filter.atTop,
      dilatedModelCotangentErrorSkirtEnergy n ≤
        (Real.pi ^ 4 / 27) * 4096 ^ 3 * (n : ℝ) ^ (-1 / 2 : ℝ) * (Real.log n) ^ 7

theorem dilatedModelCotangentErrorSkirtEnergy_small (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, dilatedModelCotangentErrorSkirtEnergy n ≤ δ * (n : ℝ)

theorem dilatedModelCoherentErrorSkirtEnergy_le_pow_log :
    ∀ᶠ n : ℕ in Filter.atTop,
      dilatedModelCoherentErrorSkirtEnergy n ≤
        16384 * Real.pi ^ 2 * (n : ℝ) ^ (11 / 24 : ℝ) * (Real.log n) ^ 3

theorem dilatedModelCoherentErrorSkirtEnergy_small (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, dilatedModelCoherentErrorSkirtEnergy n ≤ δ * (n : ℝ)
```

| error | two-sided annulus bound | skirt energy |
|---|---|---|
| `E₃` cosine (M189) | `8·B₁⁴·(ρ − ρ₀)` | `65536·n^{1/3}·(log n)³` |
| `E₁` cotangent | `(π⁴/54)·B₁⁶·(ρ³ − ρ₀³)` | `(π⁴/27)·4096³·n^{-1/2}·(log n)⁷` |
| `E₂` coherent | `(π²/2)·(2+U)²·B₁⁴·(ρ − ρ₀)` | `16384·π²·n^{11/24}·(log n)³` |

### 197.2 The cotangent error: where the negative power of `n` comes from

The cotangent error is not merely `o(n)` but `o(1)`.  The reason is the annulus factor: M193's
two-sided bound is `(π⁴/54)·B₁⁶·(ρ³ − ρ₀³)`, and the skirt radius is `ρ = cutoffH/(qn) ≈ n^{-2/3}`,
so `ρ³ ≈ n^{-2}`.  Against that, `B₁⁶ ≤ n^{3/2}` and `cutoffH³ ≤ 4096³·n·(log n)⁶`, and the
`q,h` sum costs only `Σ_q φ(q)·q^{-3} ≤ Σ_q q^{-2}`, i.e. a bounded factor.  Altogether

```text
(π⁴/54) · n^{3/2} · 4096³ n (log n)⁶ / n³ · 2 log n
    =  (π⁴/27) · 4096³ · n^{-1/2} · (log n)⁷  →  0 .
```

The `q`-dependence is handled by `q · (cutoffH/(qn))³ = cutoffH³/(q² n³) ≤ cutoffH³/n³`, which is
`div_le_self` after a `field_simp` rewrite — no `Σ q^{-2}` estimate is needed.

### 197.3 The coherent error, and a corrected constant

The predicted constant for the coherent error was `4096·π²`.  **That is off by a factor of 4.**
The pointwise bound is `(π²/2)·(2 + cutoffU n)²·B₁⁴`, and `cutoffU n = ⌊n^{1/16}⌋₊`, so

```text
(2 + U)²  ≤  (2·n^{1/16})²  =  4·n^{1/8}       (using 2 ≤ n^{1/16} for n ≥ 2¹⁶)
```

not `n^{1/8}`.  The exponent is unaffected — `n^{1/8}·n^{1/3} = n^{11/24}`, and `11/24 < 1` — but
the constant is `16384 = 4·4096`.  Recorded here rather than quietly absorbed.

The `2 ≤ n^{1/16}` step needs `n ≥ 65536`, so the theorem filters on
`Filter.eventually_ge_atTop 65536`; this is the only place in the milestone where the threshold is
larger than `3`.

### 197.4 The `hsmall` discharge

Both two-sided annulus bounds need `(lowCut n : ℝ)·ρ ≤ 1/2` at the skirt radius
`ρ = cutoffH/(qn)`.  M186's `eventually_lowCut_mul_cutoffH_le` gives
`lowCut·cutoffH ≤ n/2`, and one small lemma converts that to every `q ≥ 1`:

```lean
theorem lowCut_mul_skirtRadius_le {n q : ℕ} (hn : 0 < n) (hq : 1 ≤ q)
    (hBH : (lowCut n : ℝ) * (cutoffH n : ℝ) ≤ (n : ℝ) / 2) :
    (lowCut n : ℝ) * ((cutoffH n : ℝ) / ((q : ℝ) * (n : ℝ))) ≤ 1 / 2
```

Note this is the *positive* `hsmall`; the negative annulus needs the same inequality, not
`(lowCut n)·(−ρ₀) ≤ 1/2` — the M196 correction applies here too.

The inner radius `ρ₀ = longModulusCutoff/(qn)` is positive by M186's
`eventually_longModulusCutoff_pos`, and `ρ₀ ≤ ρ` by `eventually_longModulusCutoff_le_cutoffH`.

### 197.5 What remains

With the cosine, cotangent and coherent errors all `o(n)`, the skirt's error side is closed and
the remaining mathematical input is the **signed `θ_q` estimate**

```text
Σ_{q ≤ R} q φ(q) ‖θ_q‖²  ≤  K · R
```

which M188's `theta_signed.py` measures at `K ≈ 3` with no growth over ten decades.  The coherent
main term `8Θ_q²/(π²ρ₀)` of M196's `annulus_energy_le_coherent` still has to be summed over `q,h`
— that is the `Σ_{q≤R} qφ(q)‖θ_q‖²` side, and it is the next milestone's target.

`hlarge` and `hmain` are unchanged and open.

### 197.6 Landmines

* `div_le_self (ha : 0 ≤ a) (hb : 1 ≤ b) : a / b ≤ a` is the cheap way to absorb a `q`-factor into
  a denominator: rewrite `q·(c/(qn))³ = (c³/n³)/q²` with `field_simp`, then apply it.
* `field_simp` frequently closes its goal outright, so a following `ring` errors "No goals to be
  solved".  Write `field_simp; try ring` when a `ring` may or may not be needed.
* `rpow` arithmetic: `x ^ (5/2) / x ^ (3 : ℝ) = x ^ (-1/2)` needs `rw [← Real.rpow_sub hnR]` and
  `norm_num`, and the numerator must already be a single `x ^ _` — so combine
  `x ^ (3/2) * x` into `x ^ (5/2)` **first** (`rw [← Real.rpow_one, ← Real.rpow_add]`), in an
  isolated `have` so the `rw` cannot hit the wrong occurrence of `x`.
  **And the isolated `have` is not enough on its own**: `rw [← Real.rpow_one (n : ℝ)]` on
  `(n : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)` rewrites *both* the bare factor and the **base** of the
  `rpow`, giving `n ^ 1 * (n ^ 1) ^ (3 / 2)`, after which `← Real.rpow_add` no longer matches.
  Use `nth_rw 1 [← Real.rpow_one (n : ℝ)]` to pin the occurrence.  This was the milestone's only
  compile error.
* `(cutoffU n : ℝ) ≤ n^{1/16}` is `Nat.floor_le (by positivity)`, exactly as for `lowCut`.
* `gcongr` handles the "substitute three bounds into a product" steps, but the expression must be
  shaped as a product of nonnegative factors — which is why the intermediate `hsum` bounds keep
  `lowCut`, `cutoffH` and `longModulusCutoff` separate rather than pre-simplifying.

## Milestone 198: the model-energy reduction, and the capstone

### 198.1 What is proved

```lean
theorem skirtModelEnergy_dilatedPrimeModel_le_coherent (n : ℕ) (hn : 0 < n)
    (hR : 0 < longModulusCutoff n) (hH : longModulusCutoff n ≤ cutoffH n)
    (hsmall : (lowCut n : ℝ) * (cutoffH n : ℝ) ≤ (n : ℝ) / 2) :
    skirtModelEnergy n (longModulusCutoff n) (longModulusCutoff n) (dilatedPrimeModel n) ≤
      (8 * (n : ℝ) / (Real.pi ^ 2 * (longModulusCutoff n : ℝ))) *
        ∑ q ∈ (Finset.Icc 1 (cutoffB n)).filter (fun q => q ≤ longModulusCutoff n),
          (q : ℝ) * (((Finset.range q).filter (fun h => h.Coprime q)).card : ℝ) *
            ‖dilatedModelLocalDensitySum n q 1‖ ^ 2 +
      4 * dilatedModelCotangentErrorSkirtEnergy n +
      4 * dilatedModelCoherentErrorSkirtEnergy n +
      4 * dilatedModelCosineErrorSkirtEnergy n

theorem skirtModelEnergy_dilatedPrimeModel_le_of_signedDensity
    (hsigned : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n, Σ_{q ≤ R} q φ(q) ‖θ_q‖² ≤ K · R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n, skirtModelEnergy n R R (dilatedPrimeModel n) ≤ C * n

theorem evenSmall_deepIntegral_of_signedDensity
    (hsigned : …) (hlarge : LargeMajorArcDiscrepancy dilatedPrimeModel longModulusCutoff)
    (hmain : ModelMainTerm dilatedPrimeModel) :
    EvenSmall deepIntegral
```

### 198.2 The reduction, and why the arithmetic input is exactly `Σ qφ(q)‖θ_q‖²`

M196's `annulus_energy_le_coherent` bounds one `(q, h)` cell by

```text
8Θ_q² / (π² ρ₀)  +  dilatedModelTotalErrorEnergy n q h ρ₀ ρ ,     ρ₀ = R/(qn),  ρ = cutoffH/(qn)
```

Since `1/ρ₀ = qn/R`, the main term is `(8n/(π²R))·q·‖Θ_q‖²`.  There are `φ(q)` residues `h`
coprime to `q`, and M188's `dilatedModelLocalDensitySum_eq_of_coprime` makes `Θ_q` independent of
`h`.  Summing over `h` and then over `q ≤ R`:

```text
Σ_{q ≤ R} Σ_{h} 8Θ_q²/(π²ρ₀)  =  (8n/(π²R)) · Σ_{q ≤ R} q φ(q) ‖Θ_q‖² .
```

So the model energy is `O(n)` **exactly** when `Σ_{q≤R} qφ(q)‖θ_q‖² ≤ K·R`, with `C = 8K/π²`
plus the `o(n)` error contribution.  In the Lean statement `θ_q` is
`dilatedModelLocalDensitySum n q 1` and `φ(q)` is
`((Finset.range q).filter (fun h => h.Coprime q)).card`.

`theta_signed.py` measures `Σ_{q≤R} qφ(q)θ_q²/R ∈ [0.43, 3.05]` over ten decades with no growth,
so `K ≈ 3` is the expected value.  **That is a conditional heuristic, not a proof**, and it is the
one remaining mathematical input on the skirt side.

### 198.3 The three error terms

`dilatedModelTotalErrorEnergy` is exactly `4·(cotangent cell) + 4·(coherent cell) + 4·(cosine
cell)`, so the summed error term is `4·E₁ + 4·E₂ + 4·E₃` in terms of M197's skirt energies.  The
identification is a standalone lemma, `sum_dilatedModelTotalErrorEnergy_eq n R`, whose proof is
just

```lean
  unfold dilatedModelTotalErrorEnergy
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
```

All three are `o(n)` (M189 for the cosine, M197 for the other two), so with `δ = 1/12` each,
`4·E₁ + 4·E₂ + 4·E₃ ≤ n`, and `C = 8K/π² + 1` works.

### 198.3a Why the reduction is split into three lemmas

The first attempt inlined the cell bound, the main-term sum identity and the error-sum identity as
`have`s inside `skirtModelEnergy_dilatedPrimeModel_le_coherent`.  That **exceeded the 4 000 000
heartbeat budget** at `whnf` with no tactic-level blame.  Splitting them into

```lean
theorem dilatedPrimeModel_skirt_cell_le_coherent   -- one (q, h) cell
theorem sum_skirt_mainTerm_eq                      -- Σ_q Σ_h C·q‖Θ_q‖² = C·Σ_q q·φ(q)·‖Θ_q‖²
theorem sum_dilatedModelTotalErrorEnergy_eq        -- Σ_q Σ_h totalError = 4·E₁ + 4·E₂ + 4·E₃
```

gives each its own budget, and the assembled theorem then needs only
`Finset.sum_le_sum` twice plus `simp only [Finset.sum_add_distrib]; rw […]; unfold …; ring`.

This is the same lesson as M193/M194/M196: **abstract the expensive positions into separate
declarations** rather than fighting the heartbeat counter.

### 198.4 What the capstone dominates

`evenSmall_deepIntegral_of_signedDensity` strictly dominates M185's
`evenSmall_deepIntegral_of_modelGrowth`, whose input was an *uninterpreted* model-energy bound
`C·n·g n` with `g n = o((log n)²)`.  Here `g = 1` and `C` is explicit in `K`.  It goes through
M185's `evenSmall_deepIntegral_of_longErrorEnergy_modelEnergy'` (the `g = 1` specialisation), so
nothing downstream changed.

### 198.5 What remains

The skirt is finished modulo `hsigned`.  Open:

| item | status |
|---|---|
| `hsigned` — `Σ_{q≤R} qφ(q)‖θ_q‖² ≤ K·R` | **open**; the one remaining skirt input |
| `hlarge` — `LargeMajorArcDiscrepancy` | open, unchanged |
| `hmain` — `ModelMainTerm` | open, unchanged; M126–M158 singular-series route remains primary |
| M188's `annulus_energy_le_coherent_two_sided_note` placeholder | still in the file with a now-false docstring |

The `hsigned` statement is a signed second moment of `θ_q` over the reduced residues, weighted by
`qφ(q)`.  The absolute-value version of the same sum grows (M187's obstruction), which is why the
signed route matters.  Do **not** try to prove it from `θ_q ≈ μ(q)θ/q`: M188's own script refutes
that approximation.

### 198.6 Landmines

* `innerArcRadius n q H₀ = min (H₀/(qn)) (cutoffH/(qn))`, so the cell bound must first rewrite it
  to `R/(qn)` with `innerArcRadius_eq_of_le` (needs `R ≤ cutoffH n`, which is M186's
  `eventually_longModulusCutoff_le_cutoffH`).
* **Binder bug that cost a build.**  In the sum `∑ _a ∈ (Finset.range q).filter (fun a => …), …`,
  writing the binder as `_a` while the *body* uses `a` produces
  `error: Unknown identifier 'a'` — and the resulting malformed term also triggered a spurious
  `whnf` timeout at the declaration level.  Use `∑ a ∈` whenever the body refers to the index, and
  `∑ _a ∈` only when it does not.
* `set R := longModulusCutoff n` before `unfold skirtModelEnergy`; the skirt-energy definitions
  also contain `longModulusCutoff n`, and `set` rewrites the goal so both sides agree.
* The main-term sum identity is `rw [Finset.mul_sum]; apply Finset.sum_congr rfl; …; simp only
  [Finset.sum_const, nsmul_eq_mul]; ring` — the same shape as M186's
  `skirtModelEnergy_dilatedPrimeModel_le_tailDensity`.
* `linarith` needs `(8K/π² + 1)·n = (8K/π²)·n + n` supplied explicitly as a `have` proved by
  `ring`; it does not distribute the product on its own.
* `field_simp; try ring` for the `1/ρ₀ = qn/R` and `(8n/(π²R))·(K·R) = (8K/π²)·n` identities —
  `field_simp` needs `Real.pi_ne_zero` and the nonvanishing of `R`, `q`, `n` in context.  In this
  milestone `field_simp` closed both goals outright, so the `try ring` is dead code (the linter
  says so) — kept for safety.

## Milestone 199: assessment of the `hsigned` route — the sharp form is not necessary

**M198's §198.5 was wrong to call the sharp `hsigned` "the one remaining mathematical input".**
It is one remaining input, but it is **stronger than the skirt needs**, and treating it as the
bottleneck misdirects the effort.  This milestone records the corrected assessment.  No Lean
declarations; the route is not yet formalised.

### 199.1 The exact Ramanujan/divisor-fibre identity (checked, not yet formalised)

Define the divisor-fibre sum

```text
T_n(d)  =  Σ_{a ∈ (U,B], d | a}  w_U(a)/a ,        w_U = lowMoebiusWeight
```

Then, with `θ_q = dilatedModelLocalDensitySum n q 1`,

```text
θ_q  =  (1/φ(q)) · Σ_{d | q}  d · μ(q/d) · T_n(d) .
```

**This is exact, finite and sign-preserving**, and it is the right next Lean milestone.  The
derivation from what the port already has:

* `dilatedModulus q a = q / gcd(a,q)` and `dilatedNumerator q a h = (a / gcd(a,q)) · h`;
* `coprime_dilatedNumerator` gives `gcd(dilatedModulus q a, dilatedNumerator q a h) = 1`;
* `dilatedLocalMean_eq_moebius` gives `dilatedLocalMean q a h = μ(m)/φ(m)`, `m = q/gcd(a,q)`;
* the classical Ramanujan evaluation `c_q(a) = μ(q/g)·φ(q)/φ(q/g)`, `g = gcd(q,a)`, turns that into
  `dilatedLocalMean q a 1 = c_q(a)/φ(q) = (1/φ(q)) Σ_{d | gcd(q,a)} d μ(q/d)`;
* swapping the two divisibility conditions (`d | q` and `d | a`) gives the stated identity.

Checked by hand on `(q,a) = (4,2), (6,2), (6,4), (12,4)` — all four agree.

The weight identity used by the hyperbola step is also correct:
`lowMoebiusWeight U a = Σ_{d ∈ a.divisors, d > U} μ(d)`, and since `Σ_{d|a} μ(d) = 0` for `a > 1`,
this equals `-Σ_{e | a, e ≤ U} μ(e)`.  In the port `a ∈ (cutoffU n, lowCut n]` with
`cutoffU n ≥ 2`, so `a > 1` always.

### 199.2 The weak estimate suffices — the sharp `O(R)` form is not needed

Suppose the fibre analysis yields only `|T_n(d)| ≤ C·τ(d)^A/d` for some fixed `A`.  Then
`|θ_q| ≤ C'·τ(q)^{A+1}/φ(q)`, so for every fixed `ε > 0`

```text
Σ_{q ≤ R} q φ(q) |θ_q|²  ≤  C_ε · R^{2+ε}
```

and M198's main term multiplies this by `n/R`, giving `skirtModelEnergy ≤ C_ε · n · R^{1+ε}`.
Since `R = longModulusCutoff n = O(log n)`, choosing `0 < ε < 1` gives

```text
skirtModelEnergy  =  n · o((log n)²)
```

which is **exactly** the hypothesis M185's
`skirtMajorArcDiscrepancy_dilatedPrimeModel_of_modelGrowth` /
`evenSmall_deepIntegral_of_modelGrowth` already accept (`∃ C g, … g n = o((log n)²)`, with `g = 1`
recovering the `O(n)` case).  So this route does **not** prove the sharp statement in M198's
`evenSmall_deepIntegral_of_signedDensity`, but it closes the skirt through the existing
variable-growth theorem, with no new reduction needed.

**Corrected plan:** prove the weak `O_ε(R^{2+ε})` signed-sum growth and feed it to M185.  Do not
make the sharp `O(R)` estimate the immediate target.

### 199.3 The Möbius input: `O(1/log U)` is sufficient but not necessary

The hyperbola expression for `T_n(d)` produces the **logarithmically weighted** sum

```text
Σ_{e ≤ U}  μ(e)/e · log(B/e)
```

not the bare `Σ_{e≤U} μ(e)/e`.  A qualitative `Σ μ(e)/e = o(1)` (all the ported PNT supplies) is
indeed insufficient — the factor `log B ≍ log U` can eat the `o(1)`.  But the required input is
weaker than `Σ_{e≤U} μ(e)/e = O(1/log U)`: a **constant** bound on the log-weighted sum suffices,
and the checkout already contains one, unconditionally:

```lean
-- Migrated/calr3/ternary-goldbach/TernaryGoldbach/Prelim/MoebiusLog.lean:172
theorem abs_sum_moebius_div_log_coprime_le {x : ℝ} (hx : 0 < x) {q : ℕ} (hq : 1 ≤ q) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, (if Nat.Coprime n q then (μ n : ℝ) / n * Real.log (x / n) else 0)| ≤
      q / Nat.totient q + 2.67
```

with a `PlattGRH`-conditional sharpening to `1.00303 · q/φ(q)` in `MoebiusLogSharp.lean`.  So the
first dependency may be **closer than it looks** — the shape needed is already proved somewhere in
the checkout.  The obstruction is admissibility, not mathematics (see §199.4).

### 199.4 Admissibility: the machinery is in the checkout but **not importable**

Checked directly, not assumed:

| candidate | status |
|---|---|
| `TernaryGoldbach.Prelim.MoebiusLog` | **not importable** — `unknown module prefix 'TernaryGoldbach'`; `lakefile.toml` declares no lib with that root |
| `Migrated.Adapter.GRH` (`plattGRH_of_grh : PlattGRH`) | **not importable** — `unknown module prefix 'Migrated'` |
| Ramaré quantitative Möbius bounds | in `Conjectures/Cuts/Task*.lean`; the port already records these as inadmissible under the 16-module cap |
| `standardRamanujan`, `standard_ramanujan_moebius`, `sum_standard_ramanujan_divisors` (`Taskcec2d8d81f75593ed1335124.lean`) | **not reachable** from the port's five imports |
| `verified-imports.json` | 6 730 modules; **zero** `TernaryGoldbach.*`, `Migrated.*`, `Platt*`, `Ramare*` |
| `import Main` (GRH lib, `grh_show_term`) | **works**, and AGENTS.md says `Main`/`Statements`/`Lib.*`/`New.*` are open in production |

So step 3 of the route ("port or expose the quantitative coprime Möbius input") is blocked on a
**maintainer decision**: either extend the import closure, or export a headless single-file
fragment of `abs_sum_moebius_div_log_coprime_le` into the port.

### 199.5 What *is* reachable now, and the cost of step 1

Reachable from the port's existing five imports, with no new ones:

```lean
GoldbachMajorArc.unitMean_eq_ram  : a.Coprime q → unitMean q a = ram q 1 / q.totient
GoldbachMajorArc.ram             : ℕ → ℕ → ℂ
GoldbachMajorArc.ram_mul         : q.Coprime r → ram (q*r) h = ram q h * ram r h
GoldbachMajorArc.ram_prime       : p.Prime → ram p h = (if p ∣ h then p else 0) - 1
GoldbachMajorArc.ram_primePower  : p.Prime → ram (p^(j+1)) h = … - …
GoldbachMajorArc.ram_unit, GoldbachMajorArc.ram_one, Nat.totient_mul
```

Mathlib has **no** `ramanujanSum`, and neither `Nat.sum_divisors_moebius_mul_eq` nor
`ArithmeticFunction.sum_moebius_mul_eq` is available under those names.  So the divisor-sum form
`ram q h = Σ_{d | gcd(q,h)} d μ(q/d)` must be **derived** from `ram_mul` + `ram_primePower` by
induction over the prime factorisation of `q`, and then specialised.  That is finite and needs no
new imports, but it is a real formalisation task, not a one-line rewrite — expect a few hundred
lines.

### 199.6 Incidental finding, for the maintainer

`b1b1_port.lean` imports `Conjectures.Goldbach.BulkDensityOneDup`, which is **absent** from
`verified-imports.json` (the other four imports are present).  The file exists
(`Conjectures/Goldbach/BulkDensityOneDup.lean`, 302 587 bytes).  This may simply be index lag, but
it bears on the production verdict and is worth checking rather than assuming.

### 199.7 Recommendation

1. **Do not** make the sharp `O(R)` `hsigned` the target.
2. Formalise the exact identity of §199.1 — unblocked, no new imports, and it is the natural
   place for the sign-preserving structure to live.
3. In parallel, get a maintainer decision on §199.4: import closure vs. headless fragment export.
   That decision gates everything downstream of the fibre estimate.
4. Then prove the weak `O_ε(R^{2+ε})` growth and feed M185 directly.

The sharp `O(R)` estimate remains a substantial arithmetic problem and is not presently within easy
reach.  This is now a mathematical formalisation project, not another elaboration cleanup.

## Milestone 200: import check for the Ramanujan machinery — B13 is admissible, the Cuts file is not worth it

Checked directly against the checkout.  **`b1b1_port.lean` is unchanged**; the import was tested on a
throwaway copy.

### 200.1 `Conjectures.Goldbach.B13NondividingResidueReduction` — ✅ importable, recommended

| check | result |
|---|---|
| in `verified-imports.json` | **yes**, `sha=e5a98ee7baa7b8fc30c749bc9ad4d5ab323ba8d5f5e6ade9599f912d334b83d6` |
| `.olean` built | **yes** |
| its own imports | `Mathlib` only |
| community-closure cost | **+1** (10 → 11; cap 16, so 5 spare) |
| full port compiles with it added | **yes** — `lake env lean`, exit 0, 0 errors |
| namespace | `B13NondividingResidueReductionProof` |

### 200.2 `Conjectures.Cuts.Taskcec2d8d81f75593ed1335124` — trusted but redundant

In `verified-imports.json` (`sha=9e7d98d8…`), but:

* its `.olean` is **not** built;
* two of its dependencies are **not** built either — `Conjectures.Goldbach.CentralSieveUpper` and
  `Conjectures.Goldbach.FareyInitialSieveLower` — and it also pulls `Main` (the GRH lib);
* it carries the *same* Ramanujan declarations as B13 (it even does
  `open B13NondividingResidueReductionProof (standardRamanujan sum_standard_ramanujan_divisors)`).

So it would cost a build plus a larger closure for no gain.  **Use B13.**

### 200.3 What B13 provides, and how it changes the M199 cost estimate

Namespace `B13NondividingResidueReductionProof`:

```lean
def ramanujan (q : ℕ) (k : ℤ) : ℂ := ∑ a ∈ numSet q, phase ((k : ℝ) * ((a : ℝ) / q))
def standardRamanujan (q : ℕ) (k : ℤ) : ℂ := if q = 1 then 1 else ramanujan q k

theorem ramanujan_moebius {q : ℕ} [NeZero q] (qLower : 1 < q) (k : ℕ) :
    ramanujan q (k : ℤ) = ∑ e ∈ q.divisors,
      moebiusComplex e * if (q / e) ∣ k then ((q / e : ℕ) : ℂ) else 0

theorem standard_ramanujan_moebius {q : ℕ} (hq : 0 < q) (n : ℕ) :
    standardRamanujan q (-(n : ℤ)) = ∑ e ∈ q.divisors,
      moebiusComplex e * if (q / e) ∣ n then ((q / e : ℕ) : ℂ) else 0

theorem sum_standard_ramanujan_divisors (n g : ℕ) :
    (∑ q ∈ g.divisors, standardRamanujan q (-(n : ℤ))) = if g ∣ n then (g : ℂ) else 0
```

Substituting `d = q/e` in `ramanujan_moebius` gives, immediately,

```text
c_q(k)  =  Σ_{d | gcd(q,k)}  d · μ(q/d)
```

**So the divisor-sum form of the Ramanujan sum is free — no induction over prime factorisations
needed.**  That deletes most of the cost M199 §199.5 estimated ("derive
`ram q h = Σ_{d | gcd(q,h)} d μ(q/d)` from `ram_mul` + `ram_primePower`").  M199 §199.5 was written
before this import was known to be admissible.

The bridge to the port's own notation is also cheap:
`numSet q = (range q).filter (fun a => a.Coprime q)` for `q > 1`
(`numSet_eq_coprime_filter`), while `GoldbachMajorArc.ram q h = Σ a ∈ (range q).filter
(a.Coprime q), phase (h·a/q)`, and `ram_one : ram 1 h = 1`.  Hence

```text
standardRamanujan q (h : ℤ)  =  ram q h        for every q ≥ 1
```

### 200.4 What is still real work for the §199.1 identity

With B13 in the closure the identity reduces to one classical evaluation:

```text
dilatedLocalMean q a 1  =  μ(q/g)/φ(q/g)                       [dilatedLocalMean_eq_moebius, g = gcd(a,q)]
                        =  standardRamanujan q (-(a:ℤ)) / φ(q) [classical: c_q(a) = μ(q/g)φ(q)/φ(q/g)]
θ_q  =  (1/φ(q)) · Σ_{d | q}  d · μ(q/d) · T_n(d)              [swap d|q and d|a]
```

The middle step is the only substantial one.  Both sides are multiplicative in `q` for fixed `a`
(`ram_mul`, `Nat.totient_mul`, and `gcd(q₁q₂, a) = gcd(q₁,a)·gcd(q₂,a)` for `q₁ ⊥ q₂`), and the
prime-power case follows directly from `GoldbachMajorArc.ram_primePower`:

| `v = v_p(a)` vs `j` | `ram (p^(j+1)) a` | `μ(p^(j+1−min(j+1,v)))/φ(…)` |
|---|---|---|
| `v ≥ j+1` | `p^j(p−1)` | `1` (since `q/g = 1`) |
| `v = j` | `−p^j` | `−1/(p−1)` |
| `v < j` | `0` | `0` (two or more prime factors) |

Dividing by `φ(p^(j+1)) = p^j(p−1)` makes the two columns agree.  That is a finite induction, not a
research problem.

### 200.5 Status

* B13 is admissible and sufficient for the Ramanujan step.  **Not yet added to
  `b1b1_port.lean`** — the import was verified on a copy only.
* The Cuts task file is not worth importing.
* The `TernaryGoldbach.Prelim.MoebiusLog` / `Migrated.Adapter.GRH` question (M199 §199.4) is still
  open and still gates the *quantitative* Möbius input for the fibre bound.

## Milestone 201: the quantitative Möbius input ports as a 390-line Mathlib-only fragment — `PlattGRH` is not needed

Checked and **built**, not just reasoned about.  `b1b1_port.lean` is unchanged; the fragment lives in
`/tmp/opencode/frag.lean` as a verification artifact.

### 201.1 The suggested `PlattGRH` re-derivation is feasible — but unnecessary

`Migrated.Adapter.GRH` is indeed a short adapter (`plattGRH_of_grh` is ~10 lines from `Main`'s
`LFunction_eq_zero_re_of_isPrimitive`), `import Main` works, and AGENTS.md says `Main` /
`Statements` / `Lib.*` / `New.*` are open in production.  So re-deriving `PlattGRH` inside the port
is possible.

**It buys nothing on this route.**  Evidence:

| file | `PlattGRH` / `Fact` hits |
|---|---|
| `TernaryGoldbach/Prelim/MoebiusLog.lean` (260 lines) | **0** |
| `TernaryGoldbach/Prelim/MoebiusCoprime.lean` (129 lines) | **0** |

`abs_sum_moebius_div_log_coprime_le` is genuinely unconditional.  `PlattGRH` is needed only by the
`_sharp` variant in `MoebiusLogSharp.lean`, which imports a much larger tree
(`McheckRSBounds`, `McheckSmall`, `MoebiusLogCoprime`, `RamareMoebius`) and only improves the
constant from `q/φ(q) + 2.67` to `1.00303·q/φ(q)`.  M199 §199.3 already established that a
**constant** bound on the log-weighted sum suffices, so the sharp constant shifts `C` in
`|T_n(d)| ≤ C·τ(d)^A/d` without changing `A` or the `O_ε(R^{2+ε})` conclusion.

Re-deriving it would also mean restating the `PlattGRH` `Prop` verbatim from the non-importable
`Challenge.lean` — a worse trade than a clean unconditional fragment.

### 201.2 The fragment, verified

`MoebiusLog.lean`'s real dependency is **not** `MertensProduct` (2354 lines).  Scanning the
identifiers it uses, the only non-Mathlib, non-local one is
`abs_sum_moebius_div_coprime_le_one`, which lives in **`MoebiusCoprime.lean` — 129 lines, imports
`Mathlib` only**.  `abs_moebius_le_one` is `ArithmeticFunction.abs_moebius_le_one` from Mathlib, and
`sum_factored_le` is local to `MoebiusLog.lean`.  One further lemma,
`div_totient_eq_prod`, comes from `MertensProduct.lean:2129` and is ~15 Mathlib-only lines
(`q/φ(q) = ∏_{p∣q} p/(p−1)`).

Concatenating those three pieces into one namespace gives a **390-line file whose only import is
`Mathlib`**, and it compiles clean:

```text
$ lake env lean /tmp/opencode/frag.lean
exit=0   errors=0

@TernaryGoldbach.Prelim.abs_sum_moebius_div_log_coprime_le : ∀ {x : ℝ}, 0 < x →
    ∀ {q : ℕ}, 1 ≤ q →
      |∑ n ∈ Icc 1 ⌊x⌋₊, if n.Coprime q then ↑(μ n) / ↑n * Real.log (x / ↑n) else 0| ≤
        ↑q / ↑q.totient + 2.67

TernaryGoldbach.Prelim.abs_sum_moebius_div_coprime_le_one : ∀ (x : ℝ) {q : ℕ}, 1 ≤ q →
    |∑ n ∈ Icc 1 ⌊x⌋₊, if n.Coprime q then ↑(μ n) / ↑n else 0| ≤ 1

@TernaryGoldbach.Prelim.div_totient_eq_prod : ∀ {q : ℕ}, 1 ≤ q →
    ↑q / ↑q.totient = ∏ p ∈ q.primeFactors, ↑p / (↑p - 1)
```

So M199 §199.4's blocker is **resolved in the cheap direction**: no import-closure extension, no
trusted-index question, no `Main` dependency, and **zero** community-closure cost.  The 16-module
cap is untouched.

### 201.3 Attribution

Source: `Migrated/calr3/ternary-goldbach/TernaryGoldbach/Prelim/{MoebiusCoprime,MoebiusLog}.lean`
plus `div_totient_eq_prod` from `MertensProduct.lean:2129`, all in-repo under
`Migrated/calr3/ternary-goldbach/LICENSE` (Apache-2.0).  The mathematical content is
[H, (2.20)] (Granville–Ramaré [GR96, Lemma 10.2]) and [H, (2.23)].

### 201.4 What this leaves

The remaining gap is no longer a dependency question — it is genuine mathematics:

1. **The hyperbola expression for `T_n(d)`** from `w_U(a) = −Σ_{e|a, e≤U} μ(e)`, producing
   `Σ_{e≤U} μ(e)/e · log(B/e)` with the coprimality condition that `abs_sum_moebius_div_log_coprime_le`
   supplies.  This is where the fragment gets *used*.
2. **The fibre bound** `|T_n(d)| ≤ C·τ(d)^A/d` for any fixed `A`.
3. **The weak signed-sum growth** `Σ_{q≤R} qφ(q)|θ_q|² ≤ C_ε R^{2+ε}`, fed to M185 (M199 §199.2).

Still open and unaffected: `hlarge`, `hmain`, and M188's stale
`annulus_energy_le_coherent_two_sided_note` placeholder.

### 201.5 One decision still needed

The fragment costs no closure, but its **form** is a maintainer call: inline it as a headless block
in `b1b1_port.lean`, or promote it to a proper module.  AGENTS.md sanctions the headless-fragment
route for the *external* community toolkit; whether the same applies to this repo's own
`Migrated/calr3` tree is not something I should decide.

## Milestone 202: the fragment's size and axiom footprint — fully characterised

Completes M201.  `b1b1_port.lean` unchanged.

### 202.1 Size

| piece | bytes | lines | needed? |
|---|---|---|---|
| `MoebiusCoprime.lean` | 6 160 | 129 | **yes**, whole body |
| `MoebiusLog.lean` | 13 053 | 260 | **yes**, whole body |
| `MertensProduct.lean` | 134 046 | 2 354 | **no** — only `div_totient_eq_prod`, ~15 lines |
| **assembled fragment** | **19 150** | **389** | — |

The assembled fragment is **19 150 bytes ≈ 18.7 KiB**, i.e. **0.91 %** of the 2 MiB single-file
limit (2 097 152 bytes) that AGENTS.md sets for a proof PR.  So the size objection to inlining it
does not exist: it is an order of magnitude below the cap, and two orders below what would make
`b1b1_port.lean` (currently 23 619 lines) unwieldy.

The useful contrast is with `MertensProduct.lean` at 134 KiB / 2 354 lines.  Importing that
module — which is what `MoebiusLog.lean`'s `import` line *looks* like it requires — would have been
7× the necessary payload.  The 15-line `div_totient_eq_prod` extraction is what avoids it.

### 202.2 Axiom footprint — clean

```text
'TernaryGoldbach.Prelim.abs_sum_moebius_div_log_coprime_le' depends on axioms:
    [propext, Classical.choice, Quot.sound]
'TernaryGoldbach.Prelim.abs_sum_moebius_div_coprime_le_one' depends on axioms:
    [propext, Classical.choice, Quot.sound]
'TernaryGoldbach.Prelim.div_totient_eq_prod' depends on axioms:
    [propext, Classical.choice, Quot.sound]
```

That is the standard Mathlib-only axiom set.  **No `sorryAx`, no `Lean.ofReduceBool`, no
`Lean.trustCompiler`.**  Confirmed independently: both source files contain **zero** `sorry`, zero
`native_decide` and zero `decide`.

So the fragment is not merely "it compiles" — it is a fully verified, Mathlib-only, axiom-clean
block.  It would survive a `#print axioms` audit in a judged proof.

### 202.3 Consequence for the route

The quantitative Möbius input for the fibre bound is now **settled in every respect except its
form**:

* no new imports, so the 16-module community-closure cap is untouched;
* no trusted-index (`verified-imports.json`) question, because nothing new is imported;
* no `Main` / GRH dependency, so no `PlattGRH` re-derivation is needed (M201 §201.1);
* 18.7 KiB, so the 2 MiB single-file cap is irrelevant;
* axiom-clean, so it is admissible as verified content.

The only remaining choice is whether to inline the 389 lines as a headless block or promote them to
a proper module — and that is a maintainer call about this repo's own `Migrated/calr3` tree, not
something the port should decide for itself.

### 202.4 What is then left

Purely mathematical, in this order:

1. The hyperbola expression for `T_n(d)` from `w_U(a) = −Σ_{e|a, e≤U} μ(e)`, producing
   `Σ_{e≤U} μ(e)/e · log(B/e)` with the coprimality condition the fragment supplies.
2. The fibre bound `|T_n(d)| ≤ C·τ(d)^A/d` for any fixed `A`.
3. The weak signed-sum growth `Σ_{q≤R} qφ(q)|θ_q|² ≤ C_ε R^{2+ε}`, fed to M185 (M199 §199.2).

Plus the still-open, unaffected items: `hlarge`, `hmain`, the §199.1 Ramanujan identity (B13 is
admissible, M200), and M188's stale `annulus_energy_le_coherent_two_sided_note` placeholder.

## Milestone 204: the exact Ramanujan/divisor-fibre identity, modulo one classical evaluation

### 204.1 What is proved

```lean
def dilatedModelTailFibre (n d : ℕ) : ℝ :=
  ∑ a ∈ (Finset.Icc (cutoffU n + 1) (lowCut n)).filter (fun a => d ∣ a),
    lowMoebiusWeight (cutoffU n) a / (a : ℝ)

theorem dilatedModelLocalDensitySum_eq_divisorFibre_of_ramanujan
    (n q : ℕ) (hq : 0 < q)
    (hlocal : ∀ a : ℕ, dilatedLocalMean q a 1 =
      B13NondividingResidueReductionProof.standardRamanujan q (-(a : ℤ)) / (Nat.totient q : ℂ)) :
    dilatedModelLocalDensitySum n q 1 =
      (1 / (Nat.totient q : ℂ)) *
        ∑ e ∈ q.divisors,
          (B13NondividingResidueReductionProof.DyadicMixedB4MoebiusGauss.moebiusComplex e) *
            ((q / e : ℕ) : ℂ) * (dilatedModelTailFibre n (q / e) : ℂ)
```

This is **exact, finite and sign-preserving** — an identity, not a bound.  No absolute value is
taken on `w_U(a)` anywhere, which is the whole point of the signed route (M187's obstruction).

The `e`-form is used rather than the `d`-form of M199 §199.1 so that B13's
`standard_ramanujan_moebius` output can be consumed directly, with no `e ↦ q/e` reindexing of
`q.divisors`.

### 204.2 The proof

Three steps:

1. Substitute `hlocal` and `standard_ramanujan_moebius hq a`, then distribute `1/φ(q)` and the
   weight through the double sum: `rw [Finset.sum_div]; rw [Finset.mul_sum]; rw [Finset.sum_div]`.
2. Swap the sums with `Finset.sum_comm`.
3. Reindex the inner sum with `← Finset.sum_filter`, then cast `ℝ → ℂ` using `Complex.ofReal_sum`
   and `Complex.ofReal_div`.

### 204.3 The only remaining gap

The hypothesis `hlocal` is the classical per-atom evaluation

```text
dilatedLocalMean q a 1  =  standardRamanujan q (−a) / φ(q)
```

i.e. `c_q(a) = μ(q/g)·φ(q)/φ(q/g)` with `g = gcd(a,q)`.  It is a finite induction, not a research
problem:

* both sides are multiplicative in `q` for fixed `a` (`ram_mul`, `Nat.totient_mul`, and
  `gcd(q₁q₂, a) = gcd(q₁,a)·gcd(q₂,a)` for `q₁ ⊥ q₂`);
* the prime-power case drops out of `GoldbachMajorArc.ram_primePower`:

| `v = v_p(a)` | `ram (p^(j+1)) a` | `μ(p^(j+1−min(j+1,v)))/φ(…)` |
|---|---|---|
| `v ≥ j+1` | `p^j(p−1)` | `1` |
| `v = j` | `−p^j` | `−1/(p−1)` |
| `v ≤ j−2` | `0` | `0` |

Dividing by `φ(p^(j+1)) = p^j(p−1)` makes the two columns agree.

### 204.4 Landmine: two distinct `moebiusComplex` constants

There are **two** `moebiusComplex` definitions reachable from the port:

```text
DyadicMixedB4MoebiusGauss.moebiusComplex
B13NondividingResidueReductionProof.DyadicMixedB4MoebiusGauss.moebiusComplex
```

The statement must use the **fully-qualified nested** one, because that is what
`standard_ramanujan_moebius` produces.  With the root-level one, `ring` sees two different atoms and
cannot close the goal — which looks like a mysterious `unsolved goals` rather than a name clash.
This cost one build to find.

### 204.5 What is next

1. Discharge `hlocal` by the §204.3 induction, giving the unconditional identity.
2. The hyperbola expression for `T_n(d)` from `w_U(a) = −Σ_{e|a, e≤U} μ(e)`, using the inlined
   fragment's `abs_sum_moebius_div_log_coprime_le`.
3. The fibre bound `|T_n(d)| ≤ C·τ(d)^A/d` for any fixed `A`.
4. The weak signed-sum growth `Σ_{q≤R} qφ(q)|θ_q|² ≤ C_ε R^{2+ε}`, fed to M185 (M199 §199.2).

Still open and unaffected: `hlarge`, `hmain`, and M188's stale
`annulus_energy_le_coherent_two_sided_note` placeholder.

## Milestone 205: Hölder's closed form for `ram`, the bridge, and the unconditional identity

### 205.1 What is proved

M204 isolated `hlocal` as the only gap in the Ramanujan/divisor-fibre identity.  Following the
review's recommendation, this milestone proves it through **Hölder's closed form** for
`GoldbachMajorArc.ram` rather than through `standard_ramanujan_moebius` — which avoids the
divisor-sum manipulation entirely, and with it the two-`moebiusComplex` problem of M204 §204.4.

```lean
theorem goldbachRam_eq_moebius_mul_totient {q : ℕ} (hq : 1 ≤ q) (a : ℕ) :
    GoldbachMajorArc.ram q a =
      (μ (q / Nat.gcd a q) : ℂ) * (q.totient : ℂ) / ((q / Nat.gcd a q).totient : ℂ)

theorem standardRamanujan_neg_eq_ram {q a : ℕ} (hq : 1 ≤ q) :
    B13NondividingResidueReductionProof.standardRamanujan q (-(a : ℤ)) =
      GoldbachMajorArc.ram q a

theorem dilatedLocalMean_eq_standardRamanujan {q a : ℕ} (hq : 0 < q) :
    dilatedLocalMean q a 1 =
      B13NondividingResidueReductionProof.standardRamanujan q (-(a : ℤ)) / (q.totient : ℂ)

theorem dilatedModelLocalDensitySum_eq_divisorFibre (n q : ℕ) (hq : 0 < q) :
    dilatedModelLocalDensitySum n q 1 =
      (1 / (Nat.totient q : ℂ)) *
        ∑ e ∈ q.divisors,
          (B13NondividingResidueReductionProof.DyadicMixedB4MoebiusGauss.moebiusComplex e) *
            ((q / e : ℕ) : ℂ) * (dilatedModelTailFibre n (q / e) : ℂ)
```

**M204's identity is now unconditional.**

### 205.2 Step 1 — the adaptation, and where it is not verbatim

Adapted from `Migrated/lixiang90/AnalyticNumberTheory-Lean/AnalyticNumberTheory/AdditiveNumberTheory/Goldbach.lean`
lines 297–365 (`ramanujanSum_eq_moebius_mul_totient`), Apache-2.0.  The structure carries over
intact: `Nat.recOnPosPrimePosCoprime`, with the prime-power case from `Nat.dvd_prime_pow` +
`Nat.pow_div` split into `r = k`, `r = k−1`, `r < k−1`, and the coprime case from
`Nat.Coprime.gcd_mul` + `Nat.mul_div_cancel'` +
`ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime` + `Nat.totient_mul`.
`ramanujanSum_prime_pow` → `GoldbachMajorArc.ram_primePower`,
`ramanujanSum_mul_coprime` → `GoldbachMajorArc.ram_mul`.

Two places are **not** verbatim:

1. `ramanujanSum_prime_pow` states the full-divisibility case as `(p^k).totient`, whereas
   `ram_primePower` gives `p^k − p^(k−1)`.  So **both** the `r = k` and `r = k−1` branches need
   `Nat.totient_prime_pow_succ`, and the `r = k` branch additionally needs
   `Nat.cast_sub hp.one_le`, because the goal becomes
   `p * p^j − p^j = p^j * (p − 1)` with a **cast natural subtraction** that `push_cast` leaves
   alone and `ring` cannot see through.
2. The migrated proof writes `k = m.succ` before applying `totient_prime_pow_succ hp m`.  Here the
   prime-power case already has the shape `p^(j+1)`, so `totient_prime_pow_succ hp j` applies
   directly and `exists_eq_succ_of_ne_zero` is unnecessary.  Translating it literally would have
   been **wrong**: the migrated `k ≠ 0` corresponds to `j + 1 ≠ 0`, not `j ≠ 0`, and `j = 0` is
   genuinely possible in that branch.

### 205.3 Step 2 — the bridge

`phase_neg` gives `standardRamanujan q (−a) = conj (ram q a)`, and Step 1 exhibits `ram q a` as a
real number, so `conj` is the identity.  Kept as a small standalone lemma rather than mixed into
the induction, as recommended.

### 205.4 Step 3 — `hlocal`

Purely algebraic: rewrite with `dilatedLocalMean_eq_moebius`, the bridge, and Hölder; then
`field_simp` with the two totient nonvanishing facts
(`Nat.totient_pos.mpr hq` and `Nat.totient_pos.mpr (dilatedModulus_pos_dvd hq a).1`).

One wrinkle: `dilatedModulus q a` and `q / Nat.gcd a q` are **defeq but not syntactically equal**,
so `have hmod : dilatedModulus q a = q / Nat.gcd a q := rfl; rw [hmod]` is needed before
`field_simp`, or `ring` sees two different atoms.

### 205.5 Landmines

* The B13 declarations live in **three different nested namespaces**:
  `…DyadicMixedB4ArcCenters.ramanujan`, `…DyadicMixedB4ArcGeometry.numSet`,
  `…DyadicMixedB4Ramanujan.numSet_eq_coprime_filter` and `…DyadicMixedB4Ramanujan.phase_neg`.
  Guessing the wrong one costs a build.
* There are **two distinct `phase` constants** — `…DyadicMixedB4Geometric.phase` and
  `GoldbachMajorArc.phase` — with identical bodies (`exp(2πi x)`), so the bridge closes with `rfl`.
* `unfold` **order** matters: `numSet_eq_coprime_filter` can only fire *after* `ramanujan` is
  unfolded, since `numSet` appears inside it.
* `field_simp` closed the `hlocal` goal outright, so a following `ring` errors "No goals to be
  solved" — the recurring landmine.

### 205.6 What is next

1. The hyperbola expression for `T_n(d)` from `w_U(a) = −Σ_{e|a, e≤U} μ(e)`, producing
   `Σ_{e≤U} μ(e)/e · log(B/e)` — this is where the inlined fragment's
   `abs_sum_moebius_div_log_coprime_le` finally gets used.
2. The fibre bound `|T_n(d)| ≤ C·τ(d)^A/d` for any fixed `A`.
3. The weak signed-sum growth `Σ_{q≤R} qφ(q)|θ_q|² ≤ C_ε R^{2+ε}`, fed to M185 (M199 §199.2).

Still open and unaffected: `hlarge`, `hmain`, and M188's stale
`annulus_energy_le_coherent_two_sided_note` placeholder.

## Milestone 206: the fibre bound with `n`-independent `C` is **false** — the triangle-inequality route does not close the skirt

Empirical, not proved.  Scripts: `fibre_measure.py`, `fibre_measure2.py`.

### 206.1 The M205 identity is numerically confirmed

For `n = 10¹⁶` (`U = 10`, `B = 10⁴`), `θ_q` computed two ways agrees to machine precision:

| `q` | `Σ_{d|q} d μ(q/d) T_n(d)/φ(q)` | direct `Σ_a w(a)μ(m(a))/φ(m(a))/a` | diff |
|---|---|---|---|
| 2 | 1.6905388976 | 1.6905388976 | 1.1e-14 |
| 7 | 1.0292689802 | 1.0292689802 | 1.1e-15 |
| 31 | −0.0229069119 | −0.0229069119 | 2.8e-17 |

So `T_n(d)` is being computed correctly and M205's Lean identity is the right one.

### 206.2 `|T_n(d)|·d` is unbounded

| `n` | `U` | `B` | `max\|T\|·d` | `max\|T\|·d/τ` | `max\|T\|·d/τ²` | `max\|T\|·d/τ³` | prime `max\|T\|·d` |
|---|---|---|---|---|---|---|---|
| 10⁸ | 3 | 100 | 3.3807 | 0.8452 | 0.5748 | 0.5748 | 1.6904 |
| 10¹² | 5 | 10³ | 8.1776 | 2.0926 | 1.0463 | 0.5231 | 4.1852 |
| 10¹⁶ | 10 | 10⁴ | 8.0537 | 2.7532 | 1.3766 | 0.6883 | 5.5063 |
| 10²⁰ | 17 | 10⁵ | 12.8301 | 4.0069 | 2.0034 | 1.0017 | 8.0138 |
| 10²⁴ | 31 | 10⁶ | 16.1210 | 5.2769 | 2.6385 | 1.3192 | 10.5539 |

For **prime** `d` the growth is steady, at slope ≈ 0.27 per unit `log n`, against
`log(B/U) = (3/16)·log n` (slope 0.1875).  So `|T_n(d)|·d ≍ log(B/U)` for prime `d`.

### 206.3 Consequence: no fixed `A` saves the fibre bound

The review's proposed fibre bound was

```text
|T_n(d)|  ≤  C · τ(d)^A / d        for some fixed A, with C independent of n
```

For prime `d`, `τ(d) = 2`, so `τ(d)^A = 2^A` is a constant.  Hence
`|T_n(d)|·d/τ(d)^A = |T_n(d)|·d/2^A` still grows like `log n`.  **The bound is false for every
fixed `A`.**  The `A = 0,1,2,3` columns above confirm this: all four grow.

The correct statement is `|T_n(d)| ≲ τ(d)·log(B/U)/d`, i.e. **`C = Θ(log n)`**.

### 206.4 Why that breaks the chain to M185

With `C = Θ(log n)`:

```text
|θ_q|  ≤  (C/φ(q)) Σ_{d|q} τ(d)  ≤  C τ(q)²/φ(q)
Σ_{q≤R} q φ(q)|θ_q|²  ≤  C² C_ε R^{1+ε}  =  Θ((log n)²) C_ε R^{1+ε}
model energy  =  (8n/(π²R)) · that  =  Θ(n (log n)² R^ε)  =  Θ(n (log n)^{2+ε})
```

M185's `evenSmall_deepIntegral_of_modelGrowth` needs `skirtModelEnergy ≤ C·n·g n` with
`g n = o((log n)²)`.  But `g n = (log n)^{2+ε}` is **not** `o((log n)²)`.  **The
triangle-inequality route over the fibre decomposition does not close the skirt.**

This is not a defect in the reduction — it is the same obstruction M187 measured, reappearing one
level down.  M187 found that the absolute-value route stalls at `n·Θ(log² n)`; this is that
`log² n`, now localised in `T_n(d)`.

### 206.5 The cancellation is real and material

At `n = 10²⁴`, the triangle bound overestimates `|θ_q|` by a factor **1.14–2.18**:

| `q` | true `\|θ_q\|` | `Σ_{d|q} d\|T(d)\|/φ(q)` | ratio |
|---|---|---|---|
| 2 | 1.159161 | 2.530073 | 2.18 |
| 7 | 0.218890 | 0.447375 | 2.04 |
| 17 | 0.616777 | 0.702459 | 1.14 |
| 31 | 0.316686 | 0.362383 | 1.14 |

And the true `|θ_q|` is `O(1)` — at `n = 10¹⁶` it ranges over 0.016–1.69, consistent with
`theta_signed.py`'s bounded `Σ_{q≤R} qφ(q)θ_q²/R ∈ [0.43, 3.05]` over ten decades.  So `θ_q` itself
is fine; it is the fibre decomposition whose terms are `O(log n)` and whose signs cancel.

### 206.6 Revised assessment

The remaining skirt input is **not** reachable by bounding `|T_n(d)|` and applying the triangle
inequality.  A **signed** estimate is needed — one that keeps the `μ(q/d)` signs and the
`μ(e)` signs inside `w_U(a)` together, rather than discarding them in two separate absolute-value
steps.

Concretely, the hyperbola expression

```text
T_n(d)  ≈  −(log(B/U)/d) · Σ_{e ≤ U} μ(e)·gcd(e,d)/e
```

shows where the `log(B/U)` lives: it multiplies the whole Möbius sum.  Killing it requires
`Σ_{e≤U} μ(e)·gcd(e,d)/e = O(1/log U)`, not the `O(1)` that the inlined fragment's
`abs_sum_moebius_div_coprime_le_one` provides.  This is the review's `Σ_{e≤U} μ(e)/e = O(1/log U)`
requirement, and the measurement says it is **genuinely needed**, not merely sufficient.

The fragment's `abs_sum_moebius_div_log_coprime_le`
(`|Σ_{n≤x,(n,q)=1} μ(n)/n·log(x/n)| ≤ q/φ(q) + 2.67`) is exactly the right shape for this — it
bounds a *log-weighted* sum by a constant, which is the mechanism that converts `O(1)` on
`Σ μ(e)/e` into `O(1/log U)` on `Σ μ(e)·log(B/e)/e`.  So the fragment is still the right input; what
is missing is the algebraic rearrangement of `T_n(d)` that puts the `log` *inside* the Möbius sum
rather than factoring it out.

### 206.7 Caveats

* These are finite-range numerics (`n` from 10⁸ to 10²⁴, `B` from 10² to 10⁶), so they are a
  **conditional heuristic**, not a proof.  But the growth is monotone across 16 decades and the
  prime-`d` slope is stable, so `n`-independence of `C` is very unlikely.
* `w_U(a)` is computed exactly from `lowMoebiusWeight`'s definition, and `θ_q` was cross-checked
  two ways to 1e-15, so the measurement is not an artefact of a wrong formula.

## Milestone 207: correction to M206 — the fibre route is **doubtful, not refuted**

M206's headline claim ("the fibre bound with `n`-independent `C` is **false**") is **not
established** by its measurements, and two further claims were overstated.  This milestone corrects
the record.  M206 itself is left in place; per the repo's rule, corrections are follow-up commits.

Script: `fibre_fixed.py`.

### 207.1 M206's max-over-`d` measurement conflates `d`- and `n`-variation

M206 reported `max_d |T_n(d)|·d` and observed growth 3.38 → 16.12.  But the `argmax d` column moved
with `n`:

```text
n  = 10⁸, 10¹², 10¹⁶, 10²⁰, 10²⁴
U  =   3,    5,   10,   17,   31
d  =   3,    5,    7,   11,   17        (the argmax)
```

The maximiser is always a prime just below `U`, and `U` grows with `n`.  So the growth of the
**maximum** is partly the growth of the *range of `d` where the value is large*, not growth at a
fixed `d`.

Measuring at **fixed** `d` gives non-monotone data (`fibre_fixed.py`):

| `n` | `U` | `d=1` | `d=2` | `d=3` | `d=5` | `d=7` | `d=11` | `d=17` |
|---|---|---|---|---|---|---|---|---|
| 10⁸ | 3 | −0.5748 | 1.1269 | 1.6904 | −1.3166 | −1.2607 | −1.1762 | −1.2000 |
| 10¹² | 5 | 0.2155 | 2.9349 | 3.8010 | 4.1852 | −0.8483 | −0.8544 | −0.8789 |
| 10¹⁶ | 10 | −0.6693 | 1.0213 | 1.7405 | 2.1855 | 5.5063 | −1.4526 | −1.4117 |
| 10²⁰ | 17 | −0.0198 | 1.4220 | 1.7361 | 1.0046 | 3.7675 | 8.0138 | 7.8645 |
| 10²⁴ | 31 | 0.6855 | 1.8446 | 2.4672 | 3.4320 | 1.9988 | 5.4113 | 10.5539 |

No column is monotone.  The `d = 2` column — 1.13, 2.93, 1.02, 1.42, 1.84 — is exactly the sequence
the review quotes.  So **finite increasing maxima do not prove unboundedness**, and the data do not
establish asymptotic growth at fixed `d`.

**Corrected conclusion:** the proposed `n`-independent fibre bound is *doubtful and requires
investigation*, but it is **not refuted**.

### 207.2 Two further overclaims withdrawn

* "`the correct statement is C = Θ(log n)`" — **observed heuristic**, not an asymptotic result.
* "`the true |θ_q| is O(1)`" — likewise an observation over `n ≤ 10²⁴`, not a theorem.

### 207.3 The exponent in M206 §206.4

M206 wrote `Σ_{q≤R} qφ(q)|θ_q|² ≤ C²·C_ε·R^{1+ε}` from `|θ_q| ≤ C·τ(q)²/φ(q)`, using
`q/φ(q) ≤ C_ε q^ε`.  The review gives `R^{2+ε}`, which drops that step and uses only `φ(q) ≥ 1`.

**Both are valid upper bounds; M206's is the sharper one asymptotically.**  Measuring
`S(R) = Σ_{q≤R} q τ(q)⁴/φ(q)`:

| `R` | 100 | 1000 | 10⁴ | 10⁵ | 2·10⁵ |
|---|---|---|---|---|---|
| `log S/log R` | 2.90 | 2.60 | 2.40 | 2.26 | 2.22 |
| crude `Σ q τ⁴`, `log/log` | 3.58 | 3.36 | 3.21 | 3.10 | 3.07 |

`log S/log R` is decreasing steadily toward 1, consistent with
`S = R·(log R)^{15}·log log R` (the average order of `τ⁴` is `(log n)^{15}`), i.e. `S = R^{1+o(1)}`.
So M206's `R^{1+ε}` is asymptotically correct, while the review's `R^{2+ε}` is a valid weaker bound
and is **closer to the effective behaviour at the `R = O(log n)` actually used** (where the measured
exponent is ≈ 2.2–2.9).

The conclusion is unchanged either way: with `C = Θ(log n)` the model energy is
`n·(log n)^{2+ε}` (M206) or `n·(log n)^{3+ε}` (review), and both fail M185's `o((log n)²)`.

### 207.4 The "`O(1/log U)` is genuinely needed" claim is withdrawn

M206 asserted that `Σ_{e≤U} μ(e)·gcd(e,d)/e = O(1/log U)` is "genuinely needed".  That is **not
proved**, and the measurement does not support it: `S₁(d) = Σ_{e≤U} μ(e)·gcd(e,d)/e` stays
`O(1)` — e.g. at `n = 10²⁴`, `S₁(1) = −0.063`, `S₁(2) = −0.174`, `S₁(17) = −1.004`, while
`log U = 3.43`; so `S₁·log U` is *not* constant.

More importantly, the review's structural point stands: `abs_sum_moebius_div_log_coprime_le` bounds
the **combined** logarithmically weighted sum by a constant, and that can control the complete
hyperbola expression directly — including the cancellation between its `log x` and `log e` parts.
No separate `O(1/log U)` estimate for the gcd-weighted *bare* sum is required by that argument.

M206's inference "the `log(B/U)` multiplies the whole Möbius sum, so it must be killed" was too
quick: it treated `H(⌊B/L⌋) ≈ log(B/L) + γ` as if the `log(B/L)` factored out, but
`log(B/L) = log B − log d − log e + log gcd(d,e)` mixes the `log B` and `log e` parts inside the
sum, which is precisely what the log-weighted theorem controls.

### 207.5 The route remains open

The exact starting point is unchanged:

```text
T_n(d)  =  −Σ_{e ≤ U}  μ(e)/lcm(d,e) · H(⌊B/lcm(d,e)⌋)
```

For the relevant range `d ≤ q ≤ R` one has `lcm(d,e) ≤ dU ≪ B` eventually, so the harmonic
approximation applies **uniformly**.  Expanding `1/lcm(d,e) = gcd(d,e)/(de)` and then
`gcd(d,e) = Σ_{k | gcd(d,e)} φ(k)` produces precisely the coprime logarithmic sums bounded by the
inlined fragment.

**Recommendation (unchanged from the review):** do not abandon the fixed-`A` fibre/triangle route.
The next decisive step is the exact hyperbola derivation followed by the gcd/coprime decomposition.
That computation — not the finite maxima — determines whether a uniform fibre bound holds.

M205 remains a solid formal milestone: the Ramanujan/divisor-fibre identity is unconditional and
numerically confirmed to 1e-15.

## Milestone 208: the exact hyperbola formula for the divisor fibre

The decisive step M207's review called for: the exact hyperbola derivation, with **no logarithms
and no error bounds**.

### 208.1 What is proved

```lean
theorem sum_Icc_one_div_eq_harmonic (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (j : ℝ)) = (harmonic m : ℝ)

theorem sum_Icc_filter_dvd_eq_harmonic {B L : ℕ} (hL : 0 < L) :
    (∑ a ∈ (Finset.Icc 1 B).filter (fun a => L ∣ a), (1 : ℝ) / (a : ℝ)) =
      (1 / (L : ℝ)) * (harmonic (B / L) : ℝ)

theorem sum_Icc_filter_dvd_eq_harmonic_sub {U B L : ℕ} (hL : 0 < L) (hUB : U ≤ B) :
    (∑ a ∈ (Finset.Icc (U + 1) B).filter (fun a => L ∣ a), (1 : ℝ) / (a : ℝ)) =
      (1 / (L : ℝ)) * ((harmonic (B / L) : ℝ) - (harmonic (U / L) : ℝ))

theorem dilatedModelTailFibre_eq_hyperbola (n d : ℕ) (hd : 0 < d) (hn : 1 ≤ n)
    (hU : 2 ≤ cutoffU n) :
    dilatedModelTailFibre n d =
      - ∑ e ∈ Finset.Icc 1 (cutoffU n),
          (μ e : ℝ) / (Nat.lcm d e : ℝ) *
            ((harmonic (lowCut n / Nat.lcm d e) : ℝ) -
              (harmonic (cutoffU n / Nat.lcm d e) : ℝ))
```

with `U = cutoffU n`, `B = lowCut n`, `L = lcm(d,e)`.  **Exact, with no correction term.**

The three derivation steps are separate declarations — `sum_fibre_weight_eq` (the weight rewrite),
`sum_fibre_swap_eq` (the divisibility interchange), `sum_fibre_harmonic_eq` (the inner multiple sum)
— plus `cutoffU_le_lowCut`.

### 208.2 One correction to the review's target

The review's stated goal was the `[1,B]` form

```text
T_n(d)  =  −Σ_{e ≤ U}  μ(e)/lcm(d,e) · H(⌊B/lcm(d,e)⌋)
```

**That form is off by exactly `1` at `d = 1`.**  The reason: `lowMoebiusWeight_eq_neg_small`
requires `1 < a`, and at `a = 1` we have `lowMoebiusWeight U 1 = 0` while
`−Σ_{e|1, e≤U} μ(e) = −μ(1) = −1`.  So extending the `a`-sum to `[1,B]` and *then* rewriting is
wrong at the single point `a = 1`, which contributes precisely when `d ∣ 1`, i.e. `d = 1`.

Numerically confirmed at `n = 10¹⁶` (`U = 10`, `B = 10⁴`): the `[1,B]` form gives
`−1.6692819342` for `d = 1` where `T_n(1) = −0.6692819342` — a difference of exactly `1` — and is
exact for `d ≥ 2`.  The `(U,B]` form proved here needs no correction and is exact for every
`d > 0`.

The `(U,B]` form is also the better one for the downstream step: it makes the `(U,B]` structure
explicit, and `H(⌊B/L⌋) − H(⌊U/L⌋)` is where the harmonic approximation enters.

### 208.3 Numerical verification

At `n = 10¹⁶`, `U = 10`, `B = 10⁴`, the Lean statement's right-hand side matches `T_n(d)` computed
directly from `lowMoebiusWeight`:

| `d` | `T_n(d)` | `−Σ_{e≤U} μ(e)/L·(H(⌊B/L⌋)−H(⌊U/L⌋))` | diff |
|---|---|---|---|
| 1 | −0.6692819342 | −0.6692819342 | 4.4e-15 |
| 2 | 0.5106284817 | 0.5106284817 | 0.0 |
| 7 | 0.7866188496 | 0.7866188496 | 1.8e-15 |
| 17 | −0.0830437465 | −0.0830437465 | 1.4e-16 |

### 208.4 Landmines

* **`omega` cannot handle natural division or multiplication.**  For `1 ≤ a / L` use
  `Nat.div_pos` then `omega`; for injectivity use a `calc` with `Nat.div_mul_cancel`; for
  `1 ≤ b * L` use `Nat.mul_pos` then `omega`.
* **The `sum_nbij` injectivity hypothesis arrives unreduced** as
  `h : (fun a => a / L) a₁ = (fun a => a / L) a₂`, so `rw [h]` fails.  Use
  `rw [show a₁ / L = a₂ / L from h]`.
* **The cast `(a / L : ℝ)` is ambiguous.**  Writing `(a : ℝ) = (a / L : ℝ) * (L : ℝ)` elaborates
  the division in `ℝ`, not in `ℕ`.  Write `((a / L : ℕ) : ℝ)`.
* **`Finset.sum_filter` takes `s` implicitly**, so it is `Finset.sum_filter _ _`, not `_ _ _`.
* **`sum_Icc_filter_dvd_eq_harmonic_sub`:** `rw [hsplit, …]` fails because the goal is the `(U,B]`
  sum while `hsplit` concerns the `[1,B]` filter.  Instantiate `sum_Icc_filter_dvd_eq_harmonic`
  twice and rewrite the resulting identity instead.
* **The assembled theorem exceeded the 4 000 000-heartbeat budget** as a single declaration with a
  `calc` and `set U := …`.  Splitting into the three step lemmas and finishing with
  `unfold; rw [a, b, c]` is cheap.  Same lesson as M193/M194/M196/M198.

### 208.5 What is next

The hyperbola expression is now exact.  The remaining steps, in order:

1. The harmonic approximation `H(m) = log m + γ + O(1/m)` on the relevant range, uniformly in
   `L = lcm(d,e)` — for `d ≤ q ≤ R` one has `L ≤ dU ≪ B` eventually.
2. The gcd/coprime decomposition: `1/lcm(d,e) = gcd(d,e)/(de)` and
   `gcd(d,e) = Σ_{k | gcd(d,e)} φ(k)`, which turns the sum into precisely the coprime logarithmic
   sums bounded by the inlined fragment's `abs_sum_moebius_div_log_coprime_le`.
3. Whether that yields a uniform fibre bound `|T_n(d)| ≤ C·τ(d)^A/d` with `C` independent of `n` —
   the question M206 raised and M207 correctly left open.

Still open and unaffected: `hlarge`, `hmain`, and M188's stale
`annulus_energy_le_coherent_two_sided_note` placeholder.

## Milestone 209: the exact decomposition, and the residual that carries `log(B/U)`

Steps 2–3 of the review's plan, done as an **exact** decomposition and then inspected for the
residual, as the review asked.  Script: `fibre_decompose.py`.

### 209.1 The exact decomposition (verified to 1e-16)

With `L = lcm(d,e)`, `1/lcm(d,e) = gcd(d,e)/(de)`, `gcd(d,e) = Σ_{r | gcd(d,e)} φ(r)`, and `e = r f`:

```text
F(d)  :=  −Σ_{e ≤ U}  μ(e)/lcm(d,e) · log(B/lcm(d,e))
       =  −(1/d) Σ_{r | d}  (φ(r)μ(r)/r) · [ log(Br/(dU))·M_r  +  L_r  +  G_r ]

M_r  =  Σ_{f ≤ U/r, (f,r)=1}  μ(f)/f                    (bare)
L_r  =  Σ_{f ≤ U/r, (f,r)=1}  μ(f)/f · log((U/r)/f)     (log-weighted)
G_r  =  Σ_{f ≤ U/r, (f,r)=1}  μ(f)/f · log gcd(d/r, f)
```

Verified at `n = 10¹⁶` (`U = 10`, `B = 10⁴`) for `d = 1,2,3,5,7,11,13,17,19,23` — **differences
≤ 6.7e-16**, i.e. exact.

**`G_r` is a term the review's step 3 omits.**  It is there because
`lcm(d, r f) = d·f / gcd(d/r, f)`, **not** `d·f`: the review's "lcm(d,e) = d·f" needs
`gcd(d/r,f) = 1`, which is not automatic.  `G_r` vanishes exactly when `d/r` shares no prime with
any squarefree `f ≤ U/r` — e.g. for `d` prime with `d > U/2`, or for `d = 1`.

### 209.2 The residual that carries `log(B/U)`

For `d > U/2` we have `⌊U/d⌋ = 1`, hence `M_d(1) = μ(1)/1 = 1`, `L_d(1) = 0` and `G_d(1) = 0`.
So the `r = d` summand of `F(d)` is **exactly**

```text
−(φ(d)·μ(d)/d²) · log(B/U)
```

which is `Θ(log n / d)`.  No finite-maximum inference is involved: this is a single exact summand.

| `n` | `U` | `B` | `d` | `r = d` summand | `F(d)` total | `\|F\|·d/τ` | `(1/2)·log(B/U)` |
|---|---|---|---|---|---|---|---|
| 10¹² | 5 | 10³ | 3 | 1.177404 | 1.132646 | 1.69897 | 2.64916 |
| 10¹⁶ | 10 | 10⁴ | 7 | 0.845848 | 0.723374 | 2.53181 | 3.45388 |
| 10²⁰ | 17 | 10⁵ | 11 | 0.717332 | 0.680931 | 3.74512 | 4.33986 |
| 10²⁴ | 31 | 10⁶ | 17 | 0.574756 | 0.586732 | 4.98722 | 5.19076 |

The `r = d` summand accounts for ~96 % of `F(d)`, and `|F(d)|·d/τ(d)` tracks `(1/2)·log(B/U)`.

So **`|F(d)| ≤ C·τ(d)/d` with `C` independent of `n` is false for unrestricted `d`** — and this
time not by inference from maxima, but from one exact summand.

### 209.3 But the obstruction is outside the range that matters

The fibres needed for `θ_q` have `d ≤ q ≤ R = longModulusCutoff n ≈ (3/4)·log₂ n`.  The
obstruction lives at `d ∈ (U/2, U]`, and:

| `n` | `U = ⌊n^{1/16}⌋` | `R ≈ (3/4)log₂ n` | |
|---|---|---|---|
| 10¹⁶ | 10 | 39.9 | `U < R` |
| 10²⁰ | 17 | 49.8 | `U < R` |
| 10²⁴ | 31 | 59.8 | `U < R` |
| 10³⁰ | 74 | 74.7 | `U > R` |
| 10³⁴ | 133 | 84.7 | `U > R` |
| 10⁴⁰ | 316 | 99.7 | `U > R` |

So the obstruction range sits **inside** `d ≤ R` for `n ≲ 10³⁰` and **outside** it for
`n ≳ 10³⁰`.  The route is therefore *not* refuted in the regime that matters — but it is not
proved either, and the reason is 209.4.

### 209.4 What the `d ≤ R` regime actually needs

For `d ≤ R ≪ U/2`, `⌊U/d⌋ ≥ U/R → ∞`, so `M_d(⌊U/d⌋)` is a genuine sum and the `r = d` term is

```text
−(φ(d)μ(d)/d²) · log(B/U) · M_d(⌊U/d⌋)
```

Bounding this by `O(τ(d)/d)` requires

```text
|M_r(x)|  =  O(1/log x)
```

because `log(B/U) / log(U/d) → 3` (`log(B/U) = (3/16)log n`, `log(U/d) ≈ (1/16)log n`).
**The inlined fragment supplies only `|M_r(x)| ≤ 1`** (`abs_sum_moebius_div_coprime_le_one`), which
gives `O(log n)`, not `O(1)`.

So the decisive computation does **not** close with the fragment as it stands.  It needs a
**quantitative** coprime Möbius bound — `|M_r(x)| ≤ C/log x` — which is a genuine strengthening
(strictly stronger than the qualitative PNT the port already has, and not among the inlined
fragment's results).  `L_r` *is* covered: `abs_sum_moebius_div_log_coprime_le` bounds it by
`r/φ(r) + 2.67`, contributing at most `3.67·τ(d)/d` with no `n`-dependence.  `G_r` needs a separate
bound; crudely `|G_r| ≤ log(d/r)·Σ_{f ≤ U/r} 1/f ≈ log d · log(U/r)`, which for `d ≤ R` is
`O(log log n)` — so it also needs work, or cancellation.

### 209.5 Summary of the arithmetic

| term | bound available | `n`-dependence for `d ≤ R` |
|---|---|---|
| `L_r` | `r/φ(r) + 2.67` (fragment) | **none** — contributes `≤ 3.67 τ(d)/d` |
| `log(Br/(dU))·M_r` | `\|M_r\| ≤ 1` (fragment) | `Θ(log n)`; needs `\|M_r(x)\| = O(1/log x)` |
| `G_r` | none in the fragment | `O(log d · log(U/r))`; needs work |
| harmonic error | `1/m` (fragment's `harmonic_err`) | `O(U/B) → 0`, negligible ✓ |

The harmonic approximation step itself is fine: `harmonic_err` gives
`|H(M) − log y − γ| ≤ 1/M`, and with `M = ⌊B/L⌋` and `L ≤ R·U ≪ B` the error sums to `O(U/B)`.
That part of the review's step 2 is confirmed.

### 209.6 Recommendation

1. The fibre bound is **false for unrestricted `d`** (209.2) — but that range is irrelevant.
2. For `d ≤ R` the route survives, and `L_r` is already handled.
3. The gap is a **quantitative coprime Möbius bound** `|M_r(x)| ≤ C/log x`, plus a bound for `G_r`.
   The first is a real analytic input, not bookkeeping; it is not in the inlined fragment.
4. Before investing in Lean for the `d ≤ R` estimate, settle (3): either find a quantitative
   coprime Möbius bound in the checkout (the Ramaré material in `Conjectures/Cuts/Task*.lean` is the
   obvious candidate, and it is currently inadmissible under the 16-module cap), or record the
   fibre estimate as conditional on it.

M205 and M208 stand unchanged: the Ramanujan/divisor-fibre identity and the exact hyperbola formula
are both unconditional.

## Milestone 210: the direct-gcd decomposition with no `G_r`, and the unconditional bound

Steps 1 and 2 of the three-step plan.  **Step 3 is blocked**; see §210.3.

### 210.1 Step 1 — the direct-gcd decomposition, `G_r`-free (proved)

```lean
def dilatedModelTailFibreSum (n d : ℕ) : ℝ :=
  ∑ e ∈ Finset.Icc 1 (cutoffU n), (μ e : ℝ) / (Nat.lcm d e : ℝ)

def coprimeMoebiusHarmonicSum (r x : ℕ) : ℝ :=
  ∑ f ∈ (Finset.Icc 1 x).filter (fun f => f.Coprime r), (μ f : ℝ) / (f : ℝ)

theorem dilatedModelTailFibreSum_eq_gcd_sum (n d : ℕ) (hd : 0 < d) :
    dilatedModelTailFibreSum n d =
      (1 / (d : ℝ)) * ∑ r ∈ d.divisors,
        ((Nat.totient r : ℝ) * (μ r : ℝ) / (r : ℝ)) *
          coprimeMoebiusHarmonicSum r (cutoffU n / r)
```

**Exact, and with no logarithm anywhere** — so the
`G_r = Σ_{f ≤ U/r, (f,r)=1} μ(f)/f · log gcd(d/r, f)` term of M209 cannot appear.  The route:

1. `1/lcm(d,e) = gcd(d,e)/(d·e)` — `Nat.lcm_mul_gcd`.
2. `gcd(d,e) = Σ_{r | gcd(d,e)} φ(r)` — `Nat.sum_totient`.
3. Interchange `r | d` and `r | e` — `Nat.dvd_gcd_iff`, `Finset.sum_comm`.
4. Reindex `e = r f` — `Finset.sum_nbij`.
5. `μ(rf) = μ(r)μ(f)` for `(f,r) = 1`, and `0` otherwise —
   `isMultiplicative_moebius.map_mul_of_coprime` and `moebius_eq_zero_of_not_squarefree`.

Supporting declarations, each with its own heartbeat budget: `one_div_lcm_eq_gcd_div_mul`,
`gcd_eq_sum_totient_divisors`, `sum_filter_dvd_eq_div_mul_sum`, `sum_moebius_mul_eq_coprime`.

### 210.2 Step 2 of the plan — the unconditional bound (proved)

```lean
theorem abs_dilatedModelTailFibreSum_le (n d : ℕ) (hd : 0 < d) :
    |dilatedModelTailFibreSum n d| ≤ (d.divisors.card : ℝ) / (d : ℝ)
```

from `|M_r(x)| ≤ 1` — `TernaryGoldbach.Prelim.abs_sum_moebius_div_coprime_le_one`, from the
fragment inlined in M203 — plus `φ(r) ≤ r` and `|μ(r)| ≤ 1`.

Numerically (`fibre_decompose.py`, `n = 10¹⁶…10²⁴`): `T_n(d) = −log(B/U)·S_n(d) + residual` with
`|residual| ≤ 0.15`, and `|S_n(d)|·d/τ(d) ≤ 0.50` — bounded, `n`-independent.

### 210.3 Step 2 of the plan (the quantitative `M_d` bound) is blocked — and so is step 3

The checkout has only:

| lemma | statement | where |
|---|---|---|
| `abs_sum_moebius_div_le` | `\|Σ_{d ≤ x} μ(d)/d\| ≤ 2` | `ChenCoprimeShiftProducts`, `FixedModulusZeroClassSquare`, several Cuts tasks |
| `abs_sum_moebius_log_le` | `\|Σ_{d ≤ x} μ(d)/d·log(x/d)\| ≤ 5` | same |
| `abs_sum_moebius_div_coprime_le_one` | `\|Σ_{n ≤ x,(n,q)=1} μ(n)/n\| ≤ 1` | the inlined fragment |

All are `O(1)`, and all are proved by an **elementary** argument needing no prime number theorem.
The rate `|M_r(x)| ≤ C/log x` that would remove the `log(B/U)` factor is **not among them**: it
requires a quantitative PNT (e.g. `M(x) = O(x/log² x)`), which the port's PNT does not supply.

So the fibre estimate currently available is

```text
|T_n(d)|  ≤  log(B/U)·τ(d)/d + O(1) ,        i.e.  C = Θ(log n)
```

which matches M206/M209's measurement and is **not** `|T_n(d)| ≤ C·τ(d)/d` with `C` independent of
`n`.  The `O(1/log x)` rate is the single missing analytic input.

### 210.4 Landmines

* **`Finset.sum_nbij`'s last goal** needs both the Möbius term and the cast denominator
  re-expressed.  Doing it with `rw` on a *natural* equality rewrites the `e` inside `e / r` as well,
  producing `μ (r * (r * (e / r) / r))`.  Build the term equalities with `congrArg` and `rw` those.
* **`Squarefree`** is `∀ x, x * x ∣ r → IsUnit x`, so `¬Squarefree` is proved by exhibiting
  `f.gcd r` and using `Nat.isUnit_iff`.  There is no `Nat.not_squarefree_iff`.
* **`abs_sum_moebius_div_coprime_le_one` lives in `TernaryGoldbach.Prelim`**, so it needs the full
  name from `B1B1Port`; the goal also needs `Finset.sum_filter` before it matches.
* **`rw [hm, hc]` closed the `sum_nbij` goal outright**, so a following `ring` errors
  "No goals to be solved" — the recurring landmine.
* In `h3`, `Finset.mul_sum` must come **after** `← Finset.sum_filter`, or it distributes to
  `φ * (μ/e)` instead of `φ * μ / e`.

### 210.5 What is next

The `G_r`-free decomposition and the unconditional `|S_n(d)| ≤ τ(d)/d` are in place.  To finish the
fibre estimate one needs `|M_r(x)| ≤ C/log x`, which is **not in the checkout**.  Options:

1. Find a quantitative coprime Möbius bound somewhere in the repo.  The Ramaré material in
   `Conjectures/Cuts/Task*.lean` is the obvious candidate, but it is currently inadmissible under
   the 16-module cap, and `abs_sum_moebius_div_log_coprime_le_sharp` needs `PlattGRH`.
2. Record the fibre estimate as **conditional** on `|M_r(x)| ≤ C/log x`, and continue with step 4 of
   the route (feeding the weak `O_ε(R^{2+ε})` growth into M185).

Still open and unaffected: `hlarge`, `hmain`, and M188's stale
`annulus_energy_le_coherent_two_sided_note` placeholder.

## Milestone 211: the explicit Ramaré interface

`CoprimeMoebiusLogBound` packages the exact conclusion of the migrated
`TernaryGoldbach.Prelim.abs_sum_moebius_div_coprime_le_log`.  It is an explicit hypothesis, not a
new axiom or a silently discharged premise.  The adapter
`abs_coprimeMoebiusHarmonicSum_le_log_self` proves

```text
|M_r(x)| ≤ 5.6·(r/φ(r))/log x       for 1 ≤ r, r < x, r² ≤ x
```

from that hypothesis.  The source premise is `Fact TernaryGoldbach.RamareMoebius`; its proof lives
in the non-importable RSBounds source tree, so no unconditional discharge is claimed.

## Milestone 212: conditional step 4

The complete downstream assembly is now proved.  An eventual fibre bound
`|T_n(d)| ≤ C·τ(d)/d` for `d ≤ R` gives:

* `‖θ_q‖ ≤ C·τ(q)²/φ(q)`;
* the signed second moment is at most `K·R^(5/2)`;
* the skirt model energy has growth `n·(R^(3/2)+1)`, which is `n·o(log²n)`;
* M185 yields `EvenSmall deepIntegral` from `hlarge`, `hmain`, and that fibre hypothesis.

This is a conditional capstone, not a claim that the fibre estimate has been proved.

## Milestone 213: the harmonic residual

The harmonic difference in M208 is now approximated by `log(B/U)`, with Euler's constants
cancelled exactly.  The residual is eventually bounded by a fixed constant for every
`d ≤ longModulusCutoff n`.  All proofs compile with only the standard Mathlib axioms.

The additive-constant form is not yet sufficient for M212's fibre hypothesis.  The remaining
harmonic task is to strengthen it to a `1/d`-type bound up to a fixed logarithmic or divisor power;
the quantitative Möbius hypothesis of M211 is tracked separately.

## Milestone 214: the quantitative bare-fibre estimate

Under `CoprimeMoebiusLogBound`, the logarithmic part of the fibre now has the proved eventual bound

```text
|log(B/U)·S_n(d)| ≤ 44.8·τ(d)/d       for 1 ≤ d ≤ R.
```

The proof uses M210's exact gcd expansion and M211's adapter.  The eventual range `R³ ≤ U`
discharges the adapter's `r < U/r` and `r² ≤ U/r` hypotheses for every `r | d`; the common
logarithmic denominator is `log(U/(2R))`, and the final logarithm ratio is eventually at most `8`.
The constant `44.8 = 5.6·8` is independent of `n` and `d`.

This still does not prove M212's fibre hypothesis: M213's additive harmonic residual must also be
shown to decay in `d`.  The Ramaré premise remains explicit throughout.

## Milestone 215: strong harmonic-residual decay

The residual is now eventually bounded as

```text
|T_n(d) + log(B/U)·S_n(d)| ≤ 8·τ(d)·(1+log d)²/d
```

for `d ≤ longModulusCutoff n`.  After multiplication by `d`, the previous additive `O(d)` loss is
gone.

The main new exact ingredient is the truncated lcm–Möbius identity: for `d > 1`, the signed sum
over `lcm(d,e) ≤ N` vanishes.  Reindexing squarefree `e` by `e = g f`, with `g | d` and `(f,d)=1`,
factors the sum through `Σ_{g|d} μ(g) = 0`.  Finite telescoping disposes of the logarithmic version,
and harmonic expansion disposes of the harmonic version.  The `d = 1` and lower-floor-zero bands
are estimated separately.

Together, M214 and M215 give the fibre bound up to the fixed factor `(1+log d)²`; that factor must
remain visible in the final step-4 assembly until it is absorbed by a small fixed power of `q`.

## Milestone 216: the completed signed-fibre chain

M214 and M215 combine by the triangle inequality into

```text
|T_n(d)| ≤ 52.8·τ(d)·(1+log d)²/d.
```

The quadratic logarithm is bounded by `289·d^(1/8)`, giving the looser constant `16000` in the
resulting fibre envelope.  M205 then gives

```text
‖θ_q‖ ≤ 16000·τ(q)²·q^(1/8)/φ(q).
```

After the divisor estimate `τ(q)^4 ≤ C₀q^(1/2)`, each signed second-moment summand is bounded by a
fixed multiple of `q^(7/4)`.  The signed sum is therefore `O(R^(11/4))`, and M198's `n/R` scaling
leaves model growth

```text
n·(R^(7/4)+1) = n·o(log²n).
```

The final theorem is

```lean
theorem FinalChain.evenSmall_deepIntegral_of_coprimeMoebiusLogBound
    (h : CoprimeMoebiusLogBound)
    (hlarge : LargeMajorArcDiscrepancy dilatedPrimeModel longModulusCutoff)
    (hmain : ModelMainTerm dilatedPrimeModel) :
    EvenSmall deepIntegral
```

There is no separate fibre hypothesis.  The quantitative Möbius premise remains explicit, and
`hlarge`/`hmain` remain the unrelated open parent inputs.  The sharp `O(R)` `hsigned` was not needed.

## Milestone 217: the RSBounds port discharges `CoprimeMoebiusLogBound` locally

The original Ramaré/RSBounds route is now **mathematically and locally formally valid**.  The
Mathlib-4.36 source transplant is on `fuck-tecent/RSBounds`, branch `port/mathlib-4.36`, at commit
[`8b57feaa8749c6008cf984e506ee160a32a3c1e2`](https://github.com/fuck-tecent/RSBounds/tree/port/mathlib-4.36).
The source checkout is `/mnt/ramdisk/rsbounds-port`; the adapter-style build workspace is
`/mnt/ramdisk/rsbounds-work`.

### 217.1 Verified toolchain and dependency scope

The build workspace uses Lean **4.36.0** (compiler `611c117b…`) and the project Mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.  The port covers the full closure needed by
`RSBounds.Moebius003.Complete`; the unrelated full-root Helfgott appendix files are outside this
closure and are not needed here.

The verified discharge chain is exactly the original one:

```text
Main (GRH/RH)
  → TernaryGoldbach.finiteRH_rs75
  → Moebius003.ramareMoebius_of_finiteRH
  → Fact TernaryGoldbach.RamareMoebius
  → TernaryGoldbach.Prelim.abs_sum_moebius_div_coprime_le_log
  → CoprimeMoebiusLogBound.
```

Both `GRHDischarge.lean` and `CoprimeDischarge.lean` compile in the 4.36 workspace.  The exported
theorem is

```lean
CoprimeMoebiusDischarge.coprimeMoebiusLogBound :
  ∀ {x : ℝ} {q : ℕ}, 1 ≤ q → (q : ℝ) < x →
    |∑ n ∈ Icc 1 ⌊x⌋₊, (if n.Coprime q then (μ n : ℝ) / n else 0)| ≤
      2.8 * (q / Nat.totient q) / Real.log (x / q)
```

which is definitionally the proposition packaged as `CoprimeMoebiusLogBound` in M211.

### 217.2 Independent axiom audit

A fresh `#print axioms` audit of all four links reports only

```text
[propext, Classical.choice, Quot.sound]
```

for each of:

* `CoprimeMoebiusDischarge.coprimeMoebiusLogBound`;
* `Moebius003.ramareMoebius_of_finiteRH`;
* `TernaryGoldbach.Prelim.abs_sum_moebius_div_coprime_le_log`;
* `TernaryGoldbach.finiteRH_rs75`.

There is no `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`.  The kernel-checked Möbius
certificates therefore introduce no additional logical premise beyond the standard Mathlib axioms.

### 217.3 What remains before a judged proof

This is a **local proof**, not yet a production-importable platform result:

* The port branch's own `lean-toolchain` and `lake-manifest.json` still advertise 4.35; the 4.36
  workspace overrides them.  Update those branch pins for a self-contained checkout.
* RSBounds and the required TernaryGoldbach closure are not yet in the platform's trusted snapshot.
  Package the pinned port and update the accepted dependency/import snapshot before a judged PR.
* `b1b1_port.lean` still takes `CoprimeMoebiusLogBound` as an explicit argument.  After integration,
  M216 can discharge it directly with `CoprimeMoebiusDischarge.coprimeMoebiusLogBound`; no change to
  the signed-fibre or model-growth proof is needed.

The alternative `UMob.mert_bound` route is consequently unnecessary for the present goal.  Once the
packaging is complete, the skirt contributes no further open input; `hlarge` and `hmain` remain the
unrelated parent inputs.

## Milestone 218: `CoprimeMoebiusLogBound` discharged inside the port

M217 verified the chain in a separate workspace.  This milestone brings it **inside**
`b1b1_port.lean`, so the skirt's last hypothesis is discharged rather than assumed.

### 218.1 The three new declarations

```lean
theorem finiteRH_rs75 : TernaryGoldbach.RSBounds.Goals.FiniteRH 1894438.5122
theorem coprimeMoebiusLogBound : CoprimeMoebiusLogBound
theorem evenSmall_deepIntegral_of_ramare
    (hlarge : LargeMajorArcDiscrepancy dilatedPrimeModel longModulusCutoff)
    (hmain : ModelMainTerm dilatedPrimeModel) :
    EvenSmall deepIntegral
```

The chain is M217's, unchanged:

```text
Main (GRH/RH, unconditional)
  → finiteRH_rs75                       (FiniteRH 1894438.5122)
  → ramareMoebius_of_finiteRH           (Ramaré's bound; MoebiusCert kernel-checked tables)
  → Fact TernaryGoldbach.RamareMoebius
  → abs_sum_moebius_div_coprime_le_log
  → CoprimeMoebiusLogBound
```

`finiteRH_rs75` is inlined from the M217 workspace's `GRHDischarge.lean`, which is not a module of
this package.  `evenSmall_deepIntegral_of_ramare` is M216's capstone with `h` supplied — so the
skirt side now contributes **no** open input.  `hlarge` and `hmain` remain, unchanged and
unrelated.

### 218.2 Three new imports, and how to add them without disturbing the pins

```lean
import Main
import TernaryGoldbach.Prelim.LiouvilleBound
import RSBounds.Moebius003.Complete
```

`lake update RSBounds` re-resolves **every** transitive pin (plausible, aesop, Qq, batteries, Cli)
and fails the Mathlib cache — exactly what the repository instructions forbid.  The fix is Lake's
own advice: **put `require mathlib` last** in `lean/lakefile.toml`, so Mathlib's pinned versions
take precedence over the transitive requirements of `TernaryGoldbach` and `RSBounds`.  With that
ordering `lake update` adds only the two new packages and perturbs **zero** existing pins; Mathlib
stays at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

### 218.3 The M203 fragment had to be renamed

M201–M203 inlined `MoebiusCoprime` + `MoebiusLog` + `div_totient_eq_prod` as
`namespace TernaryGoldbach.Prelim` (lines 54–435) *precisely because* `TernaryGoldbach` was not
importable.  Now that `LiouvilleBound` pulls the real `TernaryGoldbach.Prelim` into scope, all 24
fragment declarations collide ("has already been declared").

The fragment's namespace is therefore renamed to `B1B1Port.Prelim`, and the 16 fully-qualified
references outside it are updated.  The port never opens `TernaryGoldbach.Prelim`, so no unqualified
reference changes meaning.  The two references to
`TernaryGoldbach.Prelim.abs_sum_moebius_div_coprime_le_log` correctly keep pointing at the **real**
module — that is M217's target.

Landmine: Lean 4's `namespace A.B` opens a **single** scope named `A.B`; it does not also open `A`.
So `end B1B1Port.Prelim` closes everything, and an extra `end B1B1Port` afterwards errors with
"Unexpected name `B1B1Port` after `end`: The current section is unnamed".

### 218.4 `import Main` perturbs the simp set

Three proofs that had compiled since M98 broke, all on empty-`Ioc` sums.  Isolated in a four-line
file: `∑ x ∈ Ioc 0 0, f x = 0` closes with `simp` *without* `Main`, but reports "`simp` made no
progress" *with* it.  `Main` changes the global simp set, so the fix is to name the lemma:

| site | before | after |
|---|---|---|
| 11382 | `simp` | `simp [Finset.Ioc_self]` |
| 11681 | `simp [hzero]` | `simp [hzero, Finset.Ioc_self]` |
| 12083 | `nlinarith` | `simp only [Finset.Ioc_self, Finset.filter_empty, Finset.sum_empty] at *` then `nlinarith` |

Landmine: the third site is a `linarith`/`nlinarith` failure on a hypothesis, and the hypothesis is
anonymous (`a✝`), so it cannot be named.  `simp only [...] at *` is the safe form — plain `simp at *`
would also touch `hm : ¬1 = 0`.

### 218.5 Scope — what the repo owner still has to do

This is a **local proof**, not yet a judged-proof result:

* `lean/lakefile.toml` requires `RSBounds` at the **absolute path** `/mnt/ramdisk/rsbounds-port`.
  That is not committable.  The Mathlib-4.36 port must be vendored (or the path replaced) before
  this can be committed, let alone judged.
* `TernaryGoldbach` and `RSBounds` are **not** in the platform trusted snapshot, and adding them
  pushes the community-closure count well past the 16-module cap.  Both are maintainer decisions.
* M217's README cites the port commit `8b57feaa`; the port's actual HEAD is `cd72e23` ("Save the
  discharge build harness"), one commit later.  The port worktree is clean.
* The port branch's own `lean-toolchain` still advertises 4.35; the 4.36 workspace overrides it.

### 218.6 Axiom footprint

Unchanged from M217 §217.2 and re-verified: the discharge and every link reports only
`[propext, Classical.choice, Quot.sound]`, with no `sorryAx`, no `Lean.ofReduceBool` and no
`Lean.trustCompiler`.

## Milestone 219: exact bridge audit — B11 `widePart` and B12 `F` against the grouped nonzero discrepancy

Question asked: does the port's grouped nonzero discrepancy contain B11's close-pair `widePart` or
B12's mixed `F` **definitionally**, or through a **genuine Vaughan decomposition**?  Answer: **no
identity for B11; a genuine Vaughan decomposition exists for B12's weight but on the complementary
arc set.**  Neither can supply `hlarge`.  This is a negative result that redirects the route; no
Lean declaration changes.

### 219.1 One component, expanded

`largeActualNonzeroFourierSum n R = ∑ z ≠ 0, actualPairCoeff n z * largeActualModeKernel n R z`
(M86).  Fix one nonzero offset `z`.  The component is

```text
C_z(n,R) = actualPairCoeff n z · largeActualModeKernel n R z

actualPairCoeff n z
  = Σ_{m,m' ∈ range(n+1),  m + m' − n = z}  tauCoeff n m · tauCoeff n m'

tauCoeff n m
  = lowBandCoefficient (cutoffU n) (lowCut n) m
  = Σ_{a | m,  cutoffU n < a ≤ lowCut n,  cutoffU n < m/a}
        lowMoebiusWeight (cutoffU n) a · Λ (m/a)

largeActualModeKernel n R z
  = Σ_{q ∈ (Icc 1 (cutoffB n)).filter (R < q)}  ramanujanPhase q z · wideArcModeKernel n q z

ramanujanPhase q z      = Σ_{a₀ ∈ (range q).filter (Coprime a₀ q)}  phase (z · a₀/q)
wideArcModeKernel n q z = sin(2π z ρ) / (π z),   ρ = cutoffH n / (q · n)      (z ≠ 0)
```

So a component is **(a convolution of `tauCoeff` over the offset hyperplane `m + m' − n = z`)
times (a sum over large moduli `q > R` of Ramanujan phase × single-arc sinc kernel)**.  There is
**no proximity restriction** on `(m, m')` anywhere in it.

### 219.2 The cutoffs coincide exactly

| port | B12 / `DyadicMixedB3ShortStep` | value |
|---|---|---|
| `cutoffU n` | `Ucut n` | `⌊n^{1/16}⌋₊` |
| `lowCut n` | `B1cut n` | `⌊n^{1/4}⌋₊` |
| `cutoffB n` | `B2cut n` | `⌊n^{1/3}⌋₊` |
| `cutoffH n` | `Hcut n` | `256·⌊n^{1/3}⌋₊·(log₂(n+2))²` |
| — | `cutoffL n` (B11) | `⌊n^{1/4}⌋₊` = `lowCut n` |

Hence `wideSet n = wide n (cutoffB n) (cutoffH n)` is **the same wide set** B12 calls
`wide n (B2cut n) (Hcut n)` and B11 reaches as `(deep n)ᶜ`, since
`deep n := (wide n (cutoffB n) (256·cutoffB n·(log₂(n+2))²))ᶜ`.  So the three developments share
one arc set — but they use it in **complementary** ways:

| object | arc set |
|---|---|
| port `deepIntegral` | `(wideSet n)ᶜ` — **minor** |
| B12 `J`, hence `F` | `(wide n (B2cut n) (Hcut n))ᶜ` — **minor** |
| B11 `widePart` | `(deep n)ᶜ = wideSet n` — **wide** |
| port `hlarge` | `shiftedArcSumFilter n (fun q => R < q)` — **large-modulus wide** |

### 219.3 B11's close-pair `widePart`: **no definitional identity**

```text
def widePart (n : ℕ) := arcRows (deep n)ᶜ (edges n (dp n)) (cutoffL n + 1) n
                            (coef n (cutoffU n) (cutoffL n))
def edges (n D : ℕ) := closePairs (Icc 1 n) D
def dp (n : ℕ) := ⌊n^{23/32}⌋₊
```

Same arc set, but three decisive differences:

1. **The close-pair restriction has no counterpart.**  `edges` keeps only pairs with
   `|i − j| ≤ dp n = ⌊n^{23/32}⌋` on the **row indices**.  The port groups by the **sum offset**
   `m + m' − n = z` with no proximity condition at all.  Different groupings; the close-pair
   structure cannot be recovered from `actualPairCoeff` without adding the restriction, which is
   exactly the content one would be trying to borrow.
2. **Type-II vs Type-I weights.**  B11's `coef n U B p a` is indexed by `(p, a)` —
   `short U a · Λ p` with `short U a = Σ_{d | a, d ≤ U} (−μ d)`.  The port's is a Type-I band
   coefficient indexed by `m` alone.
3. **Row cap** `cutoffL n + 1`, absent from the port.

Partial overlap worth recording: for `a > 1`, `short U a = lowMoebiusWeight U a`, because
`Σ_{d | a} μ(d) = 0` gives `Σ_{d | a, d > U} μ(d) = −Σ_{d | a, d ≤ U} μ(d)`.  But that is a
**lemma**, not definitional, and it needs `a > 1` (`lowMoebiusWeight U 1 = 0` while
`short U 1 = −1`).

### 219.4 B12's mixed `F`: a **genuine** Vaughan decomposition — on the complementary arc set

```text
theorem vaughan_identity (n : ℕ) : Lpart n + Rpart n = vonMangoldt
def Lpart (n : ℕ) := logPart n − zetaPart n + smallLambda n
def Rpart (n : ℕ) := (mob − smallMu n) * (vonMangoldt − smallLambda n) * ζ

def band (n lo hi : ℕ) (w : ℕ → ℝ) (m : ℕ) : ℝ :=
  Σ_{a | m,  lo < a ≤ hi,  Ucut n < m/a}  lowMoebiusWeight (Ucut n) a · w (m/a)

def J (n : ℕ) (u v : ℕ → ℝ) : ℂ :=
  ∫ t in 0..1, (wide n (B2cut n) (Hcut n))ᶜ.indicator
    (fun t => plainPolynomial n u t · plainPolynomial n v t · phase (−n·t)) t

def F (n : ℕ) : ℂ :=
  J n (band n (Ucut n) (B1cut n) (Lpart n)) (band n (B1cut n) (B2cut n) vonMangoldt) +
  J n (band n (Ucut n) (B1cut n) (Rpart n)) (band n (B1cut n) (B2cut n) (Lpart n))
```

`vaughan_identity` is **proved** (via `vonMangoldt_mul_zeta` and `coe_moebius_mul_coe_zeta`), so
this is a genuine Vaughan decomposition, not an assumed one.

**And the port's own weight admits the same split.**  `lowBandCoefficient U B m` and B12's `band`
are the same family — with `lo = U`, `hi = B`, `w = Λ`, `Ucut n = U` they are literally the same
sum, and the cutoffs agree (§219.2).  So

```text
tauCoeff n m = band n (cutoffU n) (lowCut n) vonMangoldt m
             = band n (cutoffU n) (lowCut n) (Lpart n) m
             + band n (cutoffU n) (lowCut n) (Rpart n) m
```

by `band_add` and `vaughan_identity`.  B12's `F`'s **first factors are exactly those two terms.**

**But `F` is a minor-arc object.**  `J` integrates over `(wide n (B2cut n) (Hcut n))ᶜ =
(wideSet n)ᶜ`, the same minor set as the port's `deepIntegral`.  `hlarge` is
`largeShiftedArcSum n R = shiftedArcSumFilter n (fun q => R < q)` — large-modulus **wide** arcs.
The sets are complementary, so B12's saving theorem bounds a `deepIntegral`-side quantity and
cannot supply `hlarge`.

### 219.5 Verdict

* **B11 `widePart`: no definitional identity**, and its close-pair restriction is precisely the
  content that would have to be added rather than borrowed.
* **B12 `F`: a genuine Vaughan decomposition exists and applies to the port's `tauCoeff`** — but on
  the **complementary** arc set, so it is a `deepIntegral` tool, not an `hlarge` tool.
* Neither B11 nor B12 is imported by the port, so no in-file definitional identity is possible
  without new imports in any case.

**Route.**  Do not force these minor-arc theorems into `hlarge`.  Continue with the GRH
uniform-progression / dispersion route for `hlarge`; the B12 Vaughan split remains available on the
`deepIntegral` side, where the arc sets do coincide.

## Milestone 220: the energy route is rejected — the dilation-atom count is fatal

Attempted route: feed `SqrtBandGRH.per_denominator_energy_l2` (from
`Conjectures.Goldbach.FrontierSqrtModulusArcBand`) into `largeMajorArcDiscrepancy_of_energy`, which
needs `largeErrorEnergy ≤ δn` for every `δ > 0` and `largeModelEnergy ≤ Cn`.

**Verdict: rejected.**  The geometry is compatible and the per-denominator counting is fine, but the
port's integrand is not a single-denominator error polynomial, so the bound can only be reached
through the dilation atoms — and that costs a `lowCut`-scale factor, landing at `n^{19/12}` instead
of `o(n)`.  No Lean was written: the stop condition is met, and formalising a factor already known
to be fatal would be wasted work.  README-only milestone.

### 220.1 The sharpest statement of the mismatch

`per_denominator_energy_l2` bounds, for one denominator `q`,

```text
Σ_{a : ZMod q} ∫_{-r_q}^{r_q} ‖poly (n+1) (errorCoeff a) β‖² dβ  ≤  C · H · (log n)⁴
```

and by `GoldbachGRHAnalytic.shifted_error_eq` that integrand is

```text
poly (n+1) (errorCoeff a) β = primeSum n (a/q + β) − additiveModel q a · kernel n β
```

— the **full prime sum** error.  The engine's own `sqrt_cell_l2` uses exactly this match.

The port's `largeErrorEnergy` integrand is `plainPolynomial n (tauCoeff n) (a/q + β) − model n q a β`
with

```text
tauCoeff n m = lowBandCoefficient (cutoffU n) (lowCut n) m
             = Σ_{a | m,  U < a ≤ lowCut n,  U < m/a}  lowMoebiusWeight U a · Λ (m/a)
```

**For `m = p` prime the filter is empty.**  `p.divisors = {1, p}`; `a = 1` fails `U < a` because
`U = ⌊n^{1/16}⌋₊ ≥ 1`, and `a = p` fails `U < m/a = 1` for the same reason.  Hence

```text
tauCoeff n p = 0   for every prime p,     while   primeWeight p = log p
```

The two objects are not merely unaligned — they are different objects.  No prime-sum GRH error
estimate applies to `S_{τ₁}` directly.

I also checked whether the engine has a variant that absorbs the atom sum:
`FrontierSqrtModulusArcBand.lean` contains **zero** occurrences of `lowMoebiusWeight`,
`lowBandCoefficient`, `tauCoeff`, `dilatedModulus`, or `plainPolynomial`.  There is none.

### 220.2 The only available bridge goes through dilation atoms

The port's `plainPolynomial_tauCoeff_dilated` is the "full dilation bridge for `S_{τ₁}`":

```text
plainPolynomial n (tauCoeff n) t
  = Σ_{a' ∈ Icc (cutoffU n + 1) (lowCut n)} lowMoebiusWeight U a' ·
        (primeSum (n/a') (a' t) − primeSum U (a' t))
    + (prime-power correction)
```

— a sum over `lowCut n − cutoffU n ≈ n^{1/4}` atoms, **each at its own modulus**
`dilatedModulus q a' = q / gcd(a', q)`.

**The geometry is not the obstacle.**  All four `per_denominator_energy_l2` hypotheses hold per
atom, with engine parameters `n' = n/a'`, `q' = dilatedModulus q a'`, `H' = cutoffH n · q'`:

| hypothesis | check |
|---|---|
| `2 ≤ n'` | `n/a' ≥ n/lowCut = n^{3/4} ≥ 2` |
| `q' ≤ n'` | `q' ≤ q ≤ cutoffB n = n^{1/3} ≤ n^{3/4} ≤ n/a'` |
| `0 < radius`, `radius ≤ 1/24` | `δ_{a'} = a'·cutoffH n/n ≤ 256·log²n / n^{5/12} → 0` |
| `1 ≤ (n'+1)·radius` | `(n/a'+1)·a'·cutoffH n/n ≥ cutoffH n ≥ 1` |

and `radius n' H' q' = H'/(q'·n') = a'·cutoffH n/n = dilatedCommonRadius n a'` exactly.  So M112's
`integral_dilated_long_atom_error_le_denominatorError` does compose with `per_denominator_energy_l2`.
**The obstruction is purely the atom count.**

### 220.3 The calculation

Write `U = n^{1/16}`, `L = lowCut n = n^{1/4}`, `B = cutoffB n = n^{1/3}`,
`H = cutoffH n = 256·B·(log₂(n+2))²`.  Per atom, M112 gives the `1/a'` factor and the engine gives
`C·H'·log⁴(n/a')` with `H' = cutoffH n · q' ≤ cutoffH n · q`:

```latex
\begin{aligned}
\int_{-\rho_q}^{\rho_q} \lVert E_{a'} \rVert^2
  &\le \frac{1}{a'}\,\mathrm{denominatorError}\!\left(q', \tfrac{n}{a'}, \delta_{a'}\right) \\
  &\le \frac{C\,H'\,(\log (n/a'))^4}{a'}
   \;\le\; \frac{C\,\mathrm{cutoffH}\,n\cdot q\cdot (\log n)^4}{a'}
\end{aligned}
```

Cauchy–Schwarz over the atoms, using the repo's `abs_lowMoebiusWeight_le : |lowMoebiusWeight U a| ≤
a.divisors.card`:

```latex
\begin{aligned}
\int \Bigl\lVert \sum_{a'} w_{a'} E_{a'} \Bigr\rVert^2
  &\le (L-U)\sum_{a'} \tau(a')^2 \int \lVert E_{a'}\rVert^2 \\
  &\lesssim n^{1/4}\cdot C\,\mathrm{cutoffH}\,n\cdot q\cdot (\log n)^8
   \;=\; 256\,C\,q\,n^{7/12}\,(\log n)^{10}
\end{aligned}
```

Summing over `largeErrorEnergy`'s double index `(q, a units)`:

```latex
\mathrm{largeErrorEnergy}
  \;\lesssim\; 256\,C\,n^{7/12}\,(\log n)^{10}\cdot \sum_{q \le B} q\,\varphi(q)
  \;\approx\; 256\,C\,n^{7/12}\,(\log n)^{10}\cdot B^{3}
  \;=\; 256\,C\,n^{19/12}\,(\log n)^{10}
```

`19/12 ≈ 1.583`; the requirement is `δ·n`.  **Over budget by `n^{7/12}`.**

For contrast, the direct per-denominator sum *would* have worked:

```latex
\sum_{q \le B} C\,H\,(\log n)^4
  \;=\; C\,B\,H\,(\log n)^4
  \;=\; 256\,C\,n^{2/3}\,(\log n)^6
  \;=\; o(n)
```

and that counting is **correct**: `per_denominator_energy_l2` already contains `Σ_{a : ZMod q}`, so
there is no `φ(q)` loss.  The gap between the two is `n^{11/12}·log⁴n`, from three sources:

1. the atom count `lowCut n = n^{1/4}` (Cauchy–Schwarz);
2. the per-atom height `H' = cutoffH n · dilatedModulus q a'`, which scales with the modulus;
3. `Σ_{q≤B} qφ(q) ≈ B³ = n` in place of `B = n^{1/3}`.

### 220.4 What is proved, what is standard, what is heuristic

* **Verified by inspection / already in the repo.**  `tauCoeff n p = 0` for primes;
  `plainPolynomial_tauCoeff_dilated` is the atom sum; the statements of `per_denominator_energy_l2`,
  `denominatorError` and `integral_dilated_long_atom_error_le_denominatorError`; the four geometry
  hypotheses of §220.2; the absence of any atom-absorbing theorem in `FrontierSqrtModulusArcBand`;
  `abs_lowMoebiusWeight_le`.
* **Standard asymptotics, not in the repo.**  `Σ_{a≤x} τ(a)²/a ≲ (log x)⁴` and
  `Σ_{q≤x} qφ(q) = (2/π²)x³ + O(x² log x)`.
* **Heuristic scaling.**  The `n^{19/12}·log¹⁰n` total.  The Cauchy–Schwarz step is a genuine
  inequality, but no attempt is made to beat it, so the exponent is an upper bound on this route,
  not a lower bound on the truth.

### 220.5 Consequence for the route

The energy route via `per_denominator_energy_l2` is closed.  Two facts worth carrying forward:

* **The geometry is not the obstacle.**  All four hypotheses hold per atom and M112 already supplies
  the atom-level bridge.  Any future route that reaches a *single-denominator* error polynomial —
  i.e. that removes the `lowCut` atom sum — inherits the `o(n)` calculation for free.
* **`tauCoeff` vanishing on every prime is the sharpest form of the mismatch.**  The port's `S_{τ₁}`
  is a Type-I band object; no prime-sum GRH error estimate applies to it directly.

`hlarge` and `hmain` remain open.  The GRH uniform-progression / dispersion route is unaffected by
this rejection.

## Milestone 221: reproducible build restored — pinned RSBounds, no absolute path

The M218 wiring required `RSBounds` at the absolute path `/mnt/ramdisk/rsbounds-port`.  The ramdisk
was cleared, so the port could no longer be verified at all.  This milestone restores a
reproducible build.  It is a minimal infrastructure repair, not the production-release effort.

### 221.1 Why a pinned git require rather than vendoring

Three facts decided it:

* The existing 4.35 `RSBounds` under `Migrated/calr3/ternary-goldbach/.lake/packages/` is
  **gitignored** (`lean/Migrated/calr3/ternary-goldbach/.gitignore:1: /.lake`) and **2.4 GB** on
  disk.  The repository's practice is to *fetch* Lake packages, not to vendor them in git.
* The import closure of `RSBounds.Moebius003.Complete` is **2,327 modules / 36 MB** — more than half
  the package's 4,282 Lean files.  Vendoring it would be a large, mostly-unused addition.
* The pinned revision is already published: `fuck-tecent/RSBounds`, branch `port/mathlib-4.36`, and
  its `PORTING.md` records the scope and a prior successful build.

So the fix is to require it from git at the exact revision that was verified:

```toml
[[require]]
name = "RSBounds"
git = "https://github.com/fuck-tecent/RSBounds.git"
rev = "cd72e23b7710ea7d14bd766455dbe2392e3bfce7"
```

This also settles two items from the release checklist: the actual RSBounds revision is now pinned,
and the absolute-path dependency is gone.

### 221.2 `require mathlib` last is load-bearing, not cosmetic

The port's **own** `lean-toolchain` still says `leanprover/lean4:v4.35.0`, and its
`lake-manifest.json` still pins mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` (the 4.35-era
commit).  The root's `require mathlib` **last** is what makes the Mathlib-4.36 port build under the
4.36 toolchain: Mathlib's pinned versions take precedence over the transitive requirements of
`TernaryGoldbach` and `RSBounds`.  A comment in `lean/lakefile.toml` now records this, because
reordering the requires silently re-resolves every pin.

### 221.3 Verified

* **No absolute path remains** in `lean/lakefile.toml`.
* The `lake-manifest.json` diff against the pre-change manifest shows **only** `RSBounds` changed
  (path → pinned rev).  Mathlib is still `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and all eight
  transitive pins (`plausible`, `LeanSearchClient`, `importGraph`, `proofwidgets`, `aesop`, `Qq`,
  `batteries`, `Cli`) are byte-identical.  No `lake update` pin drift.
* `lake build RSBounds.Moebius003.Complete` → **Build completed successfully (23 180 jobs)**,
  exactly the figure `PORTING.md` records.
* `lake build RSBounds.Moebius003.Upstream TernaryGoldbach.Prelim.LiouvilleBound` →
  **Build completed successfully (23 362 jobs)**, again matching `PORTING.md`.
* **Full port check rerun**: `lake env lean ../research/b1b1-port/b1b1_port.lean` → **exit 0,
  0 errors**.  The build is reproducible again from a clean `lake update`.

Landmine: `RSBounds.Moebius003.Upstream` is needed **transitively through
`TernaryGoldbach.Prelim.RamareMoebius`**, not through `RSBounds.Moebius003.Complete`.  Building only
`Complete` leaves the port failing with
`object file '.../RSBounds/Moebius003/Upstream.olean' of module RSBounds.Moebius003.Upstream does not
exist`.  Both targets must be built.

### 221.4 What this does not do

The trusted-snapshot admission of `TernaryGoldbach` and `RSBounds`, and the resulting
community-closure count against the 16-module cap, are unchanged and remain maintainer decisions
(M218 §218.5).  This milestone makes the build *reproducible*; it does not make the port
*judged-proof admissible*.

## Milestone 222: the model-energy audit — stopped, per the timebox

`largeMajorArcDiscrepancy_of_energy` needs two inputs: `largeErrorEnergy ≤ δn` for every `δ > 0`
(rejected in M220) and `largeModelEnergy ≤ Cn`.  The second is independent of the rejected error
bridge, so it was checked on a bounded budget.  **Result: it requires substantial new analysis;
stopped.**

### 222.1 There is no existing model-energy bound

`largeModelEnergy` appears in the port only in its own definition (8215), in
`largeShiftedArcSum_sub_norm_le_energy` (8228, 8274) and in `largeMajorArcDiscrepancy_of_energy`
(8285, 8308) — i.e. **only as a hypothesis, never as a conclusion**.  `wideArcModelEnergy` (20012) is
likewise only the right-hand side of `norm_modeledShiftedArcSum_le_wideArcModelEnergy`, which bounds
the modeled arc sum *by* the energy rather than the energy itself.

The available ingredients are:

| lemma | statement |
|---|---|
| `goldbachMajorArc_kernel_norm_le` | `‖GoldbachMajorArc.kernel N β‖ ≤ N + 1` |
| `BulkCircle.unitMean_norm` | `‖unitMean r b‖ ≤ 1` |
| `abs_lowMoebiusWeight_le` | `\|lowMoebiusWeight U a\| ≤ a.divisors.card` |

### 222.2 The naive estimate is over budget by `n^{2/3}`

`dilatedPrimeModel` is a sum over the same `lowCut` atoms as `tauCoeff`:

```text
dilatedPrimeModel n q h β
  = Σ_{a ∈ Icc (cutoffU n + 1) (lowCut n)} lowMoebiusWeight U a ·
      (dilatedLocalMean q a h · kernel (n/a) (a β) − dilatedLocalMean q a h · kernel U (a β))
```

With `U = n^{1/16}`, `L = lowCut n = n^{1/4}`, `B = cutoffB n = n^{1/3}`,
`H = cutoffH n = 256·B·log²n`, the pointwise bound gives
`‖M‖ ≲ Σ_{a≤L} τ(a)·(n/a) ≲ n·log²n`, hence

```latex
\begin{aligned}
\mathrm{largeModelEnergy}
  &\lesssim n^{2}(\log n)^{4}\cdot \sum_{q\le B}\varphi(q)\cdot \frac{2H}{qn} \\
  &\approx n^{2}(\log n)^{4}\cdot \frac{2H}{n}\cdot \frac{6}{\pi^{2}}B
   \;=\; \frac{3}{\pi^{2}}\,n^{5/3}\,(\log n)^{6}
\end{aligned}
```

Over `n` by `n^{2/3}`.

### 222.3 Why closing it is substantial

Two effects are being discarded, and both are needed:

1. **Cancellation in the Möbius-weighted band sum.**  `lowMoebiusWeight U a = Σ_{d | a, d > U} μ(d)`
   is signed, and `Σ_{a≤L} w_a/a` is much smaller than `Σ_{a≤L} τ(a)/a` — but only by a
   PNT-level argument, the same kind of input M220 found unavailable for `tauCoeff`.
2. **Oscillation across the short arc.**  The integral runs over `[-ρ_q, ρ_q]` with
   `ρ_q = H/(qn)`, and the phase `kaβ` with `ka` up to `n` varies by `≈ 2H/q ≈ 512·B·log²n/q` across
   it.  So `∫‖M‖²` is **not** `length × sup²`; recovering the saving needs a Parseval-type or
   oscillatory estimate over the arc.

Neither is a direct application of an existing lemma.  Per the timebox, the audit stops here.

### 222.4 Status

`largeModelEnergy ≤ Cn` is **not** established, and is not needed for the currently preferred route:
M220 rejected the energy route, and the grouped low/high route of M223 does not pass through
`largeMajorArcDiscrepancy_of_energy` at all.  Revisit only if the energy route is revived.

## Milestone 223: grouped low/high dispersion — paper feasibility decision

The grouped low/high route is the preferred `hlarge` route.  This milestone is the paper feasibility
decision required before any Lean formalisation.  **Verdict: feasible, conditional on a dispersion
(square-root) estimate; and the offset cutoff `Z` turns out not to be the sensitive parameter.**

### 223.1 The reduction chain already exists — no new plumbing

```text
LargeGroupedLowNonzeroModeDiscrepancy  R Z
LargeGroupedHighNonzeroModeDiscrepancy R Z
  → largeGroupedNonzeroModeDiscrepancy_of_low_high   → LargeGroupedNonzeroModeDiscrepancy R
  → largeNonzeroModeDiscrepancy_of_grouped            → LargeNonzeroModeDiscrepancy R
  → largeMajorArcDiscrepancy_of_nonzero               → LargeMajorArcDiscrepancy dilatedPrimeModel R
```

M84 already proves the zero mode **unconditionally** (`largeZeroModeDiscrepancy`), so `hlarge` is
exactly the two `EvenSmall` statements above.  What remains is to prove them.

### 223.2 The right object is M94/M95's unified summand, not M93's separate envelopes

M93 bounds the actual and model high shells **separately**
(`largeActualGroupedHighShell_norm_le`, `largeModelGroupedHighShell_norm_le`), which discards the
cancellation between them.  M94/M95 instead keeps actual-minus-model inside one summand:

```text
groupedNonzeroSummand n R q z
  = (actualPairCoeff n z · ramanujanPhase q (z : ℝ)
     − modelPairCoeff n q z · ramanujanPhase q (−(n : ℝ))) · wideArcModeKernel n q z

largeGroupedNonzeroDifference_eq_doubleSum :
  largeActualGroupedNonzeroFourierSum n R − largeModelGroupedNonzeroFourierSum n R
    = Σ_{q ∈ (R,B]} Σ_{z ≠ 0} groupedNonzeroSummand n R q z
```

Write `E(q,z)` for the coefficient discrepancy
`actualPairCoeff n z · ram_q(z) − modelPairCoeff n q z · ram_q(−n)`.  Using
`wideArcModeKernel_norm_le_inv : ‖wideArcModeKernel n q z‖ ≤ 1/(π|z|)`,

```latex
\bigl|\mathrm{largeGroupedNonzeroDoubleSum}\bigr|
  \;\le\; \frac{1}{\pi}\sum_{q\in(R,B]}\sum_{z\ne 0}\frac{|E(q,z)|}{|z|}
```

### 223.3 The cutoff `Z` only redistributes a logarithm

`Σ_{0<|z|≤n} 1/|z| ≈ 2 log n`.  So if `|E(q,z)| ≤ E_*(q)` **uniformly in `z`**, then

```latex
\text{low } (0<|z|\le Z):\quad \frac{2}{\pi}\log Z\cdot\sum_{q\in(R,B]}E_*(q),
\qquad
\text{high } (|z|>Z):\quad \frac{2}{\pi}\log\frac{n}{Z}\cdot\sum_{q\in(R,B]}E_*(q)
```

Both sides are governed by the **same** quantity `Σ_{q∈(R,B]} E_*(q)`; `Z` moves `log Z` against
`log(n/Z)` and nothing else.  This refines the plan, which anticipated different methods per side:
with a `z`-uniform bound, the split point is nearly free.

### 223.4 The budget

The budget closes iff `Σ_{q∈(R,B]} E_*(q) = o(n / log n)`.

| input for `E_*(q)` | total | verdict |
|---|---|---|
| GRH square-root progression error, `≲ √n·polylog` | `n^{1/3}·√n·log³n = n^{5/6}·polylog` | **`o(n)` ✓**, `n^{1/6}` to spare |
| absolute-value bounds only (the M93 route) | `n^{4/3}·polylog` | ✗ over by `n^{1/3}` |

The second row is what the existing M93 envelopes give: bounding actual and model separately,
`|actualPairCoeff n z| ≲ n·polylog`, the summand is `≲ n·gcd(q,|z|)/(π|z|)`, and
`Σ_{q≤B} Σ_{z≠0} n·gcd(q,z)/z ≈ n·B·polylog = n^{4/3}·polylog`.

**The exponent gap is exactly the `n^{1/2}` in `|E(q,z)|`.**

### 223.5 The decisive missing input, and a caveat

The missing input is a **uniform-in-`z`, square-root bound on `E(q,z)`** — equivalently a dispersion /
Type-II estimate for the shifted autocorrelation of `tauCoeff`, since
`actualPairCoeff n z = Σ_{m+m'−n=z} tauCoeff n m · tauCoeff n m'`.

The port has no such estimate.  The nearest thing, `OAI.Problem337.Vaughan.typeIIBlock_sq_le_uniform`
(used at 2979–2993 in `typeIIBlock_norm_le_general`), bounds a different block.  So this is a genuine
analytic input, not a formality.

**Caveat — `E_*(q) ≲ √n` is not automatic.**  `Σ_m tauCoeff n m ≈ n` and `|tauCoeff n m| ≈ 1` on
average, so `actualPairCoeff n z` is a correlation over `~n` terms of size `~1`: `≈ √n` requires
square-root cancellation, and `≈ n` is what absolute values give.  The model side needs a matching
estimate — `modelPairCoeff n q z` is an explicit double sum over `dilatedModelActiveIndexSet n q`
with scalars `lowMoebiusWeight U a · μ(r)/φ(r)`, `r = dilatedModulus q a`, and
`#dilatedModelIndexSet n = (lowCut n − cutoffU n)·2·(n+1)`.  The paper budget closes only once both
sides are in hand.

### 223.6 Status

No Lean was started, per the instruction not to formalise before both budgets close.  The paper
budget closes **conditionally**, at `n^{5/6}·polylog = o(n)`, on the dispersion hypothesis above;
without it the gap is `n^{1/3}` over budget.  `Z` does not need tuning.  If the dispersion estimate
cannot be obtained, the fallback is to revise the method rather than `Z`.

## Milestone 224: bounded search for an exact match to the offset correlation — stop

Searched, on a bounded budget, for an exact or nearly exact match to

```text
Σ_{m+m'−n=z} tauCoeff(n,m) · tauCoeff(n,m')        (z ≠ 0, with Ramanujan weighting)
```

Candidates examined: `ShortLagC.variance`, `LongLag0b`, `OAI.Problem337.Vaughan.typeIIBlock_sq_le_uniform`,
and the shifted-correlation / Type-II modules.  **Result: no candidate meets the four required
criteria; the search stops.**  All five modules are TRUSTED in `verified-imports.json`
(7 460 entries), so admissibility was not the obstacle — the structure was.

### 224.1 `ShortLagC.variance` — right kind of statement, wrong correlation

```lean
theorem variance : ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ n ≥ N0,
    (∑ h ∈ Finset.Icc 1 (HH n), ER n (Rr n) h ^ 2) ≤
      C * (n : ℝ) ^ 2 * Real.sqrt ((NN n : ℕ) : ℝ) * Real.log (n : ℝ) ^ 6

def ER (n Rt h : ℕ) : ℝ := LongLag0b.A n h LongLag0b.w − ((n + 1 − h : ℕ) : ℝ) * SR Rt h
def A  (n h : ℕ) (f : ℕ → ℝ) : ℝ := ∑ k ∈ Finset.range (n + 1 − h), f k * f (k + h)
def HH (n : ℕ) : ℕ := n.sqrt.sqrt
def NN (n : ℕ) : ℕ := 2 * HH n
def Rr (n : ℕ) : ℕ := Nat.sqrt (NN n)
```

This is genuinely an actual-minus-Ramanujan-model lag error, and `variance` is a square-root-in-the-
lag-range `ℓ²` bound — the shape M223 identified as missing.  But:

* **Criterion 1 fails in the precise sense.**  `LongLag0b.A n h f = Σ_{k ≤ n−h} f(k)·f(k+h)` is a
  **difference-lag** (translation) auto-correlation, i.e. the Fourier expansion of `‖S(t)‖²`.
  The target `Σ_{m+m'−n=z} tauCoeff m·tauCoeff m'` is a **sum-offset** (reflection) correlation,
  i.e. the expansion of `S(t)²·e(−nt)`.  Substituting `m' = n+z−m` gives
  `Σ_m f(m)·g(m−z)` with `g = f ∘ (n − ·)` — a cross-correlation with a *reflected* sequence, not an
  auto-correlation.  No exact reduction to `A`.
* **Criterion 2 fails.**  `LongLag0b.w k = if k.Prime then log k else 0` — the full prime log weight,
  not the Type-I band coefficient.  `tauCoeff` reaches a prime sum only through
  `plainPolynomial_tauCoeff_dilated`, which costs the `lowCut`-atom sum — the M220 obstruction.
* **Criterion 3 fails.**  `variance` covers `h ∈ Icc 1 (HH n)` with `HH n = n^{1/4}`; the target range
  is `0 < |z| ≤ n`.
* Criterion 4 holds: `ER` is actual minus model.

Quantitatively, even granting criteria 1–3, `variance` gives
`‖ER‖₂ ≤ √(C√2)·n^{17/16}·log³n`, and Cauchy–Schwarz against `Σ 1/z²` would give
`Σ_z |E(z)|/|z| ≲ n^{17/16}·log³n` — over budget by `n^{1/16}`.  Better than M223's `n^{1/3}` gap,
but still not `o(n)`.

### 224.2 `LongLag0b` — same difference-lag object

`main` is a full-circle masked integral (`∫ (mask34 n).indicator (F n) ≤ n/1152`), not a lag bound,
and it rests on the same `A n h f` difference-lag correlation and the same `w`.  `low_bound` is a
full-circle energy cap.  Criteria 1–3 fail as above.

### 224.3 `typeIIBlock_sq_le_uniform` — not a correlation at all

```lean
theorem typeIIBlock_sq_le_uniform (θ : ℝ) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hcop : IsCoprime a (q : ℤ)) (happrox : |θ − (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (N U V j : ℕ) (hqN : q ≤ N) (hU : 0 < U) (hV : 0 < V) :
    ‖typeIIBlock N U V j (fun k => VaughanBilinear.phase (θ * k))‖ ^ 2 ≤
      32 * (N : ℝ) * (typeIILogScale N) ^ 6 * ((N : ℝ) / q + (N : ℝ) / U + (N : ℝ) / V + q)
```

A **product** bilinear block `Σ_{m,n} c_m·Λ_n·e(θ·m·n)` at a **single** rational `θ ≈ a/q`, with an
explicit `N/q + N/U + N/V + q` factor.  Criterion 1 fails (product form, not an offset correlation);
criterion 3 fails (one `θ`, no offset range); criterion 2 fails (`typeIICoefficient U`, not
`tauCoeff`).

### 224.4 `ReflectedShiftedPairMoment` — the closest structure, and why it is still not a match

```lean
let S := fun (N : ℕ) (t : ℝ) => ∑ p ∈ (Finset.range (N+1)).filter Nat.Prime, (Real.log p : ℂ) * e (p*t)
let A := fun N m : ℕ => (intervalIntegral ((arcs N).indicator (fun t => (S N t)^2 * e (−(m : ℝ)*t))) 0 1 volume).re
let R := fun N m : ℕ => A N m / (2*(N:ℝ) − (m:ℝ))
… |avg F (fun m => R N m * R N (m+2*h)) − E| ≤ ε
```

This **is** the sum-offset structure: `S(t)²·e(−mt)` is exactly the Goldbach representation
coefficient `Σ_{p+p'=m} log p·log p'`, and the theorem correlates it at two nearby values.  So
criterion 1 holds in the precise sense, and criterion 4 holds (against a singular-series `E` with a
local factor depending on `h`).  But:

* **Criterion 2 fails.**  `S` uses the full prime log weight on primes; the module contains **zero**
  occurrences of `tauCoeff`, `lowBandCoefficient` or `lowMoebiusWeight`.  The reduction to `tauCoeff`
  again costs the `lowCut` atom sum.
* **Criterion 3 fails.**  It is an `ε`-statement for the **average over a band**
  `F = (B N).filter (band N (m+2h))` with `B N ⊆ Icc N (2N)`, `4N ≤ 3m ≤ …`, and shifts `h³ ≤ N`.
  The target needs a bound on the offset coefficient for `0 < |z| ≤ n`, not an averaged moment over
  `m ≈ N` at shifts `≤ N^{1/3}`.

Per the instruction not to adapt a theorem that only resembles the structure superficially, this is
where the search stops.

### 224.5 Verdict

| candidate | 1. binary correlation | 2. band coefficients | 3. nonzero-offset range | 4. actual & model |
|---|---|---|---|---|
| `ShortLagC.variance` | ✓ but difference-lag of `‖S‖²` | ✗ | ✗ (`h ≤ n^{1/4}`) | ✓ |
| `LongLag0b` | ✓ but difference-lag | ✗ | ✗ | ✓ |
| `typeIIBlock_sq_le_uniform` | ✗ (product block) | ✗ | ✗ (single `θ`) | ✗ |
| `ReflectedShiftedPairMoment` | ✓ (sum-offset) | ✗ | ✗ (band average, `h³ ≤ N`) | ✓ |

The decisive failure is **criterion 2 in every case**: all candidates are stated for the full prime
log weight, while the port's object is built from the Type-I band coefficient `tauCoeff`.  The only
route from `tauCoeff` to a prime sum is `plainPolynomial_tauCoeff_dilated`, and that is exactly the
`lowCut`-atom obstruction that killed the energy route in M220.

So the dispersion hypothesis of M223 — a uniform-in-`z`, square-root bound on
`E(q,z) = actualPairCoeff n z · ram_q(z) − modelPairCoeff n q z · ram_q(−n)` — remains genuinely
missing, and no existing module supplies it.  `hlarge` stays open; `hmain` is unaffected and can be
worked on independently.

## Milestone 225: the principal-modulus unit matching lemma, and the explicit `hmain` inputs

First `hmain` milestone on the **primary M126–M158 singular-series route** (not the alternative
`diagonalSum + wideArcModelEnergy` route of M160+, which meets the same energy/correlation
difficulties).  This milestone supplies the **next exact matching lemma** and names the two remaining
inputs explicitly.

### 225.1 Where the primary route lands

```text
ModelMainTerm dilatedPrimeModel
  ← modelMainTerm_dilatedPrimeModel_of_nonzero            [NonzeroModelMainTerm]
NonzeroModelMainTerm
  ↔ EvenSmall (fun n => dilatedModelJointResidual n 0)     [nonzeroModelMainTerm_iff_jointResidual]
dilatedModelJointResidual n R
  = dilatedDiagonalPrimeErrorJointMode n 0 + dilatedModelUnitSingularResidual n R
                                                [dilatedModelJointResidual_eq_primeError_add_unit]
```

and M158 splits the unit residual further:

```text
dilatedModelUnitSingularResidual n 0
  = (dilatedDiagonalUnitJointMode n 0 − dilatedModelPrincipalUnitSum n) − dilatedModelDenominatorTail n
```

So `hmain` is exactly two `EvenSmall` inputs.  Before this milestone, **neither piece of the unit
residual had any bound or any further identity** — `dilatedDiagonalUnitJointMode`,
`dilatedModelPrincipalUnitSum` and `dilatedModelDenominatorTail` were defined and never used again.

### 225.2 The next exact matching lemma (proved)

```lean
theorem dilatedModelFullUnitJointMode_eq_diagonalUnit (n : ℕ) (hn : 1 ≤ n) (m : ℤ) :
    dilatedModelFullUnitJointMode n m = dilatedDiagonalUnitJointMode n m

theorem dilatedModelJointMode_one_eq_diagonalUnit (n : ℕ) (hn : 1 ≤ n) (m : ℤ) :
    dilatedModelJointMode n 1 m = dilatedDiagonalUnitJointMode n m
```

**The principal-modulus (`q = 1`) model joint mode is exactly the unit diagonal convolution.**  The
matching is exact, not approximate, for two reasons:

```text
dilatedModelSupport n a j = (if j ≤ n / a then 1 else 0) − (if j ≤ cutoffU n then 1 else 0)
                          = 1[j ∈ Ioc (cutoffU n) (n / a)]        for cutoffU n ≤ n / a
dilatedModelLocalFactor 1 a = μ(dilatedModulus 1 a) / φ(dilatedModulus 1 a) = 1
```

The model's support indicator **is** the unit diagonal's index range, and the principal local factor
is `μ(1)/φ(1) = 1` because `dilatedModulus 1 a = 1 / gcd a 1 = 1`.  The hypothesis
`cutoffU n ≤ n / a` for `a ≤ lowCut n` is `cutoffU_le_n_div`, already in the port.

Supporting declarations: `dilatedModelLocalFactor_one`, `dilatedModelSupport_eq_indicator`,
`sum_range_indicator_eq_sum`.

### 225.3 The two remaining inputs, named explicitly

```lean
/-- The remaining signed-correlation input. -/
def SignedPrimeCorrelationInput : Prop :=
  EvenSmall (fun n => dilatedDiagonalPrimeErrorJointMode n 0)

/-- The remaining unit singular-series input, at the principal cutoff `R = 0`. -/
def UnitSingularSeriesInput : Prop :=
  EvenSmall (fun n => dilatedModelUnitSingularResidual n 0)

/-- **The `hmain` interface.** -/
theorem modelMainTerm_dilatedPrimeModel_of_inputs
    (hprime : SignedPrimeCorrelationInput) (hunit : UnitSingularSeriesInput) :
    ModelMainTerm dilatedPrimeModel
```

**The signed-correlation input, unpacked.**  `dilatedDiagonalPrimeErrorJointMode n 0` is

```text
Σ_{a ∈ Icc (cutoffU n + 1) (lowCut n)} Σ_{a' ∈ Icc (cutoffU n + 1) (lowCut n)}
  (lowMoebiusWeight U a · lowMoebiusWeight U a') ·
  Σ_{j ∈ Ioc U (n/a)} Σ_{k ∈ Ioc U (n/a')}
    [a·j + a'·k − n = 0] · (Λ(j)·Λ(k) − 1)
```

— the prime-pair correlation along the anti-diagonal `a·j + a'·k = n`, **with the unit term
subtracted inside the summand**, so the sum stays signed.  This is precisely the object M224 found no
existing module supplies: it is a *binary correlation* (not a single progression), it is built from
the Type-I band coefficient (not the full prime log weight), and its offset range is the full
nonzero set.  No dispersion estimate for it exists in the repo.

### 225.4 What the matching lemma buys

```lean
theorem dilatedModelUnitSingularResidual_eq_matched_principal_tail
    (n : ℕ) (hn : 1 ≤ n) (hB : 0 < cutoffB n) :
    dilatedModelUnitSingularResidual n 0 =
      (dilatedModelFullUnitJointMode n 0 −
        ∑ m ∈ dilatedModelNonzeroFrequencySet n,
          dilatedModelFullUnitJointMode n m * wideArcModeKernel n 1 m) −
        dilatedModelDenominatorTail n
```

The principal part is now **the deviation of the principal arc from the full circle at `q = 1`**: the
zero mode with weight `1` minus the nonzero modes with weight
`wideArcModeKernel n 1 m = sin(2π m ρ₁)/(π m)`, `ρ₁ = cutoffH n / n`.  So `hunit` is the sum of

1. that principal-arc deviation, and
2. `dilatedModelDenominatorTail n` — all denominators `q ≥ 2`.

Both are now explicit, and the M129–M156 classical machinery
(`dilatedModelSingularKernel`, `dilatedModelCoprimeSquarefreeSingularKernel_eq_harmonic`,
`dilatedModelCoefficient_eq_harmonic : coefficient q n = BandTail.F n q / q`) is what a bound on the
denominator tail would have to run through.

### 225.5 Status

`hmain` is reduced, with nothing else outstanding on the primary route, to `SignedPrimeCorrelationInput`
and `UnitSingularSeriesInput`.  The first is the hard analytic input (M224: no existing module
supplies a square-root bound for a band-coefficient binary correlation at nonzero offsets).  The
second splits into the principal-arc deviation and the denominator tail, both now identified exactly.

`hlarge` remains open and unaffected (M220/M224).  The response requires both `hlarge` and `hmain`.

### 225.6 Verification

* `lake env lean ../research/b1b1-port/b1b1_port.lean` → **exit 0, 0 errors**.
* `b1b1_port.lean` 27 606 lines, **0 real `sorry`**; namespace balance 16 opens / 16 ends.
* No new imports; community closure unchanged.
* `#print axioms` on `modelMainTerm_dilatedPrimeModel_of_inputs`,
  `dilatedModelFullUnitJointMode_eq_diagonalUnit`, `dilatedModelJointMode_one_eq_diagonalUnit` and
  `dilatedModelSupport_eq_indicator`: each `[propext, Classical.choice, Quot.sound]`.  No `sorryAx`,
  no `Lean.ofReduceBool`, no `Lean.trustCompiler`.

## Milestone 226: separating `UnitSingularSeriesInput` — principal-arc deviation and denominator tail

M225 identified the principal part of the unit residual as the deviation of the principal arc from
the full circle at `q = 1`.  This milestone separates `UnitSingularSeriesInput` into its two named
parts, and pins down what the existing M129–M156 machinery does and does not give for the tail.

### 226.1 Two exact identifications (proved)

```lean
theorem dilatedModelUnitSingularResidual_eq_diagonalUnit_sub_nonzero (n : ℕ) :
    dilatedModelUnitSingularResidual n 0 =
      dilatedDiagonalUnitJointMode n 0 - largeModelNonzeroFourierSum n 0

theorem dilatedModelDenominatorTail_eq_largeModelNonzeroFourierSum_one (n : ℕ) :
    dilatedModelDenominatorTail n = largeModelNonzeroFourierSum n 1
```

The second is the useful one: `(Icc 1 B).filter (1 < ·) = Icc 2 B`, so **the denominator tail is
exactly the model nonzero Fourier sum at cutoff `R = 1`**, and everything M145–M148 proved about
`largeModelNonzeroFourierSum` applies to it verbatim.

### 226.2 The tail bound, with the geometric factor retained (proved)

```lean
theorem abs_dilatedModelDenominatorTail_le_dyadic (n : ℕ) :
    ‖dilatedModelDenominatorTail n‖ ≤
      ∑ q ∈ Finset.Icc 2 (cutoffB n),
        ∑ ℓ ∈ Finset.range (dilatedModelFrequencyShellCount n),
          dilatedModelJointDyadicMass n q ℓ / (Real.pi * (2 : ℝ) ^ ℓ)
```

This is M147's `largeModelNonzeroFourierSum_norm_le_jointDyadicMass` at `R = 1`.

**Important:** the weaker M148 form
`largeModelNonzeroFourierSum_norm_le_two_div_pi_jointTotalMass` must **not** be used here.  It
discards the `1/2^ℓ` by the estimate `Σ_ℓ mass_ℓ/2^ℓ ≤ 2·Σ_ℓ mass_ℓ`, i.e. it replaces the
`1/|m|`-weighted sum by the unweighted total.  Since `Σ_m ‖M(q,m)‖` is `n²`-scale (the model has
that much total mass spread over the frequency envelope), M148 is far too lossy — it cannot give
`o(n)`.  The retained form is the one to build on.

### 226.3 The separated interface (proved)

```lean
def PrincipalArcDeviationInput : Prop :=
  EvenSmall (fun n =>
    dilatedModelFullUnitJointMode n 0 -
      ∑ m ∈ dilatedModelNonzeroFrequencySet n,
        dilatedModelFullUnitJointMode n m * wideArcModeKernel n 1 m)

def DenominatorTailInput : Prop :=
  EvenSmall (fun n => dilatedModelDenominatorTail n)

theorem unitSingularSeriesInput_of_principal_tail
    (hprincipal : PrincipalArcDeviationInput) (htail : DenominatorTailInput) :
    UnitSingularSeriesInput

theorem modelMainTerm_dilatedPrimeModel_of_three_inputs
    (hprime : SignedPrimeCorrelationInput)
    (hprincipal : PrincipalArcDeviationInput)
    (htail : DenominatorTailInput) :
    ModelMainTerm dilatedPrimeModel
```

### 226.4 Does the existing machinery discharge the tail?

**Not as wired — but the gap is a bounded, concrete piece of work, not a new idea.**

What exists:

| lemma | statement |
|---|---|
| `dilatedModelHarmonicCoeff_abs_le` | `\|BandTail.F n q / q\| ≤ 1/φ(q)` |
| `dilatedModelSum_inv_totient_le` | `Σ_{q ≤ Q} 1/φ(q) ≤ (1 + log Q)²` |
| `dilatedModelHarmonicSincSum_abs_le_inv` | `\|Σ_{q ∈ S} (F n q/q)·K_q(m)\| ≤ (1+log B)²/(π\|m\|)` |
| `dilatedModelHarmonicSincSum_abs_le_radius` | same with `2·cutoffH n/n` in place of `1/(π\|m\|)` |
| `dilatedModelCoprimeJointMode_eq_local_sq` | coprime mode `= (μ(q)/φ(q))² · unit mode` |
| `dilatedModelJointMode_eq_coprime_add_exceptional` | the coprime/exceptional split at every `(q,m)` |
| `dilatedModelJointResidual_eq_coprime_exceptional` | the residual with the classical coefficient separated |

What is **missing** is the bridge from those caps to `abs_dilatedModelDenominatorTail_le_dyadic`: the
tail is expressed through `dilatedModelJointDyadicMass`, and no lemma relates the dyadic mass to the
classical reciprocal-totient caps.

**Heuristic size (conditional, not proved).**  With the `1/2^ℓ` retained, `mass_ℓ/2^ℓ` is the
*average* of `‖M(q,m)·ram_q(−n)‖` over shell `ℓ`, and the number of shells is
`Nat.log 2 (2·envelope) + 1 ≈ (5/4)·log₂ n`.  The model's total `ℓ¹` mass is
`Σ_{a,a'} (n/a)(n/a')·|scalar|² ≈ n²·log²n` spread over `2·envelope ≈ 2n^{5/4}` frequencies, so the
per-shell average is `≈ n^{3/4}·log²n` times the local-factor scale.  The decisive point is that the
local factor is `μ(r)/φ(r)` with `r = dilatedModulus q a = q/gcd(a,q)`, so the **coprime** part
carries `1/φ(q)²`, and `Σ_q 1/φ(q)²` converges.  That would leave

```text
tail  ≲  n^{3/4} · polylog  =  o(n)
```

whereas dropping the local factor (bounding it by `1`) would give `n^{13/12}·polylog` — over by
`n^{1/12}`.  So the tail plausibly closes **if** the `1/φ(q)²` from
`dilatedModelCoprimeJointMode_eq_local_sq` is carried through to the dyadic mass.  The **exceptional**
part (`dilatedModelExceptionalJointMode`, where `r_a` is a proper divisor of `q` and `φ(r_a)` is
smaller) needs separate treatment.

### 226.5 The principal-arc deviation is a minor-arc integral

`dilatedModelFullUnitJointMode n 0 − Σ_{m ≠ 0} dilatedModelFullUnitJointMode n m·K₁(m)` is the
`m = 0` coefficient (which is the full-circle integral of the unit convolution's generating function)
minus the principal-arc integral.  So it equals the integral of that generating function over the
**complement of the principal arc** — a minor-arc quantity for the bilinear sum
`G(t) = Σ_a lowMoebiusWeight U a·Σ_{U<j≤n/a} e(a·j·t)`.  This is not a formality and no existing
module bounds it.

### 226.6 Answer to the question

**`hmain` does not reduce to the dispersion input alone.**  With `UnitSingularSeriesInput` separated,
it is three inputs:

1. `SignedPrimeCorrelationInput` — the hard dispersion input (M224: nothing in the repo supplies a
   square-root bound for a band-coefficient binary correlation at nonzero offsets);
2. `PrincipalArcDeviationInput` — a minor-arc integral of the unit bilinear convolution;
3. `DenominatorTailInput` — plausibly `o(n)` via the `1/φ(q)²` local factor, but the bridge from
   M143's caps to the dyadic mass is not in the port.

Item 3 is the most concrete next target: it needs one lemma relating `dilatedModelJointDyadicMass` to
the classical coefficient `BandTail.F n q / q`, using `dilatedModelCoprimeJointMode_eq_local_sq` and
`dilatedModelHarmonicCoeff_abs_le`.  That is a bounded piece of work, unlike items 1 and 2.

### 226.7 Verification

* `lake env lean ../research/b1b1-port/b1b1_port.lean` → **exit 0, 0 errors**.
* `b1b1_port.lean` 27 715 lines, **0 real `sorry`**; namespace balance 16 opens / 16 ends.
* No new imports; community closure unchanged.
* `#print axioms` on `modelMainTerm_dilatedPrimeModel_of_three_inputs`,
  `unitSingularSeriesInput_of_principal_tail`, `abs_dilatedModelDenominatorTail_le_dyadic` and
  `dilatedModelDenominatorTail_eq_largeModelNonzeroFourierSum_one`: each
  `[propext, Classical.choice, Quot.sound]`.  No `sorryAx`, no `Lean.ofReduceBool`,
  no `Lean.trustCompiler`.

Landmine: after `unfold`ing an `EvenSmall`-valued `def` at the goal, the goal is
`‖(fun n => …) n‖ ≤ e * ↑n` with an unreduced beta-redex, so `rw` cannot find the pattern.  Insert
`dsimp only` first.

## Milestone 227: splitting the denominator-tail dyadic mass — coprime and exceptional

M226 reduced `DenominatorTailInput` to the dyadic masses with the geometric `1/2^ℓ` factor retained.
This milestone splits that mass along the coprime/exceptional partition and locks in the `1/φ(q)`
saving on the coprime side.

### 227.1 The three masses

```lean
def coprimeDyadicMass (n q ℓ : ℕ) : ℝ :=
  ∑ m ∈ dilatedModelFrequencyShell n ℓ,
    ‖dilatedModelCoprimeJointMode n q m * ramanujanPhase q (-(n : ℝ))‖

def coprimeUnitDyadicMass (n q ℓ : ℕ) : ℝ :=
  ∑ m ∈ dilatedModelFrequencyShell n ℓ, ‖dilatedModelCoprimeUnitJointMode n q m‖

def exceptionalDyadicMass (n q ℓ : ℕ) : ℝ :=
  ∑ m ∈ dilatedModelFrequencyShell n ℓ,
    ‖dilatedModelExceptionalJointMode n q m * ramanujanPhase q (-(n : ℝ))‖
```

### 227.2 Step 1, corrected: the mass split is an inequality

```lean
theorem dilatedModelJointDyadicMass_le_coprime_add_exceptional (n q ℓ : ℕ) :
    dilatedModelJointDyadicMass n q ℓ ≤ coprimeDyadicMass n q ℓ + exceptionalDyadicMass n q ℓ
```

`dilatedModelJointMode_eq_coprime_add_exceptional` makes the **mode** split exact, but the mass is a
sum of norms, so `‖(C+E)·ram‖ ≤ ‖C·ram‖ + ‖E·ram‖`.  The statement must be `≤`; writing `=` here
would not be provable.  An upper bound is what the tail needs, so nothing is lost.

### 227.3 Step 2a: the coprime mass is the classical coefficient times the unit mass

```lean
theorem coprimeDyadicMass_eq_coeff_mul_unit (n q ℓ : ℕ) :
    coprimeDyadicMass n q ℓ =
      ‖GoldbachExplicitModeledMajor.coefficient q n‖ * coprimeUnitDyadicMass n q ℓ
```

from `dilatedModelCoprimeJointMode_mul_phase`, which turns the Ramanujan phase into the classical
coefficient at every frequency.

### 227.4 Step 2b: the `1/φ(q)` saving

```lean
theorem coefficient_norm_le_inv_totient (n q : ℕ) (hq : 0 < q) :
    ‖GoldbachExplicitModeledMajor.coefficient q n‖ ≤ 1 / (q.totient : ℝ)

theorem coprimeDyadicMass_le_inv_totient_mul_unit (n q ℓ : ℕ) (hq : 0 < q) :
    coprimeDyadicMass n q ℓ ≤ (1 / (q.totient : ℝ)) * coprimeUnitDyadicMass n q ℓ
```

The route is `dilatedModelCoefficient_eq_harmonic` (the coefficient is the **real** cast of
`BandTail.F n q / q`), then `Complex.norm_real` and `Real.norm_eq_abs`, then
`dilatedModelHarmonicCoeff_abs_le`.  Together with `dilatedModelSum_inv_totient_le`
(`Σ_{q ≤ Q} 1/φ(q) ≤ (1 + log Q)²`) this keeps the reciprocal-totient saving instead of replacing it
by `1`.

### 227.5 Nonnegativity, for the assembly step

```lean
theorem coprimeUnitDyadicMass_nonneg (n q ℓ : ℕ) : 0 ≤ coprimeUnitDyadicMass n q ℓ
theorem exceptionalDyadicMass_nonneg  (n q ℓ : ℕ) : 0 ≤ exceptionalDyadicMass n q ℓ
```

### 227.6 What is still missing for `DenominatorTailInput`

The local factor is now isolated, but it does **not** finish the tail:

1. **`coprimeUnitDyadicMass` has no bound.**  `dilatedModelCoprimeUnitJointMode` is the
   Dirichlet-kernel convolution over atom-coprime `(a, a')` with the support indicators; nothing in
   the port bounds it.  This is the estimate the plan's step 2 flagged.
2. **The exceptional part is untouched.**  `dilatedModelExceptionalJointMode` is *defined* as
   `M − coprime`, so it is not an independent sum.  M139 already supplies the gcd/reduced-modulus
   factorisation at the **arithmetic-pair** level —
   `dilatedModelReducedPair_eq_exceptional_mul_classical` with
   `dilatedModelExceptionalPart_mul_genericPart : d·r = q` — so what is needed is to lift that
   factorisation from `dilatedModelReducedPair` (atom-indexed) to the joint mode and then to
   `exceptionalDyadicMass`.

Only after both are available can the `q`- and `ℓ`-sums be assembled through
`abs_dilatedModelDenominatorTail_le_dyadic`, keeping the `1/2^ℓ` throughout (M148's unweighted
total-mass theorem must not be used).

### 227.7 Verification

* `lake env lean ../research/b1b1-port/b1b1_port.lean` → **exit 0, 0 errors** (first attempt; no
  iteration needed).
* `b1b1_port.lean` 27 788 lines, **0 real `sorry`**; namespace balance 16 opens / 16 ends.
* No new imports; community closure unchanged.
* `#print axioms` on `coprimeDyadicMass_le_inv_totient_mul_unit`,
  `coprimeDyadicMass_eq_coeff_mul_unit`, `coefficient_norm_le_inv_totient` and
  `dilatedModelJointDyadicMass_le_coprime_add_exceptional`: each
  `[propext, Classical.choice, Quot.sound]`.  No `sorryAx`, no `Lean.ofReduceBool`,
  no `Lean.trustCompiler`.

Landmine: `‖coefficient q n‖ ≤ 1/φ(q)` needs the coefficient to be a *real* cast before
`Complex.norm_real` applies; `dilatedModelCoefficient_eq_harmonic` supplies exactly that
(`coefficient q n = ((BandTail.F n q / q : ℝ) : ℂ)`), and `Real.norm_eq_abs` finishes the bridge to
`dilatedModelHarmonicCoeff_abs_le`, which is stated with `|·|` rather than `‖·‖`.

## Milestone 228: lifting the exceptional/generic factorisation to the joint mode

M227 isolated the coprime `1/φ(q)` factor.  The exceptional modes cannot reuse it, because their
reduced modulus `dilatedModulus q a = q / gcd a q` is a proper divisor of `q` whenever `a` is not
coprime to `q`.  M139 already had the gcd/reduced-modulus factorisation at the **arithmetic-pair**
level; this milestone lifts it to the **joint mode**.

### 228.1 The lift from atom scalars to arithmetic pairs

```lean
theorem dilatedModelJointMode_mul_phase_eq_arithmeticPair_sum (n q : ℕ) (m : ℤ) :
    dilatedModelJointMode n q m * ramanujanPhase q (-(n : ℝ)) =
      ∑ a ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
        ∑ a' ∈ Finset.Icc (cutoffU n + 1) (lowCut n),
          ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
            if ((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ) = m then
              dilatedModelSupport n a j * dilatedModelSupport n a' k *
                dilatedModelArithmeticPair n q a a'
            else 0

theorem dilatedModelCoprimeJointMode_mul_phase_eq_arithmeticPair_sum (n q : ℕ) (m : ℤ) : …
```

The key step is `dilatedModelAtomScalar_eq_factor`
(`atomScalar n q a j = w_a · localFactor q a · support n a j`) together with the definition
`arithmeticPair n q a a' = (w_a · localFactor q a) · (w_{a'} · localFactor q a') · ram_q(−n)`.
So the mode times its phase is a sum of **support factors times arithmetic pairs** — the object M139's
multiplicativity and exceptional/generic machinery is stated on.

### 228.2 The exceptional joint mode, without a `μ(q)/φ(q)` factor

```lean
theorem dilatedModelExceptionalJointMode_mul_phase_eq_arithmeticPair_diff (n q : ℕ) (m : ℤ) :
    dilatedModelExceptionalJointMode n q m * ramanujanPhase q (-(n : ℝ)) =
      (all-atom arithmetic-pair sum) − (atom-coprime arithmetic-pair sum)
```

`dilatedModelExceptionalJointMode` is *defined* as `M − coprime`, so no finset splitting is needed —
the two lifted identities subtract directly.  No common `μ(q)/φ(q)` factor is available on this side.

### 228.3 The exceptional/generic lift, reduced modulus explicit

```lean
theorem dilatedModelJointMode_mul_phase_eq_exceptional_classical
    (n q : ℕ) (hq : 0 < q) (m : ℤ) :
    dilatedModelJointMode n q m * ramanujanPhase q (-(n : ℝ)) =
      ∑ a ∈ …, ∑ a' ∈ …, ∑ j, ∑ k,
        if ((a * j : ℕ) : ℤ) + ((a' * k : ℕ) : ℤ) - (n : ℤ) = m then
          dilatedModelSupport n a j * dilatedModelSupport n a' k *
            ((lowMoebiusWeight U a : ℂ) * (lowMoebiusWeight U a' : ℂ) *
              dilatedModelReducedPair n (dilatedModelExceptionalPart q a a') a a' *
              GoldbachExplicitModeledMajor.coefficient (dilatedModelGenericPart q a a') n)
        else 0
```

from `dilatedModelArithmeticPair_eq_exceptional_mul_classical`.  With
`d = dilatedModelExceptionalPart q a a'` and `r = dilatedModelGenericPart q a a'`, `d · r = q`
(`dilatedModelExceptionalPart_mul_genericPart`) and `d.Coprime r`.  On the coprime side `d = 1` and
`r = q`, which is exactly why `dilatedModelCoprimeJointMode_mul_phase` collapses to
`coefficient q n · coprimeUnitJointMode`; off the coprime side the reduced modulus `d` is explicit.

### 228.4 The exceptional dyadic mass in those coordinates

```lean
theorem exceptionalDyadicMass_eq_arithmeticPair_shell (n q ℓ : ℕ) :
    exceptionalDyadicMass n q ℓ =
      ∑ m ∈ dilatedModelFrequencyShell n ℓ,
        ‖(all-atom arithmetic-pair sum at m) − (atom-coprime arithmetic-pair sum at m)‖
```

### 228.5 What remains, and an honest size caveat

Both masses are now in coordinates where the singular-series machinery applies, but **no estimate
follows yet**:

1. **`coprimeUnitDyadicMass`** (M227) still has no bound — it is the Dirichlet-kernel convolution
   `dilatedModelCoprimeUnitJointMode`.
2. **`exceptionalDyadicMass`** now has the reduced modulus explicit, but the size comparison against
   the coprime part is *not* obviously favourable.  For an atom `a` sharing a prime with `q`, the
   coefficient becomes `coefficient r n` with `r = q / d`, and `1/φ(r) ≥ 1/φ(q)` — i.e. **larger**
   per term, not smaller.  What is smaller is the number of such atoms: roughly
   `lowCut n · (1 − φ(q)/q) ≈ lowCut n · Σ_{p ∣ q} 1/p`.  Whether the product still beats the coprime
   contribution is an open question, not something this milestone establishes.

So the plan's step 3 ("if the exceptional estimate is crude but smaller than the coprime main
contribution, the tail may still close") is **not yet verified**.  The honest position is that the
coordinates are right and the estimate is outstanding.

### 228.6 Verification

* `lake env lean ../research/b1b1-port/b1b1_port.lean` → **exit 0, 0 errors** (one iteration: a
  redundant `ring` after a `rw` that had already closed the goal).
* `b1b1_port.lean` 27 944 lines, **0 real `sorry`**; namespace balance 16 opens / 16 ends.
* No new imports; community closure unchanged.
* `#print axioms` on `dilatedModelJointMode_mul_phase_eq_exceptional_classical`,
  `dilatedModelExceptionalJointMode_mul_phase_eq_arithmeticPair_diff`,
  `dilatedModelJointMode_mul_phase_eq_arithmeticPair_sum` and
  `exceptionalDyadicMass_eq_arithmeticPair_shell`: each
  `[propext, Classical.choice, Quot.sound]`.  No `sorryAx`, no `Lean.ofReduceBool`,
  no `Lean.trustCompiler`.

Landmine: in `dilatedModelJointMode_mul_phase_eq_exceptional_classical`,
`rw [dilatedModelArithmeticPair_eq_exceptional_mul_classical n q a a' hq]` closes the goal outright,
so a following `ring` errors "No goals to be solved" — the recurring landmine.  The statement is
exactly the rewrite, so no rearrangement is needed.

## Milestone 229: the dyadic `ℓ¹` sum collapses to an `ℓ²` norm

M227–M228 put both tail masses in arithmetic-pair coordinates, but the tail bound
`abs_dilatedModelDenominatorTail_le_dyadic` is a **dyadically weighted `ℓ¹` sum**

```text
Σ_ℓ (Σ_{m ∈ shell ℓ} ‖f m‖) / (π · 2^ℓ)
```

This milestone removes the `ℓ¹`/`ℓ²` mismatch.

### 229.1 The reduction (proved)

```lean
theorem sum_shell_l1_div_pow_le_l2 (n : ℕ) (f : ℤ → ℂ) :
    (∑ ℓ ∈ Finset.range (dilatedModelFrequencyShellCount n),
        (∑ m ∈ dilatedModelFrequencyShell n ℓ, ‖f m‖) / (2 : ℝ) ^ ℓ) ≤
      2 * Real.sqrt (∑ m ∈ dilatedModelNonzeroFrequencySet n, ‖f m‖ ^ 2) *
        Real.sqrt (∑ m ∈ dilatedModelNonzeroFrequencySet n, (1 / |(m : ℝ)|) ^ 2)
```

Two ingredients:

```lean
theorem one_div_two_pow_le_two_div_abs {n ℓ : ℕ} {m : ℤ}
    (hm : m ∈ dilatedModelFrequencyShell n ℓ) :
    1 / (2 : ℝ) ^ ℓ ≤ 2 / |(m : ℝ)|

theorem sum_shells_eq_sum_nonzero (n : ℕ) (g : ℤ → ℝ) :
    (∑ ℓ ∈ Finset.range (dilatedModelFrequencyShellCount n),
        ∑ m ∈ dilatedModelFrequencyShell n ℓ, g m) =
      ∑ m ∈ dilatedModelNonzeroFrequencySet n, g m
```

The first uses `mem_dilatedModelFrequencyShell` (`2^ℓ ≤ m.natAbs < 2^{ℓ+1}`): since
`|m| < 2^{ℓ+1}`, we get `1/2^ℓ = 2/2^{ℓ+1} ≤ 2/|m|`.  The second is
`Finset.sum_fiberwise_of_maps_to` — the shells are the fibres of `m ↦ Nat.log 2 m.natAbs`, and every
`m` in the nonzero set has `m.natAbs ≤ 2·envelope`, so its logarithm lies in
`range (Nat.log 2 (2·envelope) + 1)`.  Cauchy–Schwarz (`Finset.sum_mul_sq_le_sq_mul_sq`) then gives
the stated bound.

### 229.2 Why this matters

With the `ℓ²` norm in hand, the **Parseval route becomes available**.  The port already has

```lean
theorem integral_poly_norm_sq_mul_nat_parseval (N a : ℕ) (b : ℕ → ℂ) (ha : 0 < a) :
    (∫ t in (0 : ℝ)..1, ‖GoldbachWindow.poly N b ((a : ℝ) * t)‖ ^ 2) =
      ∑ k ∈ Finset.range N, ‖b k‖ ^ 2
```

So an `ℓ²` bound on `m ↦ dilatedModelCoprimeJointMode n q m` — i.e. on
`Σ_m ‖coprimeUnitJointMode n q m‖²`, which is the full-circle `L²` norm of the model's unit
exponential polynomial squared — would control the whole dyadic `ℓ¹` sum.  Without this milestone the
`ℓ¹` sum and the available `L²` machinery were talking past each other.

Concretely, for the coprime part the tail contribution is now

```text
Σ_{q ≥ 2} (2/π) · (1/φ(q)) · 2 · ‖coprimeUnitJointMode n q ·‖_{ℓ²} · (Σ_{m ≠ 0} 1/m²)^{1/2}
```

### 229.3 What remains

1. **The reciprocal-square factor.**  `Σ_{m ∈ nonzeroSet} 1/|m|² ≤ Σ_{m ≠ 0} 1/m² = π²/3`, so the
   factor is `π/√3 ≈ 1.81` — an `O(1)` constant.  This is **not yet proved**; it needs either
   `Real.hasSum_zeta_two` or the elementary telescoping bound
   `Σ_{k=1}^{M} 1/k² ≤ 1 + Σ_{k=2}^{M} 1/(k(k−1)) = 2 − 1/M ≤ 2`.
2. **The `ℓ²` bound on the modes.**  Nothing yet bounds
   `Σ_m ‖dilatedModelCoprimeJointMode n q m‖²` or
   `Σ_m ‖dilatedModelExceptionalJointMode n q m‖²`.  Via Parseval these are full-circle `L²` norms of
   the corresponding exponential polynomials, so M121–M123's full-circle energy machinery
   (`dilated_endpoint_fullCircle_energy_le`, `dilatedShortErrorFullCircleEnergy_le`,
   `GoldbachGRHKernel.full_parseval`) is the natural source.

So `DenominatorTailInput` is now reduced to two concrete estimates: a reciprocal-square constant, and
an `L²` (Parseval) bound on the model's coprime and exceptional joint modes.

### 229.4 Verification

* `lake env lean ../research/b1b1-port/b1b1_port.lean` → **exit 0, 0 errors** (three iterations).
* `b1b1_port.lean` 28 075 lines, **0 real `sorry`**; namespace balance 16 opens / 16 ends.
* No new imports; community closure unchanged.
* `#print axioms` on `sum_shell_l1_div_pow_le_l2`, `sum_shells_eq_sum_nonzero` and
  `one_div_two_pow_le_two_div_abs`: each `[propext, Classical.choice, Quot.sound]`.  No `sorryAx`,
  no `Lean.ofReduceBool`, no `Lean.trustCompiler`.

Landmines:

* `Finset.sum_fiberwise_of_maps_to` has `f` **implicit**, inferred from the explicit
  `s.filter (fun m => … = ℓ)` in the goal.  Writing `(f := fun m : ℤ => Nat.log 2 m.natAbs)` fails
  with "Function expected", and leaving it to inference from a `?_` hypothesis fails with
  "typeclass instance problem is stuck: `DecidableEq ?m`".  Use `trans` with an explicit filtered
  intermediate, exactly as Mathlib does in `Mathlib/Data/Nat/Choose/Sum.lean`.
* `Nat.log_le_log` does not exist in this Mathlib; the port's own idiom is
  `Nat.log_mono_right h` (see lines 5611, 10940).
* `rw [Int.abs_eq_natAbs, Int.cast_natCast]` on `(m.natAbs : ℤ) = |(m : ℤ)|` fails on the *second*
  rewrite: the first already produces `↑m.natAbs = ↑m.natAbs`.  Use the lemma as a term instead,
  `(Int.abs_eq_natAbs m).symm`.

## Milestone 230: the reciprocal-square constant is `π²/3`

M229 reduced the dyadic `ℓ¹` sum to `2·‖f‖_{ℓ²}·(Σ_{m ≠ 0} 1/|m|²)^{1/2}`.  This milestone bounds the
reciprocal-square factor, so the whole factor is `π/√3 ≈ 1.81` — an `O(1)` constant.

### 230.1 The one-sided input

```lean
theorem sum_Icc_inv_sq_le_zeta_two (M : ℕ) :
    (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2) ≤ Real.pi ^ 2 / 6
```

from `Real.hasSum_zeta_two : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (π ^ 2 / 6)`
(`Mathlib/NumberTheory/ZetaValues.lean`), via `HasSum.tsum_eq` and
`Summable.sum_le_tsum (s) (fun k _ => by positivity)`.

### 230.2 The two-sided reduction

```lean
theorem sum_pos_inv_sq_le {S : Finset ℤ} {M : ℕ}
    (hpos : ∀ m ∈ S, 0 < m) (hhi : ∀ m ∈ S, m ≤ (M : ℤ)) :
    (∑ m ∈ S, (1 : ℝ) / (m : ℝ) ^ 2) ≤ ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2

theorem sum_neg_inv_sq_le {S : Finset ℤ} {M : ℕ}
    (hneg : ∀ m ∈ S, m < 0) (habs : ∀ m ∈ S, m.natAbs ≤ M) :
    (∑ m ∈ S, (1 : ℝ) / (m : ℝ) ^ 2) ≤ ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2
```

Each is `Finset.sum_image` with `Set.InjOn` — `m ↦ m.toNat` on positives, `m ↦ m.natAbs` on negatives —
followed by `Finset.sum_le_sum_of_subset_of_nonneg`.  The image lands in `Icc 1 M` because the
hypothesis bounds `m` (resp. `m.natAbs`) by `M`.

### 230.3 The constant

```lean
theorem sum_nonzeroFrequencySet_inv_abs_sq_le (n : ℕ) :
    (∑ m ∈ dilatedModelNonzeroFrequencySet n, (1 / |(m : ℝ)|) ^ 2) ≤ Real.pi ^ 2 / 3
```

The nonzero frequency set is `(Icc (−E) (2E)).filter (m ≠ 0)` with
`E = dilatedModelFrequencyEnvelope n`, so it splits into positives (`m ≤ 2E`) and negatives
(`|m| ≤ E ≤ 2E`).  Each side is at most `Σ_{k=1}^{2E} 1/k² ≤ π²/6`, and the two-sided total is
`2·π²/6 = π²/3`.  The rewrite `(1/|m|)² = 1/m²` uses `div_pow`, `one_pow` and `sq_abs`.

### 230.4 Consequence for `DenominatorTailInput`

Combined with M229, the dyadic `ℓ¹` sum is now

```text
Σ_ℓ (Σ_{m ∈ shell ℓ} ‖f m‖) / 2^ℓ   ≤   (2π/√3) · ‖f‖_{ℓ²}
```

so the only outstanding estimate for the tail is the **`ℓ²` (Parseval) bound on the model's coprime
and exceptional joint modes** — M229 §229.3 item (b).  The `O(1)` constant is settled.

### 230.5 The usable form (proved)

```lean
theorem sum_shell_l1_div_pow_le_two_sqrt_pi_sq_div_three (n : ℕ) (f : ℤ → ℂ) :
    (∑ ℓ ∈ Finset.range (dilatedModelFrequencyShellCount n),
        (∑ m ∈ dilatedModelFrequencyShell n ℓ, ‖f m‖) / (2 : ℝ) ^ ℓ) ≤
      2 * Real.sqrt (∑ m ∈ dilatedModelNonzeroFrequencySet n, ‖f m‖ ^ 2) *
        Real.sqrt (Real.pi ^ 2 / 3)
```

M229 composed with the `π²/3` constant.  So the tail's `ℓ¹` dyadic sum is now controlled by
`2·√(π²/3) ≈ 3.63` times the `ℓ²` norm — the `O(1)` constant is settled and the only outstanding
estimate is the **`ℓ²` (Parseval) bound on the model's coprime and exceptional joint modes**.

### 230.6 Verification

* `lake env lean ../research/b1b1-port/b1b1_port.lean` → **exit 0, 0 errors** (three iterations).
* `b1b1_port.lean` 28 244 lines, **0 real `sorry`**; namespace balance 16 opens / 16 ends.
* No new imports; community closure unchanged.
* `#print axioms` on `sum_nonzeroFrequencySet_inv_abs_sq_le`,
  `sum_shell_l1_div_pow_le_two_sqrt_pi_sq_div_three` and `sum_Icc_inv_sq_le_zeta_two`: each
  `[propext, Classical.choice, Quot.sound]`.  No `sorryAx`, no `Lean.ofReduceBool`,
  no `Lean.trustCompiler`.

Landmines:

* `hasSum_zeta_two` is in the **root** namespace (`Mathlib/NumberTheory/ZetaValues.lean`), not
  `Real.hasSum_zeta_two`.  Dot notation on a theorem name needs parentheses:
  `(hasSum_zeta_two).tsum_eq`, `(hasSum_zeta_two).summable.sum_le_tsum …`.
* `Int.natAbs_of_nonneg : 0 ≤ a → ↑a.natAbs = a` and `Int.toNat_of_nonneg` are equalities **in `ℤ`**,
  not `ℕ`.  And `(m : ℕ)` for `m : ℤ` *is* `m.toNat`, so a statement like `m.toNat = (m : ℕ)` is
  vacuous.  Use `natAbs` on both signs, cast the injectivity equation to `ℤ`, and only then rewrite.
* `rw [Int.abs_eq_natAbs, Int.cast_natCast]` on `(m.natAbs : ℤ) = |(m : ℤ)|` fails on the *second*
  rewrite — the first already produces `↑m.natAbs = ↑m.natAbs`.  Use `(Int.abs_eq_natAbs m).symm` as a
  term.
* `Set.InjOn` hypotheses arrive beta-unreduced as `(fun m => m.natAbs) m₁ = (fun m => m.natAbs) m₂`;
  `dsimp at h` before rewriting.

## Milestone 231: the denominator tail does not close — a `polylog` gap

M229–M230 were correct and settled the `O(1)` constant, but this milestone records that **neither the
`ℓ²`/Parseval route nor the direct `1/|m|` route closes `DenominatorTailInput`** with the available
tools.  README-only; `b1b1_port.lean` is unchanged, so the M230 build and its axiom audit stand.

### 231.1 The `ℓ²`/Parseval route is the wrong tool (loss `~√n/log n`)

M229+M230 give `Σ_ℓ mass_ℓ/2^ℓ ≤ 2·√(π²/3)·‖f‖_{ℓ²}`.  That is correct, but it is **lossy** here: for
a mode spread over the frequency envelope, the dyadic `ℓ¹` sum is `#shells × avg` while the `ℓ²`
bound is `2c·√(2E)·avg`.  The ratio is `√(2E)/#shells ≈ √(2n)/log n`.

Measured on the actual model (`coprimeUnitJointMode`, `q = 1`, real cutoffs, `Σ_m ‖f m‖/|m|` versus
`2√(π²/3)·‖f‖₂`):

| `n` | direct `Σ‖f m‖/\|m\|` | `2√(π²/3)·‖f‖₂` | ratio | `√(2n)/log n` |
|---|---|---|---|---|
| 2 000 | 8 103.7 | 88 079.5 | 10.87 | 8.32 |
| 6 000 | 8 864.9 | 160 374.8 | 18.09 | 12.59 |

The ratio grows as predicted.  **So a Parseval `ℓ²` bound on the joint modes cannot close the tail** —
it is worse than the object it is bounding, by a factor tending to infinity.

### 231.2 The direct route gives `n·log⁵n`, not `o(n)`

The direct object is `Σ_m ‖f m‖/|m|`, which by the atom structure is bounded by

```text
Σ_{a,a' ∈ (U,L]} |w_a|·|w_{a'}| · Σ_{j ∈ Ioc U (n/a)} Σ_{k ∈ Ioc U (n/a')} 1/|a·j + a'·k − n|
  ≍  (Σ_{a ∈ (U,L]} |w_a|/a)² · n · log n
```

Measured against that prediction (`Σ_{a ∈ (U,L]} |w_a|/a ≈ ½·log²L`):

| `n` | `U` | `L` | `(Σ\|w_a\|/a)²·n·log n` | measured tail | ratio |
|---|---|---|---|---|---|
| 1 000 | 1 | 5 | 11 376.7 | 20 703.8 | 1.82 |
| 4 000 | 1 | 7 | 123 090.7 | 234 113.8 | 1.90 |
| 16 000 | 1 | 11 | 1 009 680.8 | 2 429 696.3 | 2.41 |

(Here "measured tail" is `Σ_{q=2}^{B} (1/φ(q))·Σ_m ‖mode_q(m)‖/|m|`, the coprime part of the tail with
M227's `1/φ(q)` factor.)  The prediction matches within a factor `≈ 2`, and `tail/n` grows:
`20.7 → 58.5 → 151.9`, i.e. `tail ≈ n·log^{5.7}n`.

**These are conditional heuristics — numerical evidence on the actual model, not a proof.**  The
analytic estimate behind them is `Σ_{j,k} 1/|a j + a' k − n| ≍ n·log n/(a a')`, i.e. the harmonic sum
along the lattice line, which is elementary.

### 231.3 The gap, and what would close it

The gap is `polylog` — far smaller than M220's `n^{1/3}` or M224's `n^{1/16}` — but it is real.  It is
exactly the passage

```text
(Σ_{a ∈ (U,L]} |w_a|/a)²   ≍   log⁴ L        (absolute values)
(Σ_{a ∈ (U,L]}  w_a /a)²   ≍   O(1)          (signed — needs PNT-level cancellation)
```

with `w_a = lowMoebiusWeight U a = Σ_{d | a, d > U} μ(d)`.  The signed sum is a Mertens-type quantity:
`Σ_{a ≤ L} w_a/a` is small only by a quantitative PNT for the truncated Möbius weights — **the same
kind of input M220 found unavailable for `tauCoeff` and M224 found unavailable for the offset
correlation.**

So `DenominatorTailInput` is not an elementary estimate.  It needs a cancellation input of the same
nature as `SignedPrimeCorrelationInput`.

### 231.4 Consequence for `hmain`

`hmain` has **three** hard inputs, all of the same nature:

| input | obstruction |
|---|---|
| `SignedPrimeCorrelationInput` | square-root cancellation for a band-coefficient binary correlation at nonzero offsets (M224: nothing in the repo supplies it) |
| `DenominatorTailInput` | needs `(Σ_a w_a/a)²` in place of `(Σ_a \|w_a\|/a)²` — a quantitative PNT for the truncated Möbius weights (this milestone) |
| `PrincipalArcDeviationInput` | a minor-arc integral of the unit bilinear convolution (M226 §226.5) |

The tail is no longer the "bounded, concrete" input it appeared to be in M226–M230: the reductions
there were correct and useful — they isolated the `1/φ(q)` factor, lifted the exceptional/generic
factorisation, and settled the `O(1)` constant — but the estimate they reduce to needs cancellation.

`hlarge` remains separately open (M220/M224).  The response requires both.

## Milestone 232: CORRECTION to M231 — the Möbius sieve was buggy, and the unification claim is withdrawn

Two corrections to M231.  Neither changes the Lean: `b1b1_port.lean` is unchanged (28 244 lines,
0 real `sorry`), so the M230 build and its axiom audit stand.

### 232.1 Correction 1 — M231's numerics used a wrong Möbius function

M231's measurements were computed with a linear sieve that returned wrong values on semiprimes and
other composite numbers: `μ(6)`, `μ(10)`, `μ(15)` came out `−1` instead of `+1` (56 mismatches in
`1..199`).  Every "measured tail" figure in M231 §231.2 is therefore invalid.

With a sieve verified against a direct factorisation (`0` mismatches in `1..5000`):

| `n` | `U` | `L` | `B` | M231 (wrong `μ`) | corrected | corrected `tail/n` |
|---|---|---|---|---|---|---|
| 1 000 | 1 | 5 | 9 | 20 703.79 | 20 703.79 | 20.70 |
| 4 000 | 1 | 7 | 15 | 234 113.77 | **194 223.75** | 48.56 |
| 16 000 | 1 | 11 | 25 | 2 429 696.34 | **1 857 631.08** | 116.10 |

(The `n = 1000` row is unchanged because `A = {2,3,4,5}` contains no semiprime, so the buggy sieve
happened to agree there.)

**The qualitative conclusion survives**: `tail/n` still grows, `20.7 → 48.6 → 116.1`, i.e.
`tail ≈ n·log^{4.7}n` — over the `o(n)` budget by a `polylog` factor.  The exponent is `≈ 4.7`, not the
`5.7` M231 reported.  These remain conditional heuristics, not a proof.

### 232.2 Correction 2 — the unification claim is withdrawn

M231 §231.4 asserted that all three `hmain` inputs and `hlarge` "reduce to the same missing analytic
ingredient: a quantitative PNT for the truncated Möbius weights", and called it "a single, well-posed
target".  **That is not established, and is withdrawn.**  Specifically:

1. **The tail's signed replacement is a proposed route, not a proved necessity.**  The tail is a signed
   sum of joint modes against sinc kernels.  Passing from `(Σ_a |w_a|/a)²` to `(Σ_a w_a/a)²` requires
   a new rearrangement; no such rearrangement exists in the port, and no proof that it would suffice
   has been given.  *One possible route* is to exploit signed cancellation in the Möbius-weighted atom
   sums, but the required joint-mode estimate remains to be formulated and proved.
2. **A one-dimensional mean-value estimate does not imply the binary correlation estimate.**
   `SignedPrimeCorrelationInput` concerns a binary anti-diagonal correlation — a *second-moment*
   object.  Bounds on harmonic Möbius sums are *mean-value* estimates.  Conflating them is wrong: that
   input needs a dispersion, variance, or higher-moment argument.
3. **The principal-arc input is genuinely different.**  `PrincipalArcDeviationInput` is a minor-arc
   exponential-sum integral; a quantitative harmonic Möbius bound does not by itself control Fourier
   oscillation over an arc complement.
4. **`hlarge` has not been reduced to such an estimate either.**  M223–M224 produced no reduction of
   `hlarge` to a single truncated-Möbius statement; it still needs signed joint `(q,z)` actual/model
   dispersion, with both binary-correlation and model-side components.
5. **No well-posed common target was stated** — no exact proposition, uniformity ranges, norm, or
   error rate.  Calling it "one target" was unsupported.
6. **M218 already supplies a specific quantitative coprime Möbius harmonic bound locally**, so the
   missing input must be distinguished from it rather than described as generically unavailable.
   `coprimeMoebiusLogBound : CoprimeMoebiusLogBound` gives
   `|Σ_{n ≤ x, (n,q)=1} μ(n)/n| ≤ 2.8·(q/φ(q))/log(x/q)`, discharged from the imported GRH via the
   Ramaré/RSBounds chain, and M211's adapter turns it into
   `|M_r(x)| ≤ 5.6·(r/φ(r))/log x` for `r² ≤ x`.

### 232.3 What the corrected numerics do show

With the correct `μ`, the signed and absolute atom sums differ substantially — which is the
*evidence* behind route (1), not a proof:

| `U` | `L` | `Σ_{a∈(U,L]} w_a/a` | `Σ_{a∈(U,L]} \|w_a\|/a` | cancellation | `#positive w_a` |
|---|---|---|---|---|---|
| 1 | 10 | −1.9290 | 1.9290 | 0.0000 | 0 |
| 2 | 31 | −1.3681 | 1.3681 | 0.0000 | 0 |
| 3 | 177 | −0.6717 | 1.9922 | 0.6629 | 29 |
| 5 | 1 000 | 0.2155 | 3.0834 | 0.9301 | 266 |
| 8 | 5 000 | 0.0727 | 3.1303 | 0.9768 | 1 095 |
| 16 | 50 000 | −0.5223 | 3.2519 | 0.8394 | 7 425 |

The signed sum stays bounded while the absolute sum grows like `log²L`.  This is consistent with the
signed sum being a Mertens-type quantity — and M218's chain makes a quantitative harmonic Möbius bound
available locally — but **no rearrangement in the port connects that one-dimensional bound to the
joint-mode estimate the tail needs.**

### 232.4 Corrected position

`hmain` has three open analytic inputs, and they are **distinct obligations**:

| input | nature |
|---|---|
| `SignedPrimeCorrelationInput` | second-moment / dispersion for a binary anti-diagonal correlation |
| `DenominatorTailInput` | joint-mode estimate against sinc kernels; absolute-value majorants lose essential cancellation, and a signed rearrangement is a possible but unproved route |
| `PrincipalArcDeviationInput` | minor-arc exponential-sum integral |

`hlarge` remains separately open and has not been reduced to any of these.  Recent work (M226–M231)
shows that absolute-value majorants lose essential cancellation, but **no common reduction among the
three `hmain` inputs — or between them and `hlarge` — has been proved.**  A quantitative
truncated-Möbius estimate may well be useful, especially for the tail, but the binary correlation, the
principal minor-arc integral, and the large-modulus dispersion remain distinct analytic obligations.

## Milestone 233: audit of the three supported lemmas against the `hmain` inputs — no route closes

Three trusted modules were offered as candidate tools for `hmain`:
`Conjectures.Goldbach.SharpSingularSeriesRatios`, `Conjectures.Goldbach.SelbergSharpLargeSieve`,
`Conjectures.Goldbach.ChowlaMajorArcBilinearForm`.  All three are in `verified-imports.json`.
**None of them closes any of the three `hmain` inputs.**  README-only; `b1b1_port.lean` is unchanged
(28 244 lines, 0 real `sorry`), so the M230 build and its axiom audit stand.

### 233.1 `SharpSingularSeriesRatios` — different object, no bridge found

The module's main theorem bundles sharp ratio constants for the **twisted** Goldbach singular series
`S(α,β,m)` (an infinite series over `q`, twisted by primitive Dirichlet characters `α, β` of
conductors `r, s`) against the untwisted `O(m) = S(1,1,m)`:

```text
(∀ K, (∀ r s α β, α.IsPrimitive → β.IsPrimitive → ∀ m, 0 < m → Even m → ¬X α β m →
  ‖S α β m‖ ≤ K·‖O m‖) ↔ √5/3 ≤ K)
∧ (∀ r χ ψ, χ.IsPrimitive → ψ.IsPrimitive → χ*ψ = 1 → ∀ m, … → 3·‖S χ ψ m‖ ≤ ‖O m‖)
∧ (∀ p prime ≥ 3, ∃ χ quadratic mod p, ∀ m, … → (p−2)·‖S χ P m‖ = ‖O m‖ ∧ (p−2)·‖S χ χ m‖ = ‖O m‖)
```

plus a Pintz-type explicit-formula count bound.

**What `hmain` needs** is a bound or normalisation on
`GoldbachExplicitModeledMajor.coefficient q n = BandTail.F n q / q`, a **single-modulus real number**
already bounded by `1/φ(q)` (`dilatedModelHarmonicCoeff_abs_le`), with `BandTail.F n q = q·(coefficient q n).re`.

These are different objects: a global character-twisted series versus a per-modulus coefficient.  The
sharp constants `√5/3`, `1/3`, `1/(p−2)` describe how much a *twist contracts the whole series*; they
say nothing directly about one local factor.  A "principal-coefficient normalisation lemma" would need
an identity relating `coefficient q n` to a local factor of `O(m)` — **no such identity was found.**
The module's local structure (`coefficient_prime_product`, `coefficient_not_squarefree`, `F_mult`)
exists, but nothing bridges it to `S`.

### 233.2 `SelbergSharpLargeSieve` — right family, wrong order

The statement is exactly the Selberg large sieve:

```text
∀ M N x δ a, 0 < δ →
  (∀ i ≠ j, δ ≤ |x i − x j − round(x i − x j)|) →
  (∑ i, ‖∑ k ∈ range (N+1), a k · e(k·x i)‖²) ≤ (N + max 1 (2/δ)) · ∑ k ∈ range (N+1), ‖a k‖²
```

It bounds the **discrete `L²` of an exponential sum at `δ`-separated points**.  Checked against each
input:

* **`DenominatorTailInput`** — M231/M232 showed the `ℓ²` route is lossy by `~√n/log n` there, and the
  tail needs the `1/|m|`-weighted `ℓ¹` sum.  `ℓ²` energy machinery is not what it needs.
* **`SignedPrimeCorrelationInput`** — a binary anti-diagonal correlation
  `Σ_{a,a'} w_a w_{a'} Σ_{j,k} [a·j + a'·k = n]·(Λ(j)Λ(k) − 1)`, not an evaluation of an exponential
  sum at separated points.  Same *family* (second moment), different object.
* **`PrincipalArcDeviationInput`** — this is the closest, but the order is wrong.  The deviation is
  `∫_{complement} G(t)²·e(−nt) dt` with `G(t) = Σ_a w_a Σ_{U<j≤n/a} e(a·j·t)`.  Its absolute-value
  majorant is `∫|G|²`, and Parseval gives `∫_0^1|G|² = Σ_a w_a²·(n/a)`.  Measured (conditional
  heuristic, real cutoffs):

  | `n` | `U` | `L` | `Σ_a w_a²·(n/a)` | `/n` |
  |---|---|---|---|---|
  | 10⁴ | 1 | 10 | 19 289.68 | 1.9290 |
  | 10⁶ | 2 | 31 | 1 368 130.70 | 1.3681 |
  | 10⁹ | 3 | 177 | 1 992 225 845.06 | 1.9922 |
  | 10¹² | 5 | 1 000 | 3 355 969 921 502.69 | 3.3560 |

  So `∫|G|² ≈ n·log(L/U)`, already over the `o(n)` budget by `log n` — before any large sieve.  And
  the large sieve *loses* relative to Parseval: with `δ ~ 1/B² = n^{−2/3}` and `N ~ n`, the factor is
  `N + 2/δ ~ n`, so it is worse than the Parseval value by a factor `~n`.  The genuine need is
  `∫|G|⁴`, or cancellation of `e(−nt)` against `G²` — a minor-arc problem the large sieve does not
  address.

### 233.3 `ChowlaMajorArcBilinearForm` — a template with different geometry

The conclusion is `‖S_Y_maj‖ ≤ C·M·N₀·Y/L^{A_Q}` for a major-arc bilinear form with smooth weights
`η, ψ`, over

```text
M_arc = {θ ∈ [0,1] | ∃ q ≤ ⌊L^{A₀}⌋₊, ∃ j ∈ Icc (−q) (2q), gcd j q = 1, |θ − j/q| ≤ 2·L^{A₀}/Y}
```

Its geometry (`q ≤ L^{A₀}`, radius `2L^{A₀}/Y`) and its objects (smoothed bilinear form with `β`-weights)
differ from ours (`q ≤ cutoffB n = n^{1/3}`, radius `cutoffH n/(q·n)`).  It is a **methodological
template**, not a usable lemma.

### 233.4 Position

`hmain` still has three open analytic inputs, unchanged and unreduced:

| input | obstruction | does any of the three help? |
|---|---|---|
| `SignedPrimeCorrelationInput` | second-moment/dispersion for a binary anti-diagonal correlation | no — different object |
| `DenominatorTailInput` | joint-mode estimate against sinc kernels; absolute-value majorants lose essential cancellation | no — `ℓ²` is lossy here (M231/M232) |
| `PrincipalArcDeviationInput` | minor-arc integral of `G²e(−nt)`; `∫\|G\|²` alone is `n·log n` | no — right family, wrong order |

`SharpSingularSeriesRatios` needs an identity to `coefficient q n` that was not found;
`SelbergSharpLargeSieve` is a second-moment tool of the right kind but the wrong order for every
input; `ChowlaMajorArcBilinearForm` is a template with different geometry.  `hlarge` remains
separately open and was not reduced by any of them either.

## Milestone 234: audit of `~/github.com/openai/math` — nothing closes an obligation, but the modulus range is ruled out as the obstruction for `hlarge`

Audited the OpenAI mathematics collection (736 manuscripts, 376 families, ~192 000 Lean files,
249 formalization notes).  **No lemma there closes `SignedPrimeCorrelationInput`,
`DenominatorTailInput`, `PrincipalArcDeviationInput`, or `hlarge`.**  It does, however, produce
one precise *negative* result about `hlarge` and three portable tools.  README-only;
`b1b1_port.lean` is unchanged (28 244 lines, 0 real `sorry`), so the M230 build and its
`[propext, Classical.choice, Quot.sound]` audit stand.

### 234.0 Why nothing can be imported directly

* **Toolchain mismatch.**  `lean/lean-toolchain` there is `leanprover/lean4:v4.34.1`; ours is
  `v4.36.0`.  No declaration can be imported.
* **Not in the trusted index.**  `OAI.*` appears nowhere in `verified-imports.json`, so even at a
  matching toolchain it would be a maintainer decision (and the community-closure budget is
  11/16).
* Therefore the value is **mathematical**: arguments to re-prove, and exact statements to port.

The collection has 31 number-theory results.  Four matter here: **007** (two-point Chowla /
corrected binary Elliott), **003** (quasi-Riemann hypothesis), **026** (large prime gaps), and
**013** (Ostmann's inverse Goldbach).  `OAI/NumberTheory/PrimeGaps` (55 files) is by far the
richest library.

### 234.1 Family 007 — the wrong weight class *and* the wrong geometry

The only correlation result in the collection.  Its three proved statements:

```text
liouville_log_saving :
  ∃ c > 0, ∀ a₁ a₂ b₁ b₂, 0 < a₁ → 0 < a₂ → a₁·b₂ ≠ a₂·b₁ →
    ∃ C > 0, ∀ X ≥ 3, ‖Σ_{n ≤ X} λ(a₁n+b₁)·λ(a₂n+b₂)‖ ≤ C·X/(log X)^c

binary_corrected_elliott :
  f₁ f₂ multiplicative, 1-bounded, one uniformly nonpretentious →
    Σ_{n ≤ N} f₁(n+h₁)·f₂(n+h₂) / N → 0

affine_corrected_elliott : the same for f₁(a₁n+b₁)·f₂(a₂n+b₂)
```

What `SignedPrimeCorrelationInput` needs is

```text
dilatedDiagonalPrimeErrorJointMode n 0
  = Σ_{a,a' ∈ (U,L]} w_a·w_{a'} Σ_{j ∈ (U,n/a]} Σ_{k ∈ (U,n/a']}
      [a·j + a'·k − n = 0]·(Λ(j)·Λ(k) − 1)
```

Two **independent** mismatches, either of which alone is fatal:

1. **Weight class.**  Elliott/Halász/MRT are built on `‖f n‖ ≤ 1`.  `Λ` is unbounded.  The whole
   machinery (`Halasz*` — 60 files; `MRT*` — 80 files; `PretentiousDistance`; `SieveModel`) is
   unusable for a `Λ`-weighted sum.
2. **Geometry.**  Elliott is a *single-variable* correlation, `f₁(n+h₁)f₂(n+h₂)` or
   `f₁(a₁n+b₁)f₂(a₂n+b₂)`.  Ours is a *two-variable anti-diagonal* `a·j + a'·k = n`.  Substituting
   `k = (n − a·j)/a'` leaves a non-integral second argument.  Even morally, the inner sum at
   `a = a' = 1` is `Σ_{j+k=n} Λ(j)Λ(k) − n`, the binary Goldbach singular-series error — the
   Hardy–Littlewood binary problem, not two-point Chowla.  Nothing in the collection touches it.

### 234.2 `BombieriVinogradov` is proved there — and it rules out one explanation for `hlarge`

`OAI/NumberTheory/PrimeGaps/MangoldtBounds.lean:101`:

```text
def BombieriVinogradov : Prop :=
  ∀ A > 0, ∃ b > 0, ∃ M > 0, ∃ x₀ > 1, ∀ x ≥ x₀,
    (∑ q ∈ Finset.Icc 1 ⌊x^(1/2)·(log x)^(-b)⌋₊, (endpointError x q : ℝ)) ≤ M·x·(log x)^(-A)

endpointError x q = sup over c coprime to q of
  |residuePrefix Λ ⌊x⌋₊ q c − x/φ(q)|
```

and it is **proved unconditionally**: `Main.lean:158`
`theorem bombieriVinogradov : BombieriVinogradov := bombieriVinogradov_of_siegelWalfisz siegelWalfisz`
— i.e. from their own zero-free half-plane (family 003).

**The negative result.**  Our `hlarge` is
`LargeMajorArcDiscrepancy dilatedPrimeModel longModulusCutoff`, and
`largeShiftedArcSum n R F = shiftedArcSumFilter n (fun q => R < q) F`, so it concerns exactly

```text
q ∈ (longModulusCutoff n, cutoffB n] = (log₂(n / lowCut n), ⌊n^(1/3)⌋₊]
```

with `longModulusCutoff n ≤ 2·log n` (`longModulusCutoff_le_two_log`).  That range is **strictly
inside** the Bombieri–Vinogradov range `q ≤ n^(1/2)·(log n)^(-b)`.  Consequently:

* **The modulus range is not the obstruction for `hlarge`.**  A level-of-distribution statement
  covering every modulus in `hlarge` is available — unconditionally in that library, and a
  fortiori from the GRH we already import (M218).  This sharpens M223's verdict ("feasible only
  conditional on a dispersion (square-root) estimate"): *dispersion over the modulus range is
  precisely what is **not** missing.*
* **What is missing is the bridge.**  BV is a pointwise-in-arithmetic-progression estimate for `Λ`.
  `hlarge` is a *shifted-arc `β`-integral* discrepancy,
  `Σ_q Σ_{a coprime q} e(−n·a/q)·∫_{−ρ}^{ρ} (actual − model)(a/q + β) dβ` with
  `ρ = cutoffH n/(q·n)`, whose model side is a *dilated Möbius-weighted* prime model.  No lemma in
  the collection converts an AP estimate into that joint `(q,z)` arc discrepancy.

### 234.3 `rational_additive_large_sieve` — right family, better constant than M233, still short

`OAI/NumberTheory/PrimeGaps/AdditiveSieve.lean`:

```text
additive_large_sieve (s : Finset ι) (θ : ι → ℝ) {D} (hD : 0 < D)
    (hsep : ∀ i j ∈ s, i ≠ j → ∀ m : ℤ, 1/D ≤ |θ i − θ j − m|) (N) (a : Fin N → ℂ) :
  (∑ i ∈ s, ‖∑ n : Fin N, a n·bvExp(n·θ i)‖^2) ≤ (N + D·harmonic D)·(∑ n, ‖a n‖^2)

rational_additive_large_sieve (s : Finset ℚ) {Q} (hQ : 0 < Q)
    (hs : ∀ r ∈ s, 0 ≤ r ∧ r < 1 ∧ r.den ≤ Q) (N) (a : Fin N → ℂ) :
  (∑ r ∈ s, ‖∑ n : Fin N, a n·bvExp(n·r)‖^2) ≤ (N + Q^2·harmonic (Q^2))·(∑ n, ‖a n‖^2)

rational_frequency_separation {r t : ℚ} {Q} (r,t ∈ [0,1)) (r ≠ t) (r.den ≤ Q) (t.den ≤ Q) (m : ℤ) :
  1/Q^2 ≤ |r − t − m|
```

plus the abstract `gram_large_sieve` (Gram-matrix form over any `InnerProductSpace ℂ E`), the
`bvExp` API, and `exponential_sum_bound` / `exponential_sum_centered` (geometric sums).

This is the **major-arc `L²` bound over rational points** — the same family as the
`SelbergSharpLargeSieve` audited in M233, but with the major-arc geometry built in and with
`rational_frequency_separation` supplying exactly the separation lemma we would need.  At our
`Q = cutoffB n = n^(1/3)` and `N ~ n` the factor is `n + n^(2/3)·Θ(log n) ≈ n`.

It still does **not** close `PrincipalArcDeviationInput`.  M233 measured the Parseval majorant
`∫_0^1|G|² = Σ_a w_a²·(n/a)`:

| `n` | `U` | `L` | `Σ_a w_a²·(n/a)` | `/n` |
|---|---|---|---|---|
| 10⁴ | 1 | 10 | 19 289.68 | 1.9290 |
| 10⁶ | 2 | 31 | 1 368 130.70 | 1.3681 |
| 10⁹ | 3 | 177 | 1 992 225 845.06 | 1.9922 |
| 10¹² | 5 | 1 000 | 3 355 969 921 502.69 | 3.3560 |

so `∫|G|² ≈ n·log(L/U)` is already over the `o(n)` budget before any sieve, and the genuine need is
`∫|G|⁴` or oscillation of `e(−nt)` against `G²` — a minor-arc problem the large sieve does not
address.  **Same verdict as M233, with a better constant.**

### 234.4 Three portable tools (the positive finding)

**(a) Reciprocal sums — directly usable, zero new imports.**  `harmonic : ℕ → ℚ` is in our pinned
Mathlib (`Mathlib/NumberTheory/Harmonic/Defs.lean:23`) and the port already uses it 184 times.

```text
sum_totient_reciprocal_le (Q : ℕ) :
  (∑ q ∈ Finset.Icc 1 Q, (1:ℝ)/(q.totient:ℝ)) ≤ (harmonic Q : ℝ)^2

reciprocal_totient_divisor_sum_le (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (Q : ℕ) :
  (∑ q ∈ Finset.Icc 1 Q, (∑ d ∈ q.divisors, f d)/(q.totient : ℝ)) ≤
    (∑ d ∈ Finset.Icc 1 Q, f d/(d.totient : ℝ))·(harmonic Q : ℝ)^2

sum_reciprocal_sq_le {S : Finset ℕ} {y : ℕ} (hy : 0 < y) (hS : ∀ n ∈ S, y < n) :
  (∑ n ∈ S, (1:ℝ)/(n:ℝ)^2) ≤ 1/(y:ℝ)

prime_divisor_reciprocal_sum_le {D y : ℕ} (hD : 0 < D) (hy : 1 < y)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ y < p ∧ p ∣ D) :
  (∑ p ∈ S, (1:ℝ)/(p:ℝ)) ≤ Real.log D / ((y:ℝ)·Real.log y)
```

The first two are exactly what `dilatedModelHarmonicCoeff_abs_le`
(`|BandTail.F n q / q| ≤ 1/φ(q)`) needs when summing over `q ∈ Icc 2 (cutoffB n)` — they sit
directly on top of M227's `coprimeDyadicMass_le_inv_totient_mul_unit` and M230's reciprocal-square
work.  `sum_reciprocal_sq_le` is a *tail* form of M230's `π²/3` identity, and is cleaner than going
through `hasSum_zeta_two`.

**(b) A library-clean Vaughan decomposition** (`CharacterErrors.lean:389`):

```text
vaughan_identity (U V : ℕ) :
  ArithmeticFunction.vonMangoldt =
    arithmeticCutoff U Λ + arithmeticCutoff V μ * log
      − arithmeticCutoff V μ * arithmeticCutoff U Λ * ζ
      + (μ − arithmeticCutoff V μ) * (Λ − arithmeticCutoff U Λ) * ζ

vaughanSecondCoefficient_eq (U n : ℕ) :
  vaughanSecondCoefficient U n = ∑ d ∈ n.divisors, if U < d then Λ d else 0
vaughanSecondCoefficient_nonneg (U n : ℕ) : 0 ≤ vaughanSecondCoefficient U n
vaughanSecondCoefficient_le_log (U n : ℕ) : vaughanSecondCoefficient U n ≤ Real.log n
vaughanSecondCoefficient_zero_of_le {U n : ℕ} (hn : n ≤ U) : vaughanSecondCoefficient U n = 0
vaughan_character_identity : the same identity after twisting by a Dirichlet character χ
```

M219 found that B12's `F` is a genuine Vaughan decomposition but on the *complementary (minor)* arc
set.  This is a clean `ArithmeticFunction`-level version with all three coefficient properties
(non-negative, `≤ log n`, supported on `n > U`) spelled out — a better starting point than B12.

**(c) Multiplicative large sieve for bilinear forms** (`VaughanIdentity.lean:167, 300`):

```text
bilinear_primitive_mean_le (Q M N : ℕ) (a : Fin M → ℂ) (b : Fin N → ℂ) :
  primitiveCharacterMean Q (fun _ χ => ‖sequenceCharacterSum a χ * sequenceCharacterSum b χ‖)
    ≤ √((M + Q²·harmonic(Q²))·(N + Q²·harmonic(Q²)))·sequenceSize a·sequenceSize b

triangular_primitive_mean_le (Q M N k : ℕ) (hk : N ≤ 2^k) (a) (b) (t) :
  … ≤ (k + 1)·√((M + Q²·harmonic(Q²))·(N + Q²·harmonic(Q²)))·sequenceSize a·sequenceSize b
```

This is the standard Type-II bilinear large-sieve constant.  Combined with (b) it is the classical
toolkit for a dispersion estimate — but it is *unconditional in the coefficients*, so it cannot by
itself produce the arithmetic cancellation `SignedPrimeCorrelationInput` needs.

### 234.5 What is weaker than what we already have

* **Family 003** (quasi-Riemann hypothesis: every Dirichlet `L`-function zero-free in `Re s > 7/8`,
  ruling out Landau–Siegel zeros) is **weaker** than the GRH we already import via
  `grh_show_term`'s `Main` (M218).  Their BV is derived from it through Siegel–Walfisz; ours is
  available *a fortiori*.  **No new power.**
* `TwoPointCorrelations/ModFive*` (explicit formula for a mod-5 character) and
  `MRTRamareIdentity` / `MRTRamareWeights` duplicate, at lower strength, what M218 already supplies
  (`ramareMoebius_of_finiteRH`, `abs_sum_moebius_div_coprime_le_log`).
* `SingularSeries.lean` / `SingularTails.lean` give a complete truncation-plus-tail apparatus
  (`singularLocal_log_bound`, `singularLocal_log_generic`, `singularTailBound`, `singularTail_error`,
  `singularSeries_eq_truncation_mul_tail`, plus a CRT/collision toolkit `siftedCount`,
  `normalizedSiftedCount`, `siftedCount_crt`, `siftedTuple_product`, `boxTuple_collision_count`) —
  but for the **Maynard–Tao admissible-tuple** singular series
  `∏_p (1 − ν_p/p)/(1 − 1/p)^{|H|}`, not our per-modulus `coefficient q n`.  **Same verdict as
  M233's audit of `SharpSingularSeriesRatios`: different object.**  It is the cleanest available
  *template* for a truncation/tail estimate.
* Ostmann's inverse Goldbach (family 013) is a *structural* statement — no finite modification of
  the primes is `A + B` with `|A|, |B| ≥ 2` — with a one-declaration `ExponentialSum.lean`.  Not a
  quantitative arc estimate.  Families 011/012 (Dickman), 021 (Jacobsthal), 022 (Duffin–Schaeffer),
  023 (Patterson cubic Gauss moments), 024 (totient asymptotic), 028 (Gaussian moat) concern
  different objects.

### 234.6 Position

| open obligation | obstruction | does `~/github.com/openai/math` help? |
|---|---|---|
| `SignedPrimeCorrelationInput` | second-moment/dispersion for a binary anti-diagonal `Λ` correlation | **no** — wrong weight class (Λ unbounded vs `‖f‖ ≤ 1`) *and* wrong geometry (single-variable vs anti-diagonal) |
| `DenominatorTailInput` | joint-mode estimate against sinc kernels; absolute-value majorants lose essential cancellation (M231/M232) | **no** — its tail apparatus is for a different singular series; but `sum_reciprocal_sq_le` / `prime_divisor_reciprocal_sum_le` / `sum_totient_reciprocal_le` are portable |
| `PrincipalArcDeviationInput` | minor-arc integral of `G²e(−nt)`; `∫\|G\|²` alone is `n·log n` | **no** — `rational_additive_large_sieve` is the right family with a better constant than M233's, still the wrong order |
| `hlarge` | signed joint `(q,z)` actual/model arc discrepancy | **no closure, but a sharp negative**: the modulus range `(log₂(n/lowCut n), n^{1/3}]` is strictly inside the Bombieri–Vinogradov range, so the *level of distribution* is not the obstruction — the *arc/β-integral bridge* is |

### 234.7 Recommendation

1. **Port `sum_totient_reciprocal_le` and `reciprocal_totient_divisor_sum_le`.**  Short,
   Mathlib-level, no new imports (`harmonic` is already in our pin and already used 184 times), and
   they serve M227's mass estimates and the `q`-sum inside `DenominatorTailInput`.
2. **Port `vaughan_identity` with the three `vaughanSecondCoefficient` properties.**  It is a
   cleaner starting point than the B12-derived decomposition M219 identified.
3. **Do not** pursue family 007 or `rational_additive_large_sieve` as closure routes.  The first is
   the wrong weight class and geometry; the second is the right family at the wrong order.

**Bottom line.**  Nothing in the collection closes an obligation, and the toolchain and trusted-index
gaps rule out import in any case.  The one genuinely new piece of information is 234.2: `hlarge`'s
moduli all lie inside the Bombieri–Vinogradov range, so the missing ingredient there is *not* a
dispersion or level-of-distribution estimate over `q ≤ n^{1/3}` — it is a bridge from an
arithmetic-progression estimate for `Λ` to the signed joint `(q,z)` shifted-arc discrepancy.  That
is a sharper statement of what is missing than M223's "conditional on a dispersion estimate".

## Milestone 235: `hlarge` is not an independent obligation — and the `R^{11/4}` energy exponent is a proof artefact

Two results.  **First, a proved Lean reduction: `hlarge` disappears entirely once `hsmall` reaches the
full modulus cutoff.**  Second, a measurement showing that the only estimate blocking that is loose
by a factor `B^{7/4}/log B`.

### 235.1 The structural reduction (proved)

`shiftedArcSumFilter n p F` sums over `q ∈ Finset.Icc 1 (cutoffB n)`.  At `R = cutoffB n` the
large-segment filter `R < q` is therefore **empty**, so the whole large-modulus segment vanishes
identically.  Since `majorArcDiscrepancy_of_small_large` is parametric in `R`, pushing `hsmall` to
the full cutoff discharges `hlarge` outright.  New declarations (80 lines, 0 `sorry`):

```text
largeShiftedArcSum_cutoffB (n) (F) : largeShiftedArcSum n (cutoffB n) F = 0
largeMajorArcDiscrepancy_cutoffB (model) : LargeMajorArcDiscrepancy model (fun n => cutoffB n)
evenSmall_deepIntegral_of_fullRangeSmall (model) (hdecomp) (hsmall) (hmain) : EvenSmall deepIntegral
evenSmall_deepIntegral_of_fullRangeSmall_dilatedPrimeModel (hsmall) (hmain) : EvenSmall deepIntegral
```

`evenSmall_deepIntegral_of_fullRangeSmall` takes only

```text
hsmall : SmallMajorArcDiscrepancy model (fun n => cutoffB n)
hmain  : ModelMainTerm model
```

**`hlarge` is gone from the capstone.**  Two named targets were added to record what is now needed:

```text
FullRangeModelEnergy   — the model-energy bound at cutoffB n instead of longModulusCutoff n
SharpLocalDensityBound — ‖dilatedModelLocalDensitySum n q 1‖ ≤ C / φ(q)  for q ≤ cutoffB n
```

So the problem is no longer "two open obligations `hlarge` and `hmain`".  It is "`hmain`, plus one
energy estimate at the full modulus range".

### 235.2 Where `R^{11/4}` comes from — and what the sum actually is

`skirtModelEnergy_dilatedPrimeModel_le_coherent` gives

```text
skirtModelEnergy n R R (dilatedPrimeModel n) ≤
  (8 n / (π² R)) · Σ_{q ≤ R} q·φ(q)·‖dilatedModelLocalDensitySum n q 1‖²  +  4·(error energies)
```

so everything rests on `E(R) := Σ_{q ≤ R} q·φ(q)·‖D_q‖²`, `D_q = dilatedModelLocalDensitySum n q 1`.
The proved bound is `signedDensitySum_le_eleven_quarters`:

```text
E(R) ≤ C²·C₀·R^(11/4)
```

and its exponent is forced by two hypotheses:

```text
‖D_q‖ ≤ C · τ(q)² · q^(1/8) / φ(q)            (hθ)
τ(q)⁴ ≤ C₀ · q^(1/2)                           (hτ)
```

which give `q·φ(q)·‖D_q‖² ≤ C²·C₀·q^{7/4}` and then `Σ_{q ≤ R} q^{7/4} ≤ R^{11/4}`.  That the
exponent is an artefact rather than the true size is already suggested by the file's own history:
`signedDensitySum_le_five_halves` gives `R^{5/2}`, and `R^{11/4}` is the later improvement.

**Measurement.**  `D_q` is an explicit finite Möbius/totient sum — using
`dilatedLocalMean_eq_moebius`, `D_q = Σ_{a ∈ (U,L]} w_a·μ(q/gcd(a,q))/(φ(q/gcd(a,q))·a)` with
`w_a = lowMoebiusWeight U a` — so this is a measurement of a *provable* object (like M230's
`π²/3`), not a heuristic about an unknown quantity.  At fixed `U = 5`, `L = 1000`:

| `B` | `E(B)` | `E(B)/B` | `E(B)/(B log B)` | `max_{q≤B} φ(q)‖D_q‖` |
|---|---|---|---|---|
| 200 | 302.41 | 1.5121 | **0.28538** | 3.9697 |
| 500 | 920.66 | 1.8413 | **0.29629** | 3.9697 |
| 1 000 | 2 123.26 | 2.1233 | **0.30737** | 3.9697 |
| 2 000 | 4 425.83 | 2.2129 | **0.29114** | 3.9697 |
| 5 000 | 15 197.04 | 3.0394 | **0.35686** | 3.9697 |
| 10 000 | 33 698.27 | 3.3698 | **0.36587** | 3.9697 |
| 20 000 | 68 897.71 | 3.4449 | **0.34785** | 3.9697 |
| 40 000 | 138 040.44 | 3.4510 | **0.32567** | 3.9697 |

`E(B)/(B log B)` is **flat at `0.29–0.37` over a 200× range of `B`**, and
`max_{q ≤ B} φ(q)‖D_q‖` is **exactly constant** at `3.9697` — attained at a small `q` and never
exceeded.  So `E(B) ≈ 0.33·B·log B` and `φ(q)‖D_q‖ = O(1)` uniformly **in `q`**.

The growth is in `B`, not in `L`.  At fixed `B = 2000`:

| `L` | `U` | `E(B)/B` | `E/(B log²L)` | `max φ‖D_q‖` |
|---|---|---|---|---|
| 10 | 1 | 1.9405 | 0.36601 | 2.6877 |
| 31 | 2 | 1.4156 | 0.12005 | 2.4985 |
| 100 | 3 | 1.7995 | 0.08485 | 2.3886 |
| 177 | 3 | 2.0836 | 0.07777 | 2.6525 |
| 316 | 4 | 2.2485 | 0.06787 | 3.0368 |
| 1 000 | 5 | 2.2129 | 0.04638 | 3.9697 |
| 3 162 | 7 | 1.7328 | 0.02668 | 4.9929 |
| 10 000 | 10 | 1.0176 | 0.01200 | 6.1756 |

`E(B)/B` is flat-to-decreasing over a 1000× range of `L`, and `E/(B log²L)` decreases
monotonically.  **Note the caveat this exposes:** `max_q φ(q)‖D_q‖` *does* grow with `L`
(`2.39 → 6.18` from `L = 100` to `L = 10⁴`, i.e. `≈ L^{0.2}`), even though the *average*
`(q/φ(q))·(φ(q)‖D_q‖)²` does not.  So the per-modulus supremum is a poor proxy for the energy, and
the uniform sharp form with an `n`-independent constant is **not** what the measurement supports.
At the realistic `(U,L,B)` triples (`n = 10⁴, 10⁶, 10⁹, 10¹²`):

| `n` | `U` | `L` | `B` | `E(B)` | `E(B)/B` | `E(B)/B^{11/4}` |
|---|---|---|---|---|---|---|
| 10⁴ | 1 | 10 | 21 | 41.80 | 1.99 | 0.00966 |
| 10⁶ | 2 | 31 | 99 | 127.86 | 1.29 | 0.000416 |
| 10⁹ | 3 | 177 | 999 | 1 939.00 | 1.94 | 0.000011 |
| 10¹² | 5 | 1 000 | 9 999 | 33 695.77 | 3.37 | ~0 |

`E(B)/B` stays in `1.29–3.37` while `B` grows 476×; `E(B)/B^{11/4}` collapses by five orders of
magnitude.  The `E(B)/B` figures track `0.11·log n` closely (`log n = 13.8, 20.7, 27.6` predicts
`1.52, 2.28, 3.04` against measured `1.29, 1.94, 3.37`), which is exactly the `B·log B` law
`E(B) ≈ 0.33·B·log B` read at `B = n^{1/3}`.

### 235.3 What `E(B) ≍ B log B` would buy

With `R = B = cutoffB n` and `E(B) ≤ c·B·log B`:

```text
skirtModelEnergy n B B (dilatedPrimeModel n) ≤ (8/π²)·(n/B)·E(B) + errors
                                              ≈ (8c/π²)·n·log B
                                              =  (8c/(3π²))·n·log n
```

so `g n = O(log n)`, which is `o(log² n)` with room to spare — exactly the condition
`evenSmall_deepIntegral_of_modelGrowth` requires.  `c ≈ 0.33` gives `g n ≈ 0.09·log n`.  Together
with §235.1 this would make `hlarge` vacuous.

**The precise target**, in decreasing order of strength:

1. **The energy form (well supported):** `E(cutoffB n) = o(cutoffB n · (log n)²)`.  This is what
   the measurements bear on, and it is exactly what the skirt bound consumes.
2. **The sharp uniform form (NOT supported):** `SharpLocalDensityBound`,
   `‖D_q‖ ≤ C/φ(q)` for `q ≤ cutoffB n` with `C` independent of `n`.  The measurement shows the
   per-modulus supremum growing like `L^{0.2}`, so this form is too strong; it is recorded as a
   named target because it is the natural sharpening of the proved `hθ`, not because the data
   supports it.

Neither is proved.  The measurements are evidence about a finite explicit sum; the extrapolation
`E(B) ≍ B·log B` as `n → ∞` is a **heuristic, not a proof**.

### 235.4 What remains in Lean

`hsmall` at the full cutoff needs both halves of the inner/skirt split at `R = H₀ = cutoffB n`:

* `innerMajorArcDiscrepancy_dilatedPrimeModel` — currently hard-wired to `longModulusCutoff`;
* `skirtErrorEnergy_dilatedPrimeModel_le_log_rate` — likewise.

Note the trade-off: `innerArcRadius n q H₀ = min(H₀/(q n), cutoffH n/(q n))`, so raising `H₀` from
`longModulusCutoff n` to `cutoffB n` **widens** the inner window and **shrinks** the skirt.  The
split has to be re-tuned, not merely re-instantiated.  This is real Lean work but it is bounded and
structural — unlike the analytic estimate, which is the genuine obstruction.

### 235.5 Position

| obligation | status after M235 |
|---|---|
| `hlarge` | **eliminated as an independent obligation** — vacuous once `hsmall` reaches `R = cutoffB n` (§235.1, proved) |
| `hsmall` at `R = longModulusCutoff n` | discharged (M218) |
| `hsmall` at `R = cutoffB n` | open; blocked on `E(cutoffB n) = o(cutoffB n·log² n)` — measured as `≈ 0.33·B·log B`, i.e. the target is plausible |
| `hmain` | unchanged — `SignedPrimeCorrelationInput`, `PrincipalArcDeviationInput`, `DenominatorTailInput` |

The major-arc side has collapsed from two obligations to one, and the one remaining estimate is now
quantified: the proved bound overshoots the measured size by `B^{7/4}/log B`, and the gap is
entirely the `τ(q)²·q^{1/8}` factor in the per-modulus majorant `hθ`.

## Milestone 236: CORRECTION to M235 — the cutoff lemma is a reparametrisation, not an elimination

M235's headline claimed `hlarge` was "eliminated as an independent obligation".  **That is wrong.**
The four new theorems are correct, but at the same cutoff the small segment is the *entire*
shifted-arc sum, so the new `hsmall` hypothesis already contains the actual/model discrepancy on the
former large-modulus range.  The obligation is renamed, not discharged.  This milestone records the
correction, makes it machine-checked, and fixes three smaller overstatements.

### 236.1 The headline claim was wrong

`smallShiftedArcSum n R F = shiftedArcSumFilter n (fun q => q ≤ R) F`, while
`shiftedArcSum n F = Σ q ∈ Finset.Icc 1 (cutoffB n), …`.  At `R = cutoffB n` the filter `q ≤ R`
therefore selects **every** modulus in `Icc 1 (cutoffB n)`.  Two new theorems make this precise:

```text
smallShiftedArcSum_cutoffB (n) (F) : smallShiftedArcSum n (cutoffB n) F = shiftedArcSum n F
smallMajorArcDiscrepancy_cutoffB_iff (model) :
    SmallMajorArcDiscrepancy model (fun n => cutoffB n) ↔ MajorArcDiscrepancy model
```

So the `hsmall` hypothesis of `evenSmall_deepIntegral_of_fullRangeSmall` **is** the full signed
actual/model major-arc discrepancy.  `evenSmall_deepIntegral_of_fullRangeSmall` is a valid
alternative capstone, but it does not close or bypass any analytic obligation.  The M235 Lean
docstrings have been corrected in place.

### 236.2 Full-range `hsmall` is not blocked only by the model energy

`FullRangeModelEnergy` controls only `skirtModelEnergy` — the *modelled* skirt energy.  The
position table in §235.5 said full-range `hsmall` is "blocked on `E(cutoffB n) = o(cutoffB n·log² n)`"
alone.  That is too strong.  Full-range `hsmall` also needs, at the same cutoff:

* the actual/model **inner**-arc discrepancy (`InnerMajorArcDiscrepancy`);
* the actual/model **skirt error** energy (`skirtErrorEnergy`);
* the three coherent-error estimates (cotangent / coherent / cosine).

Moreover, extending `innerMajorArcDiscrepancy_dilatedPrimeModel` is **not** merely structural Lean
work.  Its input is `dilated_primeSum_long_model_error_uniform`
(`b1b1_port.lean:5590`), whose statement hard-wires `q ≤ longModulusCutoff n`:

```text
theorem dilated_primeSum_long_model_error_uniform (K : ℕ) :
    ∃ M > 0, ∀ᶠ n, ∀ q a h, 0 < q → q ≤ longModulusCutoff n → 0 < a → a ≤ lowCut n → ∀ β,
      ‖primeSum (n / a) (a·(h/q + β)) − dilatedLocalMean q a h · kernel (n / a) (a·β)‖ ≤ …
```

That is a Siegel–Walfisz estimate at the long-atom length `n/a`.  Extending it to
`q ≤ cutoffB n ≈ n^{1/3}` requires a **new analytic argument or a different arc decomposition**,
not a re-instantiation.  §235.4's "bounded structural Lean work" was wrong.

Finally, `smallMajorArcDiscrepancy_of_inner_skirt` takes `R` and `H₀` as **independent**
parameters, so `R = H₀ = cutoffB n` is one proposed route, not a forced reduction.

### 236.3 The Lean commentary overstated the sharp bound

The M235 docstring said a uniform bound on `q.totient · ‖D_q‖` "would make the energy sum `≍ R`
rather than `R ^ (11 / 4)` and hence `g n = O(1)`".  The direct consequence is only

```text
E(R) ≤ C² · Σ_{q ≤ R} q / φ(q)
```

Getting `O(R)` needs a **separate totient-average estimate** — `q/φ(q) = Σ_{d|q} μ²(d)/φ(d)`, so
`Σ_{q ≤ R} q/φ(q) ≤ R · ∏_p (1 + 1/(p(p−1)))`, which converges — and **no lower bound follows**, so
`≍ R` was unjustified.  It also conflicted with the README's own measured law
`E(B) ≈ 0.33·B·log B`, which gives `g n = O(log n)`, not `O(1)`.  §235.3's calculation is the
version to retain; the docstring is corrected.

**The two measurements constrain each other, which is worth recording.**  An `n`-independent `C` in
`SharpLocalDensityBound` would force `E(B)/B ≤ C²·C_φ` uniformly, whereas the measured `E(B)/B`
tracks `0.11·log n` and grows.  So the data require `C` to grow with `n` — consistent with the
fixed-`B` table's `max_q φ(q)‖D_q‖ ≈ L^{0.2}`.  The sharp uniform form and the measured `B·log B`
law are not independent targets; the energy form is the one the data supports.

### 236.4 Documentation corrections

* **`R^{11/4}` is not an improvement over `R^{5/2}`.**  `11/4 = 2.75 > 5/2 = 2.5`, so for `R ≥ 1` it
  is a larger exponent and a **weaker** bound.  The accurate description: the two lemmas differ in
  their fibre hypothesis.
  `signedDensitySum_le_five_halves` assumes the **stronger** `|dilatedModelTailFibre n d| ≤ C·τ(d)/d`
  (so `hθ` carries no `q^{1/8}`) and concludes `R^{5/2}`;
  `signedDensitySum_le_eleven_quarters` assumes the **weaker**
  `|dilatedModelTailFibre n d| ≤ C·τ(d)·d^{1/8}/d` — which is what M214/M215 actually deliver — and
  concludes `R^{11/4}`.  It is a **later alternative bound under a weaker hypothesis**, not an
  improvement.
* **The growth of the measured per-modulus maximum does not show `SharpLocalDensityBound` is false
  or "too strong."**  It shows only that the current data do not support an `n`-independent
  constant.  The energy form is better supported and should be prioritised.  §235.3's
  "NOT supported / too strong" wording is corrected in the Lean docstring.
* **The numerical script is now committed** as `research/b1b1-port/local_density_energy.py`.  It
  reproduces all three §235.2 tables and self-verifies its Möbius sieve against direct
  factorisation on `1..5000` (0 mismatches).  Run `python3 local_density_energy.py [--quick]`.

### 236.5 Revised status

**Proved.**

* `LargeMajorArcDiscrepancy model (fun n => cutoffB n)` is trivial.
* `smallMajorArcDiscrepancy_cutoffB_iff`: full-range `hsmall` is *equivalent to* `MajorArcDiscrepancy`.

**Unchanged.**

* The full signed actual/model major-arc discrepancy remains open.
* `hmain` remains open — `SignedPrimeCorrelationInput`, `PrincipalArcDeviationInput`,
  `DenominatorTailInput`.

**New optional route (a formulation, not a reduction).**

```text
full-range model energy
  + full-range actual/model inner and skirt controls
  + hmain
```

**Heuristic only.**

* `E(cutoffB n) = o(cutoffB n · (log n)²)`.

**Verdict.**  M235 supplies a valid alternative formulation of the capstone and a useful,
quantified numerical target — `E(B) ≈ 0.33·B·log B` against the proved `R^{11/4}`, with the entire
gap being the `τ(q)²·q^{1/8}` factor in `hθ`.  It does **not** reduce the original analytic
difficulty.  The honest summary of the major-arc side is: one open obligation (the full signed
actual/model discrepancy), not two, but that obligation is exactly as hard as `hlarge` was.

## Milestone 237: `FrontierGrhMediumZones` closes the *undilated* full-range skirt discrepancy under GRH — the energy route is alive, and blocked precisely at the dilation

M220 rejected the energy route.  That verdict was too broad.  A trusted module we have never
examined, `Conjectures.Goldbach.FrontierGrhMediumZones`, proves a GRH-conditional actual/model error
theorem on **the same arc geometry as this port, definitionally**, at the **full modulus range
`q ≤ cutoffB n`**.  The route is not dead; it is blocked at exactly one place — the dilation bridge
— and that block is now quantified.  README-only; `b1b1_port.lean` unchanged (28 367 lines, 0 real
`sorry`), so the M236 build and audit stand.

### 237.1 The geometry is identical, definitionally

| port (`FrontierType2B1B4`) | `FrontierGrhMediumZones` |
|---|---|
| `cutoffB n = ⌊n^(1/3)⌋₊` (`:5790`) | `cutoff n = ⌊n^(1/3)⌋₊` (`:9038`) |
| `cutoffH n = 256·cutoffB n·(log₂(n+2))²` (`:5793`) | `width n = 256·cutoff n·narrow n`, `narrow n = (log₂(n+2))²` (`:9037`–`:9040`) |
| `Σ_{q ∈ Icc 1 (cutoffB n)} Σ_{a ∈ range q, (a,q)=1}` | `centers (cutoff n)` = `{(q,a) : 1 ≤ q ≤ cutoff n, a ≤ q, (a,q)=1}` (`:8089`) |
| skirt `innerArcRadius n q H₀ ≤ \|β\| ≤ cutoffH n/(qn)` | `cell n (narrow n) (width n) i` = `arc n (width n) i \ arc n (narrow n) i` (`:8166`) |
| `dilatedPrimeModel` | `model n i t = (μ(q)/φ(q))·kernel n (t − center i)` — the *undilated* local model |

`cell n (narrow n) (width n) i` is exactly the port's skirt with `H₀ = narrow n`, because
`innerArcRadius n q H₀ = min(H₀/(qn), cutoffH n/(qn))` and `narrow n ≤ cutoffH n`.  So this is the
first external module whose arc geometry needs no translation at all.

### 237.2 What it proves, conditional on `Goldbach.GRH`

```text
GoldbachGRHAnalytic.per_denominator_energy (hGRH : Goldbach.GRH) :            -- :8964, public
  ∃ C > 0, ∀ (n q H : ℕ) [NeZero q], 2 ≤ n → q ≤ n →
    let δ := H / (q·n)
    0 < δ → δ ≤ 1/24 → 1 ≤ (n+1)·δ →
    (∑ a : ZMod q, ∫ β in (-δ)..δ, ‖poly (n+1) (errorCoeff a) β‖^2) ≤ C·H^2/q·(log n)^4
```

This is a **per-denominator dispersion bound valid for every `q ≤ n`** — not merely `q ≤ n^(1/3)`.
Here `errorCoeff a k = primeLog k · stdAddChar(a·k) − additiveModel q a`, and
`shifted_error_eq` (`:8922`) identifies `poly (n+1) (errorCoeff a) β` with
`primeSum n (a/q + β) − additiveModel q a · kernel n β` — exactly the port's
`dilated_primeSum_long_model_error_uniform` shape, minus the dilation.

Two consequences are packaged on top of it:

```text
GoldbachGRHApproximation.eventual_cell_l2 (hGRH) :                            -- :10288, private
  ∀ᶠ n, (∑ i ∈ centers (cutoff n), ∫ t in cell n (narrow n) (width n) i,
            ‖primeSum n t − model n i t‖^2) ≤ n^(5/6)

GoldbachGRHApproximation.eventual_signed_model_error (hGRH) (ε > 0) :        -- :10384, public
  ∀ᶠ n, ‖(∫ over the medium zones of primeSum n t ^ 2 · phase(−n t)) − signedModel n‖ ≤ ε·n
```

`eventual_cell_l2` **is** a full-range (`q ≤ cutoffB n`) skirt error-energy bound — the object M235
and M236 identified as missing — and `eventual_signed_model_error` **is** the corresponding
`o(n)` skirt discrepancy, for the undilated prime sum.

The dispersion step itself is public:

```text
GoldbachGRHWindow.sum_additive_window_error_sq_le (I : Finset ℕ) (w : ℕ → ℂ) (B P : ℝ) :  -- :5673
  (∀ χ : DirichletCharacter ℂ q, ‖(∑ k ∈ I, w k·χ k) − (if χ = 1 then I.card else 0)‖ ≤ B) →
  (∑ k ∈ I.filter (¬IsUnit ·), ‖w k‖) ≤ P →
  (∑ a : ZMod q, ‖∑ k ∈ I, (w k·stdAddChar (a·k) − additiveModel q a)‖^2) ≤ q·(B^2 + P^2)
```

This is precisely the "L² over the arc numerator from character-twisted bounds" step that M233 and
M234 recorded as absent from the repository.

### 237.3 The GRH hypothesis is dischargeable here, unconditionally

```text
FrontierGrhMediumZones:2759   abbrev GRH := ∀ q χ s, 0 < s.re → s.re < 1 → LFunction χ s = 0 → s.re = 1/2
Statements.lean:10            def DirichletLZerosOnLine := ∀ N χ s, 0 < s.re → s.re < 1 →
                                  DirichletCharacter.LFunction χ s = 0 → s.re = 1/2
Main.lean:17                  theorem LFunction_eq_zero_re : DirichletLZerosOnLine
```

`Goldbach.GRH` and `DirichletLZerosOnLine` are the same statement, and `Main` — already imported by
the port — supplies it.  So every theorem above is available **unconditionally** in this port, with
no new axiom.  This is the same `Main` that M218 already uses.

### 237.4 Where it blocks: the dilation bridge, quantified

The port's actual side is not `primeSum n t` but

```text
S(t) = plainPolynomial n (tauCoeff n) t
     = ∑ a ∈ (cutoffU n, lowCut n], lowMoebiusWeight (cutoffU n) a · [primeSum (n/a) (a·t) − primeSum (cutoffU n) (a·t)]
```

so `S − M = Σ_a w_a·E_a` with `E_a` a rescaled prime-sum error.  M220's two objections, checked:

* **`tauCoeff` vanishes on every prime — confirmed.**  `lowBandCoefficient U B m` sums over
  `a | m` with `U < a ≤ B` and `U < m/a`; for `m = p` prime the only divisors are `1` and `p`, and
  neither satisfies both conditions.  So no prime-supported GRH estimate applies to `tauCoeff`
  directly.
* **The atom count — confirmed, and now with an exact cost.**  For atom `a`, the substitution
  `t ↦ a·t` sends the arc half-width `δ = H/(q n)` to `a·δ`, so `per_denominator_energy` applies with
  `H' = a·H` (its side conditions `δ' ≤ 1/24` and `1 ≤ (n/a + 1)·δ'` both hold, since
  `(n/a)·a·δ = H/q ≥ 1`).  Converting the integral back to `β` costs `1/a`, so the per-atom energy is
  `C·a·H^2/q·(log n)^4`.  A Cauchy–Schwarz over atoms then costs
  `(Σ_a |w_a|)·(Σ_a |w_a|·a)`, and `Σ_a |w_a|·a ≈ lowCut^2·polylog = n^(1/2)·polylog`.

Net effect: the dilation multiplies the error energy by `≈ n^(3/4)`, taking it from the undilated
`6C·width^2·(log n)^5 ≈ n^(2/3)·polylog` to `≈ n^(17/12)·polylog`.  The budget is set by the Young
step against the model energy `≲ n·log n` measured in M235/M236: the error energy must be
`o(n/log n)`.  So the dilated bridge is **over budget by `≈ n^(5/12)`**.

**So M220's conclusion was right, but for a sharper reason than it gave.**  The energy route is not
blocked by the absence of a GRH prime estimate — that exists, and the module uses it to close the
undilated full-range skirt discrepancy outright.  It is blocked by the `lowCut n = n^(1/4)` atom
count interacting with the `a`-scaling of the rescaled arc width.

### 237.5 Cost and recommendation

* `Conjectures.Goldbach.FrontierGrhMediumZones` **is** in `verified-imports.json`.
* Its oleans are **not built** — `.lake/build/lib/lean/Conjectures/Goldbach/` currently contains
  only `ArcMajorFloor`.
* Importing it would move the community-closure count from 11 to 12 of 16 — a maintainer decision.

**Recommendation: do not import yet.**  The bridge fails quantitatively regardless, so the import
would buy nothing for `MajorArcDiscrepancy`.  The deliverable of this milestone is the audit.

### 237.6 Position

| item | status |
|---|---|
| full-range skirt error energy, **undilated** `primeSum` | **closed** under `Goldbach.GRH`, which `Main` supplies unconditionally (`per_denominator_energy`, `eventual_cell_l2`) |
| full-range skirt discrepancy, **undilated** | **closed**: `eventual_signed_model_error` gives `ε·n` |
| `MajorArcDiscrepancy dilatedPrimeModel` | open; blocked at the dilation bridge, over budget by `≈ n^(5/12)` |
| `hmain` | unchanged — three inputs |

The single most useful new fact: **the missing ingredient is not an analytic estimate but a
*dilation-invariant* form of `per_denominator_energy`.**  A version whose bound does not pick up the
factor `a` from the rescaled arc width — or a bilinear treatment of the atom sum that avoids the
Cauchy–Schwarz over `lowCut n` atoms — would close the major-arc side.  `sum_additive_window_error_sq_le`
is the template: it keeps the signed structure inside the norm instead of losing it to a
Cauchy–Schwarz over atoms.

## Milestone 238: CORRECTION to M237 — the dilation rescaling was wrong, and the corrected scale is **below** budget

M237's central quantitative claim is **wrong**, and correcting it inverts the conclusion.  The
rescaling used `H' = a·H`; the correct value is `H' = H/gcd(a,q)`.  That single error inflated the
per-atom cost by `a²g²`, turned a Cauchy–Schwarz factor `(Σ|w_a|)(Σ|w_a|/a)` into
`(Σ|w_a|)(Σ|w_a|·a)`, and moved the total scale from `n^{11/12}` to `n^{17/12}`.  **The claimed
`n^{5/12}` obstruction is withdrawn: the corrected scale is below the `o(n/log n)` budget with a
power margin.**  README-only; `b1b1_port.lean` unchanged (28 367 lines, 0 real `sorry`).

### 238.1 The rescaling error (critical)

`per_denominator_energy (n q H)` has window `δ = H/(q·n)` and bound `C·H²/q·(log n)⁴`.

For atom `a` with `g = gcd(a,q)`, `r = q/g`, `N = n/a`: the phase is
`e(j·a·h/q) = e(j·(a/g)·h/r)`, so **the reduced modulus is `r`, not `q`** — this is exactly the
port's `dilatedModulus q a = q / gcd a q` and `dilatedNumerator q a h = (a/gcd a q)·h`.  The
rescaled window is `|s| = |aβ| ≤ a·H/(q·n)`, and matching it to `H'/(r·N)`:

```latex
\frac{H'}{rN} = \frac{aH}{qn}
\quad\Longrightarrow\quad
H' = \frac{H}{g}
```

**not `H' = a·H`.**  Checked numerically: with `H' = H/g` the windows agree exactly, while `H' = aH`
over-sizes by a factor `a·g` — ratios `9, 49, 25, 4` at `(a,q) = (3,12), (7,49), (5,15), (4,9)`.
Since the bound is quadratic in `H'`, that is a factor `a²g²` in the energy.

### 238.2 The corrected per-atom cost, with the `g` cancellation

```latex
\text{per-atom, per-}q\text{ cost}
\;=\;
\frac{1}{a}\cdot\frac{\varphi(q)}{\varphi(r)}\cdot
\frac{C\,(H/g)^2}{r}\,(\log N)^4
\;\le\;
\frac{1}{a}\cdot g\cdot\frac{C\,H^2}{g\,q}\,(\log N)^4
\;=\;
\frac{C\,H^2}{a\,q}\,(\log N)^4
```

The `1/a` is the change of variables `s = aβ`; the `φ(q)/φ(r)` is the fibre size of
`h ∈ (ZMod q)ˣ ↦ h' = (a/g)·h mod r`; and `φ(q)/φ(r) ≤ g` (verified: the maximum of
`[φ(q)/φ(r)]/g` over `q ≤ 2000`, `a ≤ q` is exactly `1.0`) cancels the `1/g` from `(H/g)²/r`.
So the corrected pointwise scaling is `CH²/(a g q)` before the multiplicity, and `CH²/(a q)` after
it — **M237's `C·a·H²/q` was wrong by a factor `a²g`.**

There was also a literal false equality in M237's side-condition justification: it wrote
`(n/a)·a·δ = H/q`, but generally `(n/a)·a ≠ n` for natural division.  The `N+1` form repairs the
side condition, since `(n/a + 1)·a = n − n%a + a ≥ n`, so `(N+1)·aδ ≥ H/q ≥ 1`.  That fixes the side
condition but not, by itself, the main estimate — which is what 238.1 corrects.

### 238.3 The corrected total scale is below budget

```latex
E_{\mathrm{err}}
\;\lesssim\;
C\,H^2(\log n)^4
\cdot\Big(\sum_a |w_a|\Big)
\cdot\Big(\sum_a \frac{|w_a|}{a}\Big)
\cdot\sum_{q\le B}\frac1q
```

With `H = width n = 256·n^{1/3}·(\log n)^2`, `Σ_{a ≤ L}|w_a| ≤ Σ_{a≤L} τ(a) ≈ L log L = n^{1/4} log n`,
`Σ_{a≤L}|w_a|/a ≤ Σ_{a≤L} τ(a)/a ≈ ½(\log L)²` (consistent with M232's measured `log²L`), and
`Σ_{q≤B} 1/q ≈ (1/3) log n`:

```latex
E_{\mathrm{err}} \;\approx\; n^{2/3}\,n^{1/4}\,(\log n)^{8}
\;=\; n^{11/12}\,(\log n)^{8}
```

Against the budget `o(n/\log n)` set by the Young step, the ratio is
`(\log n)^9/n^{1/12} → 0`.  **Below budget with a power margin `n^{1/12}`** — the opposite of M237's
claim.  This remains a *heuristic scale computation*, not a proof: floor rounding in `N = n/a`, the
lower truncation at `cutoffU n`, prime powers in `r`, and numerator transport are all still to be
handled.

### 238.4 The cells are not definitionally the port's skirt (major)

M237's "definitionally identical" was right about the **cutoffs** and wrong about the **cell sets**.

* Correct: `cutoff n = ⌊n^{1/3}⌋₊ = cutoffB n` and `width n = 256·cutoff n·narrow n = cutoffH n`.
* Wrong: `cell n Q H i = (arc n H i \ (if i.1 ≤ Q then arc n Q i else ∅)) ∩ Set.Ioc 0 1` differs
  from the port's skirt three ways — the narrow arc is removed **only when `q ≤ Q`**; cells are
  clipped to `Ioc 0 1`; and `centers` uses numerators `a ≤ q` where the port uses `a ∈ range q`,
  which duplicates the centre at `q = 1`.

With `Q = narrow n`, `U = cutoffB n` the module's union is `cap n U H \ cap n Q Q`, while the port's
`R = U`, `H₀ = Q` skirt is `cap n U H \ cap n U Q`.  **These differ on `Q < q ≤ U`.**  The module's
`eventual_signed_model_error` includes a second "medium-core" integral
`(cap n (cutoff n) (narrow n) \ cap n (narrow n) (narrow n))` precisely to cover that difference.  A
transport theorem is needed; it is not a definitional identification.

### 238.5 Dilation is not the sole remaining obstruction (major)

M237 used the measured `≲ n·log n` model-energy law as though it were an available input and
concluded that a dilation-invariant estimate "would close the major-arc side".  That is withdrawn.
Still outstanding:

* `FullRangeModelEnergy` — M236 left the full-range dilated model energy **unproved**; the
  `≲ n·log n` law is a measurement, not a proved input.
* short-atom and prime-power contributions;
* the geometry translation of 238.4;
* `hmain` (three inputs).

### 238.6 Accessibility

`eventual_cell_l2` is **private** and cannot be referenced after import.  The public
`per_denominator_energy` is the appropriate starting point for a new dilated proof.
`eventual_signed_model_error` is public but proves the module's own medium-zone statement, not the
port's dilated skirt discrepancy.

### 238.7 Revised conclusion and next step

**Withdrawn:** "over budget by `≈ n^{5/12}`", "dilation is the unique, quantified obstruction", and
"definitionally identical" for the cells.

**Corrected conclusion.**  A useful undilated GRH estimate has been found, and a **promising dilated
route remains to be formalised**.  The corrected scaling suggests `per_denominator_energy` may
already be strong enough for the long-atom error energy.

**Recommended next step.**  Prototype a reduced-modulus application of `per_denominator_energy` with

```text
g = gcd(a,q),   r = q/g,   N = n/a,   H' = H/g
```

handling explicitly: floor rounding in `N`; the numerator multiplicities `φ(q)/φ(r) ≤ g`; the lower
truncation at `cutoffU n` (the `primeSum (cutoffU n) (a·t)` piece); and prime powers in `r`.  The
import question should be **reopened** rather than rejected on the (now withdrawn) quantitative
grounds — though it remains a maintainer decision (community closure 11 → 12 of 16) and the module's
oleans are not currently built.

### 238.8 Position

| item | status after M238 |
|---|---|
| full-range skirt error energy, undilated | closed under `Goldbach.GRH`, which `Main` supplies unconditionally |
| dilation bridge | **reopened** — corrected scale `n^{11/12}·polylog` is below the `o(n/log n)` budget; not yet formalised |
| geometry transport (`cap n U H \ cap n Q Q` vs `cap n U H \ cap n U Q`) | open, identified |
| `FullRangeModelEnergy` | open (M236); the `≲ n·log n` law is a measurement only |
| `MajorArcDiscrepancy dilatedPrimeModel` | open |
| `hmain` | open — three inputs |

## Milestone 239: the M238 rescaling is numerically validated — the dilated bridge is within budget

M238 corrected M237's rescaling algebraically.  This milestone **validates it numerically**, and
settles the `Σ_a w_a²` factor that the Cauchy–Schwarz step needs.  Result: the per-atom error energy
scales as `1/a`, not `a`, and the total is `≈ n^{11/12}·polylog` — below the `o(n/log n)` budget
with power margin `n^{1/12}`.  README-only; `b1b1_port.lean` unchanged (28 367 lines, 0 real `sorry`).

### 239.1 The per-atom scaling: decisive against M237

`research/b1b1-port/dilated_atom_energy.py` computes the atom energy

```text
A(a,q) = Σ_{h ∈ (ZMod q)ˣ} ∫_{|β| ≤ H/(qn)} ‖E_a(q,h,β)‖² dβ
```

**exactly**, using the autocorrelation of `c_j = Λ(j)·e(j·a'h/r) − μ(r)/φ(r)` (`j ∈ (U, n/a]`) against
the sinc kernel `∫_{−D}^{D} e(d·s) ds = 2·sin(d·D)/d`, with `D = a·H/(q·n)`.  At
`n = 10⁵` (`U = 2`, `L = 17`, `B = 46`, `H = 3 014 656`), comparing `A(a,q)` across `a` at **fixed `q`**:

| `q` | `A(3,q)` | `A(17,q)` | observed `A(3)/A(17)` | M238 predicts `a₂/a₁` | M237 predicts `a₁/a₂` |
|---|---|---|---|---|---|
| 1 | 1.68067e+07 | 2.36383e+06 | **7.1100** | 5.6667 | 0.1765 |
| 2 | 8.39880e+06 | 1.18288e+06 | **7.1003** | 5.6667 | 0.1765 |
| 5 | 1.49880e+07 | 2.16150e+06 | **6.9341** | 5.6667 | 0.1765 |

**M237's `H' = a·H` is refuted by a factor of 40.**  M238's `1/a` law is validated.  The residual
factor (7.1 against 5.67) is the `log⁴N` variation in `per_denominator_energy`, which the bound
over-estimates rather than under-estimates — the safe direction.

The normalised columns confirm it: M238's `A·a·q/(H²·log⁴N)` spans `4.71e-10 … 3.59e-09`
(factor **7.6**), while M237's `A·q/(a·H²·log⁴N)` spans `2.70e-12 … 2.35e-10` (factor **87**).

### 239.2 The Cauchy–Schwarz atom factor is `Θ(L)`, with no logarithm

`‖Σ_a w_a·E_a‖² ≤ (Σ_a w_a²)·(Σ_a ‖E_a‖²)`.  Measured `Σ_{a ∈ (U,L]} w_a²` with `U = L^{1/4}`
(matching `U = n^{1/16}`, `L = n^{1/4}`):

| `L` | 10 | 17 | 31 | 100 | 316 | 1 000 | 3 162 | 10 000 | 31 623 | 100 000 |
|---|---|---|---|---|---|---|---|---|---|---|
| `Σ w_a²` | 9 | 8 | 15 | 48 | 156 | 630 | 1 592 | 3 760 | 16 679 | 45 195 |
| `÷ L` | 0.900 | 0.471 | 0.484 | 0.480 | 0.494 | 0.630 | 0.504 | 0.376 | 0.527 | 0.452 |

So `Σ_a w_a² = Θ(L) = Θ(n^{1/4})` with constant `≈ 0.45–0.63` and **no logarithmic factor**.  This
is better than the review's suggested `(Σ|w_a|)·(Σ|w_a|/a)` form, which would have carried `log³`.

### 239.3 The corrected total is below budget

```latex
E_{\mathrm{tot}}
\;\approx\;
C\,H^2(\log n)^4
\Big(\sum_a w_a^2\Big)
\Big(\sum_a \frac1a\Big)
\Big(\sum_{q\le B}\frac1q\Big)
```

With `H = 256·n^{1/3}·(\log n)²`, `Σ_a w_a² ≈ 0.5·n^{1/4}`, `Σ_{a∈(U,L]} 1/a ≈ log(L/U) = (3/16)\log n`
and `Σ_{q ≤ B} 1/q ≈ (1/3)\log n`:

```latex
E_{\mathrm{tot}} \;\approx\; C'\cdot n^{2/3}\cdot n^{1/4}\cdot(\log n)^{6}
\;=\; C'\cdot n^{11/12}\,(\log n)^{6}
```

Against the `o(n/\log n)` budget the ratio is `(\log n)^7/n^{1/12} → 0`.  **Below budget with power
margin `n^{1/12}`** — confirming M238's corrected scale.

### 239.4 What could not be verified end-to-end (honest limitation)

`dilated_total_energy.py` computes `E_tot(n) = Σ_{q≤B} Σ_a w_a²·A(a,q)` exactly.  At the reachable
sizes:

| `n` | `U` | `L` | `B` | `E_tot` | `E_tot·log n / n` |
|---|---|---|---|---|---|
| 10⁴ | 1 | 10 | 21 | 2.96301e+08 | 2.729030e+05 |
| 3·10⁴ | 1 | 13 | 31 | 9.92868e+08 | 3.411809e+05 |
| 10⁵ | 2 | 17 | 46 | 1.55734e+09 | 1.792958e+05 |

This is **not conclusive**: `L = n^{1/4}` is only 10, 13, 17, so `Σ_a w_a²` = 9, 12, 8 is dominated
by a handful of terms and is non-monotone.  Reaching `L = 100` needs `n = 10⁸`, where the exact
computation would require `≈ 6.6·10⁶` FFTs of size `10⁶` — out of reach.

**So the exponent claim rests on the two validated ingredients, not on a direct end-to-end
measurement:** (i) the per-atom `1/a` law of §239.1, and (ii) the `Σ_a w_a² = Θ(L)` law of §239.2.
Both are measured over wide ranges; their combination is a scale computation, **not a proof**.

### 239.5 Scripts

Both committed, using numpy (matching the existing `arc_numerics.py` / `dilated_model_numerics.py` /
`skirt_model_numerics.py` convention):

* `research/b1b1-port/dilated_atom_energy.py` — exact per-atom energy via autocorrelation + sinc
  kernel; prints the M238 vs M237 normalised columns and the decisive fixed-`q` ratio test.
* `research/b1b1-port/dilated_total_energy.py` — exact end-to-end `E_tot` against the Young budget.

### 239.6 Position

| item | status after M239 |
|---|---|
| per-atom rescaling `H' = H/g` | **validated numerically** — `A ∝ 1/a`; M237's `H' = aH` refuted by 40× |
| Cauchy–Schwarz atom factor | `Σ_a w_a² = Θ(L)`, no log — measured over `L = 10 … 10⁵` |
| dilated error energy scale | `≈ n^{11/12}·polylog`, **below** the `o(n/log n)` budget by `n^{1/12}` |
| end-to-end exact verification | **not reached** — needs `n ≳ 10⁸`; the scale rests on two validated ingredients, not a proof |
| geometry transport (`cap n U H \ cap n Q Q` vs `cap n U H \ cap n U Q`) | open (M238) |
| `FullRangeModelEnergy` | open (M236); the `≲ n·log n` law is a measurement only |
| `MajorArcDiscrepancy dilatedPrimeModel` | open |
| `hmain` | open — three inputs |

**Bottom line.**  The dilation bridge is no longer a quantitative obstruction: the corrected scale
has a power margin.  What remains is formalisation, not a missing estimate — specifically the four
details M238 listed (floor rounding in `N = n/a`, numerator multiplicities `φ(q)/φ(r) ≤ g`, the
`cutoffU n` lower truncation, prime powers in `r`), plus the geometry transport and
`FullRangeModelEnergy`.  The port's exact identity
`E_a(q,h,β) = poly(N+1, errorCoeff h')(aβ) − poly(U+1, errorCoeff h')(aβ)` is the natural Lean
starting point.

## Milestone 240: merged upstream `main` — nothing new is importable, but the trusted index already covers our whole skirt range

Merge `770bb252b`, parents `f00826167` (M239) and `32faee38b` (upstream `main`).  1425 commits,
**5068 new `.lean` files** under `lean/Conjectures/Goldbach/` (2361 → 7429).  **Zero of them are
importable** — but searching the trusted index for our bottleneck objects turned up three
previously-unexamined trusted modules, two of which cover the entire skirt range `q ≤ cutoffB n`.
README-only.

### 240.1 The merge is inert for the port

No conflicts.  The port and README are untouched.  All six port imports are **unchanged**, and so are
the modules M237 depends on:

```text
Conjectures.Goldbach.FrontierType2B1B4                    unchanged
Conjectures.Goldbach.FrontierType2B1B1BilinearExpansion   unchanged
Conjectures.Goldbach.RoughFifthMass                       unchanged
Conjectures.Goldbach.BulkDensityOneDup                    unchanged
Conjectures.Goldbach.BeaumontOneSidedHoleCluster          unchanged
Conjectures.Goldbach.B13NondividingResidueReduction       unchanged
Conjectures.Goldbach.FrontierGrhMediumZones               unchanged
Conjectures.Goldbach.ArcMajorFloor                        unchanged
Conjectures.Goldbach.FrontierSkirtMediumModuli            unchanged
```

### 240.2 Nothing new is importable

* The live `verified-imports.json` is **unchanged**: 7460 entries, **0 newly trusted modules**.
* Of the 847 new *top-level* `Conjectures.Goldbach` modules, **0** are in the trusted index.
* The new modules whose names match our bottleneck are all submodules of task directories and all
  untrusted: `Part28b1DilatedLocalEngine`, `Part28b2DilatedAPVdC`, `Part28b3GlobalDilatedMobius`,
  `DilatedWeight`, `LowBandEstimate`, `LowBandIntegrals`, `MajorArcsAndModel`, `MajorArcBudget`,
  `DenominatorTransfer`, `DenominatorWeights`, `DenominatorMoment`, `LocalDensity`,
  `RareDenominators`.

**So the merge brings no importable lemma.**  The `BulkDensityOneDup` trusted-index gap (M-flagged
earlier, added on this branch by `e19c716af`) is unchanged and still unresolved.

### 240.3 What the trusted index already contains on our open items

Searching the 1219 trusted `Conjectures.Goldbach` modules for our bottleneck objects:

**`FrontierSkirtPolylogModuli`** (trusted, 49 520 lines) — the **low-modulus** skirt:

```text
Q n = (log₂(n+2))²,  Q₁ n = ⌊n^(1/3)⌋₊,  H n = 256·Q₁ n·Q n
arcs        = {t | ∃ q a, 1 ≤ q ≤ Q n,  a ≤ q, (a,q) = 1, |t − a/q| ≤ Q n/(q n)}
lowWideArcs = {t | ∃ q a, 1 ≤ q ≤ Q n,  a ≤ q, (a,q) = 1, |t − a/q| ≤ H n/(q n)}
lowSkirt n  = ∫ over (lowWideArcs n \ arcs n) of (S n w t)²·e(−n t) dt

∀ e > 0, ∃ N, ∀ n ≥ N, Even n → −e·n ≤ (lowSkirt n).re
```

`Q₁ n = cutoffB n` and `H n = cutoffH n` **definitionally**.  Uses `GoldbachGRH*` infrastructure
(`GoldbachGRHCharacterInput`, `GoldbachGRHWindowParseval`, `GoldbachGRHBandBase`,
`GoldbachGRHRamanujanMobius`).

**`FrontierSkirtMediumModuli`** (trusted, 595 lines) — the **medium-modulus** skirt, i.e. exactly our
`hlarge` region (moduli `Q < q ≤ Q₁ = cutoffB n`):

```text
midArcs  = {q ≤ Q₁, |t − a/q| ≤ Q n/(q n)}
wideArcs = {q ≤ Q₁, |t − a/q| ≤ H n/(q n)}
remSkirt n = ∫ over ((wideArcs \ midArcs) \ (lowWideArcs \ arcs)) of (S n w t)²·e(−n t) dt

∀ e > 0, ∃ N, ∀ n ≥ N, Even n → −e·n ≤ (remSkirt n).re
```

GRH-conditional via `LFunction_eq_zero_re`, which `Main` supplies unconditionally (M237 §237.3).

**Together these two cover the entire skirt range `q ≤ cutoffB n`.**

**`MangoldtDenominatorDecay`** (trusted, 1037 lines) — a GRH-conditional **pointwise**
prime-exponential-sum bound at rational points:

```text
∀ η > 0, ∃ N₀, ∀ N q a x, N₀ ≤ N → 2 ≤ N → 0 < q → q² ≤ N → (a,q) = 1 →
  e = |x − a/q| ≤ 1/(q·√N) → B = max(q, q·N·e) → ‖Σ_{m<N} Λ(m)·e(m·x)‖ ≤ N^η · N/√B
```

This is the **pointwise counterpart** to `per_denominator_energy`'s `L²` bound, and applies directly
to the atom error `E_a` of M238/M239 with `q ↦ r = q/gcd(a,q)` and `N ↦ n/a`.

Also relevant and trusted: `DenominatorCutoffFourthMomentFloor` (the `L⁴` floor — M233's "genuine
need"), `PrimeSquareDenominatorCancellation` (prime powers in `r`), `SkirtPairedAnnulusKernel` (the
paired-annulus kernel identity), `MajorDenominatorDilation` / `MajorNumeratorDilation` (the reduced
modulus and numerator multiplicities, though as major-arc lower bounds at `q ≤ log²n`).

### 240.4 Two caveats, both essential

1. **Wrong weight.**  All three use `w k = log k if k prime` — the *undilated* prime weight — not our
   `tauCoeff n` band coefficient.  The dilation bridge of M238/M239 is still required.
2. **Wrong direction.**  `FrontierSkirt{Polylog,Medium}Moduli` give a **lower bound on
   `Re ∫ S²·e(−nt)`** over the skirt, not an upper bound on the actual-vs-model discrepancy
   `∫(S² − M²)·e(−nt)` that `MajorArcDiscrepancy` needs.  So they do **not** close it.

### 240.5 Position

| item | status after M240 |
|---|---|
| merge | done (`770bb252b`), clean, inert for the port |
| newly importable lemmas | **none** — 0 newly trusted modules; index unchanged at 7460 |
| skirt at `q ≤ log²n`, undilated | trusted `FrontierSkirtPolylogModuli` — **lower** bound on `Re ∫S²e(−nt)` |
| skirt at `log²n < q ≤ cutoffB n`, undilated | trusted `FrontierSkirtMediumModuli` — **lower** bound, GRH-conditional |
| pointwise prime exp-sum at rationals | trusted `MangoldtDenominatorDecay` — `‖S N x‖ ≤ N^η·N/√B`, GRH-conditional |
| dilation bridge | reopened (M238/M239); scale `≈ n^{11/12}·polylog`, below budget |
| `MajorArcDiscrepancy dilatedPrimeModel` | open — needs an **upper** bound on `∫(S²−M²)e(−nt)`, for the **dilated** weight |
| `hmain` | open — three inputs |

**Bottom line.**  The merge changes nothing importable, but the audit is not empty: the trusted index
already contains GRH-conditional results over the *whole* skirt range for the undilated prime
weight, in both modulus regimes, plus a pointwise rational-point prime-exponential-sum bound.  What
is missing is the same statement in the other direction — an **upper** bound on the actual-vs-model
discrepancy — and for the **dilated** band coefficient.  M238/M239's dilation bridge remains the
route, and `MangoldtDenominatorDecay` is a second, pointwise ingredient alongside
`per_denominator_energy`.

## Milestone 241: the dilation bridge is fully specified — the port already has the weight split, and the atom error *is* `per_denominator_energy`'s object

Following M240's suggestion, this milestone works out the adaptation of `FrontierSkirtMediumModuli`'s
medium-modulus geometry and error-energy assembly around the **public** `per_denominator_energy`,
with the M238/M239 reduced-modulus dilation inserted.  The final public theorem itself does not
advance b1-b1 (it is a *lower* bound on `Re ∫S²e(−nt)` for the *undilated* weight); what follows is
the dilated replacement.  README-only; `b1b1_port.lean` unchanged (28 367 lines, 0 real `sorry`).

### 241.1 A weight mismatch — already bridged in the port

`per_denominator_energy` is stated for `errorCoeff a k = primeLog k · stdAddChar(a·k) − additiveModel
q a`, and

```text
primeLog k    = if k.Prime then Real.log k else 0     (FrontierGrhMediumZones:5784)
primeWeight k = if k.Prime then Real.log k else 0     (FrontierGrhMediumZones:138, ArcMajorFloor:3908)
```

— **prime-restricted**, not von Mangoldt.  But the port's `tauCoeff` uses `Λ`
(`lowBandCoefficient U B m = Σ … lowMoebiusWeight U a · Λ (m/a)`), i.e. **full von Mangoldt**.
This looked like a blocker.  It is not: the port already splits it.

```text
atomWave_eq_primeWave_add_correction (a U N t) :        -- b1b1_port.lean:1452
    atomWave a U N t = primeWave a U N t + primePowerCorrection a U N t

primePowerCorrection_norm_le (a U N t) :                -- :1459
    ‖primePowerCorrection a U N t‖ ≤ ∑ k ∈ Icc (U+1) N, if k.Prime then 0 else Λ k

primeWave_eq_dilated (a U N t) (hU : U ≤ N) :           -- :1497
    primeWave a U N t = primeSum N (a·t) − primeSum U (a·t)

primeSum_eq_module (N θ) :                               -- :1556
    primeSum N θ = ∑ k ∈ range (N+1), (if k.Prime then log k else 0) · phase (k·θ)
    -- "the interface on which the verified major-arc modules are stated"
```

and the assembly is already there:

```text
plainPolynomial_tauCoeff_dilated (n t) (hUa) :          -- :1524
    plainPolynomial n (tauCoeff n) t
      = Σ_{a ∈ (U,L]} w_a · primeSum (n/a) (a·t)
        − Σ_{a ∈ (U,L]} w_a · primeSum (cutoffU n) (a·t)
        + Σ_{a ∈ (U,L]} w_a · primePowerCorrection a (cutoffU n) (n/a) t
```

So the actual polynomial is a `w_a`-weighted sum of **the module's own `primeSum`** plus a
prime-power correction bounded by the composite `Λ`-mass (`≈ 2√N`).  The weight mismatch is closed.

### 241.2 The atom error *is* `per_denominator_energy`'s object — exactly

The module's object is `poly (N+1) (errorCoeff h') s = primeSum N (h'/r + s) − additiveModel r h' ·
kernel N s`.  With `g = gcd(a,q)`, `r = q/g`, `a' = a/g`, `h' = a'·h mod r`, `N = n/a`, `s = a·β`:

```latex
a\left(\frac{h}{q}+\beta\right)
=\frac{a'\,h}{r}+a\beta
```

**This is an exact identity in `ℝ`** — verified numerically over `a,q < 40`, all `h`, three `β`
values, zero mismatches.  Because `a·h/q = (g·a')·h/(g·r) = a'·h/r`, there is **no floor or
rounding argument anywhere in the bridge**; `N = n/a` enters only as the length of the sum, which is
exact by `aj ≤ n ⟺ j ≤ n/a`.

Hence, at `t = h/q + β`:

```text
primeSum (n/a) (a·(h/q + β)) − (μ(r)/φ(r)) · kernel (n/a) (a·β)  =  poly (N+1) (errorCoeff h') (a·β)
```

with `additiveModel r h' = μ(r)/φ(r)` when `(h',r) = 1` — which is exactly the port's
`dilatedLocalMean q a h` (`dilatedLocalMean_eq_moebius`, `coprime_dilatedNumerator`).

**So M239's identity is confirmed against the module's actual definitions, and it is an equality, not
an approximation.**

### 241.3 The dilated cell-`L²` bound

Applying `per_denominator_energy` at `(n' = N, q' = r, H' = H/g)`:

```text
Σ_{c ∈ ZMod r} ∫_{|s| ≤ H'/(rN)} ‖poly (N+1) (errorCoeff c) s‖² ds  ≤  C·(H/g)²/r·(log N)⁴
```

Side conditions hold: `H'/(rN) = a·H/(q·n) ≤ 256·log²n/n^{5/12} ≤ 1/24`, and
`(N+1)·H'/(rN) ≥ H/q ≥ 256·log²n ≥ 1` for `q ≤ cutoffB n`.  Then:

* **numerator transport** — `h ∈ (ZMod q)ˣ ↦ h' = a'·h mod r` has fibres of size `φ(q)/φ(r) ≤ g`
  (verified: `max [φ(q)/φ(r)]/g = 1.0` over `q ≤ 2000`);
* **change of variables** `s = a·β` costs `1/a`.

```latex
\sum_{h}\int_{|\beta|\le H/(qn)}\bigl\|E_a^{\mathrm{prime}}\bigr\|^2\,d\beta
\;\le\;
\frac1a\cdot\frac{\varphi(q)}{\varphi(r)}\cdot\frac{C(H/g)^2}{r}\,(\log N)^4
\;=\;
\frac{C\,H^2}{a\,q}\,(\log N)^4
```

— the M238/M239 corrected scaling, now with the `g` cancellation explicit.

**Prime-power piece.**  `Σ_{h}∫|PP_a|² dβ ≤ q·(Σ_{k ∈ pp ≤ N} log p)²·2δ/a ≈ 8H/a`, against
`C·H²/(a q)·log⁴N` — smaller by `≈ log⁶n`, hence negligible.

### 241.4 The Young budget must be re-tuned

`FrontierSkirtMediumModuli` uses `η = n^{-1/12}` because its cell-`L²` is `n^{5/6}`.  Ours is
`n^{11/12}·polylog` (M239), so the balance `E_err/η = η·E_model` gives

```latex
\eta \;=\; n^{-1/24}\,(\log n)^{(k-m)/2},
\qquad
\text{total}\;\approx\;2\sqrt{E_{\mathrm{err}}E_{\mathrm{model}}}
\;=\;2\,n^{23/24}\,(\log n)^{(k+m)/2}
```

which is `o(n)` since `(\log n)^{(k+m)/2} ≤ ε·n^{1/24}` eventually.  **Using the module's
`η = n^{-1/12}` would fail** — it would leave `n^{1/12}·n^{11/12} = n`.  This is the one place where
the assembly cannot be copied verbatim.

### 241.5 What the port already has, and what is missing

Already in the port (no work needed): `plainPolynomial_tau1`, `atomWave_eq_primeWave_add_correction`,
`primeWave_eq_dilated`, `plainPolynomial_tauCoeff_dilated`, `primeSum_eq_module`,
`dilatedLocalMean_eq_moebius`, `coprime_dilatedNumerator`, `dilatedModulus_pos_dvd`.

Missing, in dependency order:

1. the identity of §241.2 as a Lean theorem — needs `errorCoeff`/`poly`/`additiveModel` in scope, i.e.
   **importing `Conjectures.Goldbach.FrontierGrhMediumZones`**;
2. the dilated cell-`L²` theorem of §241.3 (numerator transport `φ(q)/φ(r) ≤ g`, change of variables,
   side conditions);
3. the prime-power piece bound;
4. Cauchy–Schwarz over atoms with `Σ_a w_a² = Θ(L)` (M239);
5. the Young step with `η = n^{-1/24}`;
6. `FullRangeModelEnergy` — **still unproved** (M236); the `≲ n·log n` law is a measurement;
7. the geometry transport of M238 §238.4.

### 241.6 Import recommendation

M237 deferred the import because the bridge failed quantitatively.  **That reason is gone.**  The
bridge is now specified, exact, and within budget, and it needs `per_denominator_energy` — which
lives in `FrontierGrhMediumZones`.  The module is in `verified-imports.json`; importing moves
community closure **11 → 12 of 16**, and its oleans are not currently built.  This is a maintainer
decision, but the case for importing is now positive rather than neutral.

### 241.7 Position

| item | status after M241 |
|---|---|
| weight mismatch `primeLog` vs `Λ` | **already bridged in the port** (`plainPolynomial_tauCoeff_dilated`, `primeSum_eq_module`) |
| atom error = `per_denominator_energy`'s object | **exact identity**, `a(h/q+β) = a'h/r + aβ` — no rounding |
| dilated cell-`L²` | `C·H²/(a q)·log⁴N`, derived with the `φ(q)/φ(r) ≤ g` cancellation explicit |
| prime-power piece | `≈ 8H/a` — smaller than the main term by `log⁶n` |
| Young budget | must use `η = n^{-1/24}`, **not** the module's `n^{-1/12}`; total `≈ n^{23/24}·polylog = o(n)` |
| `FullRangeModelEnergy` | open (M236) — measurement only |
| geometry transport | open (M238 §238.4) |
| `MajorArcDiscrepancy dilatedPrimeModel` | open; route now fully specified |
| `hmain` | open — three inputs |

**Bottom line.**  The route is no longer a research question but a formalisation task with a
specified dependency chain.  The single most useful fact is §241.2: the atom's prime error at a
dilated rational point *is* `per_denominator_energy`'s `poly` object, exactly, because
`a(h/q + β) = (a/g)h/r + aβ` — so the bridge needs no rounding argument, and the M238 rescaling
correction is what makes the resulting bound fit the budget.

## Milestone 242: §241.2's identity was already proved — the port's chain is `dilated_center` → `shifted_sum_error`, and the only real gap is the modulus range of `prefixError`

M241 listed "the identity of §241.2 as a Lean theorem" as the first missing step of the dilation
bridge.  **It is not missing.**  Attempting it surfaced that the port already contains the whole
chain, and that the identity sits inside `GoldbachMajorArc.shifted_sum_error` as an internal `have`.
This milestone corrects §241.5, exports the identity in its sharpest dilated form, and restates the
gap.  One new public theorem plus one private helper; `b1b1_port.lean` 28 425 lines, 0 real `sorry`.

### 242.1 The identity is already in the port

```text
dilated_center (q a h) (ha : 0 < a) (hq : 0 < q) (β : ℝ) :            -- b1b1_port.lean:4760
    (a:ℝ) * ((h:ℝ)/(q:ℝ) + β) =
      ((dilatedNumerator q a h : ℕ) : ℝ) / (dilatedModulus q a : ℝ) + (a:ℝ) * β

primeSum_eq_goldbachMajorArc (N θ) :                                    -- :4776
    primeSum N θ = GoldbachMajorArc.primeSum N θ

dilated_primeSum_model_error (N q a h) (ha) (hq) (β) :                  -- :4787
    ‖primeSum N (a·(h/q + β)) − dilatedLocalMean q a h · kernel N (a·β)‖ ≤
      prefixError N (dilatedNumerator q a h / dilatedModulus q a) (dilatedLocalMean q a h)
        · (1 + 2π·N·|a·β|)
```

`dilated_center` **is** §241.2's phase split, with `dilatedModulus q a = q / gcd a q` and
`dilatedNumerator q a h = (a / gcd a q)·h`.  And the identity itself is the internal `have expand` of

```text
GoldbachMajorArc.shifted_sum_error (n r β A) :                          -- ArcMajorFloor:3975
    ‖primeSum n (r + β) − A * kernel n β‖ ≤ prefixError n r A * (1 + 2π·n·|β|)
  -- proof, line 3982:
  have expand : primeSum n (r + β) - A * kernel n β = ∑ k ∈ range (n + 1), v k * g k
```

with `g = centerErrorTerm r A`, `v k = phase (k·β)`.  So **M241's step 1 was already done**, and
`dilated_primeSum_model_error` already applies it at the reduced centre.

### 242.2 What was added

`dilatedAtomPrimeError_eq_centerErrorTerm` — the identity exported in the port's **dilated** form,
which is the object `per_denominator_energy` consumes:

```text
theorem dilatedAtomPrimeError_eq_centerErrorTerm (N q a h : ℕ) (ha : 0 < a) (hq : 0 < q) (β : ℝ) :
    primeSum N ((a : ℝ) * ((h : ℝ) / (q : ℝ) + β)) -
      dilatedLocalMean q a h * GoldbachMajorArc.kernel N ((a : ℝ) * β) =
    ∑ k ∈ Finset.range (N + 1),
      GoldbachMajorArc.centerErrorTerm
        (((dilatedNumerator q a h : ℕ) : ℝ) / (dilatedModulus q a : ℝ))
        (dilatedLocalMean q a h) k * GoldbachMajorArc.phase ((k : ℝ) * ((a : ℝ) * β))
```

`GoldbachMajorArc.centerErrorTerm r A k = primeWeight k · phase (k·r) − A`, and
`per_denominator_energy`'s `errorCoeff a k = primeLog k · stdAddChar (a·k) − additiveModel q a` is
the same shape — so the bridge to `FrontierGrhMediumZones` is a definitional identification once that
module is admitted.  **No new import was needed.**

A private helper `goldbachMajorArc_phase_add` was required: `GoldbachMajorArc.phase_add` is itself
`private` (`ArcMajorFloor:3922`), and the port's `phase_add` is stated for the
definitionally-equal-but-syntactically-different `DyadicMixedB4Geometric.phase`, so the proof keeps
the two separate.

### 242.3 The corrected gap: only the modulus range of `prefixError`

With the identity in hand, the chain is complete *up to one estimate*:

```text
dilated_center
  → primeSum_eq_goldbachMajorArc
    → GoldbachMajorArc.shifted_sum_error
      → dilated_primeSum_model_error
        → ‖atom error‖ ≤ prefixError N (h'/r) (dilatedLocalMean q a h) · (1 + 2π·N·|a·β|)
```

and `prefixError` is bounded by

```text
uniform_prefix_error :                                                  -- ArcMajorFloor:4344
    ∃ M > 0, ∀ᶠ n, ∀ q a, 0 < q → q ≤ cutoff n →
      prefixError n (a/q) (unitMean q a) ≤ q * errorEnvelope M n
  -- with  cutoff n = (Nat.log 2 (n + 2)) ^ 2                          -- ArcMajorFloor:3917
```

**So the existing bound covers only `q ≤ (log₂(n+2))²` — polylog moduli.**  The whole remaining
analytic content of the dilation bridge is a `prefixError` (or `per_denominator_energy`) bound valid
at `q ≤ cutoffB n = ⌊n^{1/3}⌋₊`, i.e. `n^{1/3}` instead of `log²n`.  That is precisely what
`GoldbachGRHAnalytic.per_denominator_energy` supplies (for **all** `q ≤ n`, in `L²`), which is why
M241's import recommendation stands.

### 242.4 Correction to M241 §241.5

M241's dependency list began with "the identity of §241.2 as a Lean theorem — needs
`errorCoeff`/`poly`/`additiveModel` in scope, i.e. importing `FrontierGrhMediumZones`".  Corrected:
the identity needs no import (it is already there, in `GoldbachMajorArc` vocabulary), and only the
*identification* with `per_denominator_energy`'s `poly`/`errorCoeff` needs the import.  The revised
list is:

1. ~~the identity of §241.2~~ — **already proved** (`dilated_center`, `shifted_sum_error`,
   `dilatedAtomPrimeError_eq_centerErrorTerm`);
2. a `prefixError`/`per_denominator_energy` bound at `q ≤ cutoffB n` — **the remaining analytic
   input**;
3. numerator transport `φ(q)/φ(r) ≤ g` and the `1/a` change of variables;
4. the prime-power piece;
5. Cauchy–Schwarz over atoms with `Σ_a w_a² = Θ(L)` (M239);
6. the Young step with `η = n^{-1/24}` (M241 §241.4);
7. `FullRangeModelEnergy` — still unproved (M236);
8. the geometry transport (M238 §238.4).

### 242.5 Position

| item | status after M242 |
|---|---|
| §241.2 identity | **proved** — `dilated_center` + `shifted_sum_error`; exported in dilated form as `dilatedAtomPrimeError_eq_centerErrorTerm` |
| atom-level bound | **proved** — `dilated_primeSum_model_error`, in terms of `prefixError` |
| `prefixError` at `q ≤ log²n` | proved (`uniform_prefix_error`) |
| `prefixError` / `per_denominator_energy` at `q ≤ cutoffB n` | **open** — the single remaining analytic input for the bridge |
| `FullRangeModelEnergy` | open (M236) |
| geometry transport | open (M238 §238.4) |
| `MajorArcDiscrepancy dilatedPrimeModel` | open |
| `hmain` | open — three inputs |

**Bottom line.**  The dilation bridge is now one estimate away, not one identity away: everything up
to `prefixError` is proved, and the missing step is a bound on `prefixError` at moduli up to
`n^{1/3}` rather than `log²n` — exactly what `per_denominator_energy` provides.

## Milestone 243: the two structural factors of the dilation bridge, proved

M241 §241.3 derived the dilated cell-`L²` bound `C·H²/(a·q)·(log N)⁴` from `per_denominator_energy`
through two structural steps: the change of variables `s = a·β` (costing `1/a`) and the numerator
transport (costing `gcd a q`).  Together they turn the raw `C·H²/(a·g·q)` into `C·H²/(a·q)` —
**cancelling `g = gcd a q`, which is exactly what M238 corrected.**  Both are now proved in the port.
Two new public theorems, **no new import**; `b1b1_port.lean` 28 569 lines, 0 real `sorry`.

### 243.1 The `1/a` factor

```lean
theorem cellIntegral_dilated_eq (F : ℝ → ℂ) (a δ : ℝ) (ha : a ≠ 0) :
    (∫ β in (-δ)..δ, F (a * β)) = a⁻¹ • ∫ s in (a * (-δ))..(a * δ), F s
```

One line, from `intervalIntegral.integral_comp_mul_left`.

### 243.2 The numerator transport — the `g` cancellation

```lean
theorem sum_units_reduced_le_gcd_mul (a q : ℕ) (Φ : ℕ → ℝ) (hΦ : ∀ c, 0 ≤ Φ c) (hq : 0 < q) :
    (∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
        Φ ((a / Nat.gcd a q * h) % (q / Nat.gcd a q))) ≤
      (Nat.gcd a q : ℝ) * (∑ c ∈ Finset.range (q / Nat.gcd a q), Φ c)
```

With `g = gcd a q`, `r = q / g`, `a' = a / g` this says

```text
Σ_{h ∈ range q, (h,q)=1} Φ((a'·h) % r)  ≤  g · Σ_{c ∈ range r} Φ(c)
```

The proof has three steps:

1. **units ⊆ all residues** — `Finset.sum_le_sum_of_subset_of_nonneg`.
2. **split `h = j·r + c`** with `j < q/r`, `c < r` — a `Finset.sum_nbij` bijection
   `range (q/r) ×ˢ range r → range q`, giving the factor `q/r`.  The `mod` on the inner sum is
   removed by `a'·(j·r + c) = a'·c + r·(a'·j)` followed by `Nat.add_mul_mod_self_left`.
3. **`c ↦ (a'·c) % r` permutes `range r`** — injectivity from `Nat.ModEq.dvd` plus
   `Nat.Coprime.dvd_of_dvd_mul_left`, then `Finset.card_image_of_injOn` + `Finset.eq_of_subset_of_card_le`
   to identify the image with `range r`.

Finally `q / r = g` via `Nat.div_eq_of_eq_mul_left`, so the factor `q/r` *is* `g`.

### 243.3 Where the bridge stands

| step | status |
|---|---|
| 1. the atom identity (§241.2) | **proved** — M242 (`dilated_center`, `shifted_sum_error`, `dilatedAtomPrimeError_eq_centerErrorTerm`) |
| 2. `per_denominator_energy` at `q ≤ cutoffB n` | **open** — the remaining analytic input; needs the `FrontierGrhMediumZones` import |
| 3. numerator transport + `1/a` | **proved** — this milestone |
| 4. the prime-power piece | open |
| 5. Cauchy–Schwarz over atoms, `Σ_a w_a² = Θ(L)` (M239) | open |
| 6. the Young step with `η = n^{-1/24}` (M241 §241.4) | open |
| 7. `FullRangeModelEnergy` | open (M236) — the `≲ n·log n` law is a measurement only |
| 8. geometry transport (M238 §238.4) | open |

Steps 1 and 3 are now done, so the *structural* half of the bridge is in place.  What remains is the
analytic half: one estimate (`per_denominator_energy` at the full modulus range, step 2) plus the
assembly (steps 4–6) and two independent items (7, 8).

### 243.4 Note on the route

The port's existing chain runs through `prefixError` (`dilated_primeSum_model_error` →
`uniform_prefix_error`), and `all_class_error` is inherently polylog-modulus — its hypothesis is
`(q : ℝ) ≤ (Real.log N) ^ B`, with no GRH variant in `ArcMajorFloor`.  So the bridge cannot extend
`prefixError`; it must switch to the `L²` route that `per_denominator_energy` supports, which is
what `FrontierSkirtMediumModuli` does.  The two theorems above are the structural part of *that*
route, and they are stated for exactly the shape `per_denominator_energy` consumes.

### 243.5 Position

| item | status after M243 |
|---|---|
| §241.2 identity | proved (M242) |
| `1/a` change of variables | **proved** — `cellIntegral_dilated_eq` |
| numerator transport / `g` cancellation | **proved** — `sum_units_reduced_le_gcd_mul` |
| `per_denominator_energy` at `q ≤ cutoffB n` | open — needs the import |
| prime-power piece, atom Cauchy–Schwarz, Young step | open |
| `FullRangeModelEnergy` | open (M236) |
| geometry transport | open (M238 §238.4) |
| `MajorArcDiscrepancy dilatedPrimeModel` | open |
| `hmain` | open — three inputs |

**Bottom line.**  The `g` cancellation that M238 identified as the crux is now a proved theorem
rather than a calculation in a comment, and it needs no new import.  The bridge is one estimate
(step 2) plus an assembly (steps 4–6) away; the estimate is the one that requires admitting
`FrontierGrhMediumZones`.

## Milestone 244: the bridge identity was already proved — and the GRH import is blocked by a namespace collision

Attempting §241.2's bridge as a new theorem surfaced two things.  **First, the identity already
exists** in the port, in a stronger form than M241–M243 assumed.  **Second, the import that would
supply the remaining analytic input is impossible**, for a reason that is not about the
community-closure budget.  README-only; `b1b1_port.lean` unchanged at the M243 state (28 569 lines,
0 real `sorry`).

### 244.1 The bridge is already proved — twice over

```text
dilated_endpoint_error_eq_errorPoly (N q a h : ℕ) (ha : 0 < a) (hq : 0 < q) (β : ℝ) :   -- :12293
    let r := dilatedModulus q a
    let b := dilatedNumerator q a h
    letI : NeZero r := ⟨(dilatedModulus_pos_dvd hq a).1.ne'⟩
    GoldbachWindow.poly (N + 1) (GoldbachGRHAnalytic.errorCoeff (b : ZMod r)) ((a : ℝ) * β) =
      primeSum N ((a : ℝ) * ((h : ℝ) / (q : ℝ) + β)) -
        dilatedLocalMean q a h * GoldbachMajorArc.kernel N ((a : ℝ) * β)
```

That is **exactly** §241.2's identity (sides swapped), proved from
`GoldbachGRHAnalytic.shifted_error_eq`, `goldbachFourthMoment_primeSum_eq_majorArc`,
`goldbachGRHWindow_additiveModel_eq_majorArc`, `goldbachGRHKernel_eq_majorArc`, `dilated_center` and
`primeSum_eq_goldbachMajorArc`.  Writing it afresh duplicated it.

Better still, the port already has the **complete** atom error, truncation included:

```text
dilatedAtomError_eq_errorPoly_sub (n q h a : ℕ) (ha : 0 < a) (hq : 0 < q) (β : ℝ) :     -- :12311
    dilatedAtomError n q h a β =
      GoldbachWindow.poly (n / a + 1) (GoldbachGRHAnalytic.errorCoeff (b : ZMod r)) ((a : ℝ) * β) -
        GoldbachWindow.poly (cutoffU n + 1) (GoldbachGRHAnalytic.errorCoeff (b : ZMod r)) ((a : ℝ) * β)
```

So the `cutoffU n` truncation — M241's step 4, the "prime-power / short piece" — is already folded
in, and M112 (`dilatedCommonRadius`, `dilatedLongAtomArcEnergy`,
`dilatedLongAtomArcEnergy_le_totalError`, `dilated_endpoint_fullCircle_energy_le`) already transports
atom energy to reduced denominators.  The prime-power side is developed too
(`dilatedPrimePowerSkirtEnergy`, `dilatedPrimePowerPart_interval_energy_expand`,
`dilatedPrimePowerPart_interval_energy_eq_diagonal_add_offDiagonal`,
`dilatedPrimePowerDiagonalSkirtEnergy`).

**Correction to M241 §241.5 and M243 §243.3.**  Steps 1, 3 and 4 were already done.  The structural
half of the bridge has been in the port since M112; M241–M243 re-derived pieces of it.

### 244.2 The GRH import is blocked — by a namespace collision, not by budget

`Conjectures.Goldbach.FrontierGrhMediumZones` builds cleanly (**`lake build` succeeded, 7763 jobs**)
and its oleans exist, but it **cannot be added to the port**:

```text
error: import Conjectures.Goldbach.FrontierGrhMediumZones failed,
  environment already contains 'GoldbachGRHWindow.primeLog'
  from Conjectures.Goldbach.LowSkirtFromShortProgressions
```

The two modules are **parallel developments of the same namespace family**.  Each independently
defines `GoldbachGRHWindow.primeLog`, `GoldbachWindow.poly`, `GoldbachFourthMoment.{phase, primeSum}`,
`GoldbachGRHAnalytic.{errorCoeff, shifted_error_eq}`, `GoldbachGRHWindow.{additiveModel,
additiveModel_eq_moebius, additiveModel_eq_reduced_sum}`, `GoldbachGRHKernel.{kernel, kernel_eq_sum}`
— and **neither imports the other**.  `LowSkirtFromShortProgressions` is the **unconditional /
Siegel–Walfisz** branch (it has **no** GRH-conditional theorems at all, and no
`per_denominator_energy`); `FrontierGrhMediumZones` is the **GRH** branch.

The port is committed to the unconditional branch, through
`Conjectures.Goldbach.BeaumontOneSidedHoleCluster → Conjectures.Goldbach.LowSkirtFromShortProgressions`.
Swapping the import was tried and **fails**: the port uses `BeaumontSmallModuliPolylog.{denominatorError,
totalError, totalError_bound}` (14 references), which only `BeaumontOneSidedHoleCluster` supplies.

### 244.3 Consequence

`GoldbachGRHAnalytic.per_denominator_energy` — the GRH per-denominator `L²` bound, valid for **all
`q ≤ n`**, which is the single analytic input M242 §242.3 identified — is **unreachable in the port's
current environment**.  Its only source is `FrontierGrhMediumZones`.

The options are therefore:

1. **Headless fragment extraction.**  Inlin `twisted_prime_interval` (the GRH input,
   `FrontierGrhMediumZones:8695`:
   `‖Σ_{k ∈ [a,b]} primeWeight k · χ(k) − (χ = 1 ? |[a,b]| : 0)‖ ≤ C·√n·(log n)²` for `q ≤ n`) plus a
   re-proof of `per_denominator_energy` into the port, renamed to avoid the collision.  This is the
   route AGENTS.md prescribes for the external toolkit.  `per_denominator_energy`'s proof is short
   (`obtain ⟨C,hC,hprime⟩ := GoldbachGRHPrimeError.twisted_prime_interval hGRH; refine ⟨9216*(C²+4),
   …⟩`), so the cost is dominated by whatever `twisted_prime_interval` itself needs.
2. **Maintainer reconciliation** of the two parallel branches — a genuine repository issue: two
   trusted modules cannot be imported together.
3. **A new unconditional estimate** — the research problem.

### 244.4 Position

| item | status after M244 |
|---|---|
| §241.2 bridge identity | **already proved** — `dilated_endpoint_error_eq_errorPoly` (:12293) |
| full atom error incl. truncation | **already proved** — `dilatedAtomError_eq_errorPoly_sub` (:12311) |
| `1/a` change of variables | proved (M243) |
| numerator transport / `g` cancellation | proved (M243) |
| atom-energy transport to reduced denominators | already present (M112) |
| prime-power part | already developed (`dilatedPrimePowerSkirtEnergy`, …) |
| `per_denominator_energy` at `q ≤ cutoffB n` | **blocked** — unreachable; namespace collision with `LowSkirtFromShortProgressions` |
| `FullRangeModelEnergy` | open (M236) |
| geometry transport | open (M238 §238.4) |
| `MajorArcDiscrepancy dilatedPrimeModel` | open |
| `hmain` | open — three inputs |

**Bottom line.**  The good news is that the bridge is not merely specified but already proved, and in
a stronger form than M241–M243 credited.  The bad news is that the one remaining analytic input lives
in a trusted module that **cannot coexist** with a trusted module the port already depends on.  That
is a repository-level defect worth raising with the maintainers independently of this task: two
verified modules in the same catalogue are mutually un-importable.

## Milestone 245: `per_denominator_energy` is available through a LowSkirt-compatible module

The direct import collision is resolved locally.  The new module
`Conjectures.Goldbach.FrontierGrhEnergyCompat` imports Beaumont/LowSkirt and adds only the missing
GRH-specific chain:

```text
GoldbachGRHCharacter.twistedMangoldtInterval
  → GoldbachGRHPrimeError.twisted_prime_interval
    → GoldbachGRHAnalytic.per_denominator_energy
```

It does **not** import `FrontierGrhMediumZones` and does not redefine `GoldbachWindow.poly`,
`GoldbachGRHWindow.primeLog`, `GoldbachGRHAnalytic.errorCoeff`, or the other shared declarations.
Those are reused from `LowSkirtFromShortProgressions`.  The GRH character and prime-error source is
taken from `FrontierGrhMediumZones`; the only substantive adaptation is an explicit character case
split in `twisted_prime_interval`, needed because the two source branches elaborate different
`χ = 1` decidability instances.

The compatibility module is 4,278 lines (221 KB), builds successfully, and is now imported by the
port.  The full 28,570-line port check exits successfully.  The public theorem is available in
exactly the original form:

```text
GoldbachGRHAnalytic.per_denominator_energy (hGRH : Goldbach.GRH)
```

and `LFunction_eq_zero_re` discharges its GRH premise.  Axiom audit:

```text
[propext, Classical.choice, Quot.sound]
```

This resolves the import/engineering obstruction only.  It does not yet assemble the dilated cell
energy and does not prove `FullRangeModelEnergy`, geometry transport, `MajorArcDiscrepancy`, or any
of the three `hmain` inputs.  The new compatibility module is local research code, not a new entry
in the platform trusted snapshot.

## Milestone 246: the exact dilated endpoint cell-energy assembly

The new theorem `dilatedEndpointCellEnergy_le` combines the pieces from M242, M243 and M245:

```text
dilated_endpoint_error_eq_errorPoly
  → change of variables, costing 1/a
  → sum_units_reduced_le_gcd_mul, costing gcd(a,q)
  → sum over range r = sum over ZMod r
  → per_denominator_energy.
```

For `g = gcd(a,q)` and `r = dilatedModulus q a`, its conclusion is the raw transported bound

```text
Σ_h ∫_(-δ)^δ ‖endpointError‖²
  ≤ a⁻¹ · g · C · H'²/r · (log N)⁴.
```

The natural height and radius satisfy the exact hypothesis `aδ = H'/(rN)`.  This is deliberate:
the theorem does not pretend that `H/g` is always a natural number or that `N = n/a` makes that
window identity exact.  A later specialisation must choose an integer height, enlarge the window,
and only then cancel `g` to obtain the familiar `C·H²/(a·q)·log⁴N` scale.

The theorem is 98 lines including its documentation.  The full port check exits successfully.  It
controls the endpoint (long prime) cell energy only; short truncation, prime powers, atom
Cauchy–Schwarz, geometry transport, `FullRangeModelEnergy`, and `hmain` remain separate obligations.

## Milestone 247: `openai/math` Dec-12 update — a machine-checked `RiemannHypothesis`, verified by build and axiom audit

M234 audited the OpenAI collection and found that nothing in it closes an obligation.  The Dec-12
update (`0a7d702ba`, merging `2c4c41bc2` — "Add December 12 mathematics manuscripts and Lean
formalizations") changes that in a way far outside this port's scope: the tree
`lean/OAI/NumberTheory/ExtendedRiemannHypothesis/` now carries a **compiled, axiom-clean term of type
Mathlib's `RiemannHypothesis`**, together with the extended statement for Dedekind zeta functions and
the corresponding Hecke and Artin L-function statements.  This milestone records exactly what was
verified, how, and what it does and does not change here.  README-only; `b1b1_port.lean` is unchanged
(28 668 lines, 0 real `sorry`), so the M246 build and its audit stand.

### 247.1 The claim

`lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean` (631 files, 78 078 lines in that tree):

```lean
theorem dedekindZeta_criticalLine :
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
      (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)

theorem riemannHypothesis : _root_.RiemannHypothesis :=
  CriticalLine.riemannHypothesis dedekindZeta_criticalLine

theorem exists_heckeLFunction :
  ∀ (K : Type) [Field K] [NumberField K] (χ : HeckeCharacter K),
    ∃ D, HasHeckeEulerFactors χ D ∧ ∀ S, ∃ L, IsLFunction D S L ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → AnalyticAt ℂ L s) ∧ RegularOffCriticalLine L
```

The route is `critical_line_of_comparison Primes.primeTarget hasDigitPrimes arithmeticBound
gainLowerBound`, and **all four arguments are proved theorems, not hypotheses**:
`Primes.primeTarget` (`Primes/Theorem.lean:123`), `hasDigitPrimes` (`Primes/Digit/Exists.lean:128`),
`arithmeticBound` (`Activation/Theorem.lean:109`), `gainLowerBound`
(`Comparison/UnboundedGain.lean:32`).

### 247.2 What was verified

| check | result |
|---|---|
| `lake build OAI.NumberTheory.ExtendedRiemannHypothesis.Main` | 10 003 jobs, exit 0, 0 errors |
| `#print axioms …riemannHypothesis` | `[propext, Classical.choice, Quot.sound]` |
| `#print axioms …dedekindZeta_criticalLine` | same three |
| `#print axioms …exists_heckeLFunction` | same three |
| `sorry` / `admit` / `axiom` / `opaque` in the tree | 0 / 0 / 0 / 0 |
| local `RiemannHypothesis` in the OAI namespace | none — Mathlib's is not shadowed |

No `sorryAx`, no `Lean.ofReduceBool`, no `Lean.trustCompiler`, no custom axiom.

The statement was pinned three ways in a scratch file, which elaborated clean:

```lean
-- (1) the root statement IS the classical one
example : _root_.RiemannHypothesis =
    (∀ (s : ℂ) (_ : riemannZeta s = 0) (_ : ¬∃ n : ℕ, s = -2 * (n + 1)) (_ : s ≠ 1), s.re = 1 / 2) :=
  rfl

-- (2) the OAI theorem inhabits exactly that root statement
example : _root_.RiemannHypothesis :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

-- (3) applied to a hypothetical off-line zero
example (s : ℂ) (hz : riemannZeta s = 0) (htriv : ¬∃ n : ℕ, s = -2 * (n + 1)) (hs1 : s ≠ 1) :
    s.re = 1 / 2 :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis s hz htriv hs1
```

### 247.3 Correction to the preliminary reading

An earlier reading of this tree reported that it "has never been compiled".  **That was wrong.**  The
check ran `ls -d .lake/build` at the repository root, but the Lake project lives in `lean/`.  There,
`.lake/build` was present (1.1 GB), Mathlib was built (13 GB), and 45 of the 631 modules were already
compiled.  The claim was corrected before any conclusion rested on it; this entry records it so the
record is not misleading later.

### 247.4 What is and is not certified

Certified: the kernel accepts a term of type `_root_.RiemannHypothesis`, depending only on the three
standard axioms, in that project.  That is a machine-checked proof of the formal statement Mathlib
names the Riemann hypothesis.

Not certified, and stated as such:

* **Different pins.**  There, `leanprover/lean4:v4.34.1` with Mathlib `d13f23b723b8`; here, `v4.36.0`
  with `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.  M234's "no declaration can be imported" stands
  unchanged.
* **Not in the trusted index.**  `OAI.*` still has 0 entries in `verified-imports.json`.
* **The proof strategy was not read.**  78 078 lines were not audited by hand, and no opinion is
  offered here on the mathematics.  The certification is the kernel's, not this port's.

### 247.5 Consequence for the port — no new RH or GRH input

The port already has `import Main` at the head of `b1b1_port.lean`.  That module already exports both
`riemannHypothesis : RiemannHypothesis` and the stronger
`LFunction_eq_zero_re : DirichletLZerosOnLine`.  In particular, the GRH argument of
`GoldbachGRHAnalytic.per_denominator_energy (hGRH : Goldbach.GRH)` (M245) can already be discharged
directly by `LFunction_eq_zero_re`; no Hecke bridge is needed for the M218/M245 chain.

The December-14 check elaborated both

```lean
example : Goldbach.GRH := fun q _ χ s hs0 hs1 hz =>
  LFunction_eq_zero_re q χ s hs0 hs1 hz

#check GoldbachGRHAnalytic.per_denominator_energy LFunction_eq_zero_re
```

under the port's pinned Lean 4.36.0 toolchain.  The axiom audits of `LFunction_eq_zero_re` and
`GoldbachGRHAnalytic.per_denominator_energy` both returned exactly
`[propext, Classical.choice, Quot.sound]`.

Thus OpenAI's `riemannHypothesis` is redundant for this port, and its `exists_heckeLFunction` is not
needed to make the existing energy theorem unconditional.  The Hecke, Dedekind and Artin statements
remain independently significant formal results, but they open no additional required bridge here.
None of the open obligations moves as a result of this milestone: the three `hmain` inputs
(`SignedPrimeCorrelationInput`, `PrincipalArcDeviationInput`, `DenominatorTailInput`) remain open,
`hlarge` remains open, and `FullRangeModelEnergy` remains open.

### 247.6 Initial narrow assessment of ATG — superseded by M248

The initial reading noted that `preprints/Arithmetic-tensor-geometry-December-11-2026` has **0 `.lean`
files** and emphasized the abstract's two-error tensor-index bound.  That reading was too narrow: it
missed the accompanying family documentation and, most importantly, the ERH manuscript's explicit
Stepanov/prime-count analogy and its adelic comparison theorem over arbitrary number fields.  The name
is therefore not a false friend for analytic number theory.  The narrower conclusion that no ready
ATG theorem closes the port's signed obligations still stands.  M248 records the corrected assessment
and the resulting direct Type-II research route.

### 247.7 Status

* `b1b1_port.lean` unchanged at 28 668 lines, 0 real `sorry`; M246's build and audit stand.
* No new imports; community closure unchanged.
* This is a result well outside the port's scope, and it is recorded here rather than folded into the
  proof work.  The initially proposed `exists_heckeLFunction` → `DirichletLZerosOnLine` bridge is
  unnecessary for this port because its existing `Main` import already proves the target GRH statement.

### 247.8 The actual cross-project import experiment

A scratch file outside both repositories imported
`OAI.NumberTheory.ExtendedRiemannHypothesis.Main`, checked `riemannHypothesis` and
`exists_heckeLFunction`, and printed their axioms.

* In `/home/karl/github.com/openai/math/lean`, under Lean **4.34.1**, the import and both checks passed;
  each theorem depended only on `[propext, Classical.choice, Quot.sound]`.
* In `/home/karl/github.com/fuck-tencent/goldback-vinogradov/lean`, under Lean **4.36.0**, putting the
  OpenAI build directory on `LEAN_PATH` failed at the first import with

```text
failed to read file '…/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.olean', incompatible header
```

This is a binary toolchain incompatibility, not a defect in the OpenAI theorem.  Reusing the source
would require rebuilding and porting its full dependency closure under the port's pinned toolchain;
copying the existing `.olean` files cannot work.  No package manifest or pinned dependency was changed.
Since the port already has both RH and GRH from `Main`, that porting effort has no current payoff for
M247's proposed use.

## Milestone 248: a direct full-Type-II ATG route, and the exact Frobenius incidence identity

M247.6 has been corrected: ATG is relevant to analytic number theory through the ERH manuscript's
Stepanov analogy, independently of its transcendence and ABC applications.  The new question is
whether that machinery can attack the **whole** Type-II contribution directly, rather than prove the
band cells b1-b1, b2-b2, and so on separately.  The immediate source is the research note
`~/Downloads/answer.md`; this milestone separates its checked identities from its unverified
reduction and its proposed new theorem.

### 248.1 The proposed direct target

For even `N`, put `X = N/2` and consider the half ordered convolution

```text
R(N) = Σ_{k<X} Λ(k)Λ(N-k).
```

With `U = N^(1/5)` and

```text
a_m = Σ_{d | m, d>U} μ(d),
T_II(N) = Σ_{m,n>U, mn<X} a_m Λ(n) Λ(N-mn),
```

the note proposes a GRH reduction of the form

```text
R(N) = X·𝔖(N) + T_II(N) + O_ε(N^(9/10+ε)).
```

**Status: restored after restoring the progression-length factor `q`; see §248.9.**  The Vaughan
decomposition and the `9/10` error scale are consistent.  An intermediate review of this milestone
mistakenly used `Y/φ(q)` instead of `qY/φ(q)` and consequently reported a spurious `X·log X` term.
That report is retracted.  Under Dirichlet GRH, `T_II(N) = o(N)` is indeed equivalent to the
half-count Goldbach asymptotic, but this Type-II bound itself remains unproved.  No centering beyond
the raw sum is required.

### 248.2 Character orthogonality reaches the same critical exponent

Writing

```text
D_χ = Σ_{m,n>U, mn<X} a_m Λ(n) χ(mn),
P_χ = Σ_{X<j<N} Λ(j)χ(j),
```

character orthogonality modulo `N` formally gives, up to the prime-power/coprimality correction,

```text
T_II(N) = φ(N)⁻¹ · Σ_χ χ(-1) D_χ conj(P_χ) + O_ε(N^ε).
```

The sign is correct: on the diagonal `j = N-mn`, one has `χ(mn) = χ(-1)χ(j)`.  Nonprincipal GRH
bounds for `P_χ`, followed by orthogonality and Cauchy–Schwarz on a rectangular block with
`ML ≍ N`, give only

```text
|T_block| ≪_ε √(NML)·N^ε ≍ N^(1+ε).
```

Thus this approach again lands exactly at the critical exponent.  It does not improve on the signed
correlation barrier found in the existing route.

### 248.3 The Frobenius encoding is exact

For prime `p > N/2` and `1 ≤ mn < N/2`, the note's equivalence is correct:

```text
p = N-mn  ↔  z^N = z^(mn+1) for every z ∈ F_p.
```

Indeed, for nonzero `z`, the right side is equivalent to

```text
p-1 ∣ N-1-mn.
```

The hypotheses give `0 < N-1-mn < 2(p-1)`, so the only possible multiple is `p-1`, hence
`N-mn = p`.  The zero element satisfies the power identity separately.  Moreover,

```text
z^(mn+1) = z·(z^m)^n,
```

so the two multiplicative variables are visible in a composition of power maps.

### 248.4 An additional exact local polynomial factorization

If `p = N-mn`, then direct exponent arithmetic gives the stronger polynomial identity

```text
X^(mn+1) - X^N = X^mn · (X - X^p).
```

This is a nonzero polynomial which vanishes at every element of `F_p`: its factor `X^p-X` vanishes
at the zero and nonzero elements alike.  It has multiplicity `mn` at zero and simple roots at the
nonzero field elements.  This is a concrete Stepanov-shaped local object associated with the
Goldbach incidence.

It is **not yet a proof ingredient with a usable budget**.  The factorization encodes an already
known representation; it does not construct one.  Its degree is `N`, and no tensor-power height
saving, product-formula gain or signed bilinear estimate has been obtained from it.

### 248.5 The full-rank obstruction and its possible positive use

For a primitive root `g` modulo `p`, consider

```text
K_{m,n} = g^(mn).
```

On consecutive square blocks of size at most `p-1`, factoring out nonzero row and column scalars
leaves a Vandermonde matrix with distinct nodes `g^i`.  Hence the block has full rank.  This rules
out a naive low-rank separation of the two multiplicative variables.

Full rank is not automatically fatal to ATG: the ERH argument itself uses Vandermonde nonvanishing
and information/rank gain positively.  The precise question is whether a two-restriction
construction can make one restriction vanish on the incidence while the other retains this rank
gain, with multiplicity and global height both under control.

### 248.6 Missing theorem and status

A direct ATG proof would need all four of the following, without replacing the signed sum by an
absolute or `L²` majorant:

1. a tensor/layout encoding `p+mn=N` through local congruences;
2. tagged-power multiplicity at the primes being counted;
3. a global arithmetic size bound through the product formula;
4. a geometric nonvanishing/rank-gain theorem retaining the **signed bilinear** information.

The first item now has an exact scalar encoding and a candidate local polynomial.  The other three
remain open, and the fourth is the central mathematical gap.  Existing ATG spectral bounds are
nonnegative complexity/nonvanishing mechanisms; they do not presently imply an upper bound for the
signed Goldbach Type-II contribution.

No Lean file or dependency was changed for this milestone.  The GRH reduction has now been checked and
the progression-length correction is recorded in §248.9.  The next checkpoints are to write an
explicit two-restriction tensor construction for the raw Type-II sum, or record why the full-rank
obstruction defeats the proposed layout.  Until then this is a research direction, not a replacement
for the b1-b1 proof obligations or an established route around them.

### 248.7 Exact fit check against the ATG mask library: the multiplicative-exponent gap

The general ATG library does contain signed Vandermonde masks, three-leg layouts and nonvanishing
machinery, but the proposed exponent does not instantiate the pure-exponent interface.

`OAI.NumberTheory.Transcendence.TensorRate.Copy.LabelMask` defines

```text
PureExponent L f r :=
  (∀ field K, ∀ z ≠ 0, L.Pure (fun x => z^(f x))) ∧ (∀ x, |f x| ≤ r).
```

Its constructors are `site`, `add`, `sub` and `sum`.  Thus it handles a site-local exponent and
additive combinations of such exponents.  There is no `PureExponent.mul` or nested-power rule.  With
`m` and `n` on independent legs, the required function

```text
z^(N-mn-1) = z^(N-1)·(z^(-m))^n
```

is precisely the uncovered multiplicative-exponent case.  Putting both variables on one site would
formally make the exponent local, but would destroy the desired separation of the two arithmetic
factors.

`PureExponent.stamp` turns such a pure exponent into a zero-one detector using `2r+1` distinct
nonzero nodes over an infinite field.  A direct finite-field analogue cannot cover the present
range uniformly: here `|N-mn-1| ≤ N-2`, so the stencil would require `2N-3` distinct nonzero nodes,
whereas `F_p` has only `p-1` such elements.  The existing stencil therefore supplies no uniform
fixed-target mask over the varying fields `F_p`.

The literal full-rank matrix also exists independently as
`OAI.LinearAlgebra.FiniteFourier.geometricMatrix`, with entries `q^(ij)`, together with Vandermonde
nonvanishing and inverse-factorization tools.  These are useful linear-algebra components, but they
are not connected to `PureExponent`, prime bands, a fixed additive target or von Mangoldt weights.
Likewise, the ERH prime-weight machinery (`Primes.Band`, `primeWeight`, tagged powers and
`select_places`) is specialized to one-variable prime-band excess, not the three-index relation
`p+mn=N`.

The first missing algebraic theorem is now precise: construct, uniformly in `N` and prime
`p > N/2`, a finite signed sum of **pure** tensors detecting `p = N-mn` through evaluations of
`z^(mn+1) = z·(z^m)^n`, with explicit coefficient and cost bounds.  Schematically it must supply

```text
Σ_i c_{N,i} F_{N,i}(m,n,z) = 1_{p=N-mn},
```

where every `F_{N,i}` is pure in the tensor-layout sense.  A second theorem would then have to expand
the prime-weighted signed Type-II sum into controlled bilinear forms using this mask.  Neither
theorem currently exists.  This is a sharper no-go result for direct instantiation, but not a proof
that a new multiplicative-exponent ATG mask is impossible.

### 248.8 A global Type-II estimate would bypass b1-b1, not prove it as a cell

There are two different conclusions to keep separate.  A bound only for the unsplit sum

```text
Jdeep(typeII, typeII) = o(n)    (or the raw T_II(N) = o(N) of §248.1)
```

would prove the upstream deep-minor objective after the other reductions, making the band cells
unnecessary.  It would **not** logically imply `Jdeep(τ₁,τ₁) = o(n)`, because different cells could
cancel one another.

To prove standalone b1-b1 by specialization, the direct theorem must remain valid after independent
band indicators are inserted into either Type-II factor.  One could then set both bands to `τ₁`.
Thus the strongest useful formulation is a uniform sub-band Type-II theorem.  If only the global
statement is obtained, b1-b1 should be recorded as **open but bypassed**, not as a corollary.

### 248.9 Type-I check: restore the factor `q`; the raw reduction stands

The intermediate claim that a logarithmic Type-I term had been omitted resulted from a change-of-
variables error.  For `j = N-qℓ`, the progression interval in the **integer variable `j`** has length
`qY`, not `Y`:

```text
Σ_{1≤ℓ<Y} Λ(N-qℓ)
  = Σ_{N-qY<j<N, j≡N (mod q)} Λ(j).
```

For `(q,N)=1`, GRH therefore gives, with an endpoint adjustment absorbed in the error,

```text
Σ_{1≤ℓ<Y} Λ(N-qℓ)
  = qY/φ(q) + O(N^(1/2)·log²N).
```

The previous `Y/φ(q)` formula was wrong.  For fixed `q=3`, for example, the interval `(X,N)` has
length `X` and one reduced class has main term `X/2`, not `X/6`.  This example catches the error
without any Vaughan machinery.

Partial summation gives main term `q(Y log Y-Y+1)/φ(q)` for the log-weighted progression.  Setting
`q=d` or `q=dr` and `Y=X/q` now gives

```text
S_log - S_double
  = X·{(log X-1)A_U* - B_U* - C_U*}
    + O(U²N^(1/2)·log³N),
```

where

```text
A_U* = Σ_{d≤U, (d,N)=1} μ(d)/φ(d),
B_U* = Σ_{d≤U, (d,N)=1} μ(d)log d/φ(d),
C_U* = Σ_{d,r≤U, (dr,N)=1} μ(d)Λ(r)/φ(dr).
```

The Euler-product/truncation calculation uses

```text
F_r(s) = Σ_{(d,N)=1} μ(d)φ(r)/(φ(dr)·d^s)
       = G_r(s)/ζ(1+s).
```

RH supplies the Möbius tail bounds needed for a uniform truncation at `U=N^(1/5)`.  The result is

```text
A_U* = O_ε(N^(-1/10+ε)),
B_U* + 𝔖(N) = O_ε(N^(-1/10+ε)),
C_U* = O_ε(N^(-1/10+ε)).
```

In particular, the coefficient of `log X` tends to zero.  Since `1/ζ(1+s)=s+O(s²)`, one has
`F_r(0)=0`, while

```text
F_1'(0) = G_1(0) = 𝔖(N).
```

Thus `B_U* → -𝔖(N)`, and subtracting `B_U*` produces the **positive** singular series.  The other
double-sum coefficient vanishes in the limit.  This is the structural reason there is no extra
logarithmic main term.

Both `XU^(-1/2)` and `U²N^(1/2)` have order `N^(9/10)`.  Absorbing logarithms and the small-`k`
contribution restores the original reduction

```text
R(N) = X·𝔖(N) + T_II(N) + O_ε(N^(9/10+ε)).
```

Under Dirichlet GRH, `T_II(N)=o(N)` is therefore equivalent to the half-count asymptotic
`R(N)=X·𝔖(N)+o(N)`.  The raw Type-II bound remains the open problem, but the proposed extra
centering was spurious.  This supersedes the erroneous intermediate correction recorded earlier in
M248 and agrees with `Type-I-response.md`.  This is a checked paper derivation, not a new Lean proof.

## Milestone 249: an explicit ATG layout, nonvanishing certificate, and signed bilinear target

This milestone executes the four-step plan from the research note.  Step 1 is the restored GRH
reduction of M248.9.  Steps 2–4 below give a concrete layout and nonzero certificate, and then state
the signed estimate independently of mask cost and height.  They do **not** yet give a usable mask,
a spectral gain, or a Type-II bound.

### 249.1 Step 2: the separated three-site layout

Fix `N` and a prime `p`.  Let `A` and `B` be the finite ranges for `m` and `n`, and let `Z = Fin p`.
A concrete layout is

```text
L_sep = (Layout.atom s_m A).prod
        ((Layout.atom s_n B).prod (Layout.atom s_z Z)).
```

On `A × B × Z`, define

```text
E_{N,p}(m,n,z) = z^(mn+1),
J_{N,p}(m,n,z) = z^N,
T_{N,p}        = E_{N,p} - J_{N,p}.
```

By M248.3, in the range `p>N/2`, `1≤mn<N/2`, the tensor `T_{N,p}` vanishes at `(m,n,z)` for every
`z` precisely when `p=N-mn`.  This is an explicit tensor presentation of the fixed additive target.

Pure tensors on `L_sep` have the form

```text
F(m,n,z) = c·u(m)·v(n)·w(z).
```

Consequently `E_{N,p}` is not pure: the exponent `mn` couples two independent legs.  The alternate
collapsed layout

```text
L_pair = (Layout.atom s_{mn} (A × B)).prod (Layout.atom s_z Z)
```

makes the exponent site-local, but sacrifices exactly the separation needed for the bilinear weights.
Thus `L_sep` is the correct test layout, and the multiplicative-exponent gap of M248.7 is intrinsic to
this presentation rather than a matter of notation.

For a geometric placement, the three sites may be put at the vertices of a unit equilateral triangle.
That supplies a definite placed layout for any future geometric functional; no wire-cost saving is
asserted from this placement.

### 249.2 Step 3: exact nonvanishing, but no spectral gain

Let `g` be a primitive root modulo `p`, and set `K_{m,n}=g^(mn)`.  On an `r×r` consecutive block with
`r≤p-1`, factoring nonzero row and column scalars leaves a Vandermonde matrix with nodes `g^i`.
Hence `K` has full rank.  The library's literal form is
`OAI.LinearAlgebra.FiniteFourier.geometricMatrix`, whose entries are `q^(ij)`.

For `r≥2`, `E_{N,p}` is not the constant-exponent tensor `J_{N,p}`: its entries at `z=g` take more
than one value.  Therefore `T_{N,p} ≠ 0`.  After packaging a nonzero tensor as a spectral object,
`OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Point` gives

```text
Point.pos    : x ≠ 0 → 0 < φ x,
Point.one_le : x ≠ 0 → 1 ≤ φ x,
Point.le_rank : φ x ≤ tensorRank x.
```

This is a valid nonvanishing certificate.  It does not give a positive spectral **gain**.  In fact,
a two-leg full-rank `r×r` matrix has tensor rank `r`, so any pure-tensor decomposition requires at
least `r` terms.  For a block of size `r`, the available conclusion is only

```text
1 ≤ φ(K) ≤ tensorRank(K) = r.
```

Thus nonvanishing and low mask cost remain separate obligations; a large-rank certificate can be
perfectly valid and still useless for an `N^ε` budget.

For comparison with the adelic ATG functionals, a finite-field primitive root can be lifted to a
primitive `(p-1)`-st root of unity in the unramified extension `Q_p(ζ_{p-1})`, whose residue field is
`F_p`.  Vandermonde nonvanishing after reduction then gives nonvanishing before reduction.  This is
the natural lift for testing the global `H` and local `B_v` functionals of the adelic comparison
theorem.  `Point.pos` itself already works over `F_p`; the lift is needed only to connect with those
characteristic-zero local/global price formulas.  No estimate for `H`, `B_v`, or their gap has been
obtained.

### 249.3 Step 4: the signed bilinear estimate, separated from mask cost and height

Let

```text
T_II^0(N) = Σ_{X<p<N, p prime} Λ(p)
             Σ_{m,n>U, mn<X} a_m Λ(n) · 1_{p=N-mn}.
```

Proper prime powers contribute `O_ε(N^(1/2+ε))`, since their number is `O(√N·log N)` and each
fixed complement has at most `N^ε` weighted factorizations.  Hence

```text
T_II(N) = T_II^0(N) + O_ε(N^(1/2+ε)),
```

and it suffices to prove `T_II^0(N)=o(N)`.

Suppose, hypothetically, that the missing fixed-target pure mask can be written

```text
1_{p=N-mn}
  = Σ_i c_{N,p,i} u_{N,p,i}(m) v_{N,p,i}(n) w_{N,p,i},
```

with each summand pure in the chosen layout.  Substitution gives the exact expansion

```text
T_II^0(N) =
  Σ_{X<p<N, p prime} Λ(p) Σ_i c_{N,p,i}
    (Σ_m a_m u_{N,p,i}(m))
    (Σ_n Λ(n) v_{N,p,i}(n))
    w_{N,p,i}.
```

The required **signed bilinear** assertion is that this entire expression is `o(N)`.  It is not a
request to bound each channel by absolute values.  In particular, the following are separate inputs:

* **Mask cost:** a bound on `Σ_i |c_{N,p,i}|·cost(F_{N,p,i})`, ideally `N^ε` or polylogarithmic.
* **Multiplicity/height:** tagged-power multiplicity and global size bounds for the auxiliary tensor.
* **Signed correlation:** cancellation in the displayed prime-weighted sum after all mask channels
  are assembled.

Neither the first nor the second implies the third.  The full-rank calculation shows why a cheap mask
cannot simply be a low-rank decomposition of `g^(mn)`.

For standalone b1-b1, merely restricting `m` and `n` in this raw product sum is a different and
weaker specialization.  The actual `τ₁×τ₁` sum and its wide-arc correction are written explicitly in
§249.5.  Proving only the unrestricted expansion would bypass the band cells globally but would not
prove b1-b1 as an individual cell (M248.8).

### 249.4 Status of the four-step plan

| checkpoint | status after M249 |
|---|---|
| Verify the GRH reduction | **Complete as a paper derivation** — raw reduction restored in M248.9 |
| Write one explicit tensor layout | **Complete** — `L_sep`, with `L_pair` as a useful contrast |
| Identify a spectral functional/nonzero certificate | **Candidate identified** — `Point.pos`/`one_le`, Vandermonde, and optional `H`/`B_v` lift; no gain proved |
| State the signed bilinear estimate separately | **Complete** — exact conditional expansion and prime-power error above |
| Produce a pure fixed-target mask with low cost | **Open** — multiplicative exponent and full-rank cost obstruction |
| Obtain multiplicity, height, and signed correlation bounds | **Open** — no one of these may be replaced by another |

No Lean source was changed.  The next valid step is not a large tensor-power computation: it is to
prove or refute the existence of a low-cost pure mask on `L_sep`.  Without that mask, the candidate
spectral certificate and the conditional bilinear expansion cannot close Type II.

### 249.5 Refinement: mask defect, an explicit sufficient budget, and the actual b1-b1 sum

For a non-duplicating algebraic expansion, putting `m=dk` in `a_m` gives

```text
T_II(N) = Σ_{d>U} μ(d) Σ_{k≥1, n>U, dkn<X} Λ(n)Λ(N-dkn).
```

Each triple `(d,k,n)` represents exactly one divisor occurrence.  This is useful if the tensor layout
is built over divisor variables rather than over the aggregated index `m`.

More generally than §249.3, allow a mask with an explicit defect:

```text
1_{mn=N-p} = Σ_j c_{N,p,j} Φ_{N,p,j}(m,n) + ρ_{N,p}(m,n).
```

Define

```text
C_{N,p,j} = Σ_{(m,n)∈D_N} a_m Λ(n) Φ_{N,p,j}(m,n),
R_N       = Σ_{X<p<N, p prime} (log p)
              Σ_{(m,n)∈D_N} a_m Λ(n) ρ_{N,p}(m,n).
```

Then exactly

```text
T_II(N) = Σ_{X<p<N, p prime} (log p) Σ_j c_{N,p,j} C_{N,p,j}
          + R_N + E_pp(N),
```

with `E_pp(N)=O_ε(N^(1/2+ε))`.  The main sum and `C_{N,p,j}` must retain their signs.

A convenient sufficient budget separates scalar mask cost from arithmetic correlation.  Put

```text
K_N = Σ_{X<p<N, p prime} (log p) Σ_j |c_{N,p,j}|,
Δ_N = max_{p,j} |C_{N,p,j}|.
```

Then the main sum has norm at most `K_N·Δ_N`, so it is enough to prove

```text
K_N·Δ_N = o(N),    R_N = o(N).
```

Only scalar coefficients are pulled out in `K_N`; `Δ_N` still measures the full signed arithmetic
correlation.  This is therefore not an absolute-value or `L²` replacement for the target.

For the actual standalone b1-b1 object, put `B₁=N^(1/4)` and

```text
τ₁(s) = Σ_{ar=s, U<a≤B₁, r>U} a_a Λ(r).
```

Then

```text
T₁₁(N) = Σ_{s+t=N} τ₁(s)τ₁(t)
       = Σ_{U<a,b≤B₁} a_a a_b C_N(a,b),
C_N(a,b) = Σ_{r,s>U, ar+bs=N} Λ(r)Λ(s).
```

Every factorization is counted once.  The deep-minor cell, however, is

```text
J_deep(τ₁,τ₁) = Σ_{U<a,b≤B₁} a_a a_b
                 (C_N(a,b) - C_N^wide(a,b)),
```

where `C_N^wide` is the corresponding wide-arc contribution.  Thus the mask/cost/correlation budget
must be applied to the **difference**, not merely to `C_N` or to the raw product with `m≤B₁`.
Replacing either `Λ` by its prime-only part in this b1-b1 formulation costs `O_ε(N^(3/4+ε))`: for a
fixed proper prime power and fixed `a`, the other divisor `b` divides the fixed complement, leaving
at most `N^ε` choices, and the symmetric argument applies to the other factor.  This error is `o(N)`
and can be treated separately from the signed masked correlation.

## Milestone 250: an exact root-averaged fixed-target detector, and why contraction is the new bottleneck

M249 asked for an explicit layout and certificate.  The root-of-unity formulation supplies an exact
arithmetic detector and a nonvanishing auxiliary tensor.  It also makes the remaining problem
precise: root averaging contracts the tensor, and spectral nonvanishing is not preserved by that
contraction.

**Correction.**  The first version of this milestone incorrectly identified `D_N` with the root
average of `R_N`.  The detector actually comes from a **quotient** tensor `Q_N`, defined below.  The
average of `R_N` is a difference of two indicators, not `D_N`.  The nonvanishing proof for `R_N` is
therefore an independent observation, not a certificate for `D_N`.

### 250.1 The exact root-of-unity layout and detector

Let `N≥4`, let `p>N/2` be prime, and put `A=p-1`.  Work over a field `K` containing the `A`-th roots
of unity, and set

```text
X = Fin A × Fin A × Root(K),
L  = (Layout.atom s_m (Fin A)).prod
     ((Layout.atom s_n (Fin A)).prod (Layout.atom s_z Root(K)).
```

Here `Root(K)` is the subtype of `A`-th roots of unity.  The two `Fin A` legs are independent;
`Layout.shared` must not be used for them because it would identify their labels.

For `i,j∈Fin A` and `ζ∈Root(K)`, define the auxiliary difference tensor

```text
R_N(i,j,ζ) = ζ^(N-1) - ζ^(ij+1)
           = ζ^(N-1) - ζ·(ζ^i)^j.
```

Its variable part is the geometric matrix `G_ζ(i,j)=ζ^(ij)`.  Direct contraction of `R_N` gives

```text
(1/(p-1))·Σ_ζ R_N(i,j,ζ)
  = 1_{(p-1)∣N-1} - 1_{(p-1)∣ij+1},
```

not the fixed-target detector.  For that detector we must instead define the quotient tensor

```text
Q_N(i,j,ζ) = ζ^(N-1)·ζ^(-ij) = ζ^(N-1-ij)
```

and then

```text
D_N(i,j) = (1/(p-1)) · Σ_{ζ∈μ_{p-1}} Q_N(i,j,ζ)
         = (1/(p-1)) · Σ_{ζ∈μ_{p-1}} ζ^(N-1-ij).
```

For positive `i,j` with `ij<N/2`, root-of-unity orthogonality and the inequality
`0 < N-ij-1 < 2(p-1)` give the exact detector

```text
D_N(i,j) = 1  if p=N-ij,
D_N(i,j) = 0  otherwise.
```

Thus a fixed-target mask **does exist**, with zero algebraic mask defect.  Its scalar coefficients
are all `1/(p-1)`.  This strengthens M248–M249: the open problem is not existence of an algebraic
detector, but a pure/low-cost presentation and a useful estimate after contraction of `Q_N`.

### 250.2 Nonvanishing of the auxiliary tensors and the Teichmüller lift

For primitive `ζ`, `G_ζ` is literally `FiniteFourier.geometricMatrix A ζ`, with entries `ζ^(ij)`.
Vandermonde nonvanishing gives full rank `A=p-1`.  The matrix `ζG_ζ` therefore has rank at least two,
whereas `(i,j)↦ζ^(N-1)` has rank one.  Consequently `R_N(ζ)` is nonzero.  Separately, every entry of
`Q_N` is a root of unity, so `Q_N` is nonzero entrywise.

After forming the corresponding `Raw.of` objects, `Raw.obj_ne` and `TensorRate.Point.pos` show that
spectral points are strictly positive on these nonzero auxiliary tensors.  `FlexPrice.val_nonneg`
likewise gives nonnegative price.  Neither statement bounds the contracted detector `D_N` from below;
in particular, the rank argument for `R_N` is not a proof about `Q_N` or `D_N`.

For the adelic version, choose `ζ` as the Teichmüller lift of a generator of `F_p^×`.  Existing
`exists_teich_res` and `root_mem_unram` declarations place prime-to-`p` roots of unity in the
unramified extension.  Differences `ζ^i-ζ^j` with `0≤i<j<A` reduce to nonzero residue elements, so
they are `p`-adic units.  Hence the Vandermonde determinant and inverse geometric matrix are
`p`-integral; `1/(p-1)` is also a `p`-adic unit.  This resolves the local integrality issue for both
inverse Vandermonde maps and root averaging.

The entries of `Q_N` are roots of unity, and the entries of `R_N` are differences of roots of unity;
both are algebraic integers.  `ColdPrice.exists_pf` supplies the global `H`, and
`ColdPrice.ProductFormulaAt.query` is therefore applicable to these auxiliary tensors.
`ColdPrice.ProductFormulaAt.exists_reduction` and `Price.exists_residue` supply the corresponding
residue-field prices.  The manuscript's `B_v` is a supremum, not a separate Lean declaration; the
formal interface is `ColdPrice.Sample`/`ProductFormulaAt`.

The ERH manuscript also states conceptually that a full-rank `r×r` matrix whose two indices are one
unit apart has `H=log r`.  This suggests `H(G_ζ)=log A` for that placement.  It is **not** a theorem
computing `H(R_N)`, `H(Q_N)` or `H(D_N)`, and no strictly positive lower bound for any of these has
been obtained.

### 250.3 Why contraction still lacks a lower-bound certificate

Root averaging is a local linear map.  ATG restriction inequalities control the output from above;
they do not provide a lower bound that survives cancellation among the summands of `Q_N`.  The
nonvanishing of `R_N` cannot be invoked here because `D_N` is not its contraction.  Even the simpler
entrywise nonvanishing of `Q_N` gives no lower bound after averaging.  Moreover,

```text
D_N ≠ 0  ↔  there exist i,j in the Type-II range with p=N-ij.
```

Thus proving `D_N≠0` is already an arithmetic representation statement.  `Point.pos` cannot produce
it from nonvanishing before contraction.  This is the precise bottleneck.

The scalar coefficient cost is also immediately unfavorable if each root term is treated as a
separate mask channel.  Since there are `p-1` coefficients of size `1/(p-1)`,

```text
Σ_ζ |c_{N,p,ζ}| = 1,
K_N = Σ_{X<p<N, p prime} log p · Σ_ζ |c_{N,p,ζ}|
    = Σ_{X<p<N, p prime} log p  ∼ N.
```

Therefore the sufficient budget `K_N·Δ_N=o(N)` of M249.5 would require `Δ_N=o(1)`, an extremely
strong correlation statement.  No such estimate is available, and grouping or purity costs can only
make this naive accounting worse.  The zero mask defect does not by itself make the root detector
useful.

### 250.4 Updated next checkpoint

The next task is no longer merely to write a mask.  It is to find a **contracted** pure presentation
of `D_N` with a quantitative cost saving, or to prove that every such presentation incurs rank/cost
proportional to a positive power of `N`.  In parallel, any `H`/`B_v` estimate must be for `D_N`, not
just for the individual auxiliary tensors `G_ζ`, `R_N` or `Q_N`.

The exact root detector and the Teichmüller-integrality route are real progress in formulation.
They do not yet advance the signed Type-II estimate, and no Lean source was changed.

## Milestone 251: contract first — the divisor-fibre mask has only `N^o(1)` rank

M250.4 asked for a low-cost pure presentation of the contracted detector.  Such a presentation exists,
and it is elementary: after contraction, the fixed target is a **divisor fibre**, not a full-rank
geometric matrix.  This bypasses the multiplicative-exponent problem, but it is also just an exact
reindexing of the original Type-II sum.  The rank saving therefore does not itself provide analytic
cancellation.

### 251.1 Exact partial-permutation structure

Fix `N`, a prime `X<p<N` with `X=N/2`, and put `c=N-p`, so `0<c<X<p`.  On the Type-II domain

```text
D_N = {(m,n) : m,n>U, mn<X},
```

the detector of M250.1 is simply

```text
D_{N,p}(m,n) = 1_{mn=c}.
```

For fixed `m`, at most one `n` satisfies `mn=c`; for fixed `n`, at most one `m` does.  Thus the
incidence matrix is a partial permutation matrix.  Its nonzero rows and columns form an ordinary
permutation submatrix, so its tensor rank is exactly

```text
r_c := #{(d,e) : d,e>U, de=c},
```

whenever `r_c>0`, and zero otherwise.  In particular `r_c≤τ(c)=N^o(1)`.

An exact pure-tensor presentation is immediate:

```text
D_{N,p}(m,n) = Σ_{d,e>U, de=c} 1_{m=d}·1_{n=e}.
```

Every summand is pure on the separated two-leg layout, and extending it by the constant `1` in the
root coordinate makes it pure on `L_sep` as well.  The mask has zero defect and all scalar
coefficients are `1`.

This is the correct answer to the rank part of M250.4.  The full-rank matrices `G_ζ` have rank
`p-1`, but their contracted detector has rank at most `τ(c)`.  Contracting first and only then
decomposing is essential.

### 251.2 Spectral interpretation

For nonzero `D_{N,p}`, `Point.one_le` and `Point.le_rank` now give the direct bound

```text
1 ≤ φ(D_{N,p}) ≤ r_c ≤ τ(c).
```

At the conceptual level of the ERH manuscript's `H=log r` evaluation for a full-rank matrix with its
indices one unit apart, this suggests

```text
H(D_{N,p}) = log r_c = o(log N),
```

since `log τ(c)=O(log N/log log N)`.  This is a substantial saving over `H(G_ζ)=log(p-1)≍log N`.
It is still not a computation of `B_v`, and `D_{N,p}≠0` remains equivalent to existence of a
representation `p+de=N` in the allowed factor ranges.

### 251.3 Exact Type-II reassembly and the remaining signed sum

Substitution of the divisor-fibre mask gives

```text
T_II^0(N) = Σ_{X<p<N, p prime} (log p)
             Σ_{d,e>U, de=N-p} a_d Λ(e).
```

Set `c=N-p` and define

```text
F(c) = Σ_{d,e>U, de=c} a_d Λ(e).
```

Then, writing `Λ*` for the prime-only von Mangoldt weight,

```text
T_II^0(N) = Σ_{c<X} F(c) Λ*(N-c).
```

This is precisely the prime-only form of the original Type-II convolution.  The mask construction
has therefore identified the correct signed object more clearly; it has not estimated it.

### 251.4 The scalar `K_N·Δ_N` budget is still critical

For this pure presentation, take

```text
K_N = Σ_{X<p<N, p prime} (log p)·r_{N-p},
Δ_N = max_{p,d} |a_d Λ((N-p)/d)|.
```

The pointwise bounds `r_c≤τ(c)` and `|a_d|≤τ(d)` give `Δ_N=N^o(1)`.  More precisely, the
hyperbola-area heuristic for `U=N^δ`, `0≤δ<1/2`, gives

```text
K_N ∼ ((1-2δ)/2)·N·log N.
```

For the actual cutoff `U=N^(1/5)`, this is `K_N∼(3/10)·N·log N`.  The formula comes from counting
`{(d,e):d,e>U,de<X}`; it is a heuristic because the prime weight is replaced by its average density.
For nondegenerate support of `a_d`, prime equidistribution also suggests `Δ_N≍log N`, so typically

```text
K_N·Δ_N ≍ N·(log N)^2.
```

These are heuristic scale assessments, not proved lower bounds for `Δ_N` or `K_N`.  Rigorous
pointwise bounds alone give only `K_N·Δ_N=N^(1+o(1))`, far from `o(N)`.  Signed cancellation across
`p` and `d` must be retained jointly; bounding the channels independently lands at the familiar
critical exponent.

### 251.5 Status

* A contracted pure fixed-target mask with `N^o(1)` rank now **exists**.
* The full-rank root-summand obstruction does **not** apply to the contracted detector.
* The mask is exactly divisor-fibre reindexing, so it supplies no new arithmetic input by itself.
* The remaining target is the signed `Σ_{c<X}F(c)Λ*(N-c)=o(N)` estimate, together with its deep-minor
  and sub-band variants for standalone b1-b1.

No Lean source was changed.  The next mathematical step must exploit the Möbius signs in `F(c)` or
another source of joint `c,p` cancellation; further mask manipulations alone cannot improve the
`N^(1+o(1))` independent-channel accounting.

## Milestone 252: re-check of M250 and M251 — the M250 correction holds; M251.4's `K_N` constant is off by a factor of 2

Both milestones were re-checked by direct computation rather than by reading.  This entry records
what held, what did not, and the size of the one error found.  README-only apart from three
reproducibility scripts; `b1b1_port.lean` is unchanged (28 668 lines, 0 real `sorry`), so the M246
build and its audit stand.

### 252.1 M250 — the correction holds, with one factor-2 imprecision left

`M250.1`'s corrected contraction is right.  For the difference tensor
`R_N(i,j,ζ) = ζ^(N-1) − ζ^(ij+1)`,

```text
(1/(p-1))·Σ_ζ R_N(i,j,ζ) = 1_{(p-1)∣N-1} − 1_{(p-1)∣ij+1},
```

not the fixed-target detector, and the quotient tensor `Q_N(i,j,ζ) = ζ^(N-1-ij)` supplies the
detector.  Both were confirmed exhaustively over `N ∈ {8,10,12,16,20,24,30,36,40,50,60,100}`, every
prime `p` with `N/2 < p ≤ N+1`, and all `1 ≤ i,j < p-1` with `ij < N/2`: the contraction of `R_N`
disagrees with `1_{p=N-ij}` on **every** pair tested and can return `−1`, while the `Q_N` formula has
**0 mismatches**.  Script: `root_detector_contraction.py`.

`M250.2`'s split is also right.  The rank argument is valid for `R_N` as an independent observation
about that tensor, and every entry of `Q_N` is a root of unity, hence nonzero entrywise.  `M250.3`'s
conclusion that `Point.pos` cannot certify `D_N` after contraction is correct.

One imprecision remains in `M250.3`.  It writes

```text
K_N = Σ_{X<p<N, p prime} log p · Σ_ζ |c_{N,p,ζ}| = Σ_{X<p<N, p prime} log p  ∼ N.
```

Since `Σ_{N/2<p<N} log p = θ(N) − θ(N/2) ∼ N/2`, the asymptotic constant is `1/2`, so this should
read `∼ N/2` or `≍ N`.  The consequence drawn from it — that `K_N·Δ_N = o(N)` would require
`Δ_N = o(1)` — is unchanged.

### 252.2 M251 — the parts that hold

`M251.1`'s partial-permutation claim was verified over `N ∈ {16,24,32,48,64,100}` and every prime `p`
with `N/2 < p < N`: the incidence matrix `1_{mn=N-p}` on `{(m,n): m,n>U, mn<X}` has **no repeated
rows, no repeated columns, and exactly `r_c` nonzero entries** in every case — 0 mismatches.  The
rank conclusion `tensorRank = r_c ≤ τ(c) = N^o(1)` follows.  Script: `divisor_fibre_rank.py`.

`M251.2` and `M251.3` are correct: `1 ≤ φ(D_{N,p}) ≤ r_c ≤ τ(c)`, `log τ(c) = O(log N/log log N)`,
and the reassembly `T_II^0(N) = Σ_{c<X} F(c)·Λ*(N-c)` with `F(c) = Σ_{d,e>U, de=c} a_d Λ(e)` is an
exact substitution of the divisor-fibre mask.

The hyperbola count itself is also as stated.  With `X = N/2` and `U = N^δ`,

```text
#{(d,e) : d,e > U, de < X}  =  X·log(X/U²) − X + U²,
```

whose leading term is `((1−2δ)/2)·N·log N`.  Measured against that leading term:

| `N` | count | `((1−2δ)/2)·N·log N` | ratio |
|---|---|---|---|
| 10⁴ | 18 902 | 27 631.0 | 0.684 |
| 10⁵ | 255 915 | 345 387.8 | 0.741 |
| 10⁶ | 3 320 424 | 4 144 653.2 | 0.801 |
| 10⁷ | 39 737 961 | 48 354 287.0 | 0.822 |
| 10⁸ | 468 745 724 | 552 620 422.3 | 0.848 |

The ratio rises towards 1, the gap being the `−X` correction.  So the *count* is right.

### 252.3 M251.4 — the `K_N` constant is off by a factor of 2

`M251.4` states

```text
K_N ∼ ((1-2δ)/2)·N·log N          and at U = N^(1/5):   K_N ∼ (3/10)·N·log N,
```

"from counting `{(d,e):d,e>U,de<X}`", i.e. `K_N ≈ Σ_{c<X} r_c`.  That identification is wrong by a
factor of 2.  Computing the exact `K_N = Σ_{N/2<p<N} (log p)·r_{N-p}` against the milestone's own
`r_c`:

| `N` | `K_N` (exact) | `Σ_{c<X} r_c` | ratio | `Σ_{c<X, c odd} r_c` | ratio |
|---|---|---|---|---|---|
| 10⁴ | 10 509.7 | 18 902 | 0.556 | 4 914 | 2.139 |
| 10⁵ | 128 870.4 | 255 915 | 0.504 | 65 169 | 1.977 |
| 10⁶ | 1 647 185.6 | 3 320 424 | 0.496 | 822 050 | 2.004 |
| 2·10⁶ | 3 543 314.1 | 6 980 115 | 0.508 | 1 758 547 | 2.015 |

So `K_N ≈ ½·Σ_{c<X} r_c`, stable across two orders of magnitude.  The corrected leading constant is

```text
K_N ∼ ((1-2δ)/4)·N·log N          and at U = N^(1/5):   K_N ∼ (3/20)·N·log N.
```

**Cause.**  For even `N` and odd prime `p`, `c = N−p` is always odd, which the stated heuristic
ignores.  Two effects combine:

* `Σ_{c<X, c odd} r_c = #{(d,e) both odd, d,e>U, de<X} ≈ ¼·Count` (measured 0.248–0.260);
* `Σ_{X<p<N} (log p)·f(p) ≈ X·avg_p(f)`, and `avg_p` averages over odd `c` only, contributing a
  factor 2.

Net: `K_N ≈ 2·¼·Count = ½·Count`.  Script: `divisor_fibre_kN_parity.py`.

**Consequence.**  `K_N·Δ_N ≍ N·(log N)²` is unchanged in order; only the constant moves.  §251.5's
conclusion stands.

### 252.4 Two smaller items, not errors

* **Notation collision.**  §251.1 calls the Type-II domain `D_N`, but `D_N` is the detector in
  M250.1.  One of the two should be renamed.
* **`Δ_N` phrasing.**  §251.4's `Δ_N = max_{p,d} |a_d·Λ((N−p)/d)|` takes absolute values, so it does
  not retain the Möbius signs.  This is in slight tension with M249.5's "still measures the full
  signed arithmetic correlation".  §251.4 itself says signed cancellation must be retained and that
  independent-channel accounting gives `N^(1+o(1))`, so it is self-consistent, but the wording
  should be aligned.

### 252.5 Status

* M250's correction is accepted.  The residual `∼ N` vs `∼ N/2` in §250.3 is recorded here rather
  than edited into the committed milestone.
* §251.4's constant should be corrected to `((1−2δ)/4)·N·log N` (`(3/20)` at `U = N^(1/5)`).  M251 is
  committed as written, so that correction goes in a follow-up milestone.
* Neither finding changes any conclusion of M248–M251.  No obligation moves: the three `hmain`
  inputs, `hlarge`, and `FullRangeModelEnergy` all remain open, and the signed estimate
  `Σ_{c<X} F(c)·Λ*(N−c) = o(N)` remains the target.

## Milestone 253: M252's parity correction is right, but the “every pair” contraction claim is not

The three M252 scripts were rerun.  The important correction in §252.3 is confirmed.  Two smaller
wording issues, and one false sentence in §252.1, are recorded here rather than edited into the
committed milestone.

### 253.1 Main verdict: the factor of two is correct

For even `N` and odd prime `p`, `c=N-p` is odd, so every divisor pair `de=c` has both `d` and `e`
odd.  The odd–odd hyperbola count is asymptotically one quarter of the unrestricted count.  On the
other hand, among odd `c`, the normalized prime weight

```text
log(N-c)·1_{N-c prime}
```

has average `2`, rather than the average `1` used in the unrestricted heuristic.  Therefore

```text
K_N ≈ 2 · (1/4) · #{(d,e):d,e>U,de<X}
    = (1/2) · #{(d,e):d,e>U,de<X}.
```

Since the unrestricted hyperbola count has leading term `((1-2δ)/2)·N·log N`, the corrected leading
scale is indeed

```text
K_N ∼ ((1-2δ)/4)·N·log N,
```

which becomes `(3/20)·N·log N` at `U=N^(1/5)`.  `divisor_fibre_kN_parity.py` reproduces the stated
ratios; for example at `N=10^6`, `K_N / Σ_{c<X}r_c = 0.4961` and
`K_N / Σ_{c<X,c odd}r_c = 2.004`.  The order `K_N·Δ_N ≍ N·(log N)^2` is unchanged.

The residual correction in §252.1 is also right: `θ(N)-θ(N/2)∼N/2`, not `N`.

### 253.2 The “every pair” assertion in §252.1 is false

`root_detector_contraction.py` confirms zero mismatches for the quotient detector `Q_N`, and confirms
that the average of `R_N` is not the target.  It does **not** show disagreement on every pair.  A
one-line counterexample to that stronger wording is

```text
N=8, p=5, i=j=1:
  target 1_{p=N-ij} = 0,
  average of R_N = 1_{4∣7} - 1_{4∣2} = 0,
```

so the two agree.  The script reports mismatches only for some pairs and can return `-1` for the
difference-of-indicators average.  Thus the M250 correction itself remains valid; only M252.1's
phrase “disagrees … on **every** pair tested” must be withdrawn.

### 253.3 Two minor wording corrections

* The rank script checks that no row or column contains **more than one nonzero entry**.  The README
  phrase “no repeated rows, no repeated columns” is too strong literally, since different zero rows
  or zero columns can be identical.  The intended partial-permutation statement and its rank
  conclusion are correct; the script reports `0` duplicate-nonzero-entry/count mismatches.
* The hyperbola formula in §252.2 should use `≈`, not exact `=`: it is the area/main-term formula
  `X·log(X/U²)-X+U²`, with lower-order and integer-boundary corrections.  The script's ratios
  support the stated asymptotic leading term, and the additional parity correction is separate.

Finally, §252.4's warning about `Δ_N` is fair: after taking `max |C_{N,p,j}|`, signs have been
removed.  The signed correlation survives inside `C_{N,p,j}` before that final scalar majorization;
`K_N·Δ_N` is only a sufficient upper-budget, not a signed proof target.  No Lean source changed.

## Milestone 254: the pure-mask question is settled; the geometric contraction bound is exact but not a gain

M250.4 raised two questions: existence of a low-cost pure presentation, and a lower bound after
contraction.  M251 answered the first.  The geometric form of the second can now be answered directly
from the contracted matrix, without trying to transport nonvanishing from `Q_N`.

### 254.1 Pure mask: resolved

For `c=N-p`, the detector has the exact pure divisor-fibre presentation

```text
D_{N,p}(m,n) = Σ_{d,e>U,de=c} 1_{m=d}·1_{n=e},
```

with `r_c≤τ(c)=N^o(1)` terms.  Its rank is exactly `r_c`, including zero when no allowed divisor pair
exists.  Thus the low-cost pure-mask question is settled affirmatively.  It does not depend on a new
`PureExponent.mul` theorem.

### 254.2 Direct geometric `H` evaluation after contraction

The ERH manuscript states (§`r:prices`, used explicitly at lines 891–897) that for a nonzero matrix
whose two indices are one unit apart, the characteristic-zero geometric tensor functional satisfies

```text
H(matrix) = log(rank matrix).
```

The contracted `D_{N,p}` is a partial-permutation matrix of rank `r_c`.  Therefore, placing its two
indices one unit apart gives the direct evaluation

```text
H(D_{N,p}) = log r_c        (r_c > 0).
```

When `r_c=0`, the detector is the zero tensor and this formula does not apply.  This is a genuine
post-contraction evaluation, not an upper bound inherited from `Q_N`, and it supersedes the merely
suggestive phrasing of M251.2.

### 254.3 Why this does not supply a uniform positive gain

There are three cases:

```text
r_c = 0  → D_{N,p}=0; no representation in the allowed factor ranges,
r_c = 1  → H(D_{N,p})=0; nonzero detector but no positive rank gain,
r_c ≥ 2  → H(D_{N,p})>0, but the factorization existence is already arithmetic input.
```

Also `r_c≥1` is exactly the statement that `p+de=N` has a representation in the allowed ranges.
Consequently `Point.pos` and the direct `H=log r_c` formula cannot prove nonvanishing before that
arithmetic fact is known.  A strict positive bound is not uniform even when a representation exists:
the single-factorization case has `H=0`.

This resolves the conceptual lower-bound question without solving the original problem.  The failed
step was the attempt to obtain a lower bound from the individual root summands.  The correct direct
rank evaluation works, but it contains no new arithmetic information and gives no uniform `c₀>0`
gain to feed an ATG contradiction argument.

### 254.4 What remains open

The direct matrix-rank statement is for the characteristic-zero geometric `H`; it is not an evaluation
of the local adelic `B_v`, and no `B_v(D_{N,p})` saving has been proved.  Nor does it alter the scalar
calculation `K_N·Δ_N=N^(1+o(1))` (heuristically `N·(log N)^2` in the main regime).

The signed target therefore remains

```text
Σ_{c<X} F(c)·Λ*(N-c) = o(N),
```

together with the deep-minor and sub-band variants.  Further progress must use the Möbius signs or
other joint arithmetic cancellation, not another purity or contraction argument.  No Lean source was
changed, and no standalone `B_v` or Type-II estimate is claimed.

## Milestone 255: `BinaryChowlaMoebius` — exact Vaughan algebra, but no direct Type-II closure

The fixed-target theorem `Conjectures.Goldbach.BinaryChowlaMoebius` was checked as a possible source of
signed anti-diagonal cancellation.  The main statement is genuine and kernel-verified:

```text
|Σ_{0<n<H} μ(n)μ(H-n)| ≤ Cε·H/(log H)^(1-ε)
```

for every `0<ε<1`, eventually for even `H`.  `lake build Conjectures.Goldbach.BinaryChowlaMoebius`
completed successfully with **19 865 jobs**, and `#print axioms` returned exactly
`[propext, Classical.choice, Quot.sound]`.  This is an `o(H)` fixed-target reflected correlation, with
GRH discharged internally through `New.grh`.

### 255.1 Exact coefficient match

`ChowlaCore.vaughan_exact_on_gt` contains the Type-II coefficient

```text
1_{c=1} - Σ_{d|c,d≤U} μ(d),
```

which Möbius inversion identifies with

```text
Σ_{d|c,d>U} μ(d) = a_c.
```

Thus the file's coefficient is exactly the Möbius tail used in M251 and in the direct Type-II route.
Related occurrences are `ChowlaTop.vaughan_smooth_rough_split` and the `β_raw` in
`ChowlaTop.typeII_total_bound`.  This is a real reusable algebraic match, not merely a superficial
similarity.

### 255.2 Why specialization still fails

The Chowla theorem's second Type-II weight is `μ(r/c)`, and its reflected weight is Möbius-based.
Our target instead has

```text
F(c) = Σ_{d,e>U,de=c} a_d Λ(e),
T_II^0(N) = Σ_{c<X} F(c) Λ*(N-c).
```

`BinaryChowlaMoebius.lean` contains no `vonMangoldt` occurrence and proves no estimate allowing that
replacement.  Its reflected multiplicative geometry `h-mn`, Ramaré energy and prime-pool cutoffs are
also not the frozen `deepMinor` mask or the b1-b1 diagonal `ar+bs=n`.

The generalized declarations do not remove the mismatch:

* `ChowlaMajor.major_arc_chowla_bound` accepts a non-rough polylog `β`, so Λ is a plausible candidate
  after prime-power/coprimality excision;
* `ChowlaMinor.minor_arc_chowla_bound` additionally requires the `α` side to be bounded, rough and
  coprime, whereas `a_d` is only divisor-bounded and is not supported only on rough integers;
* the reflected weight is bounded by one and Möbius-based, so `Λ*` cannot simply be inserted;
* the smooth/rough and Ramaré cutoffs are not the M251 divisor cutoff or the frozen b1-b1 cutoffs.

The final theorem therefore proves only the pure `μ×μ` component, if such a component is separately
introduced.  It does not prove `Σ_{c<X}F(c)Λ*(N-c)=o(N)`, deep-minor b1-b1, or
`FullRangeModelEnergy`.

### 255.3 Components worth reusing

Useful supporting declarations include:

* `ChowlaCore.sum_divisors_card_le`, `sum_divisors_card_sq_le`, and
  `sum_divisors_card_cube_le`, giving `X(1+log X)`, `X(1+log X)^3` and `X(1+log X)^7` divisor-moment
  bounds;
* `ChowlaCore.sum_divisors_card_div_le` and `sum_divisors_card_sq_div_le` for weighted divisor energy;
* `ChowlaTop.divisor_truncation_bound` for high-divisor tail control;
* `ChowlaBoxRamare.option2_mod_H_parseval` and `option2_mod_qH_cauchy_schwarz` for finite Fourier and
  `qH` transfer arguments.

These can help with coefficient bookkeeping because `|a_d|≤τ(d)` and `Λ(e)≤log e`, but they supply
only truncation and losses, not the missing signed cancellation.

**Assessment:** keep `BinaryChowlaMoebius` as a source of exact Vaughan algebra, divisor moments,
dyadic/Parseval infrastructure and a possible reflected-geometry template.  Do not treat it as a
black-box closure route.  A serious adaptation would need a new Λ-weighted reflected theorem and,
for b1-b1, a new bridge from `deepMinor` to the Ramaré determinant geometry.  No Lean source changed.

## Milestone 256: `vaughan_exact_on_gt` bridged to `lowMoebiusWeight`, compiled and audited

The algebraic experiment from M255 is now an actual Lean artifact:

```text
research/b1b1-port/chowla_vaughan_bridge.lean
```

It imports `Conjectures.Goldbach.BinaryChowlaMoebius` and
`Conjectures.Goldbach.FrontierType2B1B4`, and exposes four declarations in
`B1B1Port.ChowlaBridge`:

```lean
lowMoebiusWeight_eq_chowlaCoefficient
chowlaTypeIICoefficient
vaughan_exact_on_gt_public
directTypeIICoefficient
```

(The two `...Coefficient` declarations are definitions; the other two are theorems.)

### 256.1 The exact public identities

The first theorem proves, for every `U a : ℕ`,

```text
lowMoebiusWeight U a =
  (if a=1 then 1 else 0) - Σ_{d|a,d≤U} μ(d).
```

Thus the Chowla coefficient and the b1-b1 Möbius tail are definitionally connected by Möbius
inversion, with no cutoff or nonzero-case loophole.

`chowlaTypeIICoefficient U r` is the second Type-II sum of `vaughan_exact_on_gt`, rewritten with
`lowMoebiusWeight U c` and the complementary Möbius weight `μ(r/c)`.  The theorem
`vaughan_exact_on_gt_public` then has exactly the Chowla Type-I/Type-II shape in public notation.
The full file compiles under the pinned Lean 4.36.0 toolchain, and both theorem audits return exactly
`[propext, Classical.choice, Quot.sound]`.

### 256.2 What the experiment establishes—and what it does not

`directTypeIICoefficient U r` repeats the same divisor fibre with `Λ(r/c)` instead of `μ(r/c)`.  It
is the coefficient occurring in the direct Type-II target.  The Chowla identity applies to
`chowlaTypeIICoefficient`, **not** to `directTypeIICoefficient`.

Consequently the experiment confirms that M255's algebraic match is exact and reusable, but it gives
no new analytic estimate and no replacement for the signed target `Σ_{c<X}F(c)Λ*(N-c)=o(N)`.  Any
next step must come from a genuinely Λ-weighted major/minor-arc theorem, not from further rewriting
of `vaughan_exact_on_gt`.

`b1b1_port.lean` itself and the dependency manifest are unchanged.  The new bridge is a research
file, not a production module or a claim of platform approval.

## Milestone 257: a genuinely Λ-weighted analytic interface — Vaughan identity, deep-minor equivalence, and the Goldbach closure

### 257.0 M256 re-check

`research/b1b1-port/chowla_vaughan_bridge.lean` was recompiled from the `lean/` directory with
the pinned Lean 4.36.0 toolchain:

```text
lake env lean ../research/b1b1-port/chowla_vaughan_bridge.lean
exit 0
```

Both theorem audits return exactly `[propext, Classical.choice, Quot.sound]`.  The mathematical
statements are correct.  One wording error in §256.1 was corrected here: in the four-declaration
list, the two `...Coefficient` declarations are definitions, not the “middle two”; the other two
are theorems.

### 257.1 The exact Λ-weighted Vaughan identity

M256 left the Λ analogue at the level of definitions.  The exact identity is already present in
the verified Vaughan machinery: in `FrontierVaughanType1Elimination`,
`GoldbachVaughan.vaughan_identity` gives the whole-function decomposition and
`GoldbachVaughan.typeII_coefficient` identifies the final factor with the direct coefficient.

The new research file

```text
research/b1b1-port/lambda_weighted_analytic.lean
```

records the public pointwise identity

```lean
vonMangoldt_eq_typeI_add_directTypeII (U r : ℕ) :
  Λ r =
    (if r ≤ U then Λ r else 0)
    + (low U μ * log) r
    - (low U μ * low U Λ * ζ) r
    + directTypeIICoefficient U r
```

where

```lean
directTypeIICoefficient U r =
  Σ a ∈ r.divisors.filter (U < a ∧ U < r / a),
    lowMoebiusWeight U a * Λ (r / a).
```

Thus the `directTypeIICoefficient` of M256 is literally the Type-II term of the Vaughan
decomposition of `vonMangoldt`, not a rewriting of the Möbius identity.  This makes precise why
`chowlaTypeIICoefficient` and `directTypeIICoefficient` cannot be identified by algebra alone.

### 257.2 The Λ-weighted deep-minor theorem and its equivalence to the prime-weight theorem

For the cutoff `U = n^(1/16)`, let `typeII n` be the coefficient above and let `Jdeep n u v` be
the deep-minor integral on `(wideArcs n)ᶜ`.  Define

```text
LambdaWeightedTypeIIDeepMinor :
  ∀ e > 0, ∃ N, ∀ n ≥ N, Even n →
    -(e·n) ≤ Re(Jdeep n (typeII n) (typeII n)).
```

This is a genuinely Λ-weighted analytic theorem: both `typeII` and the frequency integral
contain `vonMangoldt`.  `lambda_weighted_analytic.lean` proves, using the verified modules
`FrontierDeepMangoldtSwap` and `FrontierVaughanType1Elimination`,

```lean
primeDeepMinorO_iff_lambdaWeightedTypeII :
  PrimeDeepMinorO ↔ LambdaWeightedTypeIIDeepMinor.
```

Here `PrimeDeepMinorO` is the one-sided deep-minor estimate for the prime-only logarithmic weight
`w k = log k` on primes and `0` otherwise.  The equivalence uses the verified `o(n)` transfers

```text
‖Jdeep Λ Λ - primeDeepMinor‖ ≤ o(n)
‖Jdeep Λ Λ - Jdeep typeII typeII‖ ≤ o(n)
```

and only the elementary identity `Re(z) ≥ -‖z‖`.  Both directions lose a factor hidden in
`e/3 + e/3 + e/3`.  Theorem audits in the file depend only on
`[propext, Classical.choice, Quot.sound]`.

### 257.3 The Goldbach closure

The companion research file

```text
research/b1b1-port/goldbach_from_lambda_deep_minor.lean
```

proves

```lean
goldbach_of_primeDeepMinor (h : PrimeDeepMinorO) :
  ∃ N, ∀ n ≥ N, Even n → ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n.
```

It feeds `h` and `LFunction_eq_zero_re` from the verified GRH module `Main` into the verified
`Conjectures.Goldbach.FrontierGrhGoldbachTransfer`.  This file also compiles with exit 0 and its
audit depends only on `[propext, Classical.choice, Quot.sound]`.

Consequently the two files isolate a precise sufficient analytic theorem:

```text
LambdaWeightedTypeIIDeepMinor  ⇒  eventual binary Goldbach.
```

The implication is verified in two separately compiled pieces.  A single file cannot import both
`FrontierVaughanType1Elimination` and `FrontierGrhGoldbachTransfer` in the current tree because
`FrontierGrhMediumZones` re-declares `goldbach_round_tail` (and separately
`GrhProgressionError`/`FrontierGrhMediumZones` re-declare `Goldbach.principalFlag`), which causes
Lean environment collisions.  This is a repository packaging collision, not a mathematical gap.

### 257.4 What remains genuinely open

`LambdaWeightedTypeIIDeepMinor` is **not** proved here.  It is the remaining Λ-weighted analytic
input: the deep-minor self-integral of the direct Λ-weighted Type-II coefficient.  Existing
verified modules supply:

* `KcOmegaParityExceptionalIntervalV2`: prime-weighted cancellation of `μ(N-p)` and
  `λ(N-p)` over primes, i.e. a Λ-weighted theorem with *reflected Möbius/Liouville* weight;
* `BinaryChowlaMoebius`, `ChowlaTypicalLiouvilleCancellation`, and the upstream verified
  `VisioPrimeRoughChowlaEndToEndGrh`: large-log-saving reflected `μ`/`λ` bilinear estimates,
  again not reflected prime weight;
* `FrontierType2B1B4`, `FrontierType2B2B4`, `FrontierType2B3B4`, `FrontierType2B4B4`: several
  proven Type-II bands and cross-bands, but not the full `typeII × typeII` integral;
* `FrontierPanSingleTargetBound` in newer upstream `main`: a fixed-target decomposition of the
  prime convolution into a main term minus a `μ(j) log j · Λ(N−kj)` Type-II sum, still with the
  Type-II bound unproved.

No verified module currently proves a theorem with **Λ on the reflected variable** of the required
Type-II form; doing so is the same order of difficulty as the open binary Type-II estimate, not a
formal consequence of the Möbius-reflected Chowla theorems.  The concrete progress here is that
the missing analytic statement is now named, tied exactly to the M251/M256 direct coefficient, and
proved sufficient for eventual binary Goldbach through verified transfers.

`b1b1_port.lean` and the production catalogue are unchanged; both new files are research artifacts.

## Milestone 258: ATG Type-II phase — Frobenius encoding in Lean and the bilinear theorem target

M257 closed the existing-interface side: `LambdaWeightedTypeIIDeepMinor` is the missing
Λ-weighted analytic theorem, equivalent to the prime-log deep-minor floor, and sufficient for
eventual binary Goldbach through verified transfers.  The next phase follows `answer.md`
directly and attacks the raw Type-II contribution with Arithmetic Tensor Geometry rather than
the existing `τ_i` cell decomposition.

### 258.1 The raw Type-II target

For even `N`, `X = N/2`, cutoff `U`, and truncated Möbius tail

```text
a_m = Σ_{d | m, d > U} μ(d),
```

the raw Type-II sum of `answer.md` is

```text
T_II(N) = Σ_{m,n > U, mn < X} a_m Λ(n) Λ(N - mn).
```

As checked in M248.9 and `Type-I-response.md`, the GRH Vaughan decomposition gives

```text
R(N) = X·𝔖(N) + T_II(N) + O_ε(N^(9/10 + ε)).
```

Thus `T_II(N) = o(N)`, or a sufficiently strong one-sided lower bound, closes eventual binary
Goldbach under the stated GRH assumption.  This is the direct target now under ATG attack; it is
not the same object as the old cell-by-cell bridge, though a uniform sub-band theorem would also
specialize to individual deep-minor bands.

### 258.2 The exact Frobenius encoding, formalized in Lean

The new research file

```text
research/b1b1-port/atg_type_ii.lean
```

formalizes the local encoding behind the direct ATG construction.  For prime `p` with `N < 2p`
(so `p > N/2`) and `1 ≤ m*n`, `2*m*n < N`, it proves

```lean
frobenius_typeII_iff :
  (∀ z : ZMod p, z ^ N = z ^ (m * n + 1)) ↔ p = N - m * n
```

and the associated polynomial factorization over `ZMod p`:

```lean
goldbach_polynomial_factor :
  p = N - m * n →
  X ^ (m * n + 1) - X ^ N = X ^ (m * n) * (X - X ^ p).
```

It also proves the evaluation form

```lean
goldbach_polynomial_vanishes_iff :
  (∀ z : ZMod p, (X ^ (m * n + 1) - X ^ N).eval z = 0) ↔ p = N - m * n.
```

The file was compiled from `lean/` with the pinned Lean 4.36.0 toolchain:

```text
lake env lean ../research/b1b1-port/atg_type_ii.lean
exit 0
```

The forward direction uses a generator of the cyclic group `(ZMod p)ˣ`: the identity forces
`p - 1 ∣ N - (mn + 1)`, and the strict range inequalities rule out every positive multiple except
`p - 1` itself.  The reverse direction is the freshman-dream identity `z^p = z`.

### 258.2.1 Formalizing the three-index incidence tensor and its contraction

The same file now formalizes the separated three-leg tensor itself:

```lean
frobeniusComponent (p : ℕ) (m n : ℕ) (z : ZMod p) : ZMod p :=
  z ^ (m * n + 1)

targetComponent (N p : ℕ) (_m _n : ℕ) (z : ZMod p) : ZMod p :=
  z ^ N

incidenceTensor (N p : ℕ) (m n : ℕ) (z : ZMod p) : ZMod p :=
  frobeniusComponent p m n z - targetComponent N p m n z
```

and the separated-purity predicate `IsSeparatedPure`, proving that `targetComponent` is pure
(while `frobeniusComponent` keeps `m` and `n` coupled in the exponent).  The zero-slice
equivalence is formalized as

```lean
incidenceTensor_slice_eq_zero_iff :
  (∀ z : ZMod p, incidenceTensor N p m n z = 0) ↔ p = N - m * n
```

and its nonzero-slice complement as `incidenceTensor_slice_nonzero_iff`.

The root-of-unity contraction from M250 is also now kernel-checked.  For a generator
`g : (ZMod p)ˣ` of order `p - 1`, the file defines

```lean
rootQuotientTensor N p g m n k = ((g^k : (ZMod p)ˣ : ZMod p))^(N - 1 - m*n)

rootAveragedDetector N p g m n =
  ((p - 1 : ℕ) : ZMod p)⁻¹ *
    ∑ k ∈ Finset.range (p - 1), rootQuotientTensor N p g m n k
```

and proves the geometric-sum identity `root_sum_pow_eq` followed by the exact detector

```lean
rootAveragedDetector_eq_indicator :
  rootAveragedDetector N p g m n = if p = N - m * n then 1 else 0.
```

The full `atg_type_ii.lean` compilation exits 0, and every printed theorem audit depends only on
`[propext, Classical.choice, Quot.sound]` (the pure-component audit uses only
`[propext, Quot.sound]`).

### 258.2.2 The separated `(m,n,z)` layout

The file also formalizes the separated three-site layout itself, mirroring the ATG layout laws:

```lean
inductive IncidenceSite | m | n | z

structure IncidenceLayout (A B Z : Type) where
  rel : IncidenceSite → A × B × Z → A × B × Z → Prop
  equivalence (s : IncidenceSite) : Equivalence (rel s)
  separate : ∀ {x y}, (∀ s, rel s x y) → x = y
  glue : ∀ a f, ∃ x, ∀ s, rel s x (f s)
```

The canonical instance `separatedLayout A B Z` reads one coordinate per site via
`separatedRel`, and the file proves the site-locality characterizations
`at_m_iff`, `at_n_iff`, and `at_z_iff`, as well as the pure-tensor factorization
`pure_iff_curried`:

```lean
Pure T ↔ ∃ u v w, ∀ m n z, T (m, n, z) = u m * v n * w z.
```

On the concrete layout `ℕ × ℕ × ZMod p`:

```lean
targetComponentAt_pure :
  Pure (A := ℕ) (B := ℕ) (Z := ZMod p) (targetComponentAt N p)
```

and the coupling obstruction is kernel-checked as

```lean
frobeniusComponentAt_not_pure :
  p.Prime → 2 < p →
    ¬ Pure (A := ℕ) (B := ℕ) (Z := ZMod p) (frobeniusComponentAt p)
```

(the proof evaluates at `z = 1` and `z = -1` for `(m,n)=(1,1)` and `(2,1)`).  This confirms
inside Lean that the Frobenius leg `z^(m*n+1)` is not a pure tensor on the separated layout;
only the constant-exponent target leg `z^N` is pure.

### 258.3 What is still isolated: the bilinear ATG theorem

M248–M254 already recorded the exact three-site layout, the root detector, the contracted
divisor-fibre mask, and the obstruction to using any of those alone for the signed sum.  The
piece now needed is a genuine **bilinear/signed ATG theorem**: an estimate or nonvanishing
argument that keeps the signed arithmetic weights `a_m` and the prime weights while applying the
ATG multiplicity/height machinery to the incidence `p + mn = N`.

In the notation of M249.5, the unresolved assertion is the signed correlation

```text
Σ_{X < p < N, p prime} (log p) Σ_{m,n > U, mn = N-p} a_m Λ(n) = o(N),
```

or its deep-minor/sub-band version.  Existing ATG components give the local Frobenius detector
and nonnegative height/rank caps, but they do not currently turn the signed correlation into a
height contradiction.  The new phase targets precisely that missing bilinear statement.  In
particular, no mask-only, root-average, or absolute-value replacement closes it.

### 258.3.1 Precise interface in Lean

The same file now formalizes the raw Type-II target itself:

```lean
truncatedMoebius U m := Σ d ∈ divisors m with U<d, (μ d : ℝ)

rawTypeIIAt U N :=
  Σ m < N+1, Σ n < N+1,
    if U < m ∧ U < n ∧ 2*m*n < N then
      truncatedMoebius U m * Λ n * Λ (N - m*n)
    else 0

rawTypeII N := rawTypeIIAt ⌊N^(1/5)⌋₊ N

RawTypeIILittleO : Prop :=
  ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, Even N → |rawTypeII N| ≤ ε * N.
```

The bilinear ATG interface is stated independently of any absolute-value majorant:

```lean
structure ATGBilinearHeightSystem where
  Tensor : ℕ → Type
  height : ∀ N, Tensor N → ℝ
  signedPairing : ∀ N, Tensor N → ℝ
  height_nonneg : ∀ N X, 0 ≤ height N X
  signed_height_gain :
    ∀ N X ε, 0 < ε →
      (ε*N ≤ signedPairing N X ∨ signedPairing N X ≤ -ε*N) →
      ε*N ≤ height N X
```

Here `signedPairing` is the real signed contraction of the weighted incidence tensor, not
`K_N · Δ_N` and not a sum of absolute values.  The problem-specific interface then asks for a
witness tensor whose **signed** pairing equals `rawTypeII N` and whose ATG height is bounded by
an `o(N)` budget:

```lean
structure ATGTypeIIInterface where
  system : ATGBilinearHeightSystem
  witness : ∀ N, system.Tensor N
  witness_pairing : ∀ N, Even N →
    system.signedPairing N (witness N) = rawTypeII N
  heightBudget : ℕ → ℝ
  heightBudget_nonneg : ∀ N, 0 ≤ heightBudget N
  witness_height_le : ∀ N, Even N →
    system.height N (witness N) ≤ heightBudget N
  heightBudget_littleO :
    ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, Even N →
      heightBudget N ≤ ε * N
```

The formal bridge closes unconditionally from the interface:

```lean
rawTypeII_of_atgInterface :
  ATGTypeIIInterface → RawTypeIILittleO
```

Equivalently, the missing theorem is now precisely `ATGBilinearHeightSystem.signed_height_gain`
together with the construction of a witness satisfying `witness_pairing` and the sublinear
height budget.  This keeps the signed correlation at the center: at no point is it replaced by
`K_N`, `Δ_N`, or an absolute channel sum.  The full file compiles with exit 0 and
`rawTypeII_of_atgInterface` depends only on `[propext, Classical.choice, Quot.sound]`.

### 258.4 Next concrete subgoals

1. Formalize the three-index incidence tensor and the separated `(m,n,z)` layout over `ZMod p`
   (completed in §258.2.1–§258.2.2, including the quotient-root contraction; the Teichmüller/adic
   lift interface remains to be isolated for later use).
2. State a precise bilinear ATG height/nonvanishing interface that would imply the raw Type-II
   estimate, keeping signs rather than passing to `K_N · Δ_N` (completed in §258.3.1).
3. Test candidate bilinear inequalities against the full-rank Vandermonde obstruction and the
   `K_N ~ N` scalar accounting recorded in M251–M254 (completed in M259).
4. Instantiate `ATGTypeIIInterface` with the weighted Frobenius/root tensor construction and prove
   the `signed_height_gain` inequality; then connect the result to the one-sided deep-minor
   formulation in `lambda_weighted_analytic.lean`.

No production module, trusted import list, or platform catalogue was changed.

## Milestone 259: candidate bilinear inequalities vs. Vandermonde rank and scalar channel cost

This milestone tests the candidate forms of the bilinear ATG inequality from M258.3.1 against the
two obstructions recorded in M248–M254.  The tests are implemented in

```text
research/b1b1-port/atg_bilinear_obstruction_tests.py
```

and the full-rank form is now kernel-checked in `atg_type_ii.lean`.

### 259.1 Full-rank Vandermonde obstruction, formalized

For a generator `g` of `(ZMod p)ˣ`, define the block matrix `K_{m,n} = g^(m*n)` on
`Fin r × Fin r`.  The file defines `geometricBlockMatrix`, identifies it with a Vandermonde
matrix, and proves

```lean
geometricBlockMatrix_det_ne_zero :
  p.Prime → (g : (ZMod p)ˣ) → orderOf g = p - 1 → r ≤ p - 1 →
    (geometricBlockMatrix p r g).det ≠ 0
```

(using `Matrix.det_vandermonde_ne_zero_iff` and injectivity of `g ↦ g^i` on
`i < orderOf g`).  The Python test also checked both index conventions `{0,...,r-1}` and
`{1,...,r}` for all primes `p ∈ {5,7,11,13,17,19,23,29}` and all `1 ≤ r ≤ p-1`: **232 blocks,
0 rank mismatches**.

Consequence: a candidate inequality that replaces the separated root tensor by a bounded-rank or
cheap root-summand pure mask fails on large blocks; the full-rank rank is `r`, so a fixed
polynomial/polylog number of pure channels cannot represent the geometric matrix on a block with
`r` growing.

### 259.2 Contracted ranks and per-prime height gain

The contracted detector has `r_c = #{(d,e) : d,e > U, de = N-p}` nonzero entries and rank `r_c`
(partial permutation, M251).  The script records the rank distribution on small/medium sizes:

```text
N=100   U=2  r=0:  6  r=1: 0  r>=2:   4  maxr= 2
N=1000  U=3  r=0: 44  r=1: 1  r>=2:  28  maxr= 4   (e.g. p=919, c=81, r=1)
N=5000  U=5  r=0:135  r=1: 8  r>=2: 159  maxr=12   (e.g. p=2791, c=2209, r=1)
N=20000 U=7  r=0:448  r=1: 8  r>=2: 577  maxr=14   (e.g. p=13759, c=6241, r=1)
```

Both `r_c = 0` (zero tensor) and `r_c = 1` (nonzero but `log r_c = 0`) occur for prime `p` in
the Type-II range.  Thus a candidate "uniform positive per-prime height gain" fails: no constant
`c>0` can be extracted from `Point.pos`/`log rank` independently at each prime.  Any successful
bilinear interface must examine the aggregate signed pairing across primes, not a per-prime
nonvanishing bound.

### 259.3 Scalar channel accounting `K_N ~ N`

For the root-detector presentation, each prime has coefficient mass `Σ_ζ |1/(p-1)| = 1`, so

```text
K_N^(root) = Σ_{X<p<N} log p.
```

The script finds `K_N^(root)/N` = `0.4817, 0.4984, 0.4995` at
`N = 10^3, 10^4, 10^5` (approaching `1/2`).  For the divisor-fibre presentation,

```text
K_N^(fibre) = Σ_{X<p<N} (log p) · r_{N-p},
```

and the ratio to the leading `(3/20) N log N` (the corrected M252 parity constant) is
`0.448, 0.761, 0.746` at the same sizes, with `K_N^(fibre)/N → ∞` logarithmically.
Consequently an absolute-channel bound of the form

```text
|signed pairing| ≤ K_N · Δ_N
```

with any bounded or polylog pointwise channel value `Δ_N` is `N^{1+o(1)}`, not `o(N)`; for the
root channels even `K_N ≍ N` already forces `Δ_N = o(1)` for a naive channel estimate.  This is
precisely why the M258.3.1 interface uses `signedPairing` directly rather than `K_N · Δ_N`.

### 259.4 Candidate verdicts

| Candidate bilinear inequality | Obstruction | Verdict |
|---|---|---|
| Bounded-rank / cheap pure root-summand mask | Vandermonde rank `r` on blocks `r ≤ p-1` | Fails |
| Uniform positive per-prime height/rank gain | `r_c = 0` and `r_c = 1` both occur | Fails |
| Absolute-channel bound `≤ K_N · Δ_N` | `K_N^(root) ≍ N`, `K_N^(fibre) ≍ N log N` | Fails for `o(N)` unless impossible `Δ_N=o(1)` |
| Single-copy geometric height `log rank` dominating `εN` | `log rank ≤ log p = O(log N)` | Fails scaling; needs multiplicity amplification |

Thus the next viable step is not another pure-mask or scalar-channel estimate.  It is to define
the weighted witness tensor and prove the **multiplicity-amplified signed gain**
`signed_height_gain` in `ATGTypeIIInterface`, where the tensor height includes the product-formula
multiplicity budget and the signed contraction is never replaced by `K_N · Δ_N`.

No production module, trusted import list, or platform catalogue was changed.



## Milestone 260: connecting `T_II(N)` back to `directTypeIICoefficient` and the deep-minor formulation

M258–M259 produced `ATGTypeIIInterface → RawTypeIILittleO` in `atg_type_ii.lean`.  This milestone
connects the raw `T_II(N)` object to the direct Type-II coefficient and to the one-sided deep-minor
formulation in `lambda_weighted_analytic.lean`.

### 260.1 Exact raw convolution identity for `T_II(N)`

`lambda_weighted_analytic.lean` now defines the raw sum and its little-o form:

```lean
rawTypeIIAt U N :=
  Σ m < N+1, Σ n < N+1,
    if U < m ∧ U < n ∧ 2*m*n < N then
      lowMoebiusWeight U m * Λ n * Λ (N - m*n)
    else 0

rawTypeII N := rawTypeIIAt ⌊N^(1/5)⌋₊ N

RawTypeIILittleO : Prop :=
  ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, Even N → |rawTypeII N| ≤ ε*N
```

and proves the exact algebraic reindexing

```lean
rawTypeIIAt_eq_directConvolution (U N : ℕ) :
  rawTypeIIAt U N =
    Σ r < N+1,
      if 2*r < N then directTypeIICoefficient U r * Λ (N - r) else 0
```

via the divisor-antidiagonal bijection and `Finset.sum_fiberwise_of_maps_to` over the fibre
`r = m*n`.  This identifies the raw `T_II(N)` of `answer.md` with the half-range `2r < N`
convolution of the same `directTypeIICoefficient U r` that occurs in `typeII N r` of
`LambdaWeightedTypeIIDeepMinor` (with `U = ⌊N^(1/5)⌋₊` for the raw target and
`U = ⌊N^(1/16)⌋₊` inside the deep-minor cutoff).

### 260.2 The remaining analytic transfer to the deep-minor target

The paper-level bridge from `RawTypeIILittleO` to `LambdaWeightedTypeIIDeepMinor` is isolated as

```lean
def RawTypeIIImportsDeepMinor : Prop :=
  RawTypeIILittleO → LambdaWeightedTypeIIDeepMinor

theorem lambdaWeightedTypeIIDeepMinor_of_rawTypeII
    (hraw : RawTypeIILittleO) (hbridge : RawTypeIIImportsDeepMinor) :
    LambdaWeightedTypeIIDeepMinor

theorem primeDeepMinorO_of_rawTypeII
    (hraw : RawTypeIILittleO) (hbridge : RawTypeIIImportsDeepMinor) :
    PrimeDeepMinorO
```

`RawTypeIIImportsDeepMinor` is the GRH/Vaughan transfer recorded in M248.9 and
`Type-I-response.md`.  It is separated explicitly because it is not yet derived from the trusted
modules in Lean.  The chain to eventual binary Goldbach is then

```text
ATGTypeIIInterface  --rawTypeII_of_atgInterface-->  RawTypeIILittleO
  --RawTypeIIImportsDeepMinor-->  LambdaWeightedTypeIIDeepMinor
  ↔  PrimeDeepMinorO  --goldbach_from_lambda_deep_minor.lean-->  eventual binary Goldbach.
```

The equivalence `LambdaWeightedTypeIIDeepMinor ↔ PrimeDeepMinorO` is the verified theorem
`primeDeepMinorO_iff_lambdaWeightedTypeII` from M257.

### 260.3 The same ATG schema directly on the deep-minor object

`lambda_weighted_analytic.lean` also records the one-sided deep-minor version of the interface:

```lean
structure ATGDeepMinorSystem where
  Tensor : ℕ → Type
  height : ∀ N, Tensor N → ℝ
  signedDeepMinor : ∀ N, Tensor N → ℝ
  height_nonneg : ∀ N X, 0 ≤ height N X
  negative_signed_height_gain :
    ∀ N X e, 0 < e →
      signedDeepMinor N X ≤ -(e*N) → e*N ≤ height N X

structure ATGDeepMinorInterface where
  system : ATGDeepMinorSystem
  witness : ∀ N, system.Tensor N
  witness_value : ∀ N, Even N →
    system.signedDeepMinor N (witness N) =
      (Jdeep N (typeII N) (typeII N)).re
  heightBudget : ℕ → ℝ
  heightBudget_nonneg : ∀ N, 0 ≤ heightBudget N
  witness_height_le : ∀ N, Even N →
    system.height N (witness N) ≤ heightBudget N
  heightBudget_littleO :
    ∀ e > 0, ∃ N₀, ∀ N ≥ N₀, Even N → heightBudget N ≤ e * N
```

and proves directly

```lean
lambdaWeightedTypeIIDeepMinor_of_atgDeepMinorInterface :
  ATGDeepMinorInterface → LambdaWeightedTypeIIDeepMinor

primeDeepMinorO_of_atgDeepMinorInterface :
  ATGDeepMinorInterface → PrimeDeepMinorO
```

This is the one-sided deep-minor counterpart of `ATGTypeIIInterface`: the signed pairing is
`Re Jdeep N (typeII N) (typeII N)`, the gain condition is only the negative tail, and no `K_N`,
`Δ_N`, or absolute channel sum is introduced.

### 260.4 Verification status

`lambda_weighted_analytic.lean` compiles under Lean 4.36.0, and the new audits

```text
rawTypeIIAt_eq_directConvolution
lambdaWeightedTypeIIDeepMinor_of_atgDeepMinorInterface
primeDeepMinorO_of_atgDeepMinorInterface
```

all depend only on `[propext, Classical.choice, Quot.sound]`.  The separate file
`goldbach_from_lambda_deep_minor.lean` remains the verified endpoint
`PrimeDeepMinorO → eventual binary Goldbach`.  The open analytic/ATG work is now exactly:
prove `RawTypeIIImportsDeepMinor`, or instantiate `ATGDeepMinorInterface` (equivalently prove
`signed_height_gain`/`negative_signed_height_gain` and the witness height budget).

No production module, trusted import list, or platform catalogue was changed.


## Milestone 261: building the large tensors — power construction, large Type-II witness, and L1 attempt

M259 left the next step as constructing the large weighted witness tensors.  This milestone builds
the finite tensor-power machinery and the large Type-II witness in `atg_type_ii.lean`, then records
exactly where the L1-height attempt stops against the M259 scalar obstruction.

### 261.1 Tensor powers and large incidence tensors

The file now contains the finite tensor-power operations:

```lean
tensorPower T r x := ∏ i : Fin r, T (x i)

tensorPower_eq_zero_iff :
  tensorPower T r x = 0 ↔ ∃ i : Fin r, T (x i) = 0

PurePower r T :=
  ∃ U V W, ∀ x,
    T x = U (fun i => (x i).1) * V (fun i => (x i).2.1) *
          W (fun i => (x i).2.2)

tensorPower_pure : Pure T → PurePower r (tensorPower T r)
```

On the separated `(m,n,z)` incidence tensor this gives the large tensors

```lean
largeIncidenceTensor N p r : (Fin r → ℕ × ℕ × ZMod p) → ZMod p
largeTargetTensor    N p r : (Fin r → ℕ × ℕ × ZMod p) → ZMod p
largeFrobeniusTensor p   r : (Fin r → ℕ × ℕ × ZMod p) → ZMod p
```

with the proved properties

```lean
largeIncidenceTensor_eq_zero_iff :
  p.Prime →
  largeIncidenceTensor N p r x = 0 ↔
    ∃ i : Fin r, incidenceTensorAt N p (x i) = 0

largeTargetTensor_pure :
  PurePower r (largeTargetTensor N p r)
```

The target leg stays pure under arbitrary tensor powers; the Frobenius/incidence leg retains its
coupled zero pattern.

### 261.2 The large `(N+1)^2`-entry Type-II witness

For the raw Type-II sum, the full `(N+1)^2` grid tensor is defined by

```lean
largeTypeIIWitnessAt U N : Fin (N+1) × Fin (N+1) → ℝ

largeTypeIIWitness N := largeTypeIIWitnessAt ⌊N^(1/5)⌋₊ N
```

and the exact contraction identity is proved:

```lean
sum_largeTypeIIWitnessAt :
  (∑ x, largeTypeIIWitnessAt U N x) = rawTypeIIAt U N

sum_largeTypeIIWitness :
  (∑ x, largeTypeIIWitness N x) = rawTypeII N
```

This is the explicit large witness array for `T_II(N)` on the full grid.

### 261.3 Attempting the L1-height instantiation

The file also builds the candidate large-grid bilinear system

```lean
noncomputable def largeTypeIIL1Height N (T : Fin (N+1) × Fin (N+1) → ℝ) : ℝ :=
  ∑ x, |T x|

noncomputable def largeTypeIISystem : ATGBilinearHeightSystem where
  Tensor N := Fin (N+1) × Fin (N+1) → ℝ
  height N T := largeTypeIIL1Height N T
  signedPairing N T := ∑ x, T x
  height_nonneg := ...
  signed_height_gain := ...  -- proved by |∑ x, T x| ≤ ∑ x, |T x|
```

The witness pairing is also proved:

```lean
largeTypeIISystem_witness_pairing :
  largeTypeIISystem.signedPairing N (largeTypeIIWitness N) = rawTypeII N
```

The only missing field for `ATGTypeIIInterface` is the height budget

```lean
largeTypeIIL1BudgetLittleO :
  ∀ e > 0, ∃ N₀, ∀ N ≥ N₀, Even N →
    largeTypeIIL1Height N (largeTypeIIWitness N) ≤ e * N
```

and indeed this would immediately imply `RawTypeIILittleO`:

```lean
rawTypeII_littleO_of_largeTypeIIL1Budget :
  largeTypeIIL1BudgetLittleO → RawTypeIILittleO
```

However this budget is exactly the absolute-channel budget excluded by M259.3 (`K_N · Δ_N` with
`K_N ≍ N`): the L1 height of the large grid witness sums absolute values of Type-II terms and is
not `o(N)`.  So the large tensor itself is constructed and its nonvanishing gain is valid, but the
L1 height cannot provide the sublinear budget.  This is the concrete point where the next
multiplicity-amplified/non-Archimedean ATG height (rather than L1 norm) is required.

### 261.4 Status

All new declarations compile under Lean 4.36.0 and the printed audits use only
`[propext, Classical.choice, Quot.sound]` (the `largeTargetTensor_pure` audit also uses no extra
axiom).  The large tensors are built; the remaining open theorem is a non-L1 ATG height-gain
estimate for the large-grid witness that avoids the M259 scalar obstruction.

No production module, trusted import list, or platform catalogue was changed.


## Milestone 262: non-Archimedean / multiplicity-amplified height on the integral incidence tensor

M261 built the large tensors and showed that the L1 height fails the sublinear budget by the
M259 scalar accounting.  This milestone tries the complementary ATG route: a non-Archimedean,
multiplicity-amplified height on the integral Frobenius incidence tensor.

### 262.1 Integral Frobenius tensor and `p`-adic multiplicity

`atg_type_ii.lean` now defines the integral incidence entry

```lean
intIncidenceTensor (N _p m n : ℕ) (z : ℤ) : ℤ :=
  z ^ (m * n + 1) - z ^ N
```

and proves that at an incidence `p = N - m*n`, its evaluations are divisible by `p`:

```lean
intIncidenceTensor_dvd_of_incidence :
  p.Prime → p = N - m*n → m*n ≤ N → z : ℤ →
    (p : ℤ) ∣ intIncidenceTensor N p m n z
```

The proof passes to `ZMod p`, rewrites `z^(m*n+p) = z^(m*n) · z^p`, and uses
`ZMod.pow_card`; the divisibility follows from `ZMod.intCast_zmod_eq_zero_iff_dvd`.

Taking the `r`-fold tensor power gives the multiplicity-amplified integral tensor

```lean
largeIntIncidenceTensor N p m n r : (Fin r → ℤ) → ℤ
```

with the formal `p^r` divisibility theorem

```lean
largeIntIncidenceTensor_dvd_pow :
  p.Prime → p = N - m*n → m*n ≤ N → (x : Fin r → ℤ) →
    ((p : ℤ) ^ r) ∣ largeIntIncidenceTensor N p m n r x
```

This is the desired local non-Archimedean multiplicity gain: every factor contributes one
power of `p`, and the `r`-fold large tensor carries `p^r`.

### 262.2 From `p^r` divisibility to a height lower bound

The file also defines the local non-Archimedean log-height and the integral log-size

```lean
padicLogHeight p r := (r : ℝ) * Real.log (p : ℝ)
intEntryArchHeight n := Real.log (n.natAbs : ℝ)
```

and proves, for every nonzero entry of the `r`-fold integral tensor,

```lean
padicLogHeight_le_intEntryArchHeight :
  p.Prime → p = N - m*n → m*n ≤ N →
  x : Fin r → ℤ →
  largeIntIncidenceTensor N p m n r x ≠ 0 →
    padicLogHeight p r ≤
      intEntryArchHeight (largeIntIncidenceTensor N p m n r x)
```

The proof uses `Int.le_of_dvd` for the positive divisor `p^r` and monotonicity of `Real.log`.
This is a genuine non-Archimedean, multiplicity-amplified height lower bound: the divisibility
order `r` raises the log-size by `r log p`.

### 262.3 What this does and does not solve

What is achieved:

- The large integral incidence tensors are constructed.
- Incidence gives exactly `p^r` divisibility of every entry of the `r`-fold tensor.
- The resulting non-Archimedean log-height lower bound `r log p` is kernel-checked and avoids
  L1 growth entirely.

What remains:

- The Type-II target coefficients `a_m Λ(n)` are real-valued Möbius/log weights, not integral
  incidence entries.  The local `p`-adic height gain above applies to the algebraic incidence
  tensor; it does not yet produce a signed Type-II pairing whose value is controlled by
  `r log p`.
- To instantiate `ATGTypeIIInterface` (or `ATGDeepMinorInterface`) one still needs the
  **weighted bilinear** combination of this non-Archimedean height with the signed Type-II
  weights (`signed_height_gain` / `negative_signed_height_gain`).  That is the same missing
  analytic–geometric bridge, now with a concrete non-L1 height mechanism in hand.

All declarations compile under Lean 4.36.0 and depend only on
`[propext, Classical.choice, Quot.sound]`.  No production module, trusted import list, or
platform catalogue was changed.


## Milestone 263: tropical (log-sup) non-Archimedean height on the weighted Type-II witness

M262 built the local `p`-adic multiplicity height on the integral incidence tensor.  This
milestone tries the corresponding non-L1/tropical height directly on the **weighted** Type-II
witness.

### 263.1 Tropical log-sup height and tensor-power additivity

`atg_type_ii.lean` now defines for any finite nonempty coordinate type

```lean
tensorMaxAbs T := sup_{x} |T x|

tropicalLogHeight T := Real.log (tensorMaxAbs T)
```

and the weighted Type-II specialization

```lean
weightedTypeIITropicalHeight N T := tropicalLogHeight T
```

for `T : Fin (N+1) × Fin (N+1) → ℝ`.

The key non-Archimedean-like property is additivity under tensor powers:

```lean
tensorMaxAbs_tensorPower :
  tensorMaxAbs (tensorPower T r) = (tensorMaxAbs T) ^ r

tropicalLogHeight_tensorPower :
  tropicalLogHeight (tensorPower T r) = r * tropicalLogHeight T
```

Thus passing to the `r`-fold large tensor multiplies the log-sup height by the multiplicity
`r`, as required by a multiplicity-amplified height model.

### 263.2 A direct obstruction to the signed gain for this height

For the large grid space `Fin (N+1) × Fin (N+1) → ℝ`, a single-copy tropical height cannot
satisfy the M258.3.1 signed height-gain condition.  The file proves

```lean
tropical_signed_height_gain_fails (e : ℝ) (he : 0 < e) :
  ∃ (N : ℕ) (T : Fin (N+1) × Fin (N+1) → ℝ),
    (e * N ≤ ∑ x, T x ∨ ∑ x, T x ≤ -(e * N)) ∧
      weightedTypeIITropicalHeight N T < e * N
```

by taking the constant tensor `T x = 1`: its tropical height is `log 1 = 0`, while its signed
sum is `(N+1)^2`, which is eventually at least `e * N`.  Tensor powers of this tensor still
have height `0` by `tropicalLogHeight_tensorPower`, so multiplicity does not repair the
log-sup height alone.

### 263.3 Interpretation

The tropical log-sup height is a genuine non-L1, multiplicity-additive height on the weighted
Type-II witness, but it only records the largest coefficient magnitude.  It is blind to the
rank/multiplicity of the support and to cancellation between signed terms, exactly as the
constant-1 counterexample shows.  To get the signed-height gain one must combine:

1. the local `p`-adic multiplicity height of M262 on the Frobenius/incidence structure, and
2. the weighted log-sup (or coefficient) height of M263 on the arithmetic weights,

not use either height alone.  This is the next candidate for a combined ATG height functional.

All new declarations compile under Lean 4.36.0 and depend only on
`[propext, Classical.choice, Quot.sound]`.  No production module, trusted import list, or
platform catalogue was changed.


## Milestone 264: combined `p`-adic + weighted log-sup height and tensor-power additivity

The requested combined height is now formalized in `atg_type_ii.lean`:

```lean
padicLogHeight_mul (p r k : ℕ) :
  padicLogHeight p (r * k) = k * padicLogHeight p r

combinedHeight (p r : ℕ) {X} [Fintype X] [Nonempty X] (T : X → ℝ) : ℝ :=
  padicLogHeight p r + tropicalLogHeight T
```

Thus `combinedHeight p r T` is exactly the M262 `p`-adic multiplicity height plus the M263
weighted tropical log-sup height.

The tensor-power additivity law is proved:

```lean
combinedHeight_tensorPower (p r k : ℕ) (T : X → ℝ) :
  combinedHeight p (r * k) (tensorPower T k) =
    k * combinedHeight p r T
```

The `p`-adic multiplicity parameter scales from `r` to `r*k`, while `tropicalLogHeight`
scales by `k` via M263.

Specialized to the weighted Type-II witness:

```lean
combinedWeightedTypeIIHeight (p r N : ℕ) : ℝ :=
  combinedHeight p r (largeTypeIIWitness N)

combinedWeightedTypeIIHeight_tensorPower (p r k N : ℕ) :
  combinedHeight p (r * k) (tensorPower (largeTypeIIWitness N) k) =
    k * combinedWeightedTypeIIHeight p r N
```

There is also a combined lower bound on an incidence: if
`largeIntIncidenceTensor N p m n r x ≠ 0`, then the `r log p` contribution is bounded by the
archimedean log-size of that entry, so adding any weighted tensor's tropical height preserves
the inequality:

```lean
combinedHeight_padic_lower_bound :
  ... →
    padicLogHeight p r + tropicalLogHeight T ≤
      intEntryArchHeight (largeIntIncidenceTensor N p m n r x) +
        tropicalLogHeight T
```

Open point: `combinedHeight` does not yet derive its `(p, r)` from the signed Type-II contraction.
The tropical summand still vanishes on constant small-entry tensors, as in M263, so using this
combined height in `ATGTypeIIInterface` still requires a theorem that extracts an incidence
prime/multiplicity `(p, r)` from a large signed Type-II pairing (the bilinear signed gain).

All declarations compile under Lean 4.36.0 and depend only on
`[propext, Classical.choice, Quot.sound]`.  No production module, trusted import list, or
platform catalogue was changed.


## Milestone 265: product-formula identity on integral incidence entries

The product formula is now formalized on integer entries and specialized to the large integral
Frobenius incidence tensor.

### 265.1 Integer product formula

The file defines the integral non-Archimedean product-formula height

```lean
intPadicHeight z :=
  Σ p ∈ z.natAbs.primeFactors,
    (padicValInt p z : ℝ) * Real.log (p : ℝ)
```

and proves, using `Real.log_nat_eq_sum_factorization` and
`Nat.factorization_def`/`padicValInt`,

```lean
intPadicHeight_eq_intEntryArchHeight (z : ℤ) (hz : z ≠ 0) :
  intPadicHeight z = intEntryArchHeight z
```

where `intEntryArchHeight z = Real.log |z|`.  Thus the sum of the local `p`-adic
multiplicity contributions equals the archimedean log-size of the integer.

### 265.2 Restriction to the large integral incidence tensor

For every nonzero entry of the `r`-fold integral incidence tensor:

```lean
product_formula_largeIntIncidenceTensor
  {N p m n r : ℕ} (x : Fin r → ℤ)
  (hne : largeIntIncidenceTensor N p m n r x ≠ 0) :
  intPadicHeight (largeIntIncidenceTensor N p m n r x) =
    intEntryArchHeight (largeIntIncidenceTensor N p m n r x)
```

Combining this with the incidence divisibility `p^r ∣ largeIntIncidenceTensor ...`, the local
valuation at `p` is at least `r`, and the local M262 term is bounded by the full product-formula
height:

```lean
padicLogHeight_le_intPadicHeight_incidence :
  p.Prime → p = N - m*n → m*n ≤ N →
  x : Fin r → ℤ →
  largeIntIncidenceTensor N p m n r x ≠ 0 →
    padicLogHeight p r ≤
      intPadicHeight (largeIntIncidenceTensor N p m n r x)
```

This gives the exact local-to-global product-formula link:

```text
r log p  =  padicLogHeight p r
        ≤  Σ_q v_q(entry) log q
        =  log |entry|
        =  intEntryArchHeight entry,
```

with equality at the last step supplied by `intPadicHeight_eq_intEntryArchHeight`.  The same
height summand can therefore serve as the non-Archimedean component of `combinedHeight`, with
its archimedean counterpart identified by the product formula rather than by an L1 bound.

All declarations compile under Lean 4.36.0 and depend only on
`[propext, Classical.choice, Quot.sound]`.  No production module, trusted import list, or
platform catalogue was changed.


## Milestone 266: multiplicity gain lower bound and product-formula degree budget

This milestone attempts the two quantitative halves of the ATG height interface:

1. a lower bound on combined height by tensor-power multiplicity;
2. an `o(N)` upper budget from product-formula degree control.

### 266.1 Degree bounds on entries

The file proves the log-sup height bound

```lean
tropicalLogHeight_le_log_of_abs_le (T : X → ℝ) {B : ℝ}
  (hB1 : 1 ≤ B) (habs : ∀ x, |T x| ≤ B) :
    tropicalLogHeight T ≤ Real.log B
```

and the integer product-formula degree-control bound

```lean
intPadicHeight_le_log_of_abs_le (z : ℤ) (hz : z ≠ 0)
  {B : ℝ} (habs : (z.natAbs : ℝ) ≤ B) :
    intPadicHeight z ≤ Real.log B
```

The second is the product-formula identity `intPadicHeight z = log |z|` in degree-bound form.

### 266.2 Gain lower bound via multiplicity

For any tensor `T` with positive combined height, tensor powers amplify the height by
`k`:

```lean
exists_tensorPower_combinedHeight_ge (p r : ℕ) (T : X → ℝ)
  (hpos : 0 < combinedHeight p r T) (ε : ℝ) (N : ℕ) :
    ∃ k : ℕ, 0 < k ∧
      ε * N ≤ combinedHeight p (r * k) (tensorPower T k)
```

The proof takes `k = ⌈εN / combinedHeight p r T⌉ + 1` and applies
`combinedHeight_tensorPower`.  Thus any positive base ATG height can be amplified by
multiplicity to reach any linear threshold `εN`.

### 266.3 `o(N)` budget via product-formula / degree control

For a tensor family bounded entrywise by `B N`, with `log (B N) = o(N)`, the tropical
height has the `o(N)` budget:

```lean
tropicalLogHeight_budget_of_degree_control
  (hbound : ∀ N x, |T N x| ≤ B N)
  (hlog : log (B N) = o(N)) :
    tropicalLogHeight (T N) ≤ o(N)
```

For an integral incidence certificate plus weighted tensor, if both the incidence entry and
weighted entries are bounded by `B`, the combined height satisfies

```lean
combinedHeight_budget_of_degree_control :
  p.Prime → p = N - m*n → m*n ≤ N →
  largeIntIncidenceTensor N p m n r x ≠ 0 →
  (∀ y, |T y| ≤ B) →
  (largeIntIncidenceTensor N p m n r x).natAbs ≤ B →
    combinedHeight p r T ≤ 2 * Real.log B
```

Here the p-adic part is bounded using the product-formula identity of M265, and the tropical
part using the degree bound above.

Finally, the weighted Type-II witness gets an explicit cube degree bound:

```lean
abs_largeTypeIIWitnessAt_le_cube (U N : ℕ) (hN : 2 ≤ N) :
  |largeTypeIIWitnessAt U N x| ≤ ((N+1 : ℕ) : ℝ)^3
```

and, since `log ((N+1)^3) = 3 log (N+1) = o(N)` (`log_cube_budget`),

```lean
weightedTypeIITropicalHeight_budget (U : ℕ) :
  ∀ e > 0, ∃ N₀, ∀ N ≥ N₀, Even N →
    weightedTypeIITropicalHeight N (largeTypeIIWitnessAt U N) ≤ e * N
```

### 266.4 Status

The two requested quantitative mechanisms are now formalized and kernel-checked:

- multiplicity amplification gives the threshold-reaching lower bound from any positive base
  height;
- product-formula degree control gives the sublinear `o(N)` height budget, including an
  explicit cube-degree budget for the weighted Type-II witness.

What remains for `ATGTypeIIInterface.signed_height_gain` is the geometric/arithmetic bridge that
turns a large signed Type-II pairing into a positive combined height (or chooses a witness
tensor whose base height is positive and whose pairing remains large).  The multiplicity and
budget halves do not by themselves rule out the constant-entry obstruction of M263; they supply
the two quantitative inequalities once that bridge is proved.

All declarations compile under Lean 4.36.0 and depend only on
`[propext, Classical.choice, Quot.sound]`.  No production module, trusted import list, or
platform catalogue was changed.


## Milestone 267: bridge from large signed Type-II pairing to positive combined height

This milestone continues the open bridge identified in M266: turning a large signed raw
Type-II pairing into a positive base combined height, then amplifying it by tensor-power
multiplicity.

### 267.1 Large signed sum forces a large sup norm

The elementary finite average bound is formalized:

```lean
abs_sum_le_card_mul_tensorMaxAbs (T : X → ℝ) :
  |∑ x, T x| ≤ (Fintype.card X : ℝ) * tensorMaxAbs T
```

Thus if `e * N ≤ |rawTypeII N|` and `T = largeTypeIIWitness N`, then

```text
e * N / |Fin (N+1) × Fin (N+1)|
  ≤ tensorMaxAbs T,
```

so `tropicalLogHeight T ≥ log(e*N / (N+1)^2)` is a finite lower bound.

### 267.2 A positive base combined height from a large signed pairing

Formalized:

```lean
combinedWeightedTypeIIHeight_positive_of_large_rawTypeII :
  N > 0 → e > 0 →
  e * N ≤ |rawTypeII N| →
  p.Prime →
    ∃ r > 0, 0 < combinedWeightedTypeIIHeight p r N
```

The proof chooses the multiplicity `r` large enough that
`r * log p > log(card(X) / (e*N))`, so the positive p-adic term offsets the lower bound on
the tropical term.  This is the first formal bridge from a large signed Type-II pairing to a
positive combined height on the weighted witness.

Combining this with M266's multiplicity gain gives

```lean
large_rawTypeII_imp_amplified_combinedWeightedTypeIIHeight :
  N > 0 → e > 0 → e * N ≤ |rawTypeII N| →
  p.Prime → e2 > 0 →
    ∃ r k : ℕ, 0 < r ∧ 0 < k ∧
      e2 * N ≤ combinedHeight p (r*k) (tensorPower (largeTypeIIWitness N) k)
```

so a large signed pairing also yields a tensor-power witness reaching any prescribed linear
height scale.

### 267.3 Remaining limitation

This bridge produces a positive base height and a multiplicity-amplified height at a scale
depending on the target `e2`.  It does not yet define the signed pairing on the tensor-power
witness or give a single fixed multiplicity/witness with an `o(N)` budget for all thresholds.
Those are still the missing steps for a full instance of `ATGTypeIIInterface` / the bilinear
`signed_height_gain`.

All declarations compile under Lean 4.36.0 and depend only on
`[propext, Classical.choice, Quot.sound]`.  No production module, trusted import list, or
platform catalogue was changed.


## Milestone 268: signed pairing on the tensor-power weighted Type-II witness

The signed pairing for finite real tensors and its tensor-power law are now defined and proved:

```lean
tensorSignedPairing (T : X → ℝ) := ∑ x, T x

tensorSignedPairing_tensorPower (T : X → ℝ) (k : ℕ) :
  tensorSignedPairing (tensorPower T k) =
    (tensorSignedPairing T) ^ k
```

The proof uses `Fintype.sum_pow` and the definition of `tensorPower`.

For the weighted Type-II witness this gives the amplified signed pairing:

```lean
weightedTypeIISignedPairing (N k : ℕ) :=
  tensorSignedPairing (tensorPower (largeTypeIIWitness N) k)

weightedTypeIISignedPairing_eq_pow (N k : ℕ) :
  weightedTypeIISignedPairing N k = (rawTypeII N) ^ k

weightedTypeIISignedPairing_one (N : ℕ) :
  weightedTypeIISignedPairing N 1 = rawTypeII N
```

Thus the signed pairing on the `k`-fold tensor-power witness is exactly the `k`-th power of
the raw Type-II pairing, and level `k = 1` recovers `rawTypeII N` exactly.

Open point: the amplified pairing scales as `(rawTypeII N)^k` while the M264 combined height
scales linearly as `k` times the base height.  To instantiate `ATGTypeIIInterface` one still
needs a single fixed witness/height budget for all thresholds (or an equivalent
multiplicity-normalized height law); the signed pairing itself is now explicitly defined and
kernel-checked.

Compiled under Lean 4.36.0 with standard axioms only.  Committed and pushed.


## Milestone 269: a single fixed witness with a uniform `o(N)` budget

M267 produced a positive base height but allowed the p-adic multiplicity parameter to depend on
the threshold.  This milestone fixes the witness once and proves the uniform `o(N)` budget.

### 269.1 The fixed witness and its budget

The file defines

```lean
fixedTypeIICombinedRaw (N : ℕ) : ℝ :=
  combinedWeightedTypeIIHeight 2 2 N

fixedTypeIIHeight (N : ℕ) : ℝ :=
  if Even N then max 0 (fixedTypeIICombinedRaw N) else 0

fixedTypeIISignedPairing (N : ℕ) : ℝ :=
  if Even N then rawTypeII N else 0
```

The raw combined height has a uniform `o(N)` budget:

```lean
fixedCombinedTypeIIHeight_budget :
  ∀ e > 0, ∃ N₀, ∀ N ≥ N₀, Even N →
    fixedTypeIICombinedRaw N ≤ e * N
```

using the cube degree bound of M266, `log_cube_budget`, and an explicit constant threshold for
`2 log 2`.  Hence the nonnegative fixed height also has the uniform budget

```lean
fixedTypeIIHeight_budget :
  ∀ e > 0, ∃ N₀, ∀ N ≥ N₀, Even N →
    fixedTypeIIHeight N ≤ e * N
```

### 269.2 Exact remaining gain condition and interface instantiation

The fixed-witness gain condition is isolated as

```lean
def FixedTypeIIHeightGain : Prop :=
  ∀ N e, 0 < e → Even N →
    e * N ≤ |rawTypeII N| →
      e * N ≤ fixedTypeIIHeight N
```

If this condition holds, the fixed-witness system on the singleton tensor space
`Tensor N := Unit`, with `signedPairing N () = fixedTypeIISignedPairing N` and
`height N () = fixedTypeIIHeight N`, gives an instance of `ATGTypeIIInterface`:

```lean
noncomputable def atgTypeIIInterface_of_fixedGain
    (hGain : FixedTypeIIHeightGain) : ATGTypeIIInterface

theorem rawTypeII_littleO_of_fixedGain
    (hGain : FixedTypeIIHeightGain) : RawTypeIILittleO
```

All interface fields except `signed_height_gain` are now proved for this single fixed
witness: `witness_pairing` reduces to `fixedTypeIISignedPairing N = rawTypeII N` on even
targets, and the height budget is `fixedTypeIIHeight_budget`.

The remaining theorem `FixedTypeIIHeightGain` is therefore exactly the open analytic–geometric
input in fixed-witness form.  Proving it is equivalent to forcing the linear-height scale
`e*N` from a large signed Type-II pairing even though the fixed combined height is only
`O(log N)`; in this fixed-witness model it is the hard Type-II bound itself, not a missing
algebraic identity.

**Correction (M271):** the exact proposition `FixedTypeIIHeightGain` is false at `N=24`, so this
“open input” description is superseded.  The conditional constructors remain logically valid but
cannot be instantiated with this fixed height.

All declarations compile under Lean 4.36.0 and depend only on
`[propext, Classical.choice, Quot.sound]`.  No production module, trusted import list, or
platform catalogue was changed.

## Milestone 270: no single actual-incidence witness meets the present gain and degree budget

The fixed witness from M269 was checked specifically for the two requested properties:

1. a large signed pairing forces `e*N ≤ height` through an **actual** Frobenius incidence and its
   `p^r` multiplicity;
2. the same witness has a uniform `o(N)` height budget.

**No such witness is presently constructed, and the M262/M266 product-formula model rules it out.**
This isolates a structural gain/budget obstruction; M271 below separately proves that the exact
M269 `FixedTypeIIHeightGain` proposition is false.

### 270.1 What M267 and M269 do not supply

`combinedWeightedTypeIIHeight_positive_of_large_rawTypeII` and
`large_rawTypeII_imp_amplified_combinedWeightedTypeIIHeight` choose an arbitrary prime `p` and then
choose `r,k` large enough to make `r*log p` positive or large.  They do not require
`p = N-m*n`, do not evaluate `largeIntIncidenceTensor`, and do not use its nonzero `p^r`
divisibility certificate.  Their lower bounds are therefore parameter amplification, not actual
incidence multiplicity.

M269 then fixes `p=2, r=2` and proves the uniform `o(N)` budget for

```text
fixedTypeIICombinedRaw N = 2*log 2 + tropicalLogHeight (largeTypeIIWitness N)
                       ≤ 2*log 2 + 3*log(N+1).
```

This budget is genuine, but the fixed `2*log 2` term is not extracted from an incidence in the
signed Type-II pairing.  Thus M269 supplies property (2), not property (1).

### 270.2 Exact product-formula obstruction

Suppose an actual incidence certificate did supply the requested gain.  Write

```text
A = largeIntIncidenceTensor N p m n r x,
p = N-m*n,  A ≠ 0,  e*N ≤ r*log p.
```

The proved M262 theorem `padicLogHeight_le_intEntryArchHeight` gives

```text
e*N ≤ r*log p ≤ log |A|.
```

If the M266 degree-control budget bounds this same entry by `|A| ≤ B`, then necessarily

```text
e*N ≤ log B.
```

Consequently `log B` cannot be `o(N)` for the fixed `e>0`.  More precisely, if
`log |A| ≤ δ*N` with `δ<e` and `N>0`, the chain implies `e≤δ`, a contradiction.  Adding the
weighted tropical term does not repair this: the obstruction already concerns the non-Archimedean
summand and the same integral entry used by `combinedHeight_budget_of_degree_control`.

The new kernel-checked theorem is

```lean
actual_incidence_gain_budget_conflict :
  p.Prime → p = N-m*n → m*n ≤ N →
  largeIntIncidenceTensor N p m n r x ≠ 0 →
  0 < N →
  e*N ≤ padicLogHeight p r →
  intEntryArchHeight (largeIntIncidenceTensor N p m n r x) ≤ δ*N →
  δ < e → False
```

The full file compiles, and its audit is exactly `[propext, Classical.choice, Quot.sound]`.

### 270.3 Remaining possibility—and verdict

There is also an earlier, separate gap: a large signed sum gives a nonzero weighted term, but the
current file does not turn that term into a true-prime Frobenius incidence certificate (the Λ
support also contains prime powers).  Even granting such a certificate, §270.2 prevents the same
entry-level product-formula degree bound from supplying the requested sublinear budget.

A future construction therefore needs a genuinely different global degree law: the upper bound
must not be the Archimedean log-size of the same nonzero integer whose `p^r` divisibility supplies
the linear lower bound.  A Stepanov-style auxiliary-object degree bound, with an independent
nonvanishing statement, is the relevant shape.  Choosing larger `(p,r,k)`, retuning the tropical
weight, or fixing a singleton witness cannot evade the inequality above.

This is also the preprint's explicit warning in its “Creating multiplicity” discussion: merely
raising a determinant to the `m`th power multiplies both the local lower bound and `log|n|` (and
the degree) by `m`, leaving the normalized height unchanged.  The present `tensorPower`
construction is exactly that trivial amplification.  Genuine tagged-power/basis operations would
have to increase local multiplicity without multiplying the normalized global size, and would
still need a separate signed-pairing/nonvanishing bridge.

**Verdict:** no single witness satisfying both requested conditions exists in the current
M262–M269 model.  M269 remains a proved budget with no valid incidence gain; M267 is not an
actual-incidence gain.  M271 refutes the exact fixed-gain proposition.  No Type-II estimate is
claimed.

## Milestone 271: `FixedTypeIIHeightGain` is formally false at `N=24`

The independent M270 review produced a finite counterexample to the exact M269 gain condition.
A second certificate, chosen to use only `log 2`, was formalized in `atg_type_ii.lean`:

```lean
rawTypeII_twentyFour :
  rawTypeII 24 = -2 * (Real.log 2)^2

tensorMaxAbs_largeTypeIIWitness_twentyFour :
  tensorMaxAbs (largeTypeIIWitness 24) = (Real.log 2)^2

not_fixedTypeIIHeightGain : ¬ FixedTypeIIHeightGain
```

### 271.1 Exact finite computation

The cutoff is `⌊24^(1/5)⌋₊=1`.  Nonzero raw Type-II terms require `m,n<6`; after reducing the
finite grid to that range, only `(m,n)=(2,4)` and `(4,2)` survive.  Each has Möbius-tail coefficient
`-1` and contributes `-(log 2)^2`, proving the first identity.  The same computation proves that
the maximum absolute witness entry is `(log 2)^2`.

Consequently

```text
fixedTypeIICombinedRaw 24 = 2*log 2 + log((log 2)^2).
```

Take `e=1/32`, so `e*N=3/4`.  The rigorous Mathlib bounds

```text
0.6931471803 < log 2 < 0.6931471808
```

give both

```text
|rawTypeII 24| = 2*(log 2)^2 > 3/4,
(log 2)^2 < 1/2.
```

The second inequality implies `log((log 2)^2) < -log 2`, hence

```text
fixedTypeIIHeight 24 ≤ max 0 (2*log 2 + log((log 2)^2)) < 3/4.
```

(The proof applies `max_lt`, so no sign assumption on the raw combined height is needed.)  Thus the
premise of `FixedTypeIIHeightGain` holds at `N=24`, `e=1/32`, while its conclusion fails.

### 271.2 Consequences and scope

* `fixedTypeIISystem`, `atgTypeIIInterface_of_fixedGain`, and `rawTypeII_littleO_of_fixedGain`
  remain valid conditional declarations, but their `FixedTypeIIHeightGain` hypothesis is
  impossible.  They provide no usable Type-II proof.
* The M269 budget theorem is still correct; it is the proposed gain that is false.
* This finite counterexample is separate from M270's actual-incidence/product-formula obstruction.
* It does **not** refute the abstract `ATGTypeIIInterface` schema or every possible replacement
  height.  A different system would still need an actual signed incidence gain and an `o(N)`
  budget.

The full file compiles under Lean 4.36.0.  The audits of `rawTypeII_twentyFour`,
`tensorMaxAbs_largeTypeIIWitness_twentyFour`, and `not_fixedTypeIIHeightGain` each return exactly
`[propext, Classical.choice, Quot.sound]`.  No production module or platform catalogue changed.


## Milestone 272: Bombieri-style Frobenius auxiliary-power certificate for Type II

This milestone starts a construction outside the M270 same-entry product-formula
model.  It follows the four requirements stated for the next theorem, and mirrors the
separation of data and bound used by the ERH `Reflection/Mirror` template: a data
structure (`MirrorData` there), a signed functional bound (`MirrorBound` / `Gain` there),
and a downstream theorem consuming the bound.

### 272.1 Frobenius `r`-th power and local multiplicity

The file now defines the pointwise power tensor and the Frobenius congruence at an
auxiliary prime `q`:

```lean
def pointwisePowerTensor {X : Type} (B : X → ℤ) (r : ℕ) : X → ℤ :=
  fun x => (B x) ^ r

def IsPointwiseRthPower {X : Type} (A : X → ℤ) (r : ℕ) : Prop :=
  ∃ B : X → ℤ, A = pointwisePowerTensor B r
```

The key arithmetic facts proved are:

```lean
pointwisePowerTensor_dvd_pow :
  (p : ℤ) ∣ B x → ((p : ℤ) ^ r) ∣ pointwisePowerTensor B r x

zmod_pow_prime_pow_eq_self :
  q.Prime → 1 ≤ k → (z : ZMod q) → z ^ (q ^ k) = z

zmod_sum_pow_prime_pow_eq_sum :
  q.Prime → (∑ i ∈ s, f i) ^ (q ^ k) = ∑ i ∈ s, (f i) ^ (q ^ k)
```

Thus if the exponent is a positive power of the fixed auxiliary prime `q`, the
auxiliary object is already an `r`-th power and local multiplicity `r` at a prime
dividing the base entry costs no normalized tensor degree.  The certificate
projections are:

```lean
bombieriCertificate_localMultiplicity :
  (p : ℤ) ∣ C.baseTensor x → ((p : ℤ) ^ C.exponent) ∣ C.auxTensor x

bombieriCertificate_residueCongruence :
  ((C.baseTensor x ^ C.exponent : ℤ) : ZMod C.auxPrime) =
    (C.baseTensor x : ZMod C.auxPrime)
```

### 272.2 Independent degree measure

`BombieriTypeIICertificate N` carries a separate real field

```lean
independentDegree : ℝ
independentDegree_nonneg : 0 ≤ independentDegree
```

It is intentionally **not** `intEntryArchHeight` or `log |C.auxTensor x|` of the same
integral entry.  The interface budget therefore applies to `independentDegree`, not to
the Archimedean log-size used in M270.  This is the precise structural escape from
`actual_incidence_gain_budget_conflict`; it does not assert that any specific
independent degree law has yet been proved for the Goldbach tensor.

### 272.3 Rank increase after fixing auxiliary residues

The residual rank-jump mechanism is formalized concretely.  For a fixed residue `c`
modulo an auxiliary prime `q`, define the lifted rows

```lean
def fixedResidueRow (q : ℕ) (c : ℤ) (v : Fin q) : ℤ :=
  (q : ℤ) * (v.val : ℤ) + c
```

All rows are congruent to `c` modulo `q`.  The Vandermonde determinant over `ℚ` is
nonzero while the reduced determinant modulo `q` vanishes:

```lean
fixedResidueVandermonde_det_ne_zero :
  q.Prime → (Matrix.vandermonde (fun v : Fin q =>
    ((fixedResidueRow q c v : ℤ) : ℚ))).det ≠ 0

fixedResidueVandermonde_det_eq_zero_mod_aux :
  q.Prime → (Matrix.vandermonde (fun v : Fin q =>
    ((fixedResidueRow q c v : ℤ) : ZMod q))).det = 0

fixedResidue_rankJump :
  q.Prime → (det_ℚ ≠ 0) ∧ (det_ZModq = 0)
```

This is the Goldbach version of the Bombieri/ERH rank-increase nonvanishing pattern:
fixing the auxiliary residue retains full rank over the characteristic-zero side while
the auxiliary reduction collapses rank.  The certificate records the corresponding
integer rank slots `rankModAux < rankIntegral`; the Goldbach-specific rows and
residue constraints have not yet been constructed.

### 272.4 Signed pairing bridge and downstream theorem

Each certificate supplies a signed functional on the auxiliary integral tensor:

```lean
signedPairing : (Fin (N + 1) × Fin (N + 1) → ℤ) → ℝ

noncomputable def BombieriTypeIICertificate.signedValue (C) : ℝ :=
  C.signedPairing C.auxTensor
```

The required gain theorem for one certificate is isolated as

```lean
def BombieriTypeIIGain (N : ℕ) (C : BombieriTypeIICertificate N) : Prop :=
  ∀ ε > 0, Even N →
    ε * N ≤ |C.signedValue| → ε * N ≤ C.independentDegree
```

and the global interface packages certificates, gain, bridge, and budget:

```lean
structure BombieriTypeIIInterface where
  certificate : ∀ N, BombieriTypeIICertificate N
  gain : ∀ N, BombieriTypeIIGain N (certificate N)
  signed_pairing_bridge : ∀ N, Even N →
    (certificate N).signedValue = rawTypeII N
  degree_budget : ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, Even N →
    (certificate N).independentDegree ≤ ε * N
```

The kernel-checked downstream consequence is

```lean
theorem rawTypeII_littleO_of_bombieriInterface
    (I : BombieriTypeIIInterface) : RawTypeIILittleO
```

using the same `ε/2` budget argument as `rawTypeII_of_atgInterface`, but now with the
gain and budget living on different objects (`signedValue` of the Frobenius-power
auxiliary tensor versus the independent degree field).

### 272.5 Status of the four missing Goldbach inputs

What is now formalized:

* Frobenius-power local multiplicity and residue preservation at an auxiliary prime;
* the independent-degree interface field and its `o(N)` budget role;
* a concrete fixed-residue Vandermonde rank-jump model;
* the signed pairing bridge position and the conditional `RawTypeIILittleO` theorem.

What is still open (the actual research theorem, not hidden in the definitions):

* constructing the Goldbach Frobenius auxiliary tensor and its base tensor;
* proving the Goldbach-specific independent degree bound `o(N)`;
* proving that fixing the Goldbach auxiliary residues retains rank/nonvanishing;
* proving `BombieriTypeIIGain` and the signed pairing identity
  `signedValue = rawTypeII N` for that construction.

The new interface is not refuted by M271's `N=24` counterexample because the failed
fixed height has been replaced by an independent certificate degree; no claim is made
that a certificate exists yet.  All new declarations compile under Lean 4.36.0 and use
only the standard axioms `[propext, Classical.choice, Quot.sound]`.  No production
module, trusted import list, or platform catalogue was changed.


## Milestone 273: first concrete Goldbach Frobenius base and auxiliary tensors

This milestone fills the first slot of the M272 Bombieri certificate with a concrete
Goldbach construction: evaluate the integer Frobenius incidence polynomial at the fixed
point `z = 2`, then pass to a `q^k`-th power where `q` is the fixed auxiliary prime.

### 273.1 Definitions

The base evaluation and grid tensor are

```lean
def goldbachBaseTensorAt (N m n : ℕ) : ℤ :=
  intIncidenceTensor N (N - m * n) m n 2
  -- = 2^(m*n + 1) - 2^N

def goldbachBaseTensor (N : ℕ) :
    Fin (N + 1) × Fin (N + 1) → ℤ :=
  fun x => goldbachBaseTensorAt N x.1.val x.2.val
```

For an auxiliary prime `q` and exponent `q^k` (`k ≥ 1`), the auxiliary tensor is

```lean
def goldbachAuxTensor (N q k : ℕ) :
    Fin (N + 1) × Fin (N + 1) → ℤ :=
  pointwisePowerTensor (goldbachBaseTensor N) (q ^ k)
```

so

```lean
goldbachAuxTensor_apply :
  goldbachAuxTensor N q k x = (goldbachBaseTensor N x) ^ (q ^ k)
```

and it is already an exact pointwise `q^k`-th power:

```lean
goldbachAuxTensor_isPointwiseRthPower (N q k) :
  IsPointwiseRthPower (goldbachAuxTensor N q k) (q ^ k)
```

### 273.2 Local divisibility including the prime-power support

The earlier prime-incidence theorem was extended to prime powers, because
`vonMangoldt (N - m*n)` is supported on prime powers `p^a`:

```lean
intIncidenceTensor_dvd_of_primePower :
  p.Prime → 1 ≤ a → p^a = N - m*n → m*n ≤ N → z : ℤ →
    (p : ℤ) ∣ intIncidenceTensor N p m n z
```

The proof rewrites `N = m*n + p^a` and uses the already proved Frobenius congruence
`z^(p^a) = z` in `ZMod p`.  Consequently the base and auxiliary tensors satisfy

```lean
goldbachBaseTensorAt_dvd_of_incidence     -- p = N - m*n
goldbachBaseTensorAt_dvd_of_primePower    -- p^a = N - m*n
goldbachBaseTensor_dvd_of_incidence
goldbachBaseTensor_dvd_of_primePower
goldbachAuxTensor_dvd_pow_of_incidence    -- p^(q^k) divides auxiliary entry
goldbachAuxTensor_dvd_pow_of_primePower   -- p^(q^k) divides auxiliary entry
```

Thus the auxiliary tensor carries the local multiplicity `q^k` at the prime `p`
supporting the target `N - m*n`, without taking a tensor power of the same entry.

It also preserves the base residue modulo the auxiliary prime:

```lean
goldbachAuxTensor_residueCongruence :
  q.Prime → 1 ≤ k →
    ((goldbachAuxTensor N q k x : ℤ) : ZMod q) =
      (goldbachBaseTensor N x : ZMod q)
```

### 273.3 Check at `N = 24`

The M271 raw Type-II value at `N = 24` is supported on `(m,n) = (2,4)` and `(4,2)`,
where `N - m*n = 16 = 2^4`.  The new prime-power route covers this case:

```lean
goldbachBaseTensorAt_twentyFour_two_four :
  (2 : ℤ) ∣ goldbachBaseTensorAt 24 2 4

goldbachAuxTensor_twentyFour_two_four_dvd_pow (q k : ℕ) :
  ((2 : ℤ) ^ (q ^ k)) ∣
    goldbachAuxTensor 24 q k ((2, 4) : Fin 25 × Fin 25)
```

### 273.4 Plugging into the M272 certificate schema

The concrete pair is inserted into the Bombieri certificate by

```lean
def goldbachFrobeniusCertificate
    (N q k : ℕ) (hq : q.Prime) (hk : 1 ≤ k)
    (independentDegree : ℝ) (hdegree : 0 ≤ independentDegree)
    (rankModAux rankIntegral : ℕ) (hrank : rankModAux < rankIntegral)
    (signedPairing : (Fin (N + 1) × Fin (N + 1) → ℤ) → ℝ) :
    BombieriTypeIICertificate N
```

so the Frobenius power, base tensor, auxiliary tensor, residue behavior, and
prime-power local multiplicity are fixed concretely; only the independent degree law,
rank slots, and signed pairing are still explicit parameters.

### 273.5 Honest limitations and next steps

This is a first algebraic skeleton, not yet the full ERH/Bombieri digit construction:

* The evaluation point is fixed at `z = 2`. Divisibility by `p` is one-way: extra
  primes can divide `2^(N-mn-1) - 1` even when `N - m*n` is not a prime power, so
  local divisibility alone does not characterize the `vonMangoldt` support.
* The naive polynomial degree of `z^(m*n+1) - z^N` is `N`, not `o(N)`.  An independent
  `o(N)` degree budget has not been supplied.
* The rank slots `rankModAux < rankIntegral` are still parameterized rather than built
  from Goldbach rows/residues, and `signedPairing` is still a parameter rather than a
  kernel-checked functional whose value equals `rawTypeII N`.

The next construction step is therefore to combine this Frobenius base with a
digit-lift/Vandermonde row system (the fixed-residue rank-jump model of M272.3) so that
the `rankModAux/rankIntegral` slots and the independent degree bound become actual
Goldbach objects.

All new declarations compile under Lean 4.36.0 with standard axioms only.  No
production module, trusted import list, or platform catalogue was changed.


## Milestone 274: Goldbach-specific independent support degree and its `o(N)` bound

This milestone supplies a genuinely Goldbach-specific independent degree law for the
Type-II block: the largest coordinate allowed by the cutoff constraints
`m, n > U_N`, `2mn < N`, where `U_N = floor(N^(1/5))`.

### 274.1 Definitions and coordinate bound

The named cutoff, support predicate, and support degree are

```lean
def goldbachCutoff (N : ℕ) : ℕ :=
  ⌊(N : ℝ) ^ (1 / 5 : ℝ)⌋₊

def goldbachTypeIISupport (N m n : ℕ) : Prop :=
  goldbachCutoff N < m ∧ goldbachCutoff N < n ∧ 2 * (m * n) < N

noncomputable def goldbachSupportDegree (N : ℕ) : ℝ :=
  (N : ℝ) / ((goldbachCutoff N : ℝ) + 1)
```

In the support, `n ≥ U_N + 1` and `m * n < N`, so

```lean
goldbachTypeIISupport_coord_le :
  goldbachTypeIISupport N m n →
    (m : ℝ) ≤ goldbachSupportDegree N ∧
      (n : ℝ) ≤ goldbachSupportDegree N
```

Thus `goldbachSupportDegree N ~ N^(4/5)` is an independent coordinate/degree
bound, not the Archimedean log-size of the same integer entry.  In particular it
avoids the M270 same-entry product-formula obstruction.

### 274.2 The `o(N)` budget

The cutoff grows unboundedly:

```lean
exists_goldbachCutoff_ge (M : ℕ) :
  ∃ N₀, ∀ N ≥ N₀, M ≤ goldbachCutoff N
```

using `N₀ = M^5` and `((M^5))^(1/5) = M`.  Therefore

```lean
goldbachSupportDegree_littleO :
  ∀ e > 0, ∃ N₀, ∀ N ≥ N₀,
    goldbachSupportDegree N ≤ e * N
```

This is the requested Goldbach-specific independent degree bound `o(N)`.  The
proof divides by `N` and chooses `U_N + 1 > 1/e`.

### 274.3 Type-II-filtered Frobenius tensors and certificate wiring

The M273 tensors are now zeroed outside the Type-II support:

```lean
noncomputable def goldbachTypeIIBaseTensorAt (N m n : ℕ) : ℤ :=
  if goldbachTypeIISupport N m n then goldbachBaseTensorAt N m n else 0

noncomputable def goldbachTypeIIBaseTensor (N : ℕ) :
    Fin (N + 1) × Fin (N + 1) → ℤ

noncomputable def goldbachTypeIIAuxTensor (N q k : ℕ) :
    Fin (N + 1) × Fin (N + 1) → ℤ :=
  pointwisePowerTensor (goldbachTypeIIBaseTensor N) (q ^ k)
```

Nonzero entries satisfy the support-degree bound:

```lean
goldbachTypeIIBaseTensor_support_coord_le :
  goldbachTypeIIBaseTensor N x ≠ 0 →
    x.1.val ≤ goldbachSupportDegree N ∧
      x.2.val ≤ goldbachSupportDegree N
```

The Frobenius properties survive filtering:

```lean
goldbachTypeIIAuxTensor_isPointwiseRthPower
goldbachTypeIIBaseTensorAt_dvd_of_incidence
goldbachTypeIIBaseTensorAt_dvd_of_primePower
goldbachTypeIIBaseTensor_dvd_of_primePower
goldbachTypeIIAuxTensor_dvd_pow_of_primePower
goldbachTypeIIAuxTensor_residueCongruence
```

Finally, the certificate constructor now feeds the proved support degree directly into
the M272 independent-degree slot:

```lean
noncomputable def goldbachTypeIIFrobeniusCertificate
    (N q k : ℕ) (hq : q.Prime) (hk : 1 ≤ k)
    (rankModAux rankIntegral : ℕ) (hrank : rankModAux < rankIntegral)
    (signedPairing : (Fin (N + 1) × Fin (N + 1) → ℤ) → ℝ) :
    BombieriTypeIICertificate N
  -- independentDegree := goldbachSupportDegree N
  -- independentDegree_nonneg := goldbachSupportDegree_nonneg N
```

### 274.4 What remains open

The independent degree budget `o(N)` is now supplied and proved for the concrete
Type-II-filtered Frobenius tensors.  The following are still parameters/open:

* the rank-increase slots `rankModAux < rankIntegral` for the actual Goldbach rows;
* the signed pairing functional with `signedValue = rawTypeII N`;
* the gain theorem `BombieriTypeIIGain`: a large signed pairing must force
  `goldbachSupportDegree N` to reach the scale `εN`.

The support degree is `~N^(4/5) = o(N)`, so if the gain theorem is proved for this
same degree law, the `ε/2` versus `ε` comparison will close `RawTypeIILittleO`.
No claim of the gain theorem is made in this milestone.

All new declarations compile under Lean 4.36.0 with standard axioms only.  No
production module, trusted import list, or platform catalogue was changed.


## Milestone 275: rank retention after fixing Goldbach auxiliary residues

This milestone supplies the Goldbach-specific nonvanishing/rank-retention input left
open in M272 and M274.  The rows use the Goldbach Frobenius exponent `e = m*n + 1`
and are lifted from a fixed auxiliary residue `c` modulo the auxiliary prime `q`.

### 275.1 Lifted Goldbach rows and matrices

For `v ∈ Fin q`, define the lift and Goldbach power value

```lean
def goldbachResidueLift (q c v : ℕ) : ℤ :=
  (q : ℤ) * (v : ℤ) + (c : ℤ)

def goldbachResiduePowerValue (q c e v : ℕ) : ℤ :=
  (goldbachResidueLift q c v) ^ e
```

All `q` lifted integers are congruent to the fixed residue `c` modulo `q`.  Build
the Vandermonde matrices over `ℚ` and over `ZMod q`:

```lean
def goldbachResiduePowerMatrix (q c e : ℕ) :
    Matrix (Fin q) (Fin q) ℚ :=
  Matrix.vandermonde (fun v : Fin q =>
    ((goldbachResiduePowerValue q c e v.val : ℤ) : ℚ))

def goldbachResiduePowerMatrixMod (q c e : ℕ) :
    Matrix (Fin q) (Fin q) (ZMod q) :=
  Matrix.vandermonde (fun v : Fin q =>
    ((goldbachResiduePowerValue q c e v.val : ℤ) : ZMod q))
```

### 275.2 Rank retention and collapse

Fixing the auxiliary residue `c` retains full rank over `ℚ`:

```lean
goldbachResiduePowerMatrix_det_ne_zero :
  q.Prime → 0 < e →
    (goldbachResiduePowerMatrix q c e).det ≠ 0
```

The proof shows the lifted row values `q*v + c` are distinct nonnegative rationals;
their `e`-th powers are distinct because `e > 0`, so Vandermonde nonvanishing
(`Matrix.det_vandermonde_ne_zero_iff`) applies.

Modulo `q`, all lifts reduce to `c`, so all rows of the reduced matrix are equal:

```lean
goldbachResiduePowerMatrixMod_det_eq_zero :
  q.Prime →
    (goldbachResiduePowerMatrixMod q c e).det = 0
```

Combined:

```lean
goldbachFixedResidue_rankRetention :
  q.Prime → 0 < e →
    (goldbachResiduePowerMatrix q c e).det ≠ 0 ∧
      (goldbachResiduePowerMatrixMod q c e).det = 0
```

Specializing to the Goldbach Type-II Frobenius exponent `e = m*n + 1` gives

```lean
goldbachTypeIIResidue_rankRetention :
  q.Prime →
    (goldbachResiduePowerMatrix q c (m*n + 1)).det ≠ 0 ∧
      (goldbachResiduePowerMatrixMod q c (m*n + 1)).det = 0
```

### 275.3 Filling the certificate rank slots

The rank slots are fixed concretely as `q` retained rows over `ℚ` versus one
collapsed residue class modulo `q`:

```lean
def goldbachRankModAux : ℕ := 1
def goldbachRankIntegral (q : ℕ) : ℕ := q

goldbachRankSlots_increase :
  q.Prime → goldbachRankModAux < goldbachRankIntegral q
```

The updated constructor now fills both the independent degree slot (M274) and the
rank slots (M275):

```lean
noncomputable def goldbachTypeIIFrobeniusCertificateRanked
    (N q k : ℕ) (hq : q.Prime) (hk : 1 ≤ k)
    (signedPairing : (Fin (N + 1) × Fin (N + 1) → ℤ) → ℝ) :
    BombieriTypeIICertificate N
```

### 275.4 What remains open

* The signed pairing functional still has to be constructed so that
  `signedValue = rawTypeII N`.
* The gain theorem `BombieriTypeIIGain` still has to be proved: large signed
  pairing must force the independent support degree to reach scale `εN`.
* The rank-retention theorem is currently proved for each fixed Type-II pair
  `(m,n)` and fixed residue `c`; assembling it into a global placed tensor and the
  mirror-width estimate remains future work.

All new declarations compile under Lean 4.36.0 with standard axioms only.  No
production module, trusted import list, or platform catalogue was changed.


## Milestone 276: gain plus bridge is equivalent to the open Type-II estimate

The request to prove `BombieriTypeIIGain` together with
`signedValue = rawTypeII N` for the current certificate exposes an exact
circularity.  This milestone records it formally rather than hiding it behind a
definition.

### 276.1 The bridge can only be made definitional by a constant pairing

A constant functional can always be declared by

```lean
noncomputable def rawTypeIIConstantPairing (N : ℕ)
    (_T : Fin (N + 1) × Fin (N + 1) → ℤ) : ℝ :=
  rawTypeII N
```

and then the bridge is definitional.  But this pairing ignores the auxiliary tensor, so
all of the analytic content is forced into the gain theorem.  A nonconstant linear
functional extracting `rawTypeII N` from the concrete Frobenius tensor has not been
constructed.

### 276.2 Adjusted degree and gain

Enlarge the support degree by the actual raw Type-II size:

```lean
noncomputable def goldbachAdjustedDegree (N : ℕ) : ℝ :=
  max (goldbachSupportDegree N) |rawTypeII N|
```

If `RawTypeIILittleO` holds, then the adjusted degree also satisfies the `o(N)`
budget:

```lean
goldbachAdjustedDegree_budget :
  RawTypeIILittleO →
    ∀ e > 0, ∃ N₀, ∀ N ≥ N₀, Even N →
      goldbachAdjustedDegree N ≤ e * N
```

because both summands are eventually at most `(e/2) * N`.

For the constant pairing, the gain condition is immediate once the degree contains
`|rawTypeII N|`:

```lean
ε * N ≤ |rawTypeII N| → ε * N ≤ goldbachAdjustedDegree N
```

Consequently `RawTypeIILittleO` constructs a full `BombieriTypeIIInterface`:

```lean
noncomputable def bombieriInterface_of_rawTypeII
    (h : RawTypeIILittleO) : BombieriTypeIIInterface
```

using the concrete Type-II-filtered Frobenius tensor, the fixed-residue rank slots,
the constant bridge, and the adjusted degree.

### 276.3 Exact equivalence

Combining this with M272's downstream direction gives

```lean
theorem rawTypeIILittleO_iff_nonempty_bombieriInterface :
    RawTypeIILittleO ↔ Nonempty BombieriTypeIIInterface
```

Thus, for the current certificate model and the concrete Goldbach tensors, supplying
`BombieriTypeIIGain`, the bridge, and the `o(N)` budget is *equivalent* to proving the
original raw Type-II estimate `T_II(N) = o(N)`.

**Status:** the bridge is proved only for the definitional constant pairing; the
nonconstant linear bridge is still open.  `BombieriTypeIIGain` cannot be proved from
the local algebraic Frobenius, degree, and rank-retention results alone—proving it
would settle the open Type-II problem.  No Type-II estimate is claimed.

All new declarations compile under Lean 4.36.0 with standard axioms only.  No
production module, trusted import list, or platform catalogue was changed.


## Milestone 277: nonconstant linear pairing extracting `rawTypeII`

This milestone replaces the definitional constant pairing of M276 by a
nonconstant linear functional whose value on the concrete Frobenius auxiliary tensor
is exactly `rawTypeII N`.

### 277.1 Nonzero support and dual coefficients

Inside the Type-II support, `m*n + 1 < N`, so the base evaluation at `z = 2` is
nonzero:

```lean
goldbachBaseTensorAt_ne_zero_of_support :
  goldbachTypeIISupport N m n →
    goldbachBaseTensorAt N m n ≠ 0
```

Consequently any nonzero weighted Type-II witness term sits where the auxiliary
Frobenius tensor is nonzero:

```lean
largeTypeIIWitness_ne_zero_imp_auxTensor_ne_zero :
  q.Prime → largeTypeIIWitness N x ≠ 0 →
    goldbachTypeIIAuxTensor N q k x ≠ 0
```

Define the dual coefficients and linear pairing by

```lean
noncomputable def goldbachDualCoeff (N q k : ℕ)
    (x : Fin (N + 1) × Fin (N + 1)) : ℝ :=
  if goldbachTypeIIAuxTensor N q k x = 0 then 0
  else largeTypeIIWitness N x /
    (goldbachTypeIIAuxTensor N q k x : ℝ)

noncomputable def goldbachDualPairing (N q k : ℕ)
    (T : Fin (N + 1) × Fin (N + 1) → ℤ) : ℝ :=
  ∑ x, goldbachDualCoeff N q k x * (T x : ℝ)
```

### 277.2 Linearity and exact bridge

Linarity in the integral tensor argument is kernel-checked:

```lean
goldbachDualPairing_zero
goldbachDualPairing_add :
  L(T + S) = L(T) + L(S)

goldbachDualPairing_intSmul :
  L(c * T) = c * L(T)
```

The pairing extracts `rawTypeII N` exactly from the auxiliary Frobenius tensor:

```lean
theorem goldbachDualPairing_auxTensor
    {N q k : ℕ} (hq : q.Prime) :
    goldbachDualPairing N q k (goldbachTypeIIAuxTensor N q k) = rawTypeII N
```

The proof cancels the coefficient `largeTypeIIWitness N x / A_x` against `A_x`
for nonzero entries, and uses
`largeTypeIIWitness_ne_zero_imp_auxTensor_ne_zero` to show that a zero auxiliary
entry carries zero Type-II weight.

The pairing is genuinely nonconstant: at the M271 target `N = 24`,

```lean
goldbachDualPairing_twentyFour_nonconstant (q k : ℕ) (hq : q.Prime) :
  goldbachDualPairing 24 q k (goldbachTypeIIAuxTensor 24 q k) ≠
    goldbachDualPairing 24 q k (fun _ => 0)
```

because its value on the auxiliary tensor is `rawTypeII 24 = -2*(log 2)^2 ≠ 0`
and its value on the zero tensor is `0`.

### 277.3 Certificate and equivalence update

The dual pairing gives a full certificate with zero constant trick:

```lean
noncomputable def goldbachDualCertificate (N : ℕ) :
    BombieriTypeIICertificate N

theorem goldbachDualCertificate_signedValue (N : ℕ) :
    (goldbachDualCertificate N).signedValue = rawTypeII N
```

It carries:

* the Type-II-filtered Frobenius base/aux tensors (M273–M274);
* the proved independent support degree `N/(U_N+1) = o(N)` (M274);
* the fixed-residue rank slots `1 < q` (M275);
* the nonconstant linear dual pairing and exact bridge (M277).

Assuming `RawTypeIILittleO`, this builds a full interface:

```lean
noncomputable def bombieriInterface_of_rawTypeII_dual
    (h : RawTypeIILittleO) : BombieriTypeIIInterface
```

and the equivalence remains

```lean
rawTypeIILittleO_iff_nonempty_bombieriInterface_dual :
  RawTypeIILittleO ↔ Nonempty BombieriTypeIIInterface
```

### 277.4 Honest caveat and remaining gap

The dual pairing is witness-dependent: its coefficients use the actual auxiliary
tensor values `goldbachTypeIIAuxTensor N q k x` in the denominator (and reduce to
zero where the tensor vanishes).  It is therefore a legitimate nonconstant linear
functional for each fixed witness, but it is not yet an intrinsic dual tensor built
only from Möbius/von Mangoldt weights independently of the Frobenius tensor.

What is now closed: the bridge `signedValue = rawTypeII N` is proved for a
nonconstant linear pairing (not merely the constant functional).

What remains open: `BombieriTypeIIGain`.  As M276 showed, with the proved `o(N)`
degree budget and exact bridge, proving this gain is still equivalent to the open
raw Type-II estimate `T_II(N) = o(N)`.  No Type-II estimate is claimed.

All new declarations compile under Lean 4.36.0 with standard axioms only.  No
production module, trusted import list, or platform catalogue was changed.


## Milestone 278: structural independent degree (support coordinates + auxiliary residues)

M276 introduced an adjusted degree containing `|rawTypeII N|` only to expose the exact
logical equivalence.  This milestone replaces it in the structural certificate by a
degree that depends only on the auxiliary object and the Goldbach support cutoff,
never on `rawTypeII N`.

### 278.1 Definition

The structural degree is

```lean
noncomputable def goldbachStructuralDegree (N q : ℕ) : ℝ :=
  max (goldbachSupportDegree N) (q : ℝ)
```

where

```lean
goldbachSupportDegree N = N / (goldbachCutoff N + 1)
                         ~ N^(4/5).
```

The two summands are genuine structural quantities:

* `goldbachSupportDegree N` bounds the number of possible support coordinates
  `m` or `n` in the Type-II block;
* `q` is the number of auxiliary residue classes modulo the auxiliary prime `q`.

The auxiliary residue count is explicitly bounded:

```lean
goldbachResidueCount_le_structuralDegree (N q) :
  (q : ℝ) ≤ goldbachStructuralDegree N q
```

### 278.2 Coordinate bound for the actual auxiliary tensor

Previously the support-coordinate bound was proved for the base tensor.  It now
extends to every nonzero entry of the auxiliary Frobenius tensor:

```lean
goldbachTypeIIAuxTensor_support_coord_le :
  q.Prime →
    goldbachTypeIIAuxTensor N q k x ≠ 0 →
      x.1.val ≤ goldbachSupportDegree N ∧
        x.2.val ≤ goldbachSupportDegree N

goldbachTypeIIAuxTensor_structural_coord_le :
  q.Prime →
    goldbachTypeIIAuxTensor N q k x ≠ 0 →
      x.1.val ≤ goldbachStructuralDegree N q ∧
        x.2.val ≤ goldbachStructuralDegree N q
```

The proof uses that a nonzero auxiliary entry comes from a nonzero base entry
(because the Frobenius exponent `q^k` is positive), and the support coordinate
bound from M274.

### 278.3 Genuine `o(N)` reason

For any fixed number `q` of auxiliary residues,

```lean
goldbachStructuralDegree_littleO (q : ℕ) :
  ∀ e > 0, ∃ N₀, ∀ N ≥ N₀,
    goldbachStructuralDegree N q ≤ e * N
```

Proof:

* by M274, `goldbachSupportDegree N ≤ (e/2)*N` eventually because
  `N/(U_N+1) ~ N^(4/5) = o(N)`;
* the fixed constant `q` satisfies `q ≤ (e/2)*N` eventually;
* hence their maximum is at most `(e/2)*N ≤ e*N`.

There is no hidden dependence on `|rawTypeII N|` here.

### 278.4 Structural certificate and remaining gain

The structural certificate constructor is

```lean
noncomputable def goldbachTypeIIFrobeniusCertificateStructural
    (N q k : ℕ) (hq : q.Prime) (hk : 1 ≤ k)
    (signedPairing : (Fin (N + 1) × Fin (N + 1) → ℤ) → ℝ) :
    BombieriTypeIICertificate N
```

and with the nonconstant linear dual pairing of M277 and fixed `q = 2`, `k = 1`:

```lean
noncomputable def goldbachDualStructuralCertificate (N : ℕ) :
    BombieriTypeIICertificate N

goldbachDualStructuralCertificate_signedValue :
  (goldbachDualStructuralCertificate N).signedValue = rawTypeII N
```

The only remaining analytic input is the structural gain theorem:

```lean
theorem rawTypeII_littleO_of_structuralDualGain
    (hGain : ∀ N, BombieriTypeIIGain N (goldbachDualStructuralCertificate N)) :
    RawTypeIILittleO
```

**Qualification (M281):** “only remaining” refers to sufficiency for this fixed certificate, not to
equal difficulty.  The structural gain is equivalent to `|rawTypeII N|≤goldbachStructuralDegree N 2`,
a power-saving bound of order `N^(4/5)`, which is strictly stronger than `RawTypeIILittleO`.

### Scope note

`goldbachStructuralDegree` is an index/residue-count degree, not the naive
`z`-polynomial degree of `z^(m*n+1) - z^N`, which is still `N`.  A polynomial-degree
`o(N)` bound would require reducing the Frobenius polynomial or a digit-split row
system.  The structural degree proved here is nevertheless genuinely independent of
`rawTypeII` and is `o(N)` because the Type-II cutoff forces `m, n ≤ N/(U_N+1) = o(N)`
and the auxiliary residue count is fixed.

All new declarations compile under Lean 4.36.0 with standard axioms only.  No
production module, trusted import list, or platform catalogue was changed.


## Milestone 279: what local rank-jump can and cannot give for the gain

This milestone tests whether `BombieriTypeIIGain` can be pushed out of the current
fixed-residue rank-jump alone.  Two formal obstructions show that it cannot without
a new global coupling and a genuine degree reduction.

### 279.1 Local rank/degree data does not imply the gain

For an arbitrary signed pairing functional, all the local Frobenius, structural
degree, and rank-retention fields can hold while the gain fails.  This is formalized
as

```lean
theorem localData_not_imply_bombieriGain :
  ∃ (N : ℕ) (C : BombieriTypeIICertificate N),
    Even N ∧ ¬ BombieriTypeIIGain N C
```

Construction:

* use the structural degree `o(N)` bound with `e = 1/2` to choose an even `N`
  with `goldbachStructuralDegree N 2 ≤ N/2`;
* take the concrete certificate with `q = 2`, `k = 1`, valid rank slots, and the
  constant signed pairing `fun _ => (N : ℝ)`;
* then `signedValue = N`, so the gain premise at `ε = 1` is satisfied,
  but its conclusion `N ≤ goldbachStructuralDegree N 2 ≤ N/2` is false.

Thus `BombieriTypeIIGain` must come from a real coupling between the signed pairing
and nonvanishing, not from the local algebraic fields or from arbitrary linear
functionals.

### 279.2 The current rank-jump integer has linear log-size

For `q = 2`, `c = 0`, and exponent `e > 0`, the integer Vandermonde determinant of
the fixed-residue rank rows has the exact value

```lean
goldbachResiduePowerIntMatrix_two_zero_det :
  0 < e →
    (goldbachResiduePowerIntMatrix 2 0 e).det = (2 : ℤ) ^ e
```

so

```text
log |det| = e log 2.
```

For Type-II support pairs with exponent `e = m*n + 1`, `e` can be as large as
`Θ(N)` (for `m ≈ n ≈ sqrt(N)`, both well above `N^(1/5)`), so this determinant has
Archimedean log-size `Θ(N)`, not `o(N)`.  Using it as the global nonvanishing integer
would therefore reintroduce the M270 same-entry/product-formula scaling issue rather
than supply an `o(N)` independent degree.

### 279.3 Conclusion for the gain

The current local rank-retention result is genuine: fixing a residue retains `q`
independent rows over `ℚ` while collapsing modulo `q`.  But it has no inequality
coupling it to the signed raw Type-II sum, and its integer determinant is too large
(`exp(e)` with `e` linear in `N`).

To obtain `BombieriTypeIIGain` from nonvanishing, the next required object is a
**global coupling theorem** of one of these forms:

* a placed/global tensor functional `J` with a nonvanishing lower bound coupled to
  the signed pairing, together with a width/degree budget of `o(N)`;
* a digit-split / filtered-power reduction that produces an auxiliary integer with
  local multiplicity but only `o(N)` normalized polynomial/geometric degree;
* a global determinant/nonvanishing integer whose local prime multiplicities sum to
  the raw Type-II scale and whose independent height budget is genuinely `o(N)`.

None of these global couplings is currently proved.  In particular, `BombieriTypeIIGain`
remains open and cannot be obtained by inflating the structural degree or by local
rank-jump alone.

All new declarations compile under Lean 4.36.0 with standard axioms only.  No
production module, trusted import list, or platform catalogue was changed.

## Milestone 280: a kernel-checked upper bound for the ERH mirror reveal increment

The ERH `mirrorBound` inspection produced a new auxiliary theorem, now stored durably in the
native OpenAI source tree:

```text
openai/math/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/Upper.lean
```

### 280.1 The existing lower bound and the new upper bound

For `V=(-1,1)`, write the reveal-cost increment as

```text
Cₙ = J.center (baseView q n S K₁ ⊔ View.copy V permuted)
     - J.center (baseView q n S K₁).
```

The existing unconditional `Reflection.Mirror.mirrorBound` gives an eventual lower bound on `Cₙ`.
The new theorem in `Upper.lean` proves, for every `n` and with **no `MirrorData` hypothesis**,

```lean
mirror_reveal_center_le {q n : ℕ} [Fact q.Prime]
    (J : PlanePrice (trivAV (ZMod q))) (S K₁ : Finset Plane) :
    J.center (baseView q n S K₁ ⊔ View.copy !₂[-1,1] permuted) -
        J.center (baseView q n S K₁) ≤
      Flat.width {0, !₂[-1,1]} * (n * Real.log q)
```

The proof uses `Price.center_sup_le`, `Price.center_copies_range`, the range bound
`Nat.card (Set.range permuted) ≤ q^n`, and `Flat.width {0,V}=dist 0 V=√2`.  It is the ordinary
Reveal estimate: the width increment times the logarithm of the alphabet size.

Thus, with `I∞=(√2-1)/2`, the two-sided package has the form

```text
n*log q*(I∞ - 5/T) ≤ Cₙ ≤ √2*n*log q,
```

where the left inequality holds eventually by `mirrorBound`, and the right inequality holds for
all `n` by the new theorem.

### 280.2 Verification

The new file was built with the native OpenAI Lean 4.34.1 toolchain:

```text
lake build OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Upper
Build completed successfully (9144 jobs).
```

The axiom audits of both `mirrorBound` and `mirror_reveal_center_le` return exactly
`[propext, Classical.choice, Quot.sound]`.  This is a new auxiliary upper bound, not a claim that
the original `mirrorBound` already contained it.

### 280.3 Consequence for Goldbach: the upper bound is real, but its scale is insufficient

The lower and upper bounds both scale as `n*log q`.  If `n*log q=o(N)`, the mirror lower bound is
also `o(N)` and cannot certify an `e*N` gain.  If `n*log q≥e*N`, the generic upper bound is at
least linear in `N`, not `o(N)`.

Consequently this theorem does **not** instantiate M272–M279's independent `degree_budget`, and it
does not connect `goldbachSupportDegree` or `goldbachStructuralDegree` to the mirror increment.
It also does not remove M279's global-coupling obstruction.  A useful Goldbach upper bound must
come from a different arithmetic normalization: an independently proved `o(N)` degree/height law
for the same object whose signed mirror gain is at scale `e*N`.

The remaining question is therefore not whether any upper bound exists, but whether the Goldbach
auxiliary tensor has an arithmetic presentation whose upper cost is `o(N)` while its signed lower
gain remains linear in `N`.  The generic Mirror/Reveal estimates alone cannot supply that law.

The OpenAI artifact is native to Lean 4.34.1 and was not imported into the pinned Goldbach Lean
4.36.0 development.  No Goldbach production module, trusted import list, or platform catalogue was
changed.

## Milestone 281: the gain is exactly a size comparison—and the structural gain is power-saving

The proposed criticism of M278 is correct.  The gain predicate is not intrinsically geometric; at a
fixed positive even target it is exactly a pointwise comparison between signed value and degree.

### 281.1 General equivalence

For every `N>0`, `Even N`, and certificate `C`, `atg_type_ii.lean` now proves

```lean
bombieriTypeIIGain_iff_abs_signedValue_le_independentDegree :
  BombieriTypeIIGain N C ↔ |C.signedValue| ≤ C.independentDegree
```

For the forward direction, if `|C.signedValue|=0`, nonnegativity of the degree suffices.  Otherwise
choose `ε=|C.signedValue|/N`; the gain premise is an equality and its conclusion is exactly the
desired comparison.  The reverse direction is transitivity: `ε*N≤|V|` and `|V|≤D` imply `ε*N≤D`.
Equivalently, if `|V|>D`, any `D/N<ε≤|V|/N` makes the premise true and the conclusion false.

### 281.2 Structural-dual specialization

Using the exact M277 bridge, the file also proves

```lean
bombieriTypeIIGain_structuralDual_iff :
  0 < N → Even N →
    (BombieriTypeIIGain N (goldbachDualStructuralCertificate N) ↔
      |rawTypeII N| ≤ goldbachStructuralDegree N 2)
```

For fixed `q=2`,

```text
goldbachStructuralDegree N 2 = max (N/(floor(N^(1/5))+1)) 2 ∼ N^(4/5).
```

Thus the M278 structural gain is equivalent to an `N^(4/5)` power-saving estimate.  Such an estimate
implies `rawTypeII N=o(N)`, but the converse does not follow.  The remaining input is therefore
**strictly stronger than the original little-o target**, not merely another formulation of the same
strength.

This does not contradict M276's equivalence `RawTypeIILittleO ↔ Nonempty BombieriTypeIIInterface`:
M276 permits an adjusted degree containing `|rawTypeII N|`, whereas M278 fixes the independent
structural degree.  The accurate M278 statement is that gain is the only remaining *sufficient*
input for that particular certificate, not that it is equivalent in difficulty to the original
problem.

Both new theorems compile under Lean 4.36.0 and their axiom audits are exactly
`[propext, Classical.choice, Quot.sound]`.  M278 now carries an explicit qualification pointing to
this milestone.  No production module or platform catalogue changed.

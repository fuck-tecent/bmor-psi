# Wheel-floor cut `759995ea` — verified reduction + the one remaining analytic lemma

Task: **`L-goldbach-cut-759995ea2af944e177ace407`** (1141 pts, unclaimed at handoff).
Large-wheel half of the two-shift floor `L-goldbach-wheel-two-shift-floor`.

Status at handoff: **everything is proved except one named lemma, `minor_floor`.**
`proof.lean` compiles with exactly **one `sorry`** (line ~826). Filling that lemma closes the cut
*mechanically* — **but see §5: `minor_floor` is NOT established as a known theorem of GRH.** The
natural route (pointwise binary Hardy–Littlewood asymptotic under GRH) is a conjecture, so this cut
carries **mathematical risk**, not just formalization effort. Determine the status before committing.

---

## 1. The frozen statement

```
GRH →
∃ N₀, ∀ N W, N₀ ≤ N → Even N → 2 ≤ W → Even W → Squarefree W →
  W^12 ≤ N → (N:ℝ)^(1/24) ≤ W →
  (1/1000)·N·W·#U(W,N) ≤ φ(W)^2·(R(N) + R(N+W))
```

where
- `U(W,N) = {a < W : gcd(a,W)=1 ∧ gcd(N+W−a,W)=1}` (admissible residues),
- `R(n) = ∑_{p≤n} log p · log(n−p) · 1_{prime}(n−p)` (prime-log representation count),
- GRH is the zeros-on-line form, **discharged by `import Main`** (`LFunction_eq_zero_re`).

The large-wheel hypothesis `N^(1/24) ≤ W` is present in the statement but is **not used** by the
reduction below (the crude singular-series bound works for all wheels). It is kept only to match
the frozen statement.

## 2. Files

| File | Content | State |
|---|---|---|
| `proof.lean` | Full reduction + assembly; `wheel_large_floor` = frozen statement | compiles, **1 sorry** (`minor_floor`) |
| `minor_grh.lean` | Parseval foundations for the GRH minor-arc build | compiles, **0 sorry** |
| `statement.lean` | the frozen statement alone (reference) | compiles |

Compile (from the `goldback-wheel-floor` worktree):
```
cd lean
lake env lean ../research/wheel-floor/proof.lean       # ~6 s, 1 sorry warning
lake env lean ../research/wheel-floor/minor_grh.lean   # ~6 s, clean
```
`proof.lean` imports `Mathlib`, `Main`, and `Conjectures.Cuts.Task7d8c4c70f1744c13a4165978`
(the proved major-floor sibling). All are trusted / on `main`.

## 3. What is already proved (in `proof.lean`)

Write `X = N + W`, `S_X(t) = ∑_{k≤X} Λ(k)·e(kt)`, and
`major N = {t : ∃ q≤N^(1/10), a≤q, gcd(a,q)=1, |t−a/q| ≤ log⁴N/N}`.
Let `gcdFactor d = ∏_{p|d} p/(p−1)` and `δ = (1/144 − 1/1000)/2 ≈ 0.00297`.

1. **GRH discharge** — `have hGRH : DirichletGRH := LFunction_eq_zero_re` (from `Main`).
2. **`major_floor_144`** — `∃N₀, ∀N W …, (1/144)·N·gcdFactor(W.gcd N) ≤ Re ∫_{major N} S_X²·(e(−Nt)+e(−Xt))`.
   Ported from the proved sibling `Task7d8c4c70…` (its private `uniform_actual_model_error` +
   assembly are reproduced here so the constant `1/144` is explicit).
3. **`full_circle_identity`** — `∫₀¹ S_X²·(e(−Nt)+e(−Xt)) = r₂(N)+r₂(X)` (Λ-weighted counts, orthogonality).
4. **`major_minor_sum`** — `∫_{major} + ∫_{minor} = ∫₀¹`.
5. **`r2_sub_R_le_psi_theta`** — `r₂(X,m) − R(m) ≤ 2(log m+1)(ψ(m)−θ(m))` (prime-power correction).
6. **`correction_budget`** — `∃N₂, …, (r₂(X,N)−R(N)) + (r₂(X,X)−R(X)) ≤ δ·N`
   (uses `Chebyshev.psi_sub_theta_le_mul_sqrt` + eventual `log` absorption).
7. **`card_U_le_prod`** — `#U(W,n) ≤ ∏_{p|W}(p−1−if p|n then 0 else 1)` (CRT injection).
8. **`wheel_product_bound`** — `W·#U(W,n) ≤ φ(W)²·gcdFactor(W.gcd n)`.
9. **`main_theorem`** — assembly: from (2),(6),(8) and `minor_floor` it derives the target inequality.
10. **`wheel_large_floor`** — the frozen statement, closed by `defeq` from `main_theorem`.

The arithmetic margin: `1/144 ≈ 0.00694 > 1/1000 = 0.001`; `δ` is half the gap. The `φ²` factors
cancel in the assembly; `gcdFactor ≥ 1` (`gcdFactor_one_le`).

## 4. The ONE remaining lemma

```lean
theorem minor_floor :
    ∃ N₁ : ℕ, ∀ N W : ℕ, N₁ ≤ N → Even N → 2 ≤ W → Even W → Squarefree W → W ^ 12 ≤ N →
      -δ * (N : ℝ) ≤
        (∫ t in (0:ℝ)..1, (major N)ᶜ.indicator
          (fun t => S_X t ^ 2 * (e (-(N:ℝ)*t) + e (-(X:ℝ)*t))) t).re
```
(`S_X`, `e`, `major` are the local definitions in `proof.lean`; `X = N+W`.)

This is a **one-sided, pointwise, fixed-region, tight** minor-arc bound for the **two-shift** form.
It is the GRH minor-arc cancellation, i.e. the statement that the minor-arc contribution to
`r₂(N)+r₂(X)` is `o(N)`.

## 5. Why it is hard (the confirmed obstacle) — and the MATHEMATICAL STATUS

- The minor region is almost the whole circle (major measure `~N^{−4/5}·log⁴N`).
- By Parseval, `∫₀¹|S_X|² = ∑Λ² ~ N·log N`, and the major arcs capture only `~N·log Q` of it.
  Hence `∫_{minor}|S_X|² ~ N·log N`.
- Therefore the absolute bound `|∫_{minor} S_X²·(…)| ≤ 2∫_{minor}|S_X|² ~ N·log N` is **far larger**
  than `δ·N`. **No sup-bound or L²-absolute route can close this.** Cancellation is essential.

### ⚠️ Mathematical status — NOT a known theorem of GRH (corrected)

An earlier version of this README claimed the remaining work was "settled mathematics / effort-only".
**That was wrong and is retracted.** The natural route — prove the pointwise binary asymptotic
`r₂(m) = 𝔖(m)·m + o(m)` for every sufficiently large even `m` under GRH — is the **binary
Hardy–Littlewood asymptotic**, which is a **conjecture**, NOT a consequence of GRH.

What GRH actually gives (cf. Bhowmik–Grimmelt, *The exceptional set of the Goldbach problem*):
- **Almost-all**: the exceptional set `E(X) ≪ X^{1/2+ε}` (their Theorem 3.1).
- The **all-even pointwise asymptotic** is stated as **Conjecture 2.1**, i.e. open under GRH.

This is consistent with the available tool `AdaptiveMinorNegativeTail` being an **almost-all**
statement (exceptional set `≤ X^{4/7}`), not a pointwise one.

**Nuance:** the present two-shift cut is *weaker* than the full asymptotic, so it is not automatically
open in the same sense. **But this reduction has NOT exhibited a known theorem to formalize.** The
`minor_floor` lemma may itself be open, or may require a new argument. Treat this as carrying
**mathematical risk**, not merely formalization effort. Before investing in a full proof, establish
whether the exact two-shift statement (or the `minor_floor` bound) is a known consequence of GRH or
is itself open.

## 6. Available trusted engines (importable) and what they do / do not give

All on `main` and in `verified-imports.json`:

| Module | Gives | Does NOT give |
|---|---|---|
| `GrhProgressionError` | `|ψ(X;q,a)−X/φ| ≤ C√X·log²(2qX)`, uniform `q` | minor-arc cancellation |
| `GrhWindowsClassEnergy` | `∑_{a coprime q}(A(q,a,X)−X/φ)² ≤ C·q·X·log⁴` (encapsulates the progression bound) | minor-arc cancellation |
| `GrhWindowsMajorPhase` | arc approx `‖S_X(a/q+t)−(c_q/φ)V_X(t)‖ ≤ C·q·√X·log²·(1+X|t|)` | minor-arc cancellation |
| `AnalyticLargeSieve` | `∑_{q≤Q}∑_a|S(a/q)|² ≤ (πN+Q²)∑|c|²` (Mathlib-only) | minor-arc cancellation |
| `ArcMajorFloor` | major-arc kernel / prefix / model machinery | minor-arc cancellation |
| `Task7d8c4c70…` | the `1/144` major floor (already used) | minor-arc cancellation |

**Import conflict:** `GrhProgressionError` and `GrhWindowsClassEnergy` both define
`Goldbach.principalFlag` — you cannot import both. Use `GrhWindowsClassEnergy` (it re-derives the
progression bound internally) or `GrhProgressionError` alone.

Near-miss tools (do NOT directly apply):
- `AdaptiveMinorNegativeTail` — minor lower bound, but **almost-all** `n` (exceptional set `≤X^{4/7}`),
  **self-form** `S_n²e(−nt)`, **adaptive** radii, **loose** `−(3/4)n`. Our cut needs pointwise / two-shift /
  fixed-region / tight `−δN`.
- `FrontierGrhDeepEquivalence`, `MinorBilinearSupport` — decompose the **self-form** b1-b1 minor integral;
  they shift the difficulty to other unproved inputs, not our two-shift case.

## 7. Route considerations (NOT a known proof — see §5 status)

Goal: `Re ∫_{minor} S_X²·(e(−Nt)+e(−Xt)) ≥ −δ·N`.

Equivalently (via `full_circle_identity` + `major_minor_sum`):
`∫_{major} S_X²·(…) ≤ r₂(N)+r₂(X) + δ·N`.

**Caution:** the "obvious" route below is NOT a known theorem under GRH — do not treat it as
effort-only formalization. First determine the mathematical status of the exact statement.

1. **Status check first.** Determine whether the exact two-shift lower bound (or `minor_floor`) is a
   known consequence of GRH, or is itself open. The full pointwise binary asymptotic is a conjecture
   under GRH (§5); the cut is weaker, but no known proof has been exhibited here. Consult the
   exceptional-set literature (Bhowmik–Grimmelt) and any two-shift / shifted-Goldbach results.
2. **If a known route exists**, it would likely combine: a major-arc main term + *upper* bound
   (extend the sibling's lower-bound model computation), a representation asymptotic or a direct
   minor-arc `o(N)` estimate from `GrhProgressionError` / `GrhWindowsClassEnergy` + `AnalyticLargeSieve`.
   Note the pointwise minor-arc `o(N)` is exactly the conjectural step.
3. **If it is open**, this cut is a research problem, not a formalization task — do not commit to
   closing it as "effort-only".
4. Only once a genuine proof of `minor_floor` is in hand: replace the `sorry`, recompile `proof.lean`
   (0 sorry / 0 error), and `wheel_large_floor` closes.

Foundations already available in `minor_grh.lean` (all proved): phase algebra `E_add/E_neg/E_zero`,
integer-mode orthogonality `integral_E_int`, and **Parseval** `parseval_Ssum : ∫₀¹‖S_X‖² = ∑Λ²`.
These are unconditional and reusable regardless of how the status question resolves.

## 8. Submission checklist (once `minor_floor` is filled)

- The proof PR adds exactly ONE file: `lean/Conjectures/Cuts/Task759995ea2af944e177ace407.lean`,
  containing the frozen statement + proof (copy the final `wheel_large_floor` theorem, renamed to the
  module name `Conjectures.Cuts.Task759995ea2af944e177ace407`).
- Imports: `Mathlib`, `Main`, plus the trusted engines used (≤16 community deps). Inline any helper
  lemmas needed so the file is self-contained apart from those imports.
- File ≤ 2 MiB (current scaffolding ~47 KB; ample headroom — the b1-b1 port is ~580 KB).
- No `sorry`/`admit`; axioms only `propext, Classical.choice, Quot.sound`.
- Verify with `python tools/check_goldbach_tool.py` and the skill's `verify_tool.py --smoke`.
- Claim under `fuck-tecent`, push branch, open PR, `/goldbach-check`.

## 9. Provenance / locations

- Worktree: `~/github.com/fuck-tencent/goldback-wheel-floor`, branch `research/wheel-floor`.
- Scratch originals: `~/github.com/fuck-tencent/goldback-wheel-floor-dev/` (not under git).
- Major-floor sibling source: `lean/Conjectures/Cuts/Task7d8c4c70f1744c13a4165978.lean`.
- Related tool note: `research/notes/goldbach-import-tools-2026-11-29.md` (the 23-module tool library).

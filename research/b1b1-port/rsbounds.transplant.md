# RSBounds → current Mathlib transplant — handoff brief

**Objective:** Port the `RSBounds` development (Ramaré Möbius certificate machinery) from its
pinned Mathlib `56a00585` to the repo's pinned Mathlib `fc4f59e5`, so it compiles clean and
axiom-free. End goal: a verified, reusable **Ramaré bound** that can be proposed to the repo
owner for the trusted snapshot, which then discharges the `CoprimeMoebiusLogBound` premise of
the b1-b1 dossier (`research/b1b1-port/b1b1_port.lean`, milestone M216 `FinalChain`).

**Status when this brief was written:** the port is *not* done. A full build was attempted and
hits **~49–52 Mathlib-API-drift errors**. The gap is small (835 commits, ~1 month), so this is a
tractable port, not a fundamental incompatibility. Another session should execute it.

---

## 1. Why this matters (context)

- b1-b1 (`L-goldbach-frontier-type2-b1-b1`) is reduced by dossier M216 to
  `FinalChain.evenSmall_deepIntegral_of_coprimeMoebiusLogBound (h : CoprimeMoebiusLogBound) (hlarge) (hmain)`.
- `CoprimeMoebiusLogBound` is a quantitative coprime Möbius harmonic bound. The only known
  formalization of a strong enough bound is the **Ramaré certificate** in `RSBounds` /
  `MoebiusCert` (Helfgott's ternary-Goldbach machinery).
- That chain is currently unusable for three independent reasons:
  1. **Not trusted** — absent from `https://www.goldbach.tech/verified-imports.json`
     (zero `Migrated.*` modules are trusted).
  2. **Too large to inline** — `MoebiusCert` alone is ~1.33 MiB; the b1-b1 dossier is already
     ~1.42 MiB; combined exceeds the 2 MiB single-file proof-PR cap.
  3. **Does not build** against the repo's pinned Mathlib (this brief's target problem).
- Fixing (3) is a prerequisite to even *propose* fixing (1). (2) is solved only if the owner
  opens RSBounds as a trusted import (GRH-style exemption), not by inlining.

**No direct points** are awarded for import/dependency work (see CONTRIBUTING.md). The payoff is
a reusable trusted tool + enabling the b1-b1 proof. Do not expect points for the port itself.

---

## 2. Version & commit facts (verified)

| Item | Value |
|---|---|
| Repo pinned Lean toolchain | `leanprover/lean4:v4.36.0` |
| Repo pinned Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (2026-11-16) |
| RSBounds' own Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` (2026-10-13) |
| Relationship | `56a00585` is a **direct ancestor** of `fc4f59e5` |
| Drift distance | **835 commits** (`git rev-list --count 56a00585..fc4f59e5`) |
| RSBounds source repo | `https://github.com/Garald1/RSBounds` |
| RSBounds checked-out rev | `82d7a55f02e52cd071cd8ed800cc889a23ad3e61` |
| RSBounds total size | ~127,867 lines (incl. `vendor/rh100`, Helfgott appendices) |
| MoebiusCert certificate | ~24,474 lines / ~1.33 MiB |

The drift is ~1 month of Mathlib. Errors are API renames / tactic / typeclass changes, plus a few
recursion-depth issues. Use `git log 56a00585..fc4f59e5 -- <path>` in the Mathlib checkout to find
renames affecting each failing file.

---

## 3. Locations & projects

All paths relative to the repo root (`goldback-vinogradov/`), under `lean/`:

| Path | Role |
|---|---|
| `Migrated/calr3/ternary-goldbach/.lake/packages/RSBounds/` | **the source to port** (gitignored lake dep) |
| `Migrated/calr3/ternary-goldbach/.lake/packages/RSBounds/RSBounds/Moebius003/` | Ramaré-from-FiniteRH path |
| `Migrated/calr3/ternary-goldbach/.lake/packages/RSBounds/MoebiusCert*` | kernel-checked certificate tables (build OK) |
| `Migrated/calr3/ternary-goldbach/TernaryGoldbach/Prelim/LiouvilleBound.lean` | `abs_sum_moebius_div_coprime_le_log` (the target bound) |
| `Migrated/Adapter/` | lake project wiring GRH + TernaryGoldbach + RSBounds; **build here** |
| `Migrated/Adapter/GRH.lean` | `finiteRH_of_grh`, `finiteRH_rs75`, `plattGRH_of_grh` |
| `Migrated/lsernau/grh-lean/grh_show_term/` | proven GRH (`Main`), importable |
| `research/b1b1-port/b1b1_port.lean` | b1-b1 dossier (defines `CoprimeMoebiusLogBound`) |

**Adapter lakefile** (`Migrated/Adapter/lakefile.toml`) requires mathlib @ `fc4f59e5`, and path-requires
`GRH`, `TernaryGoldbach`, `RSBounds`, `BuchstabSwitchingK2`. `packagesDir = "../../.lake/packages"`
(shares the main `lean/.lake/packages`). Mathlib cache already present (9117 files).

### CRITICAL GOTCHA — RSBounds is gitignored
`lean/Migrated/calr3/ternary-goldbach/.lake/packages/RSBounds` is a **lake dependency, gitignored**
in the main repo (`git check-ignore` confirms). Edits made there are **local-only and not committed
by the main repo's git**. To make the port durable/shareable you must do ONE of:
- Fork `Garald1/RSBounds`, push the ported branch there, and point the manifest at your fork/rev; OR
- Produce a `git diff`/patch of the RSBounds changes and attach it to the handoff/PR; OR
- Vendor the ported RSBounds into a tracked location.
Do **not** assume editing `.lake/packages/RSBounds` persists across clones.

---

## 4. The target proof chain (exact names & statements)

Discharge goal (dossier `CoprimeMoebiusLogBound`, verbatim):
```lean
∀ {x : ℝ} {q : ℕ} (_hq : 1 ≤ q) (_hqx : (q : ℝ) < x),
  |∑ n ∈ Icc 1 ⌊x⌋₊, (if Nat.Coprime n q then (μ n : ℝ) / n else 0)| ≤
    2.8 * (q / Nat.totient q) / Real.log (x / q)
```

Chain (all names verified):
1. **Proven GRH → FiniteRH.**
   `TernaryGoldbach.finiteRH_rs75 : RSBounds.Goals.FiniteRH 1894438.5122`
   (in `Adapter/GRH.lean`, `= finiteRH_of_grh _`, which uses `_root_.riemannZeta_eq_zero_re` from `Main`).
   `FiniteRH` def: `TernaryGoldbach.RSBounds.Goals.FiniteRH` in `RSBounds/RSBounds/Targets.lean`:
   `∀ ρ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ A → ρ.re = 1/2`.
2. **FiniteRH → Ramaré.**
   `TernaryGoldbach.RSBounds.Moebius003.ramareMoebius_of_finiteRH (hRH : FiniteRH 1894438.5122) : RamareMoebius`
   (in `RSBounds/RSBounds/Moebius003/Complete.lean`,
   `= ramareMoebius MoebiusInputs.mertensSqrt MoebiusInputs.smallMoebiusSum hRH`).
3. **Ramaré definitions coincide.**
   `TernaryGoldbach.RSBounds.Moebius003.RamareMoebius` (def in `RSBounds/Moebius003Statement.lean:29`)
   is **verbatim** `TernaryGoldbach.RamareMoebius`:
   `∀ x : ℝ, 11815 ≤ x → |∑ n ∈ Icc 1 ⌊x⌋₊, (moebius n : ℝ) / n| ≤ 0.03 / Real.log x`.
   They are defeq; transport the `Fact` by `simpa [both defs]` or `show`.
4. **Ramaré → coprime bound.**
   `TernaryGoldbach.Prelim.abs_sum_moebius_div_coprime_le_log {x} {q} (hq : 1 ≤ q) (hqx : (q:ℝ) < x)`
   (in `TernaryGoldbach/Prelim/LiouvilleBound.lean`) has **exactly** the target statement and
   requires `[Fact TernaryGoldbach.RamareMoebius]`.

Import closure of the target:
`Moebius003.Complete → Final → TargetL → Main → Range2/Tail`, and
`Final → Schoenfeld1976Final → PsiFinite.Final + Schoenfeld1976Theorem7Proved + Theorem11Proved`
(the latter pull in the **Backlund** machinery — this is where the drift errors live).
`Moebius003.Step` is imported by `Checker.lean`; `Moebius003.SquarefreeData` by `JSum.lean`.
`MoebiusCert.Final` (the tables) **already builds fine** — do not touch it unless needed.

---

## 5. How to build

```bash
cd lean/Migrated/Adapter
lake exe cache get          # mathlib cache; already present, usually a no-op
lake build                  # full Adapter build (~90 min; builds whole ternary-Goldbach too)
```
Targeted (much faster; use this to iterate on the port):
```bash
lake build RSBounds.Moebius003.Complete        # ~30 s when deps cached; hits the blocking errors
lake build TernaryGoldbach.Prelim.LiouvilleBound
```
**Target syntax notes:** `lake build RSBounds.Moebius003.Complete` (package.module) works.
`lake build Adapter.GRH` is an **unknown target** — the Adapter lib's root module is `GRH`, not
`Adapter.GRH`. Prefer building the specific dependency modules you need.

A prior full build reached ~99% (25,430/25,590 jobs) before a 90-min timeout; lake is incremental,
so re-running resumes. Logs from the attempt: `/tmp/opencode/adapter_build2.log` (full) and
`/tmp/opencode/complete_build.log` (targeted). These may be gone in a fresh session — regenerate.

---

## 6. Blocking error checklist (Mathlib drift)

~52 distinct error sites across these files (from the full build). Grouped; fix bottom-up
(dependencies first). Categories seen: `maximum recursion depth`, `Type mismatch`,
`Application type mismatch`, `Invalid projection`, `fun_prop unable`, `positivity failed`,
`apply failed to unify`.

| File | Error lines |
|---|---|
| `RSBounds/Moebius003/Step.lean` | 85, 92, 112, 177 (recursion depth) |
| `RSBounds/Moebius003/SquarefreeData.lean` | 218, 225, 247, 262, 434 |
| `RSBounds/BacklundAnchor.lean` | 117, 144 |
| `RSBounds/BacklundCountMultiplicity.lean` | 55 |
| `RSBounds/BacklundCountPole.lean` | 40, 44, 52, 87, 89, 95 |
| `RSBounds/BacklundHalfStrip.lean` | 72 (invalid projection) |
| `RSBounds/BacklundJensen.lean` | 38, 41 |
| `RSBounds/BacklundReflection.lean` | 104, 124, 132, 190 |
| `RSBounds/BacklundRightArc.lean` | 130, 138 |
| `RSBounds/BacklundStripNormalizer.lean` | 44 (fun_prop), 46 (positivity) |
| `RSBounds/BacklundZetaBoundary.lean` | 56, 106 |
| `RSBounds/PolynomialQuarticFormula.lean` | 30, 72, 83, 114, 130 |
| `RSBounds/RS75GoldenSeries.lean` | 107, 172, 193, 214 |
| `RSBounds/HelfgottAppA/EtaPlusSup.lean` | 67, 70, 81, 191, 197, 225, 257, 310 |
| `RSBounds/HelfgottB6/Expand.lean` | 108 |
| `RSBounds/IEANTNGamma/Recurrence.lean` | 76 |
| `vendor/rh100/Zeta23/Analytic/RectangleLogDeriv.lean` | 69 |
| `vendor/rh100/Zeta23/FromPNTPlus/ZetaBounds.lean` | 883 |

**Note:** not all of these are on the minimal `Moebius003.Complete` path. The targeted build
(`lake build RSBounds.Moebius003.Complete`) reported the blocking subset as:
`BacklundAnchor`, `BacklundCountPole`, `PolynomialQuarticFormula`, `BacklundZetaBoundary`,
`Moebius003.SquarefreeData` (plus `Step`, `BacklundJensen`, `BacklundHalfStrip`, `RS75GoldenSeries`,
`BacklundRightArc`, `BacklundStripNormalizer`, `BacklundCountMultiplicity`, `IEANTNGamma/Recurrence`,
`vendor/rh100/...`). Focus on the modules actually imported by the target closure; you may not need
to fix every Helfgott appendix file.

---

## 7. Transplant strategy (recommended)

1. **Isolate.** Work in a dedicated worktree/branch (do not clobber `research/b1b1-arcsplit`,
   which the original b1-b1 session uses). Because RSBounds is gitignored, also fork
   `Garald1/RSBounds` (or plan a patch) so the port is durable.
2. **Reproduce.** `cd lean/Migrated/Adapter && lake build RSBounds.Moebius003.Complete`; capture errors.
3. **Fix bottom-up.** Start with leaf dependencies (`PolynomialQuarticFormula`, `IEANTNGamma/Recurrence`,
   `vendor/rh100`), then Backlund, then `Moebius003.Step`/`SquarefreeData`. Rebuild the targeted module
   after each batch.
4. **For each error:** inspect the goal; use `git log 56a00585..fc4f59e5 -- Mathlib/<area>` in the
   Mathlib checkout to find renamed/restructured lemmas. Most fixes are lemma renames, `simp`/`fun_prop`
   attribute changes, or cast/`Nat`-subtraction bookkeeping.
5. **Recursion-depth errors** (`Step.lean`): may need `set_option maxRecDepth …` locally. NOTE the
   platform proof-file guard forbids non-limit `set_option` in *submitted proof files*; RSBounds is a
   dependency, but if it is to be trusted, keep options minimal/justified and confirm with the owner.
6. **Preserve attribution.** RSBounds is Apache-2.0, © Harald Andrés Helfgott (authors Helfgott, Claude).
   Keep headers/LICENSE/NOTICE; mark your port changes clearly.
7. **Do NOT `lake update`** the main repo or change the repo's pinned Mathlib (`fc4f59e5`). The port
   adapts RSBounds *to* `fc4f59e5`, not the other way round.

---

## 8. Success criteria

- `lake build RSBounds.Moebius003.Complete` and
  `lake build TernaryGoldbach.Prelim.LiouvilleBound` succeed (EXIT=0, no errors).
- The discharge fragment compiles (see §9): `coprimeMoebiusLogBound` proved, EXIT=0.
- Axiom check on the final theorem: `#print axioms` shows only
  `[propext, Classical.choice, Quot.sound]` — **no `sorryAx`**, no illegal axioms.
- No `sorry`/`admit` introduced anywhere in the ported path.

---

## 9. Artifacts already prepared (in the `research/b1b1-grh-moebius` worktree)

Worktree: `goldback-vinogradov-grh/` (branch `research/b1b1-grh-moebius`); its `lean/.lake` is a
symlink to the main repo's `lean/.lake`.

- `research/b1b1-port/grh_moebius_fragment.lean` — **verified (EXIT=0)**: proves
  GRH → RH zero-free half-plane → Schoenfeld ψ-bound (`|ψ(x)−x| ≤ √x·log²x/(8π)`), importing
  `Main` + `Conjectures.Goldbach.RhSchoenfeldPsi`. (This is the *alternative* route (a) stepping stone;
  note the ψ-bound alone does NOT give the Möbius decay — see §11.)
- `research/b1b1-port/coprime_moebius_discharge.lean` — **written, NOT yet compiled** (blocked by the
  build errors). It is the exact discharge: imports `Main`, `GRH`, `TernaryGoldbach.Prelim.LiouvilleBound`,
  `RSBounds.Moebius003.Complete`; chains `finiteRH_rs75 → ramareMoebius_of_finiteRH → Fact →
  abs_sum_moebius_div_coprime_le_log`. Once RSBounds builds, compile this against the Adapter env:
  `cd lean/Migrated/Adapter && lake env lean <path>/coprime_moebius_discharge.lean`.
- Prior build logs: `/tmp/opencode/adapter_build2.log`, `/tmp/opencode/complete_build.log` (ephemeral).

---

## 10. After a clean port: proposing to the owner

- The port alone does not make RSBounds trusted. Propose it to the repo owner/maintainer as a
  verified, reusable development (precedent: the GRH module `grh_show_term` was opened for import by
  a special production exemption). Ask for a similar exemption so `import RSBounds…` /
  `import MoebiusCert…` become allowed.
- Provide: the clean-build evidence, axiom footprint, the fork/patch with attribution, and the
  discharge fragment showing the concrete payoff (`CoprimeMoebiusLogBound`).
- Even if trusted, check the **≤16 community-dependency closure** rule for the b1-b1 proof file;
  a GRH-style exemption may be needed to bypass the closure count. Confirm with the owner.
- Remember: **no direct points** for the port; points come only from the eventual verified b1-b1 proof
  (or an adopted cut / published child task).

---

## 11. Fallback alternatives (if the port stalls or the owner declines)

- **(b) Weakest sufficient bound:** determine the *weakest* Möbius input the skirt actually needs
  (dossier M198/M216). It may be far weaker than Ramaré's `0.03/log x` and provable from already-trusted
  tools. Cheapest; investigate first if the port looks expensive.
- **(a) GRH explicit formula for `1/ζ`:** build the Möbius harmonic decay directly from the proven GRH,
  `fc4f59e5`-native, self-contained, fits the size budget. Larger analytic formalization, but no version
  conflict and no owner dependency. NOTE: the Schoenfeld ψ-bound (`RhSchoenfeldPsi`, route (a) stepping
  stone above) is for `−ζ'/ζ`, NOT `1/ζ`; elementary partial summation from a ψ/Mertens bound gives only
  `O(1)` for `∑μ(n)/n`, not decay — the decay needs the `1/ζ` explicit formula (oscillation). Do not
  assume the ψ-bound suffices.

---

## 12. Quick-reference commands

```bash
# reproduce the blocking errors
cd lean/Migrated/Adapter && lake build RSBounds.Moebius003.Complete

# mathlib drift lookup (in the mathlib checkout)
cd lean/.lake/packages/mathlib
git log --oneline 56a005855ea17e0b0958f73ec801ae140b0a1679..fc4f59e577feb1a4956671bc04ac18aaaf8cd842 -- Mathlib/Analysis
git rev-list --count 56a00585..fc4f59e5     # 835

# compile the discharge once RSBounds builds
cd lean/Migrated/Adapter && lake env lean <worktree>/research/b1b1-port/coprime_moebius_discharge.lean
```

*Prepared by the b1-b1 fork session. All version/commit/error facts above were measured, not assumed.*
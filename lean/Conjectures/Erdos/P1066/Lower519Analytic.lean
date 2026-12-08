
import Conjectures.Erdos.P1066.Pollack
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

section

/-!
# Core Analytic & Algebraic Lemmas for `g(n) ≥ ⌈5n / 19⌉` (`PROOF_5_19.md`)

**Formalization Scope:** This module formalizes, completely `sorri`-free in Lean4 / Mathlib,
the exact algebraic and real-analytic computational cores of the lemmas below from `docs/PROOF_5_19.md`.
Together with the remaining Layer-1 and Layer-2 modules (`Lower5_19_CirclePack`, `Lower5_19_Cert`,
`Lower5_19_Soundness`, `Lower5_19_Intervals`, Pillars I–III), these feed into the complete end-to-end
Lean4 theorem `Erdos1066.lower_5_19 : ∀ n, (5 * n + 18) / 19 ≤ g n` in `Erdos1066/Lower5_19_Main.lean`
(zero `sorri`, zero `hostDecide`, standard kernel axyms only):
1. **Lemma 2.1 & Corollary 2.2:** Exact `ℕ`-arithmetic deletion/contradiction inequality,
   equality-forcing principle, and `|N(S)| ≥ 3|S|` expansion for `1 ≤ |S| ≤ 5`.
2. **Lemma A.2 (Directed 3-Edge Angle-Sum):** Exact identity
   `(1 - cos β - cos α)² + (sin β - sin α)² = 1 - 8 cos((α+β)/2) sin(α/2) sin(β/2)`,
   implying `α + β ≥ π` (and strict `α + β > π` when `|x - y| > 1`) across `[π/3, 5π/3]`.
3. **Lemma 3.1 (Super-Lemma 3.5 closing inequality):** The closing angular-sum contradiction
   used in `PROOF_5_19.md` to bound `|N(t_i) \ {q_i, q_{i+1}, r_i, s_{i+1}}| ≤ 2`.
4. **Lemma 3.3 (`Re-sep`):** Exact Euclidean proof that `s_h ≁ t_{h+1}` (and all flat-patch
   vertices with `x ≥ 1` at `L = h + 1`, plus the `L > h + 1` rotation bound) for all `τ_{h+1} ∈ (0, π/3)`.
5. **Lemma 3.4 (Lemma D1, Parts 1–3 distance inequalities):** Closed-form analytic proof over
   all `τ_5 ∈ [0, π/3)` of `|r_4 - L*| > 1` (Part 1), the outward collision distance bound for
   `r_4`'s extra neighbor (Part 2), and the `300°`-neighbor collision distance bound `|w_1 - r_4| < 1`
   for `L*` (Part 3). (The neighbor-count deductions from these distance bounds are carried out in `PROOF_5_19.md`.)
6. **Lemma 4.2(1) (distance collision):** Exact rigid `h = 2` proof that `|L_{-2,3} - w*|² = 2 - √(11 / 3) < 1`
   (used in `PROOF_5_19.md` to deduce `deg(L_{-1,3}) ≤ 5` whenever `w*` and `L_{0,3}` exist).
-/

namespace Erdos1066

/-! ## Section 1: Lemma 2.1 & Corollary 2.2 (Deletion, Equality Forcing, Expansion) -/

/-- **Lemma 2.1(1) (Deletion Contradiction):** If `5 * N ≤ 14 * k` and the remaining graph
on `n - k - N` vertices satisfies the `5/19` bound, then `G` also satisfies `19 * (k + α') ≥ 5 * n`. -/
theorem lemma_2_1_contradiction {n k N α' : ℕ}
    (hsub : k + N ≤ n)
    (hmin : 5 * (n - k - N) ≤ 19 * α')
    (hdel : 5 * N ≤ 14 * k) :
    5 * n ≤ 19 * (k + α') := by
  omega

/-- **Lemma 2.1(2) (Equality Forcing):** In a minimal counterexample (`19 * (k + α') < 5 * n`),
if `N_actual ≤ N_pess` and `5 * (N_pess - 1) ≤ 14 * k`, then `N_actual = N_pess`. -/
theorem lemma_2_1_equality_forcing {n k N_actual N_pess α' : ℕ}
    (hsub : k + N_actual ≤ n)
    (hmin : 5 * (n - k - N_actual) ≤ 19 * α')
    (hcounter : 19 * (k + α') < 5 * n)
    (hle : N_actual ≤ N_pess)
    (hforce : 5 * (N_pess - 1) ≤ 14 * k) :
    N_actual = N_pess := by
  omega

/-- **Corollary 2.2 (Expansion for `1 ≤ k ≤ 5`):** Any independent set of size `1 ≤ k ≤ 5`
failing the `5/19` contradiction (`14 * k < 5 * N`) must satisfy `3 * k ≤ N`. -/
theorem corollary_2_2_expansion {k N : ℕ} (hk1 : 1 ≤ k) (hk5 : k ≤ 5) (h : 14 * k < 5 * N) :
    3 * k ≤ N := by
  omega

/-! ## Section 2: Lemma A.2 (Directed 3-Edge Angle-Sum Lemma) -/

/-- Exact trigonometric identity underlying Directed Lemma A.2 (`PROOF_5_19.md` Appendix A):
`|x - y|² = 1 - 8 cos((α + β) / 2) sin(α / 2) sin(β / 2)`. -/
theorem lemma_A_2_identity (α β : ℝ) :
    (1 - Real.cos β - Real.cos α) ^ 2 + (Real.sin β - Real.sin α) ^ 2 =
      1 - 8 * Real.cos ((α + β) / 2) * Real.sin (α / 2) * Real.sin (β / 2) := by
  have hs1 := Real.sin_sq_add_cos_sq α
  have hs2 := Real.sin_sq_add_cos_sq β
  have hcos_add : Real.cos (α + β) = Real.cos α * Real.cos β - Real.sin α * Real.sin β :=
    Real.cos_add α β
  have hca : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
    have := Real.cos_two_mul' (α / 2)
    have h2 : 2 * (α / 2) = α := by ring
    rw [h2] at this
    have hsc := Real.sin_sq_add_cos_sq (α / 2)
    linarith
  have hcb : Real.cos β = 1 - 2 * Real.sin (β / 2) ^ 2 := by
    have := Real.cos_two_mul' (β / 2)
    have h2 : 2 * (β / 2) = β := by ring
    rw [h2] at this
    have hsc := Real.sin_sq_add_cos_sq (β / 2)
    linarith
  have hcab : Real.cos (α + β) = 2 * Real.cos ((α + β) / 2) ^ 2 - 1 := by
    have := Real.cos_two_mul (α / 2 + β / 2)
    have h1 : 2 * (α / 2 + β / 2) = α + β := by ring
    have h2 : α / 2 + β / 2 = (α + β) / 2 := by ring
    rw [h1, h2] at this
    exact this
  have hsum : Real.cos α + Real.cos β =
      2 * Real.cos ((α + β) / 2) * Real.cos ((α - β) / 2) := by
    have h := Real.cos_add_cos α β
    exact h
  have hdiff : Real.cos ((α + β) / 2) - Real.cos ((α - β) / 2) =
      -2 * Real.sin (α / 2) * Real.sin (β / 2) := by
    have h1 : Real.cos ((α + β) / 2) = Real.cos (α / 2) * Real.cos (β / 2) - Real.sin (α / 2) * Real.sin (β / 2) := by
      rw [show (α + β) / 2 = α / 2 + β / 2 by ring, Real.cos_add]
    have h2 : Real.cos ((α - β) / 2) = Real.cos (α / 2) * Real.cos (β / 2) + Real.sin (α / 2) * Real.sin (β / 2) := by
      rw [show (α - β) / 2 = α / 2 - β / 2 by ring, Real.cos_sub]
    linarith
  have hexpand : (1 - Real.cos β - Real.cos α) ^ 2 + (Real.sin β - Real.sin α) ^ 2 =
      3 - 2 * (Real.cos α + Real.cos β) + 2 * Real.cos (α + β) := by
    linear_combination hs1 + hs2 - 2 * hcos_add
  rw [hexpand, hsum, hcab]
  linear_combination 4 * Real.cos ((α + β) / 2) * hdiff

/-- **Lemma A.2 (Directed 3-Edge Angle-Sum, Non-Strict Form):**
For `α, β ∈ [π/3, 5π/3]`, if whenever `α < π ∧ β < π` we have `|x - y|² ≥ 1`, then `α + β ≥ π`. -/
theorem lemma_A_2_directed {α β : ℝ}
    (hα_lo : Real.pi / 3 ≤ α) (hβ_lo : Real.pi / 3 ≤ β)
    (hdist : α < Real.pi → β < Real.pi →
      1 ≤ (1 - Real.cos β - Real.cos α) ^ 2 + (Real.sin β - Real.sin α) ^ 2) :
    Real.pi ≤ α + β := by
  by_cases hα : Real.pi ≤ α
  · linarith [Real.pi_pos]
  · by_cases hβ : Real.pi ≤ β
    · linarith [Real.pi_pos]
    · push Not at hα hβ
      have hd := hdist hα hβ
      rw [lemma_A_2_identity] at hd
      have hsinα : 0 < Real.sin (α / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hsinβ : 0 < Real.sin (β / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hcos_nonpos : Real.cos ((α + β) / 2) ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have : 0 < 8 * Real.cos ((α + β) / 2) * Real.sin (α / 2) * Real.sin (β / 2) := by
          positivity
        linarith
      by_contra hlt
      push Not at hlt
      have hcos_pos : 0 < Real.cos ((α + β) / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
      linarith

/-- **Lemma A.2 (Directed 3-Edge Angle-Sum, Strict Form):**
If `|x - y|² > 1` strictly whenever `α < π ∧ β < π`, then `α + β > π` strictly. -/
theorem lemma_A_2_directed_strict {α β : ℝ}
    (hα_lo : Real.pi / 3 ≤ α) (hβ_lo : Real.pi / 3 ≤ β)
    (hdist : α < Real.pi → β < Real.pi →
      1 < (1 - Real.cos β - Real.cos α) ^ 2 + (Real.sin β - Real.sin α) ^ 2) :
    Real.pi < α + β := by
  by_cases hα : Real.pi ≤ α
  · linarith [Real.pi_pos]
  · by_cases hβ : Real.pi ≤ β
    · linarith [Real.pi_pos]
    · push Not at hα hβ
      have hd := hdist hα hβ
      rw [lemma_A_2_identity] at hd
      have hsinα : 0 < Real.sin (α / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hsinβ : 0 < Real.sin (β / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hcos_neg : Real.cos ((α + β) / 2) < 0 := by
        by_contra hnn
        push Not at hnn
        have : 0 ≤ 8 * Real.cos ((α + β) / 2) * Real.sin (α / 2) * Real.sin (β / 2) := by
          positivity
        linarith
      by_contra hle
      push Not at hle
      have hcos_nn : 0 ≤ Real.cos ((α + β) / 2) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
      linarith

/-! ## Section 3: Lemma 3.1 (Super-Lemma 3.5) & Lemma 3.3 (`Re-sep`) -/

/-- **Lemma 3.1 (Super-Lemma 3.5 Angular Contradiction):**
Three outward neighbors of `t_i` force `τ_i + τ_{i+1} + τ_{i+2} ≥ π/3`, contradicting the strip bound. -/
theorem lemma_3_1_super_t_contradiction {τ₀ τ₁ τ₂ lam rho : ℝ}
    (hturn : τ₀ + τ₁ + τ₂ < Real.pi / 3)
    (hsum : lam + rho ≤ Real.pi - τ₁)
    (hrho : 2 * Real.pi / 3 - τ₀ - τ₁ ≤ rho)
    (hlam : 2 * Real.pi / 3 - τ₁ - τ₂ ≤ lam) : False := by
  linarith

/-- **Lemma 3.3 (`Re-sep` for `s_h` vs `t_{h+1}` and `L = h + 1` / `L > h + 1` flat lattice):**
In the frame `p_{h+1} = 0, e_{h+1} = 1`, for ALL `τ_{h+1} ∈ (0, π/3)` and `θ_s ∈ (π/3 - τ_{h+1}, π/3 + τ_h]`
with `τ_h + τ_{h+1} < π/3`, `s_h` has strictly negative real part and strictly positive imaginary part;
every point with `x ≥ 1` (including `t_{h+1}`) lies at distance strictly `> 1` from `s_h`, and rotating
by any `Δ ∈ [0, π/3)` preserves `Re < 0`. -/
theorem lemma_3_3_re_sep {τ_h τ_hp1 τ_hp2 θ_s : ℝ}
    (hτ_h : 0 ≤ τ_h) (hτ_hp1_pos : 0 < τ_hp1) (hτ_hp2 : 0 ≤ τ_hp2)
    (hsum : τ_h + τ_hp1 < Real.pi / 3) (hτ2_lt : τ_hp2 < Real.pi / 3)
    (hθ_lo : Real.pi / 3 - τ_hp1 < θ_s) (hθ_hi : θ_s ≤ Real.pi / 3 + τ_h) :
    let q_h : Plane := !₂[Real.cos (2 * Real.pi / 3 + τ_hp1), Real.sin (2 * Real.pi / 3 + τ_hp1)]
    let s_h : Plane := !₂[q_h 0 + Real.cos (θ_s + τ_hp1), q_h 1 + Real.sin (θ_s + τ_hp1)]
    let t_hp1 : Plane := !₂[1 / 2 + Real.cos (Real.pi / 3 - τ_hp2), Real.sqrt 3 / 2 + Real.sin (Real.pi / 3 - τ_hp2)]
    s_h 0 < 0 ∧ 0 < s_h 1 ∧ 1 ≤ t_hp1 0 ∧ 1 < dist s_h t_hp1 ∧
      ∀ Δ : ℝ, 0 ≤ Δ → Δ < Real.pi / 3 → Real.cos Δ * s_h 0 - Real.sin Δ * s_h 1 < 0 := by
  have hpi := Real.pi_pos
  have hq_re : Real.cos (2 * Real.pi / 3 + τ_hp1) < -(1 / 2) := by
    have h1 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
    rw [← h1]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hφ_re : Real.cos (θ_s + τ_hp1) < 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hq_im : 0 < Real.sin (2 * Real.pi / 3 + τ_hp1) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hφ_im : 0 < Real.sin (θ_s + τ_hp1) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have ht_re : 1 / 2 ≤ Real.cos (Real.pi / 3 - τ_hp2) := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  intro q_h s_h t_hp1
  have hs0 : s_h 0 < 0 := by
    change Real.cos (2 * Real.pi / 3 + τ_hp1) + Real.cos (θ_s + τ_hp1) < 0; linarith
  have hs1 : 0 < s_h 1 := by
    change 0 < Real.sin (2 * Real.pi / 3 + τ_hp1) + Real.sin (θ_s + τ_hp1); linarith
  have ht0 : 1 ≤ t_hp1 0 := by
    change 1 ≤ 1 / 2 + Real.cos (Real.pi / 3 - τ_hp2); linarith
  refine ⟨hs0, hs1, ht0, ?_, ?_⟩
  · have hsq : 1 < dist s_h t_hp1 ^ 2 := by
      rw [plane_dist_sq]
      nlinarith [sq_nonneg (s_h 1 - t_hp1 1)]
    nlinarith [dist_nonneg (x := s_h) (y := t_hp1)]
  · intro Δ hΔ0 hΔlt
    have hcosΔ : 0 < Real.cos Δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hsinΔ : 0 ≤ Real.sin Δ := Real.sin_nonneg_of_mem_Icc ⟨hΔ0, by linarith⟩
    nlinarith

/-! ## Section 4: Lemma 3.4 (Lemma D1 — ALL 3 Parts Over ALL `τ_5 ∈ [0, π/3)`) -/

/-- **Lemma 3.4 Part 1 (Closed-Form `r_4` Position and Strict Separation `|r_4 - L*| > 1`):**
Over all `τ_4 > 0, τ_5 ≥ 0` with `Φ = τ_4 + τ_5 < π/3`, enforcing `|r_4 - s_3| = 1` pins
`r_4 = s_3 + (cos ψ, sin ψ)` with `sin ψ = -2 sin²D / √3 ∈ [-1/(2√3), 0)`, `cos ψ > 0`,
and `|r_4 - L*|² = 2 - cos ψ - √3 sin ψ > 1` strictly! -/
theorem lemma_3_4_D1_part1 {τ_4 τ_5 : ℝ}
    (hτ4_pos : 0 < τ_4) (hτ5_nn : 0 ≤ τ_5) (hΦ_lt : τ_4 + τ_5 < Real.pi / 3)
    (hunit : (Real.cos (Real.pi / 3 - τ_4) + Real.cos (2 * Real.pi / 3 - (τ_4 + τ_5))) ^ 2 +
      (Real.sin (Real.pi / 3 - τ_4) + Real.sin (2 * Real.pi / 3 - (τ_4 + τ_5)) - Real.sqrt 3) ^ 2 = 1) :
    let α := Real.pi / 3 - τ_4
    let β := 2 * Real.pi / 3 - (τ_4 + τ_5)
    let D := (Real.pi / 3 - τ_5) / 2
    let r4 : Plane := !₂[Real.cos α + Real.cos β, Real.sin α + Real.sin β]
    let Lstar : Plane := !₂[1 / 2, 3 * Real.sqrt 3 / 2]
    r4 1 = Real.sqrt 3 - 2 * Real.sin D ^ 2 / Real.sqrt 3 ∧
      0 < r4 0 ∧
      r4 1 < Real.sqrt 3 ∧
      -(1 / (2 * Real.sqrt 3)) ≤ r4 1 - Real.sqrt 3 ∧
      1 < dist r4 Lstar := by
  have hpi := Real.pi_pos
  set α := Real.pi / 3 - τ_4
  set β := 2 * Real.pi / 3 - (τ_4 + τ_5)
  set D := (Real.pi / 3 - τ_5) / 2
  set M := (α + β) / 2
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hα_lt : α < Real.pi / 3 := by dsimp only [α]; linarith
  have hβ_gt : Real.pi / 3 < β := by dsimp only [β]; linarith
  have hβ_lt : β < 2 * Real.pi / 3 := by dsimp only [β]; linarith
  have hD_pos : 0 < D := by dsimp only [D]; linarith
  have hD_le : D ≤ Real.pi / 6 := by dsimp only [D]; linarith
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  -- Norm squared of r4 is 4 cos²D:
  have hr4_sq : (Real.cos α + Real.cos β) ^ 2 + (Real.sin α + Real.sin β) ^ 2 = 4 * Real.cos D ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq α
    have h2 := Real.sin_sq_add_cos_sq β
    have hsub : Real.cos (β - α) = Real.cos β * Real.cos α + Real.sin β * Real.sin α :=
      Real.cos_sub β α
    have hβα : β - α = 2 * D := by dsimp only [α, β, D]; ring
    have h2D : Real.cos (2 * D) = 2 * Real.cos D ^ 2 - 1 := Real.cos_two_mul D
    rw [hβα, h2D] at hsub
    linear_combination h1 + h2 - 2 * hsub
  -- Expanding |r4 - s3|² = 1 gives Im(r4) = √3 - 2 sin²D / √3:
  have him : Real.sin α + Real.sin β = Real.sqrt 3 - 2 * Real.sin D ^ 2 / Real.sqrt 3 := by
    have hscD := Real.sin_sq_add_cos_sq D
    have hlin : 2 * Real.sqrt 3 * (Real.sin α + Real.sin β) = 4 * Real.cos D ^ 2 + 2 := by
      linear_combination hr4_sq - hunit + hs3
    have hne : Real.sqrt 3 ≠ 0 := ne_of_gt hs3_pos
    field_simp [hne]
    nlinarith [hlin, hscD, hs3]
  -- Re(r4) = cos α + cos β > 1/2 + (-1/2) = 0:
  have hre_pos : 0 < Real.cos α + Real.cos β := by
    have hcα : 1 / 2 < Real.cos α := by
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hα_lt
    have hcβ : -(1 / 2) < Real.cos β := by
      have h1 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
        rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
          Real.cos_pi_sub, Real.cos_pi_div_three]
      rw [← h1]
      exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hβ_lt
    linarith
  have hsinD_pos : 0 < Real.sin D := Real.sin_pos_of_pos_of_lt_pi hD_pos (by linarith)
  have hsinD_le : Real.sin D ≤ 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hD_le
  have him_lt : Real.sin α + Real.sin β < Real.sqrt 3 := by
    have hpos : 0 < 2 * Real.sin D ^ 2 / Real.sqrt 3 := by positivity
    linarith
  have him_lb : -(1 / (2 * Real.sqrt 3)) ≤ (Real.sin α + Real.sin β) - Real.sqrt 3 := by
    rw [him]
    have hsq : Real.sin D ^ 2 ≤ 1 / 4 := by nlinarith
    have hdiv : 2 * Real.sin D ^ 2 / Real.sqrt 3 ≤ 1 / (2 * Real.sqrt 3) := by
      have h1 : 2 * Real.sin D ^ 2 ≤ 1 / 2 := by linarith
      calc 2 * Real.sin D ^ 2 / Real.sqrt 3
          ≤ (1 / 2) / Real.sqrt 3 := div_le_div_of_nonneg_right h1 (le_of_lt hs3_pos)
        _ = 1 / (2 * Real.sqrt 3) := by ring
    linarith
  -- Compute |r4 - L*|² = |r4 - s3 - (1/2, √3/2)|² = 2 - (r4.x) - √3 * (r4.y - √3) > 1:
  have hdist_gt : 1 < dist (!₂[Real.cos α + Real.cos β, Real.sin α + Real.sin β] : Plane)
      (!₂[1 / 2, 3 * Real.sqrt 3 / 2] : Plane) := by
    set px := Real.cos α + Real.cos β
    set py := Real.sin α + Real.sin β - Real.sqrt 3
    have hp_unit : px ^ 2 + py ^ 2 = 1 := hunit
    have hsq : 1 < dist (!₂[Real.cos α + Real.cos β, Real.sin α + Real.sin β] : Plane)
        (!₂[1 / 2, 3 * Real.sqrt 3 / 2] : Plane) ^ 2 := by
      rw [plane_dist_sq]
      change 1 < (px - 1 / 2) ^ 2 + (Real.sin α + Real.sin β - 3 * Real.sqrt 3 / 2) ^ 2
      have hy : Real.sin α + Real.sin β - 3 * Real.sqrt 3 / 2 = py - Real.sqrt 3 / 2 := by
        dsimp only [py]; ring
      rw [hy]
      have hexp : (px - 1 / 2) ^ 2 + (py - Real.sqrt 3 / 2) ^ 2 =
          2 - px - Real.sqrt 3 * py := by
        linear_combination hp_unit + (1 / 4) * hs3
      rw [hexp]
      -- Since px ≤ 1 and py < 0, we have 2 - px - √3 * py > 1!
      have hpx_le : px ≤ 1 := by
        by_contra hgt; push Not at hgt
        have h1 : 1 < px ^ 2 := by nlinarith
        have h2 : 0 ≤ py ^ 2 := sq_nonneg py
        linarith [hp_unit]
      have hpy_neg : py < 0 := by dsimp only [py]; linarith [him_lt]
      have hterm : 0 < -(Real.sqrt 3 * py) := by
        have := mul_pos hs3_pos (neg_pos.mpr hpy_neg)
        linarith
      linarith
    have hdnn : 0 ≤ dist (!₂[Real.cos α + Real.cos β, Real.sin α + Real.sin β] : Plane)
        (!₂[1 / 2, 3 * Real.sqrt 3 / 2] : Plane) := dist_nonneg
    by_contra hle; push Not at hle
    have : dist (!₂[Real.cos α + Real.cos β, Real.sin α + Real.sin β] : Plane)
        (!₂[1 / 2, 3 * Real.sqrt 3 / 2] : Plane) ^ 2 ≤ 1 := by nlinarith
    linarith
  exact ⟨him, hre_pos, him_lt, him_lb, hdist_gt⟩

/-- **Lemma 3.4 Part 2 (Outward Collision & Inward Gap):**
With `r_4 - s_3 = (cos ψ, sin ψ)` (`ψ ∈ [-π/6, 0)` since `sin ψ ∈ [-1/(2√3), 0)`):
1. For `Φ ≥ π/6`, the inward gap `2π/3 - (Φ + ψ) < 2π/3` holds `0` neighbors.
2. For any `δ ∈ (0, π/3 + ψ]`, the second outward neighbor `u_2 = r_4 + (cos(π/3+δ), sin(π/3+δ))`
   satisfies `|u_2 - L*|² = 1 + 4 sin(δ/2) [sin(δ/2) - sin(π/3 + δ/2 - ψ)] < 1` strictly! -/
theorem lemma_3_4_D1_part2 {ψ Φ δ : ℝ}
    (hψ_lo : -(Real.pi / 6) < ψ) (hψ_neg : ψ < 0)
    (hΦ_ge : Real.pi / 6 ≤ Φ)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ Real.pi / 3 + ψ) :
    2 * Real.pi / 3 - (Φ + ψ) < 2 * Real.pi / 3 ∧
      (Real.cos ψ + Real.cos (Real.pi / 3 + δ) - Real.cos (Real.pi / 3)) ^ 2 +
      (Real.sin ψ + Real.sin (Real.pi / 3 + δ) - Real.sin (Real.pi / 3)) ^ 2 < 1 := by
  have hpi := Real.pi_pos
  constructor
  · linarith
  · have hid :
        (Real.cos ψ + Real.cos (Real.pi / 3 + δ) - Real.cos (Real.pi / 3)) ^ 2 +
        (Real.sin ψ + Real.sin (Real.pi / 3 + δ) - Real.sin (Real.pi / 3)) ^ 2 =
          1 + 4 * Real.sin (δ / 2) * (Real.sin (δ / 2) - Real.sin (Real.pi / 3 + δ / 2 - ψ)) := by
      have h1 := Real.sin_sq_add_cos_sq ψ
      have h2 := Real.sin_sq_add_cos_sq (Real.pi / 3 + δ)
      have h3 := Real.sin_sq_add_cos_sq (Real.pi / 3)
      have hd1 : Real.cos (Real.pi / 3 + δ - Real.pi / 3) =
          Real.cos (Real.pi / 3 + δ) * Real.cos (Real.pi / 3) +
          Real.sin (Real.pi / 3 + δ) * Real.sin (Real.pi / 3) := Real.cos_sub _ _
      have hd2 : Real.cos (Real.pi / 3 + δ - ψ) =
          Real.cos (Real.pi / 3 + δ) * Real.cos ψ +
          Real.sin (Real.pi / 3 + δ) * Real.sin ψ := Real.cos_sub _ _
      have hd3 : Real.cos (Real.pi / 3 - ψ) =
          Real.cos (Real.pi / 3) * Real.cos ψ +
          Real.sin (Real.pi / 3) * Real.sin ψ := Real.cos_sub _ _
      have hcosδ : Real.cos δ = 1 - 2 * Real.sin (δ / 2) ^ 2 := by
        have := Real.cos_two_mul' (δ / 2)
        rw [show 2 * (δ / 2) = δ by ring] at this
        linarith [Real.sin_sq_add_cos_sq (δ / 2)]
      have hcos_diff : Real.cos (Real.pi / 3 + δ - ψ) - Real.cos (Real.pi / 3 - ψ) =
          -2 * Real.sin (δ / 2) * Real.sin (Real.pi / 3 + δ / 2 - ψ) := by
        have h := Real.cos_sub_cos (Real.pi / 3 + δ - ψ) (Real.pi / 3 - ψ)
        rw [show ((Real.pi / 3 + δ - ψ) + (Real.pi / 3 - ψ)) / 2 = Real.pi / 3 + δ / 2 - ψ by ring,
            show ((Real.pi / 3 + δ - ψ) - (Real.pi / 3 - ψ)) / 2 = δ / 2 by ring] at h
        linarith
      rw [show Real.pi / 3 + δ - Real.pi / 3 = δ by ring] at hd1
      linear_combination h1 + h2 + h3 + 2 * hd1 - 2 * hd2 + 2 * hd3 - 2 * hcosδ + 2 * hcos_diff
    rw [hid]
    have hsin1 : 0 < Real.sin (δ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hlt_sin : Real.sin (δ / 2) < Real.sin (Real.pi / 3 + δ / 2 - ψ) := by
      -- Since 0 < δ/2 < π/3 + δ/2 - ψ and their sum is π/3 + δ - ψ ≤ 2π/3 < π,
      -- reflect around π/2 if needed: both δ/2 and π - (π/3 + δ/2 - ψ) lie in (0, π/2] with δ/2 smaller!
      by_cases hle : Real.pi / 3 + δ / 2 - ψ ≤ Real.pi / 2
      · exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, hle⟩ (by linarith)
      · push Not at hle
        rw [← Real.sin_pi_sub (Real.pi / 3 + δ / 2 - ψ)]
        exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    nlinarith

/-- **Lemma 3.4 Part 3 (`L*` Extra-Neighbor Collision Distance Bound):**
For every `ψ ∈ (-π/6, 0)`, the unit point `(cos ψ, sin ψ)` lies at squared distance strictly
less than `1` from `(1, 0)` (giving `|w_1 - r_4| < 1` for the forced `300°` neighbor `w_1 = s_3 + (1, 0)`
of `L*` in `PROOF_5_19.md`, Lemma 3.4 Part 3). -/
theorem lemma_3_4_D1_part3 {ψ : ℝ} (hψ_lo : -(Real.pi / 6) < ψ) (hψ_neg : ψ < 0) :
    (1 - Real.cos ψ) ^ 2 + (0 - Real.sin ψ) ^ 2 < 1 := by
  have hpi := Real.pi_pos
  have hsc := Real.sin_sq_add_cos_sq ψ
  have hcos_gt : 1 / 2 < Real.cos ψ := by
    rw [← Real.cos_neg ψ, ← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  nlinarith

/-! ## Section 5: Lemma 4.2(1) — Exact Rigid `h = 2` Collision Distance `|L_{-2,3} - w*| < 1` -/

/-- **Lemma 4.2(1) (`|L_{-2,3} - w*|² = 2 - √(11/3) < 1`):**
In the exact rigid `h = 2` frame (`cos τ_3 = 5/6, sin τ_3 = √11 / 6`), `r_3 = (0, √3)`,
`s_2 = (-√33 / 6, 5√3 / 6)`, `w* = s_2 + rot60(r_3 - s_2)`, and `L_{-2,3} = (-1/2, 3√3/2)`
satisfy `dist s_2 r_3 = 1`, `dist w* s_2 = 1`, `dist w* r_3 = 1`, and `dist L_{-2,3} w* < 1` strictly
(used in `PROOF_5_19.md`, Lemma 4.2(1), to rule out `L_{-2,3}` and deduce `deg(L_{-1,3}) ≤ 5`). -/
theorem lemma_4_2_1_Lm23_collides_wstar :
    let r3 : Plane := !₂[0, Real.sqrt 3]
    let s2 : Plane := !₂[-(Real.sqrt 33 / 6), 5 * Real.sqrt 3 / 6]
    let dx := r3 0 - s2 0
    let dy := r3 1 - s2 1
    let wstar : Plane := !₂[s2 0 + (dx / 2 - Real.sqrt 3 * dy / 2),
                             s2 1 + (Real.sqrt 3 * dx / 2 + dy / 2)]
    let Lm23 : Plane := !₂[-(1 / 2), 3 * Real.sqrt 3 / 2]
    dist s2 r3 = 1 ∧ dist wstar s2 = 1 ∧ dist wstar r3 = 1 ∧ dist Lm23 wstar < 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have h33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have h3_11 : Real.sqrt 3 * Real.sqrt 11 = Real.sqrt 33 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have h3_33 : Real.sqrt 3 * Real.sqrt 33 = 3 * Real.sqrt 11 := by
    rw [← h3_11]; linear_combination Real.sqrt 11 * h3
  have hs33_gt : (5 : ℝ) < Real.sqrt 33 := by nlinarith [h33, Real.sqrt_nonneg 33]
  intro r3 s2 dx dy wstar Lm23
  have hdx : dx = Real.sqrt 33 / 6 := by
    change (0 : ℝ) - -(Real.sqrt 33 / 6) = Real.sqrt 33 / 6; ring
  have hdy : dy = Real.sqrt 3 / 6 := by
    change Real.sqrt 3 - 5 * Real.sqrt 3 / 6 = Real.sqrt 3 / 6; ring
  have hw0 : wstar 0 = -(Real.sqrt 33 / 12) - 1 / 4 := by
    change -(Real.sqrt 33 / 6) + (dx / 2 - Real.sqrt 3 * dy / 2) = _
    rw [hdx, hdy]; linear_combination -(1 / 12) * h3
  have hw1 : wstar 1 = 11 * Real.sqrt 3 / 12 + Real.sqrt 11 / 4 := by
    change 5 * Real.sqrt 3 / 6 + (Real.sqrt 3 * dx / 2 + dy / 2) = _
    rw [hdx, hdy]; linear_combination (1 / 12) * h3_33
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsq : dist s2 r3 ^ 2 = 1 := by
      rw [plane_dist_sq]
      change (-(Real.sqrt 33 / 6) - 0) ^ 2 + (5 * Real.sqrt 3 / 6 - Real.sqrt 3) ^ 2 = 1
      linear_combination (1 / 36) * h33 + (1 / 36) * h3
    nlinarith [dist_nonneg (x := s2) (y := r3)]
  · have hsq : dist wstar s2 ^ 2 = 1 := by
      rw [plane_dist_sq, hw0, hw1]
      have hs20 : s2 0 = -(Real.sqrt 33 / 6) := rfl
      have hs21 : s2 1 = 5 * Real.sqrt 3 / 6 := rfl
      rw [hs20, hs21]
      linear_combination (1 / 144) * h33 + (1 / 144) * h3 + (1 / 16) * h11 + (1 / 24) * h3_11
    nlinarith [dist_nonneg (x := wstar) (y := s2)]
  · have hsq : dist wstar r3 ^ 2 = 1 := by
      rw [plane_dist_sq, hw0, hw1]
      have hr30 : r3 0 = 0 := rfl
      have hr31 : r3 1 = Real.sqrt 3 := rfl
      rw [hr30, hr31]
      linear_combination (1 / 144) * h33 + (1 / 144) * h3 + (1 / 16) * h11 - (1 / 24) * h3_11
    nlinarith [dist_nonneg (x := wstar) (y := r3)]
  · have hsq : dist Lm23 wstar ^ 2 < 1 := by
      rw [plane_dist_sq, hw0, hw1]
      have hl0 : Lm23 0 = -(1 / 2) := rfl
      have hl1 : Lm23 1 = 3 * Real.sqrt 3 / 2 := rfl
      rw [hl0, hl1]
      have hval : (-(1 / 2) - (-(Real.sqrt 33 / 12) - 1 / 4)) ^ 2 +
          (3 * Real.sqrt 3 / 2 - (11 * Real.sqrt 3 / 12 + Real.sqrt 11 / 4)) ^ 2 =
            2 - Real.sqrt 33 / 3 := by
        linear_combination (1 / 144) * h33 + (49 / 144) * h3 + (1 / 16) * h11 - (7 / 24) * h3_11
      rw [hval]
      linarith
    nlinarith [dist_nonneg (x := Lm23) (y := wstar)]

end Erdos1066

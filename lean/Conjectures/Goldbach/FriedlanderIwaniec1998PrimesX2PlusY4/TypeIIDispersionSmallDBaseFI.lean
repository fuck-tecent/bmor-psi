import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionExpansionCoreFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeII2AdicSplitCoreFI

/-!
# Type II Dispersion Small-Modulus Core Infrastructure (FI 1998)

Self-contained building blocks for `TypeIIDispersionSmallDFI`:
1. `PrimeFactoredCoeff` closure under smooth multiplicative weights (`mul_smooth`) and smooth
   squarefree divisor extraction (`div_smooth`).
2. Exact off-cross-divisor base factor `baseFactor p z₁ z₂ = (1 - 1/p^2) * baseU p z₁ * baseU p z₂ * baseGN p z₁ z₂`,
   matching `localF0` and `localF2NonJac` identically when `p ∤ gCross z₁ z₂`, together with
   exact `1 / h^2` Dirichlet expansion and tail truncation for `∏ baseGN`.
3. 1D polar Fejér kernel separation `polarFejerKernel` (via `rampProfile2Pi` and `fejer4`),
   giving an exact single-frequency sum over `m ∈ [-K, K]` in `gAngCharM m z₁ * gAngCharM (-m) z₂`
   and uniform pointwise approximation error, plus exact vanishing of `polarDispKernel` on `z₁ · z₂ ≤ 0`.
4. `gBoxAll` prime-factored Grössencharacter cancellation (`norm_sum_gBoxAll_primeFactored_grossenM_le`)
   and unit-coprime residue-class cancellation (`norm_sum_gBoxAll_mod_mul_grossenM_le`) after
   extracting a smooth primary Gaussian divisor `γ`.
5. Orbit-invariant zero-mean theorem `sum_localS2Mod_eq_sum_localS0Mod_orbit`, exact bridge
   `localF0 = localS0Mod / p^(2e)` and `localF2 = localS2Mod / p^(2e)` whenever `p^e ∤ gCross z₁ z₂`,
   and universal bound `localS2Mod / p^(2e) ≤ 2 * e + 1` (valid even at `gCross = 0`).
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical
open GaussianChen

/-! ### Section 1: `PrimeFactoredCoeff` Closure under Smooth Weights and Divisor Extraction -/

/-- Multiplying a `PrimeFactoredCoeff` sequence by a bounded function `f` that is invariant under
multiplying base elements by primes `p > Y` preserves `PrimeFactoredCoeff Y D₀ D₁`. -/
noncomputable def PrimeFactoredCoeff.mul_smooth {Y D₀ D₁ : ℕ} {α : ℕ → ℝ}
    (hα : PrimeFactoredCoeff Y D₀ D₁ α) (f : ℕ → ℝ)
    (hf_bd : ∀ n, |f n| ≤ 1)
    (hf_inv : ∀ d₀ ∈ hα.base, ∀ p : ℕ, p.Prime → Y < p → f (d₀ * p) = f d₀) :
    PrimeFactoredCoeff Y D₀ D₁ (fun n => α n * f n) where
  supp d hd := hα.supp d (left_ne_zero_of_mul hd)
  bound d := by
    rw [abs_mul]
    calc |α d| * |f d| ≤ 1 * 1 := mul_le_mul (hα.bound d) (hf_bd d) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  base := hα.base
  base_spec := hα.base_spec
  c d₀ := hα.c d₀ * f d₀
  c_bound d₀ hd₀ := by
    rw [abs_mul]
    calc |hα.c d₀| * |f d₀| ≤ 1 * 1 := mul_le_mul (hα.c_bound d₀ hd₀) (hf_bd d₀) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  L := hα.L
  R := hα.R
  L_gt_Y := hα.L_gt_Y
  L_gt_fac := hα.L_gt_fac
  R_le := hα.R_le
  eq_sum d := by
    rw [hα.eq_sum d, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₀ hd₀ => ?_
    split_ifs with h
    · rcases h with ⟨hd₀_dvd, hp_pr, hLp, _⟩
      have hgtY : Y < d / d₀ := lt_of_lt_of_le (hα.L_gt_Y d₀ hd₀) hLp
      have hd_eq : d = d₀ * (d / d₀) := (Nat.mul_div_cancel' hd₀_dvd).symm
      rw [mul_one, mul_one, hd_eq, hf_inv d₀ hd₀ (d / d₀) hp_pr hgtY]
    · ring

/-- Extracting a smooth odd squarefree divisor `g` (all prime factors `≤ Y`) from a
`PrimeFactoredCoeff Y D₀ D₁ α` sequence yields `PrimeFactoredCoeff Y (D₀ / g) (D₁ / g) (fun n => α (g * n))`. -/
noncomputable def PrimeFactoredCoeff.div_smooth {Y D₀ D₁ g : ℕ} {α : ℕ → ℝ}
    (hα : PrimeFactoredCoeff Y D₀ D₁ α)
    (hg1 : 1 ≤ g)
    (hg_smooth : ∀ p ∈ g.primeFactors, p ≤ Y) :
    PrimeFactoredCoeff Y (D₀ / g) (D₁ / g) (fun n => α (g * n)) where
  supp n hn := by
    rcases hα.supp (g * n) hn with ⟨hlo, hhi, hsqf, hodd⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact Nat.div_le_of_le_mul hlo
    · exact (Nat.le_div_iff_mul_le (by omega : 0 < g)).mpr (by simpa [mul_comm] using hhi)
    · exact hsqf.squarefree_of_dvd (dvd_mul_left n g)
    · exact Odd.of_dvd_nat hodd (dvd_mul_left n g)
  bound n := hα.bound (g * n)
  base := (hα.base.filter (fun d₀ => g ∣ d₀)).image (fun d₀ => d₀ / g)
  base_spec d₀' hd₀' := by
    rcases Finset.mem_image.mp hd₀' with ⟨d₀, hd₀_f, rfl⟩
    rcases Finset.mem_filter.mp hd₀_f with ⟨hd₀_b, hg_dvd⟩
    rcases hα.base_spec d₀ hd₀_b with ⟨h1, hhi, hsqf, hodd⟩
    have hd₀_eq : g * (d₀ / g) = d₀ := Nat.mul_div_cancel' hg_dvd
    have hdiv_dvd : d₀ / g ∣ d₀ := ⟨g, by rw [mul_comm]; exact hd₀_eq.symm⟩
    refine ⟨?_, ?_, hsqf.squarefree_of_dvd hdiv_dvd, Odd.of_dvd_nat hodd hdiv_dvd⟩
    · exact Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd) (by omega)
    · exact (Nat.le_div_iff_mul_le (by omega : 0 < g)).mpr (by rw [mul_comm, hd₀_eq]; exact hhi)
  c d₀' := hα.c (g * d₀')
  c_bound d₀' hd₀' := by
    rcases Finset.mem_image.mp hd₀' with ⟨d₀, hd₀_f, rfl⟩
    rcases Finset.mem_filter.mp hd₀_f with ⟨hd₀_b, hg_dvd⟩
    rw [Nat.mul_div_cancel' hg_dvd]
    exact hα.c_bound d₀ hd₀_b
  L d₀' := hα.L (g * d₀')
  R d₀' := hα.R (g * d₀')
  L_gt_Y d₀' hd₀' := by
    rcases Finset.mem_image.mp hd₀' with ⟨d₀, hd₀_f, rfl⟩
    rcases Finset.mem_filter.mp hd₀_f with ⟨hd₀_b, hg_dvd⟩
    rw [Nat.mul_div_cancel' hg_dvd]
    exact hα.L_gt_Y d₀ hd₀_b
  L_gt_fac d₀' hd₀' q hq := by
    rcases Finset.mem_image.mp hd₀' with ⟨d₀, hd₀_f, rfl⟩
    rcases Finset.mem_filter.mp hd₀_f with ⟨hd₀_b, hg_dvd⟩
    have hd₀_eq : g * (d₀ / g) = d₀ := Nat.mul_div_cancel' hg_dvd
    rw [hd₀_eq]
    have hq_pr := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ d₀ := dvd_trans (Nat.dvd_of_mem_primeFactors hq) ⟨g, by rw [mul_comm]; exact hd₀_eq.symm⟩
    have hd₀_ne : d₀ ≠ 0 := by have := (hα.base_spec d₀ hd₀_b).1; omega
    exact hα.L_gt_fac d₀ hd₀_b q (Nat.mem_primeFactors.mpr ⟨hq_pr, hq_dvd, hd₀_ne⟩)
  R_le d₀' hd₀' := by
    rcases Finset.mem_image.mp hd₀' with ⟨d₀, hd₀_f, rfl⟩
    rcases Finset.mem_filter.mp hd₀_f with ⟨hd₀_b, hg_dvd⟩
    have hd₀_eq : g * (d₀ / g) = d₀ := Nat.mul_div_cancel' hg_dvd
    rw [hd₀_eq]
    have hR := hα.R_le d₀ hd₀_b
    refine (Nat.le_div_iff_mul_le (by omega : 0 < g)).mpr ?_
    calc (d₀ / g) * hα.R d₀ * g = (g * (d₀ / g)) * hα.R d₀ := by ring
      _ = d₀ * hα.R d₀ := by rw [hd₀_eq]
      _ ≤ D₁ := hR
  eq_sum n := by
    rw [hα.eq_sum (g * n)]
    have hfilt_eq :
        (∑ d₀ ∈ hα.base, hα.c d₀ *
            if d₀ ∣ g * n ∧ (g * n / d₀).Prime ∧ hα.L d₀ ≤ g * n / d₀ ∧ g * n / d₀ ≤ hα.R d₀ then 1 else 0) =
        ∑ d₀ ∈ hα.base.filter (fun d₀ => g ∣ d₀), hα.c d₀ *
            if d₀ ∣ g * n ∧ (g * n / d₀).Prime ∧ hα.L d₀ ≤ g * n / d₀ ∧ g * n / d₀ ≤ hα.R d₀ then 1 else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d₀ hd₀ => ?_
      by_cases hgd : g ∣ d₀
      · rw [if_pos hgd]
      · rw [if_neg hgd]
        split_ifs with h
        · exfalso
          rcases h with ⟨hd₀_dvd, hp_pr, hLp, _⟩
          have hgtY : Y < g * n / d₀ := lt_of_lt_of_le (hα.L_gt_Y d₀ hd₀) hLp
          have hcop : Nat.Coprime g (g * n / d₀) := by
            rw [Nat.coprime_comm]
            refine hp_pr.coprime_iff_not_dvd.mpr fun hp_dvd_g => ?_
            have hp_mem : g * n / d₀ ∈ g.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd_g, by omega⟩
            have := hg_smooth _ hp_mem; omega
          have hmul_eq : d₀ * (g * n / d₀) = g * n := Nat.mul_div_cancel' hd₀_dvd
          have hg_dvd_prod : g ∣ d₀ * (g * n / d₀) := ⟨n, hmul_eq⟩
          exact hgd (hcop.dvd_of_dvd_mul_right hg_dvd_prod)
        · simp
    rw [hfilt_eq]
    have hinj : Set.InjOn (fun d₀ => d₀ / g) ((hα.base.filter (fun d₀ => g ∣ d₀)) : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      have hga : g ∣ a := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      have hgb : g ∣ b := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
      rw [← Nat.mul_div_cancel' hga, ← Nat.mul_div_cancel' hgb, hab]
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun d₀ hd₀ => ?_
    have hgd : g ∣ d₀ := (Finset.mem_filter.mp hd₀).2
    have hd₀_eq : g * (d₀ / g) = d₀ := Nat.mul_div_cancel' hgd
    have hdvd_iff : d₀ ∣ g * n ↔ d₀ / g ∣ n := by
      conv_lhs => rw [← hd₀_eq]
      exact mul_dvd_mul_iff_left (by omega : g ≠ 0)
    have hdiv_eq : g * n / d₀ = n / (d₀ / g) := by
      conv_lhs => rw [← hd₀_eq]
      exact Nat.mul_div_mul_left n (d₀ / g) (by omega : 0 < g)
    simp only [hd₀_eq, hdvd_iff, hdiv_eq]

/-! ### Section 2: Off-Cross Base Factor `baseFactor` and `1 / h^2` Truncation of `baseGN` -/

/-- Pure constant Euler factor `∏_{p ≤ P₀ odd prime} (1 - 1/p^2)`. -/
noncomputable def baseC0 (P₀ : ℕ) : ℝ :=
  ∏ p ∈ oddPrimesLe P₀, (1 - 1 / (p : ℝ) ^ 2)

/-- Single-variable multiplicative factor `p / (p + 1)` when `p ∣ z.norm`, else `1`. -/
noncomputable def baseU (p : ℕ) (z : GaussianInt) : ℝ :=
  if (p : ℤ) ∣ z.norm then (p : ℝ) / ((p : ℝ) + 1) else 1

/-- Joint norm-gcd factor `1 - 1/p^2` when `p ∣ z₁.norm ∧ p ∣ z₂.norm`, else `1`. -/
noncomputable def baseGN (p : ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
  if (p : ℤ) ∣ z₁.norm ∧ (p : ℤ) ∣ z₂.norm then 1 - 1 / (p : ℝ) ^ 2 else 1

/-- Exact common base factor agreeing with both `localF0` and `localF2NonJac` whenever `p ∤ Δ`. -/
noncomputable def baseFactor (p : ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
  (1 - 1 / (p : ℝ) ^ 2) * baseU p z₁ * baseU p z₂ * baseGN p z₁ z₂

lemma baseU_nonneg (p : ℕ) (z : GaussianInt) : 0 ≤ baseU p z := by
  unfold baseU; split_ifs <;> positivity

lemma baseU_le_one (p : ℕ) (z : GaussianInt) : baseU p z ≤ 1 := by
  unfold baseU; split_ifs
  · exact (div_le_one (by positivity)).mpr (by linarith)
  · exact le_rfl

lemma baseGN_bounds {p : ℕ} (hp : p.Prime) (z₁ z₂ : GaussianInt) :
    1 - 1 / (p : ℝ) ^ 2 ≤ baseGN p z₁ z₂ ∧ baseGN p z₁ z₂ ≤ 1 := by
  unfold baseGN; split_ifs
  · exact ⟨le_rfl, by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2 by positivity]⟩
  · exact ⟨by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2 by positivity], le_rfl⟩

lemma baseFactor_cases {p : ℕ} (hp : p.Prime) (z₁ z₂ : GaussianInt) :
    baseFactor p z₁ z₂ =
      if (p : ℤ) ∣ z₁.norm then
        if (p : ℤ) ∣ z₂.norm then (1 - 1 / (p : ℝ)) ^ 2 else 1 - 1 / (p : ℝ)
      else
        if (p : ℤ) ∣ z₂.norm then 1 - 1 / (p : ℝ) else 1 - 1 / (p : ℝ) ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hp1_ne : (p : ℝ) + 1 ≠ 0 := by linarith
  unfold baseFactor baseU baseGN
  by_cases h1 : (p : ℤ) ∣ z₁.norm <;> by_cases h2 : (p : ℤ) ∣ z₂.norm <;>
    simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte] <;>
    field_simp [hp_ne, hp1_ne] <;> ring

lemma baseFactor_bounds {p : ℕ} (hp : p.Prime) (hodd : Odd p) (z₁ z₂ : GaussianInt) :
    (1 - 1 / (p : ℝ)) ^ 2 ≤ baseFactor p z₁ z₂ ∧
    (4 / 9 : ℝ) ≤ baseFactor p z₁ z₂ ∧
    baseFactor p z₁ z₂ ≤ 1 := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
    have h2 := hp.two_le
    rcases hodd with ⟨m, hm⟩
    exact_mod_cast (by omega : 3 ≤ p)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have h1p_ge : (2 / 3 : ℝ) ≤ 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hp3
    linarith
  have hsq_ge : (4 / 9 : ℝ) ≤ (1 - 1 / (p : ℝ)) ^ 2 := by nlinarith
  have h1p_le1 : 1 - 1 / (p : ℝ) ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]
  have h1p2_le1 : 1 - 1 / (p : ℝ) ^ 2 ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2 by positivity]
  have hsq_le_lin : (1 - 1 / (p : ℝ)) ^ 2 ≤ 1 - 1 / (p : ℝ) := by nlinarith
  have hlin_le_sq : 1 - 1 / (p : ℝ) ≤ 1 - 1 / (p : ℝ) ^ 2 := by
    have : 1 / (p : ℝ) ^ 2 ≤ 1 / (p : ℝ) := one_div_le_one_div_of_le hp_pos (by nlinarith)
    linarith
  rw [baseFactor_cases hp z₁ z₂]
  split_ifs
  · exact ⟨le_rfl, hsq_ge, by nlinarith⟩
  · exact ⟨hsq_le_lin, hsq_ge.trans hsq_le_lin, h1p_le1⟩
  · exact ⟨hsq_le_lin, hsq_ge.trans hsq_le_lin, h1p_le1⟩
  · exact ⟨hsq_le_lin.trans hlin_le_sq, hsq_ge.trans (hsq_le_lin.trans hlin_le_sq), h1p2_le1⟩

/-- Exact evaluation of `localF0 P₀ z₁ z₂ p` when `p ≤ P₀` is an odd prime not dividing `gCross z₁ z₂`. -/
theorem localF0_eq_baseFactor_of_not_dvd {P₀ p : ℕ} (hp : p.Prime) (hle : p ≤ P₀)
    {z₁ z₂ : GaussianInt} (hnd : ¬ (p : ℤ) ∣ gCross z₁ z₂) :
    localF0 P₀ z₁ z₂ p = baseFactor p z₁ z₂ := by
  have hp_pos : 0 < p := hp.pos
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have : Fact p.Prime := ⟨hp⟩
  rw [baseFactor_cases hp z₁ z₂]
  -- Count `w ∈ (ZMod (p^1))^2` via the bijection `w ↦ (Im(w z₁), Im(w z₂))` (det = `gCross z₁ z₂ ≢ 0 mod p`)!
  let : NeZero (p ^ 1) := ⟨by positivity⟩
  have hdet_ne : ((gCross z₁ z₂ : ℤ) : ZMod p) ≠ 0 :=
    fun h0 => hnd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
  have hcast_eq : ∀ w : ZMod (p ^ 1) × ZMod (p ^ 1),
      (¬ p ∣ (gMulModP p 1 w z₁).2.val ↔ (gMulModP p 1 w z₁).2 ≠ 0) ∧
      (¬ p ∣ (gMulModP p 1 w z₂).2.val ↔ (gMulModP p 1 w z₂).2 ≠ 0) := by
    intro w
    have haux : ∀ y : ZMod (p ^ 1), ¬ p ∣ y.val ↔ y ≠ 0 := fun y => by
      have hlt : y.val < p := by simpa [pow_one] using ZMod.val_lt y
      constructor
      · intro hnd0 h0; apply hnd0; rw [h0, ZMod.val_zero]; exact dvd_zero p
      · intro hne hd; apply hne
        exact ZMod.val_injective _ (by simpa [ZMod.val_zero] using Nat.eq_zero_of_dvd_of_lt hd hlt)
    exact ⟨haux _, haux _⟩
  -- Linear map `L : (ZMod (p^1))^2 → (ZMod (p^1))^2`, `w ↦ ((gMulModP p 1 w z₁).2, (gMulModP p 1 w z₂).2)` is bijective!
  let L : ZMod (p ^ 1) × ZMod (p ^ 1) → ZMod (p ^ 1) × ZMod (p ^ 1) :=
    fun w => ((gMulModP p 1 w z₁).2, (gMulModP p 1 w z₂).2)
  have hL_bij : Function.Bijective L := by
    have hinj : Function.Injective L := by
      intro w₁ w₂ heq
      have h1 : (w₁.1 - w₂.1) * (z₁.im : ZMod (p ^ 1)) + (w₁.2 - w₂.2) * (z₁.re : ZMod (p ^ 1)) = 0 := by
        have := congrArg Prod.fst heq; unfold L gMulModP at this; dsimp only at this; linear_combination this
      have h2 : (w₁.1 - w₂.1) * (z₂.im : ZMod (p ^ 1)) + (w₁.2 - w₂.2) * (z₂.re : ZMod (p ^ 1)) = 0 := by
        have := congrArg Prod.snd heq; unfold L gMulModP at this; dsimp only at this; linear_combination this
      have hm1 : ((gCross z₁ z₂ : ℤ) : ZMod (p ^ 1)) * (w₁.1 - w₂.1) = 0 := by
        unfold gCross; push_cast; linear_combination -(z₂.re : ZMod (p ^ 1)) * h1 + (z₁.re : ZMod (p ^ 1)) * h2
      have hm2 : ((gCross z₁ z₂ : ℤ) : ZMod (p ^ 1)) * (w₁.2 - w₂.2) = 0 := by
        unfold gCross; push_cast; linear_combination (z₂.im : ZMod (p ^ 1)) * h1 - (z₁.im : ZMod (p ^ 1)) * h2
      have hdom : ∀ x : ZMod (p ^ 1), ((gCross z₁ z₂ : ℤ) : ZMod (p ^ 1)) * x = 0 → x = 0 := by
        intro x hx
        have hm := congrArg (ZMod.castHom (dvd_of_eq (pow_one p).symm) (ZMod p)) hx
        rw [map_mul, map_zero, map_intCast] at hm
        have hx0 := (mul_eq_zero.mp hm).resolve_left hdet_ne
        have hlt : x.val < p := by simpa [pow_one] using ZMod.val_lt x
        have hd : p ∣ x.val := (ZMod.natCast_eq_zero_iff x.val p).mp (by simpa [ZMod.castHom_apply] using hx0)
        exact ZMod.val_injective _ (by simpa using Nat.eq_zero_of_dvd_of_lt hd hlt)
      exact Prod.ext (sub_eq_zero.mp (hdom _ hm1)) (sub_eq_zero.mp (hdom _ hm2))
    exact Finite.injective_iff_bijective.mp hinj
  have hcard_box : ∀ (P₁ P₂ : ZMod (p ^ 1) → Prop),
      (Finset.univ.filter (fun w : ZMod (p ^ 1) × ZMod (p ^ 1) => P₁ (L w).1 ∧ P₂ (L w).2)).card =
      ((Finset.univ.filter P₁).card) * ((Finset.univ.filter P₂).card) := by
    intro P₁ P₂
    rw [← Finset.card_product]
    refine Finset.card_bij (fun w _ => L w) ?_ ?_ ?_
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨_, h1, h2⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
    · intro w₁ _ w₂ _ h; exact hL_bij.1 h
    · intro y hy
      rcases Finset.mem_product.mp hy with ⟨hy1, hy2⟩
      obtain ⟨w, hw⟩ := hL_bij.2 y
      refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hw⟩
      · rw [hw]; exact (Finset.mem_filter.mp hy1).2
      · rw [hw]; exact (Finset.mem_filter.mp hy2).2
  have hcard_univ : (Finset.univ : Finset (ZMod (p ^ 1))).card = p := by rw [Finset.card_univ, ZMod.card, pow_one]
  have hcard_nz : ((Finset.univ : Finset (ZMod (p ^ 1))).filter (fun y => y ≠ 0)).card = p - 1 := by
    have h1 : (Finset.univ : Finset (ZMod (p ^ 1))).filter (fun y => y ≠ 0) = Finset.univ.erase 0 := by
      ext y; simp [Finset.mem_erase]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ 0), hcard_univ]
  have hp1 : 1 ≤ p := hp.one_le
  unfold localF0 localS0Factor
  by_cases h1 : (p : ℤ) ∣ z₁.norm <;> by_cases h2 : (p : ℤ) ∣ z₂.norm
  · simp only [Finset.notMem_empty, Finset.mem_singleton_self, ↓reduceIte, hle, hp_pos, ↓reduceDIte,
      h1, h2, true_or, not_true_eq_false, false_or, sub_zero]
    have hcard : (Finset.univ.filter (fun w : ZMod (p ^ 1) × ZMod (p ^ 1) =>
        ¬ p ∣ (gMulModP p 1 w z₁).2.val ∧ ¬ p ∣ (gMulModP p 1 w z₂).2.val)).card = (p - 1) * (p - 1) := by
      have hfeq : (Finset.univ.filter (fun w : ZMod (p ^ 1) × ZMod (p ^ 1) =>
          ¬ p ∣ (gMulModP p 1 w z₁).2.val ∧ ¬ p ∣ (gMulModP p 1 w z₂).2.val)) =
          Finset.univ.filter (fun w => (L w).1 ≠ 0 ∧ (L w).2 ≠ 0) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, L, (hcast_eq w).1, (hcast_eq w).2]
      calc (Finset.univ.filter (fun w : ZMod (p ^ 1) × ZMod (p ^ 1) =>
            ¬ p ∣ (gMulModP p 1 w z₁).2.val ∧ ¬ p ∣ (gMulModP p 1 w z₂).2.val)).card
          = (Finset.univ.filter (fun w => (L w).1 ≠ 0 ∧ (L w).2 ≠ 0)).card := congrArg Finset.card hfeq
        _ = ((Finset.univ.filter (fun y : ZMod (p ^ 1) => y ≠ 0)).card) *
            ((Finset.univ.filter (fun y : ZMod (p ^ 1) => y ≠ 0)).card) := by
              convert hcard_box (fun y => y ≠ 0) (fun y => y ≠ 0)
        _ = (p - 1) * (p - 1) := by rw [hcard_nz]
    rw [hcard]; push_cast [Nat.cast_sub hp1]; field_simp [hp_ne]
  · simp only [Finset.notMem_empty, Finset.mem_singleton_self, ↓reduceIte, hle, hp_pos, ↓reduceDIte,
      h1, h2, true_or, not_true_eq_false, false_or, not_false_eq_true, and_true, sub_zero]
    have hcard : (Finset.univ.filter (fun w : ZMod (p ^ 1) × ZMod (p ^ 1) =>
        ¬ p ∣ (gMulModP p 1 w z₁).2.val)).card = (p - 1) * p := by
      have hfeq : (Finset.univ.filter (fun w : ZMod (p ^ 1) × ZMod (p ^ 1) => ¬ p ∣ (gMulModP p 1 w z₁).2.val)) =
          Finset.univ.filter (fun w => (L w).1 ≠ 0 ∧ True) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, L, (hcast_eq w).1]
      calc (Finset.univ.filter (fun w : ZMod (p ^ 1) × ZMod (p ^ 1) => ¬ p ∣ (gMulModP p 1 w z₁).2.val)).card
          = (Finset.univ.filter (fun w => (L w).1 ≠ 0 ∧ True)).card := congrArg Finset.card hfeq
        _ = ((Finset.univ.filter (fun y : ZMod (p ^ 1) => y ≠ 0)).card) *
            ((Finset.univ.filter (fun _ : ZMod (p ^ 1) => True)).card) := by
              convert hcard_box (fun y => y ≠ 0) (fun _ => True)
        _ = (p - 1) * p := by rw [hcard_nz, Finset.filter_true, hcard_univ]
    rw [hcard]; push_cast [Nat.cast_sub hp1]; field_simp [hp_ne]
  · simp only [Finset.notMem_empty, Finset.mem_singleton_self, ↓reduceIte, hle, hp_pos, ↓reduceDIte,
      h1, h2, or_true, true_or, not_true_eq_false, false_or, not_false_eq_true, true_and, sub_zero]
    have hcard : (Finset.univ.filter (fun w : ZMod (p ^ 1) × ZMod (p ^ 1) =>
        ¬ p ∣ (gMulModP p 1 w z₂).2.val)).card = p * (p - 1) := by
      have hfeq : (Finset.univ.filter (fun w : ZMod (p ^ 1) × ZMod (p ^ 1) => ¬ p ∣ (gMulModP p 1 w z₂).2.val)) =
          Finset.univ.filter (fun w => True ∧ (L w).2 ≠ 0) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, L, (hcast_eq w).2]
      calc (Finset.univ.filter (fun w : ZMod (p ^ 1) × ZMod (p ^ 1) => ¬ p ∣ (gMulModP p 1 w z₂).2.val)).card
          = (Finset.univ.filter (fun w => True ∧ (L w).2 ≠ 0)).card := congrArg Finset.card hfeq
        _ = ((Finset.univ.filter (fun _ : ZMod (p ^ 1) => True)).card) *
            ((Finset.univ.filter (fun y : ZMod (p ^ 1) => y ≠ 0)).card) := by
              convert hcard_box (fun _ => True) (fun y => y ≠ 0)
        _ = p * (p - 1) := by rw [hcard_nz, Finset.filter_true, hcard_univ]
    rw [hcard]; push_cast [Nat.cast_sub hp1]; field_simp [hp_ne]
  · simp only [Finset.notMem_empty, Finset.mem_singleton_self, ↓reduceIte, hle, hp_pos, ↓reduceDIte,
      h1, h2, or_self, not_false_eq_true, true_or, and_self, Finset.filter_true, Finset.card_univ,
      Fintype.card_prod, ZMod.card, pow_one]
    push_cast; field_simp [hp_ne]

theorem localF2NonJac_eq_baseFactor_of_not_dvd {P₀ p : ℕ} (hp : p.Prime) (hle : p ≤ P₀)
    {z₁ z₂ : GaussianInt} (hnd : ¬ (p : ℤ) ∣ gCross z₁ z₂) :
    localF2NonJac P₀ z₁ z₂ p = baseFactor p z₁ z₂ := by
  have hval0 : padicValNat p (gCross z₁ z₂).natAbs = 0 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd (fun h => hnd (Int.natCast_dvd.mpr h))
  unfold localF2NonJac
  rw [if_neg (fun h => by omega)]
  unfold localF2
  rw [localS2Factor_eq_localS0Factor_of_not_dvd ∅ hp (fun h => (Finset.notMem_empty p h).elim) hnd,
      localS2Factor_eq_localS0Factor_of_not_dvd {p} hp (fun h => by rw [Finset.mem_singleton.mp h]; exact hle) hnd]
  exact localF0_eq_baseFactor_of_not_dvd hp hle hnd

/-- Universal pointwise bound `|localF2 P₀ z₁ z₂ p| ≤ v_p(|Δ|) + 1` for odd prime `p ≤ P₀`
and primitive `z₁, z₂`. -/
lemma abs_localF2_le_padicVal_add_one {P₀ p : ℕ} (hp : p.Prime) (hodd : Odd p) (hle : p ≤ P₀)
    {z₁ z₂ : GaussianInt} (hz₁ : IsPrimitive z₁) (hz₂ : IsPrimitive z₂) :
    |localF2 P₀ z₁ z₂ p| ≤ ((padicValNat p (gCross z₁ z₂).natAbs + 1 : ℕ) : ℝ) := by
  set e := padicValNat p (gCross z₁ z₂).natAbs
  have h0_nn : 0 ≤ localS2Factor P₀ ∅ z₁ z₂ p := localS2Factor_nonneg P₀ ∅ z₁ z₂ p
  have h1_nn : 0 ≤ localS2Factor P₀ {p} z₁ z₂ p := localS2Factor_nonneg P₀ {p} z₁ z₂ p
  have h0_le : localS2Factor P₀ ∅ z₁ z₂ p ≤ ((e + 1 : ℕ) : ℝ) :=
    localS2Factor_not_mem_le P₀ hp hodd (Finset.notMem_empty p) hz₁ hz₂
  have h1_le : localS2Factor P₀ {p} z₁ z₂ p ≤ ((e + 1 : ℕ) : ℝ) := by
    have h := localS2Factor_mem_le P₀ hp hodd (Finset.mem_singleton_self p) hle hz₁ hz₂
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have h2 := hp.two_le; rcases hodd with ⟨m, hm⟩; exact_mod_cast (by omega : 3 ≤ p)
    split_ifs at h with hdvd
    · refine h.trans ?_
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < (p : ℝ))]
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) e]
    · refine h.trans ?_
      have h1 : 1 / (p : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) e]
  unfold localF2
  rw [abs_le]; constructor <;> linarith

lemma abs_localF2NonJac_le_padicVal_add_one {P₀ p : ℕ} (hp : p.Prime) (hodd : Odd p) (hle : p ≤ P₀)
    {z₁ z₂ : GaussianInt} (hz₁ : IsPrimitive z₁) (hz₂ : IsPrimitive z₂) :
    |localF2NonJac P₀ z₁ z₂ p| ≤ ((padicValNat p (gCross z₁ z₂).natAbs + 1 : ℕ) : ℝ) := by
  unfold localF2NonJac
  split_ifs with h
  · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have h1p_nn : 0 ≤ 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr (by exact_mod_cast hp.one_le)
      linarith
    rw [abs_of_nonneg h1p_nn, h.1]; push_cast
    linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]
  · exact abs_localF2_le_padicVal_add_one hp hodd hle hz₁ hz₂

/-- Lower bound `1 / 2 ≤ ∏_{p ≤ P₀ odd prime} (1 - 1/p^2)`. -/
lemma baseC0_ge_half (P₀ : ℕ) : (1 / 2 : ℝ) ≤ baseC0 P₀ := by
  have hprod : ∀ S : Finset ℕ, (∀ p ∈ S, (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2 ∧ 1 / (p : ℝ) ^ 2 ≤ 1) →
      1 - ∑ p ∈ S, (1 / (p : ℝ) ^ 2) ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have ha_bd := hS a (Finset.mem_insert_self a s)
      have hs_bd : ∀ p ∈ s, (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2 ∧ 1 / (p : ℝ) ^ 2 ≤ 1 :=
        fun p hp => hS p (Finset.mem_insert_of_mem hp)
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have hih := ih hs_bd
      have hnn_sum : 0 ≤ ∑ p ∈ s, (1 / (p : ℝ) ^ 2) := Finset.sum_nonneg fun p hp => (hs_bd p hp).1
      nlinarith
  have hsum : ∑ p ∈ oddPrimesLe P₀, (1 / (p : ℝ) ^ 2) ≤ 1 / 2 := by
    have hsub : oddPrimesLe P₀ ⊆ Finset.Icc 3 (max 3 P₀) := by
      intro p hp
      have hi := mem_oddPrimesLe_iff.mp hp
      have h2 := hi.1.two_le
      rcases hi.2.1 with ⟨m, hm⟩
      exact Finset.mem_Icc.mpr ⟨by omega, le_trans hi.2.2 (le_max_right 3 P₀)⟩
    have h1 : ∀ n ∈ Finset.Icc 3 (max 3 P₀),
        (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
      intro n hn
      have h3 : 3 ≤ n := (Finset.mem_Icc.mp hn).1
      have h3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      rw [hcast, div_sub_div _ _ (by linarith) hn_pos.ne', div_le_div_iff₀ (by positivity) (by nlinarith)]
      nlinarith
    have htele : ∀ N : ℕ, 3 ≤ N →
        ∑ n ∈ Finset.Icc 3 N, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) = 1 / 2 - 1 / (N : ℝ) := by
      intro N hN
      induction N with
      | zero => omega
      | succ m ih =>
        by_cases hm : m = 2
        · subst hm; norm_num
        · have hm3 : 3 ≤ m := by omega
          have hIcc : Finset.Icc 3 (m + 1) = insert (m + 1) (Finset.Icc 3 m) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih hm3]
          simp only [Nat.add_sub_cancel]; ring
    calc ∑ p ∈ oddPrimesLe P₀, (1 / (p : ℝ) ^ 2)
        ≤ ∑ n ∈ Finset.Icc 3 (max 3 P₀), (1 / (n : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ n ∈ Finset.Icc 3 (max 3 P₀), (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := Finset.sum_le_sum h1
      _ = 1 / 2 - 1 / ((max 3 P₀ : ℕ) : ℝ) := htele (max 3 P₀) (le_max_left 3 P₀)
      _ ≤ 1 / 2 := by linarith [show (0 : ℝ) ≤ 1 / ((max 3 P₀ : ℕ) : ℝ) by positivity]
  have hbd : ∀ p ∈ oddPrimesLe P₀, (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2 ∧ 1 / (p : ℝ) ^ 2 ≤ 1 := by
    intro p hp
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_oddPrimesLe_iff.mp hp).1.two_le
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by nlinarith)⟩
  unfold baseC0
  linarith [hprod (oddPrimesLe P₀) hbd]

lemma prod_baseGN_ge_half (P₀ : ℕ) (z₁ z₂ : GaussianInt) :
    (1 / 2 : ℝ) ≤ ∏ p ∈ oddPrimesLe P₀, baseGN p z₁ z₂ := by
  refine (baseC0_ge_half P₀).trans ?_
  unfold baseC0
  refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => (baseGN_bounds (mem_oddPrimesLe_iff.mp hp).1 z₁ z₂).1)
  have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_oddPrimesLe_iff.mp hp).1.two_le
  have : 1 / (p : ℝ) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  linarith

/-- Exact Dirichlet truncation of `∏_{p ≤ P₀ odd prime} baseGN p z₁ z₂` at `h ≤ H_gn`:
tail error is universally bounded by `1 / H_gn`. -/
noncomputable def truncBaseGN (P₀ H_gn : ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
  ∑ h ∈ (Finset.Icc 1 H_gn).filter (fun h => Odd h ∧ Squarefree h ∧ ∀ p ∈ h.primeFactors, p ≤ P₀),
    if (h : ℤ) ∣ z₁.norm ∧ (h : ℤ) ∣ z₂.norm then (-1 : ℝ) ^ h.primeFactors.card / (h : ℝ) ^ 2 else 0

lemma abs_prod_baseGN_sub_trunc_le (P₀ H_gn : ℕ) (hH : 1 ≤ H_gn) (z₁ z₂ : GaussianInt) :
    |(∏ p ∈ oddPrimesLe P₀, baseGN p z₁ z₂) - truncBaseGN P₀ H_gn z₁ z₂| ≤ 1 / (H_gn : ℝ) := by
  set U : Finset ℕ := (oddPrimesLe P₀).filter (fun p => (p : ℤ) ∣ z₁.norm ∧ (p : ℤ) ∣ z₂.norm)
  have hprod_eq : ∏ p ∈ oddPrimesLe P₀, baseGN p z₁ z₂ =
      ∑ S ∈ U.powerset, (-1 : ℝ) ^ S.card / (((∏ p ∈ S, p) : ℕ) : ℝ) ^ 2 := by
    have hsub : U ⊆ oddPrimesLe P₀ := Finset.filter_subset _ _
    rw [← Finset.prod_sdiff hsub]
    have h1 : ∏ p ∈ oddPrimesLe P₀ \ U, baseGN p z₁ z₂ = 1 :=
      Finset.prod_eq_one fun p hp => by
        unfold baseGN
        rw [if_neg fun h => (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, h⟩)]
    have h2 : ∏ p ∈ U, baseGN p z₁ z₂ = ∏ p ∈ U, ((-1 / (p : ℝ) ^ 2) + 1) :=
      Finset.prod_congr rfl fun p hp => by
        unfold baseGN; rw [if_pos (Finset.mem_filter.mp hp).2]; ring
    rw [h1, one_mul, h2, Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Finset.prod_const_one, mul_one]
    have hrew : ∀ p ∈ S, (-1 / (p : ℝ) ^ 2 : ℝ) = (-1 : ℝ) * (1 / (p : ℝ) ^ 2) := fun _ _ => by ring
    rw [Finset.prod_congr rfl hrew, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow, ← Nat.cast_prod]
    ring
  -- Biject `S ∈ U.powerset` with `h = ∏ p ∈ S, p`
  have hU_prime : ∀ p : ℕ, p ∈ U → p.Prime ∧ Odd p ∧ p ≤ P₀ := fun p hp =>
    mem_oddPrimesLe_iff.mp (Finset.mem_filter.mp hp).1
  have hpf_prod : ∀ S ⊆ U, (∏ p ∈ S, p).primeFactors = S := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | insert p s hp ih =>
      have hpp := (hU_prime p (hS (Finset.mem_insert_self p s))).1
      have hs_sub : s ⊆ U := Finset.Subset.trans (Finset.subset_insert p s) hS
      have hs_ne : ∏ q ∈ s, q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hU_prime q (hs_sub hq)).1.ne_zero
      rw [Finset.prod_insert hp, Nat.primeFactors_mul hpp.ne_zero hs_ne, hpp.primeFactors, ih hs_sub,
          Finset.singleton_union]
  have hsqf_prod : ∀ S ⊆ U, Squarefree (∏ p ∈ S, p) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | insert p s hp ih =>
      have hpp := (hU_prime p (hS (Finset.mem_insert_self p s))).1
      have hs_sub : s ⊆ U := Finset.Subset.trans (Finset.subset_insert p s) hS
      have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
        Nat.Coprime.prod_right fun q hq =>
          (Nat.coprime_primes hpp (hU_prime q (hs_sub hq)).1).mpr (fun heq => hp (heq ▸ hq))
      rw [Finset.prod_insert hp]
      exact (Nat.squarefree_mul hcop).mpr ⟨hpp.squarefree, ih hs_sub⟩
  have hodd_prod : ∀ S ⊆ U, Odd (∏ p ∈ S, p) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | insert p s hp ih =>
      rw [Finset.prod_insert hp]
      exact (hU_prime p (hS (Finset.mem_insert_self p s))).2.1.mul (ih (Finset.Subset.trans (Finset.subset_insert p s) hS))
  have hdvd_prod : ∀ S ⊆ U, ((∏ p ∈ S, p : ℕ) : ℤ) ∣ z₁.norm ∧ ((∏ p ∈ S, p : ℕ) : ℤ) ∣ z₂.norm := by
    intro S hS
    have hcop_pair : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Nat.Coprime a b := fun a ha b hb hne =>
      (Nat.coprime_primes (hU_prime a (hS ha)).1 (hU_prime b (hS hb)).1).mpr hne
    have hprod_dvd : ∀ N : ℕ, (∀ p ∈ S, p ∣ N) → (∏ p ∈ S, p) ∣ N := by
      intro N hN
      clear hcop_pair
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hs_sub : s ⊆ U := Finset.Subset.trans (Finset.subset_insert a s) hS
        have hcop_a : Nat.Coprime a (∏ b ∈ s, b) :=
          Nat.Coprime.prod_right fun b hb =>
            (Nat.coprime_primes (hU_prime a (hS (Finset.mem_insert_self a s))).1 (hU_prime b (hs_sub hb)).1).mpr
              (fun h => ha (h ▸ hb))
        rw [Finset.prod_insert ha]
        exact hcop_a.mul_dvd_of_dvd_of_dvd (hN a (Finset.mem_insert_self a s))
          (ih hs_sub fun b hb => hN b (Finset.mem_insert_of_mem hb))
    exact ⟨Int.natCast_dvd.mpr (hprod_dvd _ fun p hp => Int.natCast_dvd.mp (Finset.mem_filter.mp (hS hp)).2.1),
           Int.natCast_dvd.mpr (hprod_dvd _ fun p hp => Int.natCast_dvd.mp (Finset.mem_filter.mp (hS hp)).2.2)⟩
  -- Split `U.powerset` into `∏ p ∈ S, p ≤ H_gn` (equals `truncBaseGN`) and `H_gn < ∏ p ∈ S, p` (tail)
  have htrunc_eq : truncBaseGN P₀ H_gn z₁ z₂ =
      ∑ S ∈ U.powerset.filter (fun S => ∏ p ∈ S, p ≤ H_gn), (-1 : ℝ) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ) ^ 2 := by
    unfold truncBaseGN
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun S _ => ∏ p ∈ S, p) ?_ ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSp, hle⟩
      have hS_sub : S ⊆ U := Finset.mem_powerset.mp hSp
      have hpos : 1 ≤ ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hU_prime p (hS_sub hp)).1.pos
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩,
        hodd_prod S hS_sub, hsqf_prod S hS_sub, ?_⟩, hdvd_prod S hS_sub⟩
      rw [hpf_prod S hS_sub]
      intro p hp; exact (hU_prime p (hS_sub hp)).2.2
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := hpf_prod S₁ (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1)
      have h2 := hpf_prod S₂ (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1)
      rw [← h1, ← h2, heq]
    · intro h hh
      rcases Finset.mem_filter.mp hh with ⟨hh1, hd1, hd2⟩
      rcases Finset.mem_filter.mp hh1 with ⟨hhI, hodd, hsqf, hsm⟩
      have hsubU : h.primeFactors ⊆ U := by
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpd := Nat.dvd_of_mem_primeFactors hp
        refine Finset.mem_filter.mpr ⟨mem_oddPrimesLe_iff.mpr ⟨hpp, Odd.of_dvd_nat hodd hpd, hsm p hp⟩,
          dvd_trans (Int.natCast_dvd_natCast.mpr hpd) hd1,
          dvd_trans (Int.natCast_dvd_natCast.mpr hpd) hd2⟩
      have hprod_h : ∏ p ∈ h.primeFactors, p = h := Nat.prod_primeFactors_of_squarefree hsqf
      refine ⟨h.primeFactors, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsubU, by
        rw [hprod_h]; exact (Finset.mem_Icc.mp hhI).2⟩, hprod_h⟩
    · intro S hS
      rw [hpf_prod S (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)]
  rw [hprod_eq, htrunc_eq]
  have hdiff :
      (∑ S ∈ U.powerset, (-1 : ℝ) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ) ^ 2) -
      (∑ S ∈ U.powerset.filter (fun S => ∏ p ∈ S, p ≤ H_gn), (-1 : ℝ) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ) ^ 2) =
      ∑ S ∈ U.powerset.filter (fun S => H_gn < ∏ p ∈ S, p), (-1 : ℝ) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ) ^ 2 := by
    have hsp := Finset.sum_filter_add_sum_filter_not U.powerset (fun S => ∏ p ∈ S, p ≤ H_gn)
      (fun S => (-1 : ℝ) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ) ^ 2)
    have hnot : U.powerset.filter (fun S => ¬ (∏ p ∈ S, p ≤ H_gn)) =
        U.powerset.filter (fun S => H_gn < ∏ p ∈ S, p) := by
      ext S; simp only [Finset.mem_filter, not_le]
    rw [hnot] at hsp; linarith
  rw [hdiff]
  set Tail := U.powerset.filter (fun S => H_gn < ∏ p ∈ S, p)
  by_cases hne : Tail.Nonempty
  · set M := (Tail.image (fun S => ∏ p ∈ S, p)).max' (hne.image _)
    have hM_gt : H_gn < M := by
      have hmem := Finset.max'_mem (Tail.image (fun S => ∏ p ∈ S, p)) (hne.image _)
      rcases Finset.mem_image.mp hmem with ⟨S, hS, hSe⟩
      have hSe' : ∏ p ∈ S, p = M := hSe
      rw [← hSe']; exact (Finset.mem_filter.mp hS).2
    have hinjT : Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) (Tail : Set (Finset ℕ)) := by
      intro S₁ hS₁ S₂ hS₂ heq
      have heq' : ∏ p ∈ S₁, p = ∏ p ∈ S₂, p := heq
      have h1 := hpf_prod S₁ (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hS₁)).1)
      have h2 := hpf_prod S₂ (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hS₂)).1)
      rw [← h1, ← h2, heq']
    have himg_sub : Tail.image (fun S => ∏ p ∈ S, p) ⊆ Finset.Icc (H_gn + 1) M := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨S, hS, rfl⟩
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hS).2, Finset.le_max' _ _ hn⟩
    have htele : ∀ K : ℕ, H_gn + 1 ≤ K →
        ∑ n ∈ Finset.Icc (H_gn + 1) K, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
        1 / (H_gn : ℝ) - 1 / (K : ℝ) := by
      intro K hK
      induction K with
      | zero => omega
      | succ m ih =>
        by_cases hm : m = H_gn
        · subst hm; simp
        · have hm_ge : H_gn + 1 ≤ m := by omega
          have hIcc : Finset.Icc (H_gn + 1) (m + 1) = insert (m + 1) (Finset.Icc (H_gn + 1) m) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih hm_ge]
          simp only [Nat.add_sub_cancel]; ring
    calc |∑ S ∈ Tail, (-1 : ℝ) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ) ^ 2|
        ≤ ∑ S ∈ Tail, |(-1 : ℝ) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℝ) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ S ∈ Tail, (1 / ((∏ p ∈ S, p : ℕ) : ℝ) ^ 2) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (sq_nonneg _)]
      _ = ∑ n ∈ Tail.image (fun S => ∏ p ∈ S, p), (1 / (n : ℝ) ^ 2) :=
          (Finset.sum_image (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) hinjT).symm
      _ ≤ ∑ n ∈ Finset.Icc (H_gn + 1) M, (1 / (n : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => by positivity)
      _ ≤ ∑ n ∈ Finset.Icc (H_gn + 1) M, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn2 : 2 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
          have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
          have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
          rw [hcast, div_sub_div _ _ (by linarith) hn_pos.ne', div_le_div_iff₀ (by positivity) (by nlinarith)]
          nlinarith
      _ = 1 / (H_gn : ℝ) - 1 / (M : ℝ) := htele M hM_gt
      _ ≤ 1 / (H_gn : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, abs_zero]
    positivity

/-! ### Section 3: 1D Polar Fejér Separation and Exact `z₁ · z₂ ≤ 0` Vanishing -/

/-- Exact vanishing of `polarDispKernel δ z₁ z₂` whenever `z₁.re * z₂.re + z₁.im * z₂.im ≤ 0`. -/
theorem polarDispKernel_eq_zero_of_dot_nonpos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {z₁ z₂ : GaussianInt} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (hdot : z₁.re * z₂.re + z₁.im * z₂.im ≤ 0) :
    polarDispKernel δ z₁ z₂ = 0 := by
  unfold polarDispKernel
  suffices hpt : ∀ φ : ℝ,
      polarAngWeight δ (φ + Complex.arg (gToComplex z₁)) *
      polarAngWeight δ (φ + Complex.arg (gToComplex z₂)) = 0 by
    simp_rw [hpt, intervalIntegral.integral_zero, zero_div]
  intro φ
  unfold polarAngWeight
  split_ifs with h1 h2
  · exfalso
    -- `cos(φ + θ₁) > 0, sin(φ + θ₁) > 0` and `cos(φ + θ₂) > 0, sin(φ + θ₂) > 0`
    -- implies `cos(θ₁ - θ₂) = cos(φ+θ₁)cos(φ+θ₂) + sin(φ+θ₁)sin(φ+θ₂) > 0`, contradicting `z₁ · z₂ ≤ 0`!
    set θ₁ := Complex.arg (gToComplex z₁)
    set θ₂ := Complex.arg (gToComplex z₂)
    have hs1 : 0 < Real.sin (φ + θ₁) := lt_of_lt_of_le hδ0 h1.2
    have hs2 : 0 < Real.sin (φ + θ₂) := lt_of_lt_of_le hδ0 h2.2
    have hcos_pos : 0 < Real.cos (θ₁ - θ₂) := by
      have hid : θ₁ - θ₂ = (φ + θ₁) - (φ + θ₂) := by ring
      rw [hid, Real.cos_sub]
      nlinarith [mul_pos h1.1 h2.1, mul_pos hs1 hs2]
    have hz1C : gToComplex z₁ ≠ 0 := by
      intro h0; apply hz₁; ext
      · have hre : (z₁.re : ℝ) = 0 := by simpa [gToComplex] using congrArg Complex.re h0
        exact_mod_cast hre
      · have him : (z₁.im : ℝ) = 0 := by simpa [gToComplex] using congrArg Complex.im h0
        exact_mod_cast him
    have hz2C : gToComplex z₂ ≠ 0 := by
      intro h0; apply hz₂; ext
      · have hre : (z₂.re : ℝ) = 0 := by simpa [gToComplex] using congrArg Complex.re h0
        exact_mod_cast hre
      · have him : (z₂.im : ℝ) = 0 := by simpa [gToComplex] using congrArg Complex.im h0
        exact_mod_cast him
    have hn1 : 0 < ‖gToComplex z₁‖ := norm_pos_iff.mpr hz1C
    have hn2 : 0 < ‖gToComplex z₂‖ := norm_pos_iff.mpr hz2C
    have hre1 : (z₁.re : ℝ) = Real.cos θ₁ * ‖gToComplex z₁‖ := by
      have h := Complex.cos_arg hz1C
      have h1' := congrArg (· * ‖gToComplex z₁‖) h
      rw [div_mul_cancel₀ _ hn1.ne'] at h1'; exact h1'.symm
    have him1 : (z₁.im : ℝ) = Real.sin θ₁ * ‖gToComplex z₁‖ := by
      have h := Complex.sin_arg (gToComplex z₁)
      have h1' := congrArg (· * ‖gToComplex z₁‖) h
      rw [div_mul_cancel₀ _ hn1.ne'] at h1'; exact h1'.symm
    have hre2 : (z₂.re : ℝ) = Real.cos θ₂ * ‖gToComplex z₂‖ := by
      have h := Complex.cos_arg hz2C
      have h1' := congrArg (· * ‖gToComplex z₂‖) h
      rw [div_mul_cancel₀ _ hn2.ne'] at h1'; exact h1'.symm
    have him2 : (z₂.im : ℝ) = Real.sin θ₂ * ‖gToComplex z₂‖ := by
      have h := Complex.sin_arg (gToComplex z₂)
      have h1' := congrArg (· * ‖gToComplex z₂‖) h
      rw [div_mul_cancel₀ _ hn2.ne'] at h1'; exact h1'.symm
    have hdotR : (z₁.re : ℝ) * (z₂.re : ℝ) + (z₁.im : ℝ) * (z₂.im : ℝ) =
        ‖gToComplex z₁‖ * ‖gToComplex z₂‖ * Real.cos (θ₁ - θ₂) := by
      rw [hre1, him1, hre2, him2, Real.cos_sub]; ring
    have hdot_le : (z₁.re : ℝ) * (z₂.re : ℝ) + (z₁.im : ℝ) * (z₂.im : ℝ) ≤ 0 := by exact_mod_cast hdot
    have hprod_pos : 0 < ‖gToComplex z₁‖ * ‖gToComplex z₂‖ * Real.cos (θ₁ - θ₂) :=
      mul_pos (mul_pos hn1 hn2) hcos_pos
    linarith
  · ring
  · ring
  · ring

/-- Rescaled `π/2`-periodic smooth angular profile `2 * rampProfile2Pi δ ε (4 * v)`. -/
noncomputable def polarRampProf (δ ε v : ℝ) : ℝ :=
  2 * rampProfile2Pi δ ε (4 * v)

/-- `2π`-periodic degree-`K` Fejér polynomial approximating `polarAngWeight δ θ`. -/
noncomputable def polarFejerPoly (δ ε : ℝ) (K : ℕ) (θ : ℝ) : ℝ :=
  (2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2), polarRampProf δ ε u * fejer4 K (θ / 4 - u)

/-- Polar Fejér separated kernel approximating `polarDispKernel δ z₁ z₂`. -/
noncomputable def polarFejerKernel (δ ε : ℝ) (K : ℕ) (z₁ z₂ : GaussianInt) : ℝ :=
  (∫ φ in (0 : ℝ)..(2 * Real.pi),
    polarFejerPoly δ ε K (φ + Complex.arg (gToComplex z₁)) *
    polarFejerPoly δ ε K (φ + Complex.arg (gToComplex z₂))) /
  Real.sqrt (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ))

lemma polarRampProf_periodic (δ ε v : ℝ) :
    polarRampProf δ ε (v + Real.pi / 2) = polarRampProf δ ε v := by
  unfold polarRampProf
  rw [show 4 * (v + Real.pi / 2) = 4 * v + 2 * Real.pi by ring, rampProfile2Pi_periodic]

lemma polarRampProf_abs_le {δ ε : ℝ} (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16)
    (hε0 : 0 < ε) (hεδ : ε ≤ δ / 4) (v : ℝ) :
    |polarRampProf δ ε v| ≤ 2 * δ ^ (-(1 : ℝ) / 2) := by
  unfold polarRampProf
  rw [abs_mul, abs_of_pos two_pos]
  exact mul_le_mul_of_nonneg_left (rampProfile2Pi_abs_le hδ0 hδ16 hε0 hεδ _) zero_le_two

lemma polarRampProf_lipschitz {δ ε : ℝ} (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16)
    (hε0 : 0 < ε) (hεδ : ε ≤ δ / 4) (v₁ v₂ : ℝ) :
    |polarRampProf δ ε v₁ - polarRampProf δ ε v₂| ≤ (8 * δ ^ (-(1 : ℝ) / 2) / ε) * |v₁ - v₂| := by
  unfold polarRampProf
  rw [← mul_sub, abs_mul, abs_of_pos two_pos]
  have h1 := rampProfile2Pi_lipschitz hδ0 hδ16 hε0 hεδ (4 * v₁) (4 * v₂)
  have h4 : |4 * v₁ - 4 * v₂| = 4 * |v₁ - v₂| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  rw [h4] at h1
  calc 2 * |rampProfile2Pi δ ε (4 * v₁) - rampProfile2Pi δ ε (4 * v₂)|
      ≤ 2 * (δ ^ (-(1 : ℝ) / 2) / ε * (4 * |v₁ - v₂|)) := mul_le_mul_of_nonneg_left h1 zero_le_two
    _ = (8 * δ ^ (-(1 : ℝ) / 2) / ε) * |v₁ - v₂| := by ring

lemma polarRampProf_continuous {δ ε : ℝ} (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16)
    (hε0 : 0 < ε) (hεδ : ε ≤ δ / 4) : Continuous (polarRampProf δ ε) := by
  refine Metric.continuous_iff.mpr fun v r hr => ?_
  set L : ℝ := 8 * δ ^ (-(1 : ℝ) / 2) / ε + 1
  have hL : 0 < L := by positivity
  refine ⟨r / L, div_pos hr hL, fun w hw => ?_⟩
  rw [Real.dist_eq] at hw ⊢
  have hlip := polarRampProf_lipschitz hδ0 hδ16 hε0 hεδ w v
  have hle1 : 8 * δ ^ (-(1 : ℝ) / 2) / ε ≤ L := by dsimp only [L]; linarith
  calc |polarRampProf δ ε w - polarRampProf δ ε v|
      ≤ (8 * δ ^ (-(1 : ℝ) / 2) / ε) * |w - v| := hlip
    _ ≤ L * |w - v| := mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
    _ < L * (r / L) := mul_lt_mul_of_pos_left hw hL
    _ = r := mul_div_cancel₀ r hL.ne'

lemma norm_fejerCoeff_polarRampProf_le {δ ε : ℝ} (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16)
    (hε0 : 0 < ε) (hεδ : ε ≤ δ / 4) (K : ℕ) (m : ℤ) :
    ‖fejerCoeff (polarRampProf δ ε) K m‖ ≤ 2 * δ ^ (-(1 : ℝ) / 2) := by
  unfold fejerCoeff
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((K + 1 - m.natAbs : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ)),
      abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)]
  have hrat : ((K + 1 - m.natAbs : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.sub_le (K + 1) m.natAbs)
  have hint_bd : ‖∫ u in (0 : ℝ)..(Real.pi / 2),
      (polarRampProf δ ε u : ℂ) * Complex.exp (-(4 * (m : ℂ) * Complex.I * (u : ℂ)))‖ ≤
      (2 * δ ^ (-(1 : ℝ) / 2)) * (Real.pi / 2) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Real.pi / 2)
      (C := 2 * δ ^ (-(1 : ℝ) / 2))
      (f := fun u : ℝ => (polarRampProf δ ε u : ℂ) * Complex.exp (-(4 * (m : ℂ) * Complex.I * (u : ℂ))))
      (fun u _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hexp : ‖Complex.exp (-(4 * (m : ℂ) * Complex.I * (u : ℂ)))‖ = 1 := by
          have : -(4 * (m : ℂ) * Complex.I * (u : ℂ)) = ((-(4 * (m : ℝ) * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [hexp, mul_one]
        exact polarRampProf_abs_le hδ0 hδ16 hε0 hεδ u)
    simpa [abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2), sub_zero] using hle
  calc (((K + 1 - m.natAbs : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ)) *
        ((2 / Real.pi) * ‖∫ u in (0 : ℝ)..(Real.pi / 2),
          (polarRampProf δ ε u : ℂ) * Complex.exp (-(4 * (m : ℂ) * Complex.I * (u : ℂ)))‖)
      ≤ 1 * ((2 / Real.pi) * ((2 * δ ^ (-(1 : ℝ) / 2)) * (Real.pi / 2))) := by
        refine mul_le_mul hrat (mul_le_mul_of_nonneg_left hint_bd (by positivity)) (by positivity) zero_le_one
    _ = 2 * δ ^ (-(1 : ℝ) / 2) := by field_simp [Real.pi_ne_zero]

lemma polarFejerPoly_eq_trig_poly {δ ε : ℝ} (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16)
    (hε0 : 0 < ε) (hεδ : ε ≤ δ / 4) (K : ℕ) (θ : ℝ) :
    (polarFejerPoly δ ε K θ : ℂ) =
      ∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        fejerCoeff (polarRampProf δ ε) K m * Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ)) := by
  unfold polarFejerPoly
  rw [fejer4_conv_eq_trig_poly (polarRampProf δ ε) (polarRampProf_continuous hδ0 hδ16 hε0 hεδ) K (θ / 4)]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 2; push_cast; ring

lemma gAngCharM_eq_exp_arg {z : GaussianInt} (hz : z ≠ 0) (m : ℤ) :
    gAngCharM m z = Complex.exp ((m : ℂ) * Complex.I * (Complex.arg (gToComplex z) : ℂ)) := by
  have hzC : (z : ℂ) = gToComplex z := by unfold GaussianInt.toComplex gToComplex; apply Complex.ext <;> simp
  have hne : gToComplex z ≠ 0 := by rw [← hzC]; exact (gaussianInt_toComplex_eq_zero_iff z).not.mpr hz
  have hnorm_ne : (‖gToComplex z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)
  have hdir : gToComplex z / (‖gToComplex z‖ : ℂ) = Complex.exp ((Complex.arg (gToComplex z) : ℂ) * Complex.I) := by
    rw [div_eq_iff hnorm_ne, mul_comm]
    exact (Complex.norm_mul_exp_arg_mul_I (gToComplex z)).symm
  unfold gAngCharM gComplexAngCharM
  rw [hzC, if_neg hne, hdir, ← Complex.exp_int_mul]
  congr 1; ring

/-- Exact single-frequency expansion of `polarFejerKernel δ ε K z₁ z₂` in `gAngCharM m z₁ * gAngCharM (-m) z₂`. -/
theorem polarFejerKernel_eq_sum {δ ε : ℝ} (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16)
    (hε0 : 0 < ε) (hεδ : ε ≤ δ / 4) (K : ℕ)
    {z₁ z₂ : GaussianInt} (hz₁ : 0 < z₁.norm) (hz₂ : 0 < z₂.norm) :
    (polarFejerKernel δ ε K z₁ z₂ : ℂ) =
      (2 * Real.pi : ℂ) *
        ∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          fejerCoeff (polarRampProf δ ε) K m * fejerCoeff (polarRampProf δ ε) K (-m) *
            ((((z₁.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) * gAngCharM m z₁) *
            ((((z₂.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) * gAngCharM (-m) z₂) := by
  have hz1_ne : z₁ ≠ 0 := fun h0 => by rw [h0, Zsqrtd.norm_zero] at hz₁; omega
  have hz2_ne : z₂ ≠ 0 := fun h0 => by rw [h0, Zsqrtd.norm_zero] at hz₂; omega
  have hz1_pos : (0 : ℝ) < (z₁.norm : ℝ) := by exact_mod_cast hz₁
  have hz2_pos : (0 : ℝ) < (z₂.norm : ℝ) := by exact_mod_cast hz₂
  have hrad : ((1 / Real.sqrt (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ)) : ℝ) : ℂ) =
      (((z₁.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) * (((z₂.norm : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1
    rw [Real.sqrt_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        Real.sqrt_eq_rpow, ← Real.rpow_mul hz1_pos.le, ← Real.rpow_mul hz2_pos.le,
        show (1 : ℝ) / 2 * ((1 : ℝ) / 2) = (1 : ℝ) / 4 by norm_num,
        show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring,
        Real.rpow_neg hz1_pos.le, Real.rpow_neg hz2_pos.le]
    ring
  set θ₁ := Complex.arg (gToComplex z₁)
  set θ₂ := Complex.arg (gToComplex z₂)
  set c := fejerCoeff (polarRampProf δ ε) K
  set I := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hint_exp : ∀ k : ℤ,
      ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((k : ℂ) * Complex.I * (φ : ℂ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
    intro k
    split_ifs with hk0
    · subst hk0; simp
    · have hc_ne : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk0) Complex.I_ne_zero
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun φ : ℝ => Complex.exp ((k : ℂ) * Complex.I * (φ : ℂ)) / ((k : ℂ) * Complex.I))
            (Complex.exp ((k : ℂ) * Complex.I * (x : ℂ))) x := by
        intro x _
        have h1 : HasDerivAt (fun φ : ℝ => (k : ℂ) * Complex.I * (φ : ℂ)) ((k : ℂ) * Complex.I) x := by
          have := (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul ((k : ℂ) * Complex.I)
          simpa [mul_one] using this
        have h2 := (h1.cexp).div_const ((k : ℂ) * Complex.I)
        convert h2 using 1; field_simp [hc_ne]
      have hcont : Continuous (fun φ : ℝ => Complex.exp ((k : ℂ) * Complex.I * (φ : ℂ))) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
      have htop : Complex.exp ((k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
        have : (k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      rw [htop]; simp
  have hint_prod :
      ((∫ φ in (0 : ℝ)..(2 * Real.pi), polarFejerPoly δ ε K (φ + θ₁) * polarFejerPoly δ ε K (φ + θ₂) : ℝ) : ℂ) =
      (2 * Real.pi : ℂ) * ∑ m ∈ I, c m * c (-m) * gAngCharM m z₁ * gAngCharM (-m) z₂ := by
    rw [← intervalIntegral.integral_ofReal]
    have hpt : ∀ φ : ℝ,
        ((polarFejerPoly δ ε K (φ + θ₁) * polarFejerPoly δ ε K (φ + θ₂) : ℝ) : ℂ) =
        ∑ p ∈ I ×ˢ I,
          (c p.1 * c p.2 * Complex.exp ((p.1 : ℂ) * Complex.I * (θ₁ : ℂ)) *
            Complex.exp ((p.2 : ℂ) * Complex.I * (θ₂ : ℂ))) *
            Complex.exp (((p.1 + p.2 : ℤ) : ℂ) * Complex.I * (φ : ℂ)) := by
      intro φ
      rw [Complex.ofReal_mul, polarFejerPoly_eq_trig_poly hδ0 hδ16 hε0 hεδ K (φ + θ₁),
          polarFejerPoly_eq_trig_poly hδ0 hδ16 hε0 hεδ K (φ + θ₂), Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ => ?_
      have he1 : Complex.exp ((p.1 : ℂ) * Complex.I * ((φ + θ₁ : ℝ) : ℂ)) =
          Complex.exp ((p.1 : ℂ) * Complex.I * (θ₁ : ℂ)) * Complex.exp ((p.1 : ℂ) * Complex.I * (φ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have he2 : Complex.exp ((p.2 : ℂ) * Complex.I * ((φ + θ₂ : ℝ) : ℂ)) =
          Complex.exp ((p.2 : ℂ) * Complex.I * (θ₂ : ℂ)) * Complex.exp ((p.2 : ℂ) * Complex.I * (φ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have he12 : Complex.exp ((p.1 : ℂ) * Complex.I * (φ : ℂ)) * Complex.exp ((p.2 : ℂ) * Complex.I * (φ : ℂ)) =
          Complex.exp (((p.1 + p.2 : ℤ) : ℂ) * Complex.I * (φ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [he1, he2]; linear_combination
        (c p.1 * c p.2 * Complex.exp ((p.1 : ℂ) * Complex.I * (θ₁ : ℂ)) *
          Complex.exp ((p.2 : ℂ) * Complex.I * (θ₂ : ℂ))) * he12
    simp_rw [hpt]
    have hint_sum : ∀ (S : Finset (ℤ × ℤ)) (F : ℤ × ℤ → ℝ → ℂ),
        (∀ p ∈ S, IntervalIntegrable (F p) MeasureTheory.volume 0 (2 * Real.pi)) →
        (∫ φ in (0 : ℝ)..(2 * Real.pi), ∑ p ∈ S, F p φ) = ∑ p ∈ S, ∫ φ in (0 : ℝ)..(2 * Real.pi), F p φ := by
      intro S F hF
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have hs_int : IntervalIntegrable (fun φ => ∑ p ∈ s, F p φ) MeasureTheory.volume 0 (2 * Real.pi) := by
          have : (fun φ => ∑ p ∈ s, F p φ) = ∑ p ∈ s, F p := by funext φ; simp [Finset.sum_apply]
          rw [this]; exact IntervalIntegrable.sum s fun p hp => hF p (Finset.mem_insert_of_mem hp)
        rw [intervalIntegral.integral_add (hF a (Finset.mem_insert_self a s)) hs_int,
            ih fun p hp => hF p (Finset.mem_insert_of_mem hp)]
    have hint_eq := hint_sum (I ×ˢ I)
      (fun p φ => (c p.1 * c p.2 * Complex.exp ((p.1 : ℂ) * Complex.I * (θ₁ : ℂ)) *
        Complex.exp ((p.2 : ℂ) * Complex.I * (θ₂ : ℂ))) *
        Complex.exp (((p.1 + p.2 : ℤ) : ℂ) * Complex.I * (φ : ℂ)))
      fun p _ => (continuous_const.mul (by fun_prop : Continuous fun φ : ℝ =>
        Complex.exp (((p.1 + p.2 : ℤ) : ℂ) * Complex.I * (φ : ℂ)))).intervalIntegrable _ _
    rw [hint_eq]
    simp_rw [intervalIntegral.integral_const_mul, hint_exp]
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hneg_mem : -m ∈ I := by
      rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hinner : ∑ n ∈ I,
        c m * c n * Complex.exp ((m : ℂ) * Complex.I * (θ₁ : ℂ)) *
          Complex.exp ((n : ℂ) * Complex.I * (θ₂ : ℂ)) * (if m + n = 0 then (2 * Real.pi : ℂ) else 0) =
        (2 * Real.pi : ℂ) * (c m * c (-m) * Complex.exp ((m : ℂ) * Complex.I * (θ₁ : ℂ)) *
          Complex.exp (((-m : ℤ) : ℂ) * Complex.I * (θ₂ : ℂ))) := by
      have hrew : ∀ n ∈ I,
          c m * c n * Complex.exp ((m : ℂ) * Complex.I * (θ₁ : ℂ)) *
            Complex.exp ((n : ℂ) * Complex.I * (θ₂ : ℂ)) * (if m + n = 0 then (2 * Real.pi : ℂ) else 0) =
          if n = -m then (2 * Real.pi : ℂ) * (c m * c (-m) * Complex.exp ((m : ℂ) * Complex.I * (θ₁ : ℂ)) *
            Complex.exp (((-m : ℤ) : ℂ) * Complex.I * (θ₂ : ℂ))) else 0 := by
        intro n _
        by_cases hnm : n = -m
        · subst hnm; simp [add_neg_cancel]; ring
        · have hne : m + n ≠ 0 := by omega
          simp [hnm, hne]
      rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq' I (-m), if_pos hneg_mem]
    rw [hinner, gAngCharM_eq_exp_arg hz1_ne m, gAngCharM_eq_exp_arg hz2_ne (-m)]
  unfold polarFejerKernel
  rw [div_eq_mul_one_div, Complex.ofReal_mul, hint_prod, hrad, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => by ring

private lemma intervalIntegrable_of_bound_sb {f : ℝ → ℝ} {a b C : ℝ}
    (hf : Measurable f) (hbd : ∀ x, ‖f x‖ ≤ C) :
    IntervalIntegrable f MeasureTheory.volume a b :=
  ⟨MeasureTheory.Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hbd),
   MeasureTheory.Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hbd)⟩

/-- Uniform pointwise error bound between `polarDispKernel` and `polarFejerKernel`. -/
theorem abs_polarDispKernel_sub_fejer_le {δ ε η : ℝ} (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16)
    (hε0 : 0 < ε) (hεδ : ε ≤ δ / 4) (hη0 : 0 < η) (hη_le : η ≤ Real.pi / 4)
    (K : ℕ) {z₁ z₂ : GaussianInt} (hz₁ : 0 < z₁.norm) (hz₂ : 0 < z₂.norm) :
    |polarDispKernel δ z₁ z₂ - polarFejerKernel δ ε K z₁ z₂| ≤
      (200 / δ) * (ε + η / ε + 1 / (((K + 1 : ℕ) : ℝ) * η)) /
        Real.sqrt (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ)) := by
  set θ₁ := Complex.arg (gToComplex z₁)
  set θ₂ := Complex.arg (gToComplex z₂)
  set R : ℝ → ℝ := fun t => 2 * rampProfile2Pi δ ε t
  set P : ℝ → ℝ := fun t => polarFejerPoly δ ε K t
  set W : ℝ → ℝ := fun t => polarAngWeight δ t
  have hsqδ_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hδm12 : δ ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt δ := by
    rw [Real.sqrt_eq_rpow, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hδ0.le, ← one_div]
  -- Step 1: Uniform sup-norm bound `|P t - R t| ≤ E_fejer` from `fejer4_conv_approx`
  set E_fejer : ℝ := (8 * δ ^ (-(1 : ℝ) / 2) / ε) * η + 4 * (2 * δ ^ (-(1 : ℝ) / 2)) / (((K + 1 : ℕ) : ℝ) * η)
  have hPR : ∀ t : ℝ, |P t - R t| ≤ E_fejer := by
    intro t
    have h1 := fejer4_conv_approx (h := polarRampProf δ ε)
      (L := 8 * δ ^ (-(1 : ℝ) / 2) / ε) (M := 2 * δ ^ (-(1 : ℝ) / 2))
      (by positivity) (by positivity)
      (polarRampProf_periodic δ ε) (polarRampProf_abs_le hδ0 hδ16 hε0 hεδ)
      (polarRampProf_lipschitz hδ0 hδ16 hε0 hεδ) K hη0 hη_le (t / 4)
    have hrew : polarRampProf δ ε (t / 4) = R t := by
      unfold polarRampProf R; congr 2; ring
    rw [hrew] at h1
    exact h1
  -- Step 2: Uniform sup bounds `|W t| ≤ 1/√δ`, `|R t| ≤ 2/√δ`, `|P t| ≤ 2/√δ + E_fejer`
  have hW_bd : ∀ t, |W t| ≤ 1 / Real.sqrt δ := fun t => by
    rw [abs_of_nonneg (polarAngWeight_nonneg δ t)]; exact polarAngWeight_le hδ0 t
  have hR_bd : ∀ t, |R t| ≤ 2 / Real.sqrt δ := fun t => by
    dsimp only [R]; rw [abs_mul, abs_of_pos two_pos]
    calc 2 * |rampProfile2Pi δ ε t| ≤ 2 * δ ^ (-(1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (rampProfile2Pi_abs_le hδ0 hδ16 hε0 hεδ t) zero_le_two
      _ = 2 / Real.sqrt δ := by rw [hδm12]; ring
  have hP_bd : ∀ t, |P t| ≤ 2 / Real.sqrt δ + E_fejer := fun t => by
    have := abs_sub_le (P t) (R t) 0
    simp only [sub_zero] at this
    linarith [hPR t, hR_bd t]
  -- Wait: even better, `|P t| ≤ 2 / √δ` ALWAYS since `fejer4 K ≥ 0` and `(2/π) ∫ fejer4 = 1`!
  have hP_bd2 : ∀ t, |P t| ≤ 2 / Real.sqrt δ := by
    intro t
    dsimp only [P, polarFejerPoly]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)]
    have hcont_f : Continuous (fun u => polarRampProf δ ε u * fejer4 K (t / 4 - u)) :=
      (polarRampProf_continuous hδ0 hδ16 hε0 hεδ).mul
        ((fejer4_continuous K).comp (continuous_const.sub continuous_id))
    have hle1 := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := Real.pi / 2)
      (f := fun u => polarRampProf δ ε u * fejer4 K (t / 4 - u)) (by positivity)
    have hmono : ∫ u in (0 : ℝ)..(Real.pi / 2), |polarRampProf δ ε u * fejer4 K (t / 4 - u)| ≤
        ∫ u in (0 : ℝ)..(Real.pi / 2), (2 / Real.sqrt δ) * fejer4 K (t / 4 - u) := by
      refine intervalIntegral.integral_mono_on (by positivity) (hcont_f.abs.intervalIntegrable _ _)
        ((continuous_const.mul ((fejer4_continuous K).comp (continuous_const.sub continuous_id))).intervalIntegrable _ _)
        fun u _ => ?_
      rw [abs_mul, abs_of_nonneg (fejer4_nonneg K _)]
      have h1 := polarRampProf_abs_le hδ0 hδ16 hε0 hεδ u
      rw [hδm12] at h1
      have h2 : |polarRampProf δ ε u| ≤ 2 / Real.sqrt δ := by
        linarith [show 2 * (1 / Real.sqrt δ) = 2 / Real.sqrt δ by ring]
      exact mul_le_mul_of_nonneg_right h2 (fejer4_nonneg K _)
    have hint_fejer : (2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2), fejer4 K (t / 4 - u) = 1 := by
      have hsub := intervalIntegral.integral_comp_sub_left (fejer4 K) (t / 4) (a := (0 : ℝ)) (b := Real.pi / 2)
      rw [sub_zero] at hsub
      rw [hsub]
      have hper : Function.Periodic (fejer4 K) (Real.pi / 2) := fejer4_periodic K
      have hshift := hper.intervalIntegral_add_eq (t / 4 - Real.pi / 2) 0
      rw [sub_add_cancel, zero_add] at hshift
      rw [hshift, fejer4_integral_quarter]
    calc (2 / Real.pi) * |∫ u in (0 : ℝ)..(Real.pi / 2), polarRampProf δ ε u * fejer4 K (t / 4 - u)|
        ≤ (2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2), (2 / Real.sqrt δ) * fejer4 K (t / 4 - u) :=
          mul_le_mul_of_nonneg_left (hle1.trans hmono) (by positivity)
      _ = (2 / Real.sqrt δ) * ((2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2), fejer4 K (t / 4 - u)) := by
          rw [intervalIntegral.integral_const_mul]; ring
      _ = 2 / Real.sqrt δ := by rw [hint_fejer, mul_one]
  -- Step 3: `L¹` bound `∫_0^{2π} |W (φ + θ₀) - R (φ + θ₀)| dφ ≤ 2 * ε / √δ`!
  have hWR_L1 : ∀ θ₀ : ℝ,
      ∫ φ in (0 : ℝ)..(2 * Real.pi), |W (φ + θ₀) - R (φ + θ₀)| ≤ 2 * ε / Real.sqrt δ := by
    intro θ₀
    have hper : Function.Periodic (fun t => |W t - R t|) (2 * Real.pi) := fun t => by
      dsimp only [W, R]; rw [polarAngWeight_periodic δ t, rampProfile2Pi_periodic δ ε t]
    have hshift : ∫ φ in (0 : ℝ)..(2 * Real.pi), |W (φ + θ₀) - R (φ + θ₀)| =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), |W θ - R θ| := by
      rw [intervalIntegral.integral_comp_add_right (fun t => |W t - R t|) θ₀]
      simpa [zero_add, add_comm] using hper.intervalIntegral_add_eq θ₀ 0
    rw [hshift]
    set a := Real.arcsin δ
    have ha_pos : 0 < a := by
      dsimp only [a]; rw [← Real.arcsin_zero]; exact Real.arcsin_lt_arcsin (by norm_num) hδ0 (by linarith)
    have ha_le : a ≤ Real.pi / 4 := by
      have h1 : Real.arcsin δ ≤ Real.arcsin (1 / 2) := Real.arcsin_le_arcsin (by linarith)
      have h2 : Real.arcsin (1 / 2) = Real.pi / 6 := by
        rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
      linarith [Real.pi_pos]
    set Bad : Set ℝ := {θ : ℝ | (a ≤ θ ∧ θ ≤ a + ε) ∨ (Real.pi / 2 - ε ≤ θ ∧ θ ≤ Real.pi / 2)}
    set g : ℝ → ℝ := fun θ => if θ ∈ Bad then 1 / Real.sqrt δ else 0
    have hpt_le : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), |W θ - R θ| ≤ g θ := by
      intro θ ⟨hθ0, hθ2⟩
      by_cases hθ_open : 0 < θ ∧ θ < Real.pi / 2
      · have hW_eq : W θ = 2 * sharpAngDensity δ θ := by
          dsimp only [W]; rw [polarAngWeight_eq_on_Icc hδ0 (by linarith) hθ0 hθ2]
          unfold sharpAngDensity
          have hsin_iff : δ ≤ Real.sin θ ↔ a ≤ θ := by
            constructor
            · intro h; have h1 := Real.arcsin_le_arcsin h
              rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) hθ_open.2.le] at h1
            · intro h; have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (Real.neg_pi_div_two_le_arcsin δ) hθ_open.2.le h
              rwa [Real.sin_arcsin (by linarith) (by linarith)] at h1
          simp only [hθ_open.2, and_true]
          by_cases h : a ≤ θ
          · rw [if_pos h, if_pos (hsin_iff.mpr h)]; ring
          · rw [if_neg h, if_neg (fun hs => h (hsin_iff.mp hs)), mul_zero]
        rw [hW_eq]
        dsimp only [R, g]
        rw [← mul_sub, abs_mul, abs_of_pos two_pos]
        have h1 := abs_sharp_sub_rampProfile2Pi_le hδ0 hδ16 hε0 hεδ hθ_open.1 hθ_open.2
        have hbad_iff : θ ∈ Bad ↔
            (Real.arcsin δ ≤ θ ∧ θ ≤ Real.arcsin δ + ε) ∨ (Real.pi / 2 - ε ≤ θ ∧ θ ≤ Real.pi / 2) := Iff.rfl
        by_cases hbad : θ ∈ Bad
        · rw [if_pos hbad]
          rw [if_pos (hbad_iff.mp hbad)] at h1
          calc 2 * |sharpAngDensity δ θ - rampProfile2Pi δ ε θ|
              ≤ 2 * (1 / (2 * Real.sqrt δ)) := mul_le_mul_of_nonneg_left h1 zero_le_two
            _ = 1 / Real.sqrt δ := by ring
        · rw [if_neg hbad]
          rw [if_neg (fun h => hbad (hbad_iff.mpr h))] at h1
          linarith
      · -- `θ = 0` or `θ ≥ π/2`: both `W θ = 0` and `R θ = 0`!
        have hW0 : W θ = 0 := by
          dsimp only [W]; rw [polarAngWeight_eq_on_Icc hδ0 (by linarith) hθ0 hθ2]
          rw [if_neg fun h => hθ_open ⟨lt_of_lt_of_le ha_pos h.1, h.2⟩]
        have hR0 : R θ = 0 := by
          dsimp only [R]
          suffices hr : rampProfile2Pi δ ε θ = 0 by rw [hr, mul_zero]
          by_cases hθ_top : θ = 2 * Real.pi
          · rw [hθ_top, show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, rampProfile2Pi_periodic]
            unfold rampProfile2Pi; simp only [zero_div, Int.floor_zero, Int.cast_zero, mul_zero, sub_zero]
            unfold rampProfileCore; rw [if_pos ha_pos.le]
          · have hlt : θ < 2 * Real.pi := lt_of_le_of_ne hθ2 hθ_top
            have hfl : ⌊θ / (2 * Real.pi)⌋ = 0 := by
              rw [Int.floor_eq_iff]; push_cast
              exact ⟨div_nonneg hθ0 (by positivity), by simpa using (div_lt_one (by positivity : (0 : ℝ) < 2 * Real.pi)).mpr hlt⟩
            unfold rampProfile2Pi; rw [hfl]; simp only [Int.cast_zero, mul_zero, sub_zero]
            unfold rampProfileCore
            rcases eq_or_lt_of_le hθ0 with rfl | hpos
            · rw [if_pos ha_pos.le]
            · have hge : Real.pi / 2 ≤ θ := by by_contra h; exact hθ_open ⟨hpos, not_le.mp h⟩
              have h1 : ¬ (θ ≤ a) := by linarith [Real.pi_pos]
              have h2 : ¬ (θ ≤ a + ε) := by linarith [Real.pi_gt_three, ha_le, hεδ, hδ16]
              have h3 : ¬ (θ ≤ Real.pi / 2 - ε) := by linarith
              by_cases h4 : θ ≤ Real.pi / 2
              · have heq : θ = Real.pi / 2 := le_antisymm h4 hge
                rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4, heq, sub_self, zero_div, zero_mul]
              · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
        rw [hW0, hR0, sub_self, abs_zero]
        dsimp only [g]; split_ifs <;> positivity
    have hcont_R : Continuous R := by
      have h1 : R = fun t => polarRampProf δ ε (t / 4) := funext fun t => by unfold R polarRampProf; congr 2; ring
      rw [h1]; exact (polarRampProf_continuous hδ0 hδ16 hε0 hεδ).comp (continuous_id.div_const 4)
    have hmeas_W : Measurable W := by
      unfold W polarAngWeight
      have hs : MeasurableSet {θ : ℝ | 0 < Real.cos θ ∧ δ ≤ Real.sin θ} :=
        (measurableSet_lt (measurable_const : Measurable (fun _ : ℝ => (0 : ℝ))) Real.continuous_cos.measurable).inter
          (measurableSet_le (measurable_const : Measurable (fun _ : ℝ => δ)) Real.continuous_sin.measurable)
      exact Measurable.ite hs
        (measurable_const.div (Real.continuous_sqrt.measurable.comp Real.continuous_sin.measurable)) measurable_const
    have hint_WR : IntervalIntegrable (fun θ => |W θ - R θ|) MeasureTheory.volume 0 (2 * Real.pi) :=
      intervalIntegrable_of_bound_sb (C := 3 / Real.sqrt δ) ((hmeas_W.sub hcont_R.measurable).abs) fun θ => by
        rw [Real.norm_eq_abs, abs_abs]
        calc |W θ - R θ| ≤ |W θ| + |R θ| := abs_sub _ _
          _ ≤ 1 / Real.sqrt δ + 2 / Real.sqrt δ := add_le_add (hW_bd θ) (hR_bd θ)
          _ = 3 / Real.sqrt δ := by ring
    have hBad_meas : MeasurableSet Bad := by
      dsimp only [Bad]
      exact ((measurableSet_le measurable_const measurable_id).inter (measurableSet_le measurable_id measurable_const)).union
        ((measurableSet_le measurable_const measurable_id).inter (measurableSet_le measurable_id measurable_const))
    have hint_g : IntervalIntegrable g MeasureTheory.volume 0 (2 * Real.pi) :=
      intervalIntegrable_of_bound_sb (C := 1 / Real.sqrt δ)
        (Measurable.ite hBad_meas measurable_const measurable_const) fun θ => by
          dsimp only [g]; split_ifs
          · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          · rw [norm_zero]; positivity
    have hg_le : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ ≤ 2 * ε / Real.sqrt δ := by
      -- `g θ ≤ (if a ≤ θ ∧ θ ≤ a + ε then 1/√δ else 0) + (if π/2 - ε ≤ θ ∧ θ ≤ π/2 then 1/√δ else 0)`
      set g₁ : ℝ → ℝ := fun θ => if a ≤ θ ∧ θ ≤ a + ε then 1 / Real.sqrt δ else 0
      set g₂ : ℝ → ℝ := fun θ => if Real.pi / 2 - ε ≤ θ ∧ θ ≤ Real.pi / 2 then 1 / Real.sqrt δ else 0
      have hint_g1 : IntervalIntegrable g₁ MeasureTheory.volume 0 (2 * Real.pi) :=
        intervalIntegrable_of_bound_sb (C := 1 / Real.sqrt δ)
          (Measurable.ite ((measurableSet_le measurable_const measurable_id).inter (measurableSet_le measurable_id measurable_const))
            measurable_const measurable_const) fun θ => by
              dsimp only [g₁]; split_ifs
              · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              · rw [norm_zero]; positivity
      have hint_g2 : IntervalIntegrable g₂ MeasureTheory.volume 0 (2 * Real.pi) :=
        intervalIntegrable_of_bound_sb (C := 1 / Real.sqrt δ)
          (Measurable.ite ((measurableSet_le measurable_const measurable_id).inter (measurableSet_le measurable_id measurable_const))
            measurable_const measurable_const) fun θ => by
              dsimp only [g₂]; split_ifs
              · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              · rw [norm_zero]; positivity
      have hstep : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ ≤
          (∫ θ in (0 : ℝ)..(2 * Real.pi), g₁ θ) + (∫ θ in (0 : ℝ)..(2 * Real.pi), g₂ θ) := by
        rw [← intervalIntegral.integral_add hint_g1 hint_g2]
        refine intervalIntegral.integral_mono_on (by positivity) hint_g (hint_g1.add hint_g2) fun θ _ => ?_
        dsimp only [g, g₁, g₂]
        have hmem_iff : θ ∈ Bad ↔ (a ≤ θ ∧ θ ≤ a + ε) ∨ (Real.pi / 2 - ε ≤ θ ∧ θ ≤ Real.pi / 2) := Iff.rfl
        have hnn : (0 : ℝ) ≤ 1 / Real.sqrt δ := by positivity
        by_cases h1 : a ≤ θ ∧ θ ≤ a + ε <;> by_cases h2 : Real.pi / 2 - ε ≤ θ ∧ θ ≤ Real.pi / 2
        · rw [if_pos (hmem_iff.mpr (Or.inl h1)), if_pos h1, if_pos h2]; linarith
        · rw [if_pos (hmem_iff.mpr (Or.inl h1)), if_pos h1, if_neg h2]; linarith
        · rw [if_pos (hmem_iff.mpr (Or.inr h2)), if_neg h1, if_pos h2]; linarith
        · rw [if_neg (fun hm => (hmem_iff.mp hm).elim h1 h2), if_neg h1, if_neg h2]; linarith
      have hint_ind : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 2 * Real.pi →
          ∫ θ in (0 : ℝ)..(2 * Real.pi), (if u ≤ θ ∧ θ ≤ v then 1 / Real.sqrt δ else 0) =
            (v - u) / Real.sqrt δ := by
        intro u v hu huv hv
        rw [intervalIntegral.integral_of_le (by positivity)]
        have hfun : (fun θ : ℝ => if u ≤ θ ∧ θ ≤ v then 1 / Real.sqrt δ else 0) =
            Set.indicator (Set.Icc u v) (fun _ => 1 / Real.sqrt δ) := by
          funext θ; simp [Set.indicator, Set.mem_Icc]
        rw [hfun, MeasureTheory.setIntegral_indicator measurableSet_Icc,
            MeasureTheory.setIntegral_const, smul_eq_mul]
        have hinter : Set.Ioc (0 : ℝ) (2 * Real.pi) ∩ Set.Icc u v =
            if u = 0 then Set.Ioc 0 v else Set.Icc u v := by
          ext θ; split_ifs with hu0
          · subst hu0; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]; constructor
            · rintro ⟨⟨h1, _⟩, ⟨_, h2⟩⟩; exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans hv⟩, ⟨h1.le, h2⟩⟩
          · simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]; constructor
            · rintro ⟨_, h⟩; exact h
            · intro h; exact ⟨⟨lt_of_le_of_ne (hu.trans h.1) (fun h0 => hu0 (le_antisymm (h0 ▸ h.1) hu)), h.2.trans hv⟩, h⟩
        rw [hinter]
        split_ifs with hu0
        · subst hu0; rw [Real.volume_real_Ioc_of_le huv]; ring
        · rw [Real.volume_real_Icc_of_le huv]; ring
      have h1 := hint_ind a (a + ε) ha_pos.le (by linarith) (by linarith [Real.pi_gt_three, ha_le, hεδ, hδ16])
      have h2 := hint_ind (Real.pi / 2 - ε) (Real.pi / 2) (by linarith [Real.pi_gt_three, hεδ, hδ16])
        (by linarith) (by linarith [Real.pi_pos])
      dsimp only [g₁, g₂] at hstep
      rw [h1, h2] at hstep
      linarith [show (a + ε - a) / Real.sqrt δ + (Real.pi / 2 - (Real.pi / 2 - ε)) / Real.sqrt δ =
        2 * ε / Real.sqrt δ by ring]
    exact (intervalIntegral.integral_mono_on (by positivity) hint_WR hint_g hpt_le).trans hg_le
  -- Step 4: Combine via `W(φ+θ₁) W(φ+θ₂) - P(φ+θ₁) P(φ+θ₂) = (W₁ - P₁) W₂ + P₁ (W₂ - P₂)`!
  have hcont_P : Continuous P := by
    have h1 : P = fun t : ℝ => ((∑ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        fejerCoeff (polarRampProf δ ε) K m * Complex.exp ((m : ℂ) * Complex.I * (t : ℂ)))).re := by
      funext t
      have h2 := congrArg Complex.re (polarFejerPoly_eq_trig_poly hδ0 hδ16 hε0 hεδ K t)
      simpa using h2
    rw [h1]; fun_prop
  have hmeas_W : Measurable W := by
    unfold W polarAngWeight
    have hs : MeasurableSet {θ : ℝ | 0 < Real.cos θ ∧ δ ≤ Real.sin θ} :=
      (measurableSet_lt (measurable_const : Measurable (fun _ : ℝ => (0 : ℝ))) Real.continuous_cos.measurable).inter
        (measurableSet_le (measurable_const : Measurable (fun _ : ℝ => δ)) Real.continuous_sin.measurable)
    exact Measurable.ite hs
      (measurable_const.div (Real.continuous_sqrt.measurable.comp Real.continuous_sin.measurable)) measurable_const
  have hint_WW : IntervalIntegrable (fun φ => W (φ + θ₁) * W (φ + θ₂)) MeasureTheory.volume 0 (2 * Real.pi) :=
    intervalIntegrable_of_bound_sb (C := (1 / Real.sqrt δ) ^ 2)
      ((hmeas_W.comp (measurable_id.add measurable_const)).mul (hmeas_W.comp (measurable_id.add measurable_const)))
      fun φ => by
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (hW_bd _) (hW_bd _) (abs_nonneg _) (by positivity)
  have hint_PP : IntervalIntegrable (fun φ => P (φ + θ₁) * P (φ + θ₂)) MeasureTheory.volume 0 (2 * Real.pi) :=
    ((hcont_P.comp (continuous_id.add continuous_const)).mul
      (hcont_P.comp (continuous_id.add continuous_const))).intervalIntegrable _ _
  have hWP_L1 : ∀ θ₀ : ℝ,
      ∫ φ in (0 : ℝ)..(2 * Real.pi), |W (φ + θ₀) - P (φ + θ₀)| ≤
        2 * ε / Real.sqrt δ + 2 * Real.pi * E_fejer := by
    intro θ₀
    have hcont_R : Continuous R := by
      have h1 : R = fun t => polarRampProf δ ε (t / 4) := funext fun t => by unfold R polarRampProf; congr 2; ring
      rw [h1]; exact (polarRampProf_continuous hδ0 hδ16 hε0 hεδ).comp (continuous_id.div_const 4)
    have hint_WP : IntervalIntegrable (fun φ => |W (φ + θ₀) - P (φ + θ₀)|) MeasureTheory.volume 0 (2 * Real.pi) :=
      intervalIntegrable_of_bound_sb (C := 3 / Real.sqrt δ)
        (((hmeas_W.comp (measurable_id.add measurable_const)).sub
          (hcont_P.comp (continuous_id.add continuous_const)).measurable).abs) fun φ => by
            rw [Real.norm_eq_abs, abs_abs]
            calc |W (φ + θ₀) - P (φ + θ₀)| ≤ |W (φ + θ₀)| + |P (φ + θ₀)| := abs_sub _ _
              _ ≤ 1 / Real.sqrt δ + 2 / Real.sqrt δ := add_le_add (hW_bd _) (hP_bd2 _)
              _ = 3 / Real.sqrt δ := by ring
    have hint_WR0 : IntervalIntegrable (fun φ => |W (φ + θ₀) - R (φ + θ₀)|) MeasureTheory.volume 0 (2 * Real.pi) :=
      intervalIntegrable_of_bound_sb (C := 3 / Real.sqrt δ)
        (((hmeas_W.comp (measurable_id.add measurable_const)).sub
          (hcont_R.comp (continuous_id.add continuous_const)).measurable).abs) fun φ => by
            rw [Real.norm_eq_abs, abs_abs]
            calc |W (φ + θ₀) - R (φ + θ₀)| ≤ |W (φ + θ₀)| + |R (φ + θ₀)| := abs_sub _ _
              _ ≤ 1 / Real.sqrt δ + 2 / Real.sqrt δ := add_le_add (hW_bd _) (hR_bd _)
              _ = 3 / Real.sqrt δ := by ring
    have h1 : ∫ φ in (0 : ℝ)..(2 * Real.pi), |W (φ + θ₀) - P (φ + θ₀)| ≤
        ∫ φ in (0 : ℝ)..(2 * Real.pi), (|W (φ + θ₀) - R (φ + θ₀)| + E_fejer) := by
      refine intervalIntegral.integral_mono_on (by positivity) hint_WP (hint_WR0.add intervalIntegrable_const) fun φ _ => ?_
      have htri := abs_sub_le (W (φ + θ₀)) (R (φ + θ₀)) (P (φ + θ₀))
      rw [abs_sub_comm (R (φ + θ₀)) (P (φ + θ₀))] at htri
      linarith [hPR (φ + θ₀)]
    rw [intervalIntegral.integral_add hint_WR0 intervalIntegrable_const, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul] at h1
    linarith [hWR_L1 θ₀]
  have hint_diff :
      |∫ φ in (0 : ℝ)..(2 * Real.pi), (W (φ + θ₁) * W (φ + θ₂) - P (φ + θ₁) * P (φ + θ₂))| ≤
        (3 / Real.sqrt δ) * (2 * ε / Real.sqrt δ + 2 * Real.pi * E_fejer) := by
    have hle1 := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := fun φ => W (φ + θ₁) * W (φ + θ₂) - P (φ + θ₁) * P (φ + θ₂)) (by positivity)
    have hint_WP1 : IntervalIntegrable (fun φ => |W (φ + θ₁) - P (φ + θ₁)|) MeasureTheory.volume 0 (2 * Real.pi) :=
      intervalIntegrable_of_bound_sb (C := 3 / Real.sqrt δ)
        (((hmeas_W.comp (measurable_id.add measurable_const)).sub
          (hcont_P.comp (continuous_id.add continuous_const)).measurable).abs) fun φ => by
            rw [Real.norm_eq_abs, abs_abs]
            calc |W (φ + θ₁) - P (φ + θ₁)| ≤ |W (φ + θ₁)| + |P (φ + θ₁)| := abs_sub _ _
              _ ≤ 1 / Real.sqrt δ + 2 / Real.sqrt δ := add_le_add (hW_bd _) (hP_bd2 _)
              _ = 3 / Real.sqrt δ := by ring
    have hint_WP2 : IntervalIntegrable (fun φ => |W (φ + θ₂) - P (φ + θ₂)|) MeasureTheory.volume 0 (2 * Real.pi) :=
      intervalIntegrable_of_bound_sb (C := 3 / Real.sqrt δ)
        (((hmeas_W.comp (measurable_id.add measurable_const)).sub
          (hcont_P.comp (continuous_id.add continuous_const)).measurable).abs) fun φ => by
            rw [Real.norm_eq_abs, abs_abs]
            calc |W (φ + θ₂) - P (φ + θ₂)| ≤ |W (φ + θ₂)| + |P (φ + θ₂)| := abs_sub _ _
              _ ≤ 1 / Real.sqrt δ + 2 / Real.sqrt δ := add_le_add (hW_bd _) (hP_bd2 _)
              _ = 3 / Real.sqrt δ := by ring
    have hmono : ∫ φ in (0 : ℝ)..(2 * Real.pi), |W (φ + θ₁) * W (φ + θ₂) - P (φ + θ₁) * P (φ + θ₂)| ≤
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ((1 / Real.sqrt δ) * |W (φ + θ₁) - P (φ + θ₁)| + (2 / Real.sqrt δ) * |W (φ + θ₂) - P (φ + θ₂)|) := by
      refine intervalIntegral.integral_mono_on (by positivity) (hint_WW.sub hint_PP).abs
        ((hint_WP1.const_mul _).add (hint_WP2.const_mul _)) fun φ _ => ?_
      have hid : W (φ + θ₁) * W (φ + θ₂) - P (φ + θ₁) * P (φ + θ₂) =
          (W (φ + θ₁) - P (φ + θ₁)) * W (φ + θ₂) + P (φ + θ₁) * (W (φ + θ₂) - P (φ + θ₂)) := by ring
      rw [hid]
      have htri := abs_add_le ((W (φ + θ₁) - P (φ + θ₁)) * W (φ + θ₂)) (P (φ + θ₁) * (W (φ + θ₂) - P (φ + θ₂)))
      rw [abs_mul, abs_mul] at htri
      have h1 := mul_le_mul_of_nonneg_left (hW_bd (φ + θ₂)) (abs_nonneg (W (φ + θ₁) - P (φ + θ₁)))
      have h2 := mul_le_mul_of_nonneg_right (hP_bd2 (φ + θ₁)) (abs_nonneg (W (φ + θ₂) - P (φ + θ₂)))
      linarith
    rw [intervalIntegral.integral_add (hint_WP1.const_mul _) (hint_WP2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    have h1 := mul_le_mul_of_nonneg_left (hWP_L1 θ₁) (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt δ)
    have h2 := mul_le_mul_of_nonneg_left (hWP_L1 θ₂) (by positivity : (0 : ℝ) ≤ 2 / Real.sqrt δ)
    have hsum_eq : (1 / Real.sqrt δ) * (2 * ε / Real.sqrt δ + 2 * Real.pi * E_fejer) +
        (2 / Real.sqrt δ) * (2 * ε / Real.sqrt δ + 2 * Real.pi * E_fejer) =
        (3 / Real.sqrt δ) * (2 * ε / Real.sqrt δ + 2 * Real.pi * E_fejer) := by ring
    linarith [hle1.trans hmono, h1, h2, hsum_eq]
  have hnum_le : (3 / Real.sqrt δ) * (2 * ε / Real.sqrt δ + 2 * Real.pi * E_fejer) ≤
      (200 / δ) * (ε + η / ε + 1 / (((K + 1 : ℕ) : ℝ) * η)) := by
    have hsq2 : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ0.le
    have hK1_ne : (((K + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hE_eq : E_fejer = (8 / Real.sqrt δ) * (η / ε + 1 / (((K + 1 : ℕ) : ℝ) * η)) := by
      dsimp only [E_fejer]; rw [hδm12]; field_simp [hsqδ_pos.ne', hε0.ne', hη0.ne', hK1_ne]; ring
    rw [hE_eq]
    have hrew : (3 / Real.sqrt δ) * (2 * ε / Real.sqrt δ +
        2 * Real.pi * ((8 / Real.sqrt δ) * (η / ε + 1 / (((K + 1 : ℕ) : ℝ) * η)))) =
        (6 / δ) * ε + (48 * Real.pi / δ) * (η / ε + 1 / (((K + 1 : ℕ) : ℝ) * η)) := by
      field_simp [hsqδ_pos.ne', hδ0.ne', hε0.ne', hη0.ne', hK1_ne]; rw [hsq2]; ring
    rw [hrew]
    have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
    have hnn1 : 0 ≤ ε := hε0.le
    have hnn2 : 0 ≤ η / ε + 1 / (((K + 1 : ℕ) : ℝ) * η) := by positivity
    have h48 : 48 * Real.pi / δ ≤ 200 / δ :=
      div_le_div_of_nonneg_right (by linarith) hδ0.le
    have h6 : 6 / δ ≤ 200 / δ := div_le_div_of_nonneg_right (by norm_num) hδ0.le
    calc (6 / δ) * ε + (48 * Real.pi / δ) * (η / ε + 1 / (((K + 1 : ℕ) : ℝ) * η))
        ≤ (200 / δ) * ε + (200 / δ) * (η / ε + 1 / (((K + 1 : ℕ) : ℝ) * η)) :=
          (add_le_add) (mul_le_mul_of_nonneg_right h6 hnn1) (mul_le_mul_of_nonneg_right h48 hnn2)
      _ = (200 / δ) * (ε + η / ε + 1 / (((K + 1 : ℕ) : ℝ) * η)) := by ring
  unfold polarDispKernel polarFejerKernel
  rw [← sub_div, ← intervalIntegral.integral_sub hint_WW hint_PP, abs_div,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right (hint_diff.trans hnum_le) (Real.sqrt_nonneg _)


end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

import Mathlib
import Conjectures.Goldbach.PolynomialFourierTransference
import Conjectures.Goldbach.PrimeLocalCompatibleColors

/-!
Generalized `l^(29/10)` Fourier extension estimate (`29/10 < 3`) for any nonnegative majorant
`μ : ℤ → ℝ` admitting a finite reduced-fraction Fourier expansion over squarefree moduli
`q ∈ SF W Q_max` (`Q_max ≤ R_eff ^ 2`, `R_eff = ⌊N ^ (1 / 20)⌋₊`) with uniform coefficient decay
`‖w q r‖ ≤ 4 * q ^ (-(9 / 10))`. The resulting extension constant `M_abs ≥ 1` is universal.
-/

namespace MatomakiShao2017

open Finset Real PrimeLocalCompatibleColors
open scoped ComplexConjugate BigOperators

noncomputable section

/-- Crude pointwise bound from a `4 * q ^ (-9/10)` Fourier expansion over `SF W Q_max`. -/
lemma mu_crude_of_fourier {W Q_max N : ℕ} (hN : 1 ≤ N)
    (hQ : (Q_max : ℝ) ^ (11 / 10 : ℝ) ≤ 4 * ((⌊(N : ℝ) ^ (1 / 20 : ℝ)⌋₊ : ℕ) : ℝ) ^ (1 / 10 : ℝ))
    {μ : ℤ → ℝ} (hμ_nn : ∀ n, 0 ≤ μ n)
    {w : ℕ → ℕ → ℂ}
    (hw_le : ∀ q ∈ SF W Q_max, ∀ r ∈ reducedRes q, ‖w q r‖ ≤ 4 * (q : ℝ) ^ (-(9 / 10 : ℝ)))
    (hμ_exp : ∀ n : ℤ, (μ n : ℂ) =
      ∑ q ∈ SF W Q_max, ∑ r ∈ reducedRes q, w q r * phase (-(r : ℝ) * (n : ℝ) / (q : ℝ)))
    (n : ℤ) :
    μ n ≤ 16 * ((⌊(N : ℝ) ^ (1 / 20 : ℝ)⌋₊ : ℕ) : ℝ) ^ (1 / 10 : ℝ) := by
  have _ := hN
  rw [← abs_of_nonneg (hμ_nn n), ← Real.norm_eq_abs, ← Complex.norm_real, hμ_exp n]
  have h1 : ‖∑ q ∈ SF W Q_max, ∑ r ∈ reducedRes q, w q r * phase (-(r : ℝ) * (n : ℝ) / (q : ℝ))‖ ≤
      ∑ q ∈ SF W Q_max, 4 * (q : ℝ) ^ (1 / 10 : ℝ) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
    have hq1 : 1 ≤ q := (mem_Icc.mp (mem_filter.mp hq).1).1
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ r ∈ reducedRes q, ‖w q r * phase (-(r : ℝ) * (n : ℝ) / (q : ℝ))‖
          ≤ ∑ _r ∈ reducedRes q, 4 * (q : ℝ) ^ (-(9 / 10 : ℝ)) := by
            refine sum_le_sum fun r hr => ?_
            rw [norm_mul, norm_phase, mul_one]
            exact hw_le q hq r hr
      _ = ((reducedRes q).card : ℝ) * (4 * (q : ℝ) ^ (-(9 / 10 : ℝ))) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) * (4 * (q : ℝ) ^ (-(9 / 10 : ℝ))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (card_le_card (filter_subset _ _)).trans_eq (card_range q)
      _ = 4 * ((q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ (-(9 / 10 : ℝ))) := by rw [Real.rpow_one]; ring
      _ = 4 * (q : ℝ) ^ (1 / 10 : ℝ) := by rw [← Real.rpow_add hqpos]; norm_num
  have h2 : ∑ q ∈ SF W Q_max, 4 * (q : ℝ) ^ (1 / 10 : ℝ) ≤ 4 * (Q_max : ℝ) ^ (11 / 10 : ℝ) := by
    by_cases hQ0 : Q_max = 0
    · subst hQ0
      have hemp : SF W 0 = ∅ := by ext q; simp [SF]
      rw [hemp, sum_empty]; norm_num
    · have hQpos : (0 : ℝ) < (Q_max : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hQ0)
      calc
        ∑ q ∈ SF W Q_max, 4 * (q : ℝ) ^ (1 / 10 : ℝ)
            ≤ ∑ _q ∈ Icc 1 Q_max, 4 * (Q_max : ℝ) ^ (1 / 10 : ℝ) := by
              refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans ?_
              refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (mem_Icc.mp hq).2) (by norm_num))
                (by norm_num)
        _ = (Q_max : ℝ) * (4 * (Q_max : ℝ) ^ (1 / 10 : ℝ)) := by
              rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ = 4 * ((Q_max : ℝ) ^ (1 : ℝ) * (Q_max : ℝ) ^ (1 / 10 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 4 * (Q_max : ℝ) ^ (11 / 10 : ℝ) := by rw [← Real.rpow_add hQpos]; norm_num
  linarith [h1, h2, hQ]

set_option maxHeartbeats 1600000 in
lemma cluster_restriction_set_bound_13_10 :
    ∃ C_set : ℝ, 0 < C_set ∧
      ∀ (d Q_max N : ℕ) [NeZero N],
      Q_max ≤ ⌊(N : ℝ) ^ (1 / 20 : ℝ)⌋₊ ^ 2 →
      ∀ (μ : ℤ → ℝ), (∀ n, 0 ≤ μ n) →
      (∀ n, μ n ≤ 16 * ((⌊(N : ℝ) ^ (1 / 20 : ℝ)⌋₊ : ℕ) : ℝ) ^ (1 / 10 : ℝ)) →
      ∀ (w : ℕ → ℕ → ℂ),
      (∀ q ∈ SF d Q_max, ∀ r ∈ reducedRes q, ‖w q r‖ ≤ 4 * (q : ℝ) ^ (-(9 / 10 : ℝ))) →
      (∀ n : ℤ, (μ n : ℂ) =
        ∑ q ∈ SF d Q_max, ∑ r ∈ reducedRes q, w q r * phase (-(r : ℝ) * (n : ℝ) / (q : ℝ))) →
      ∀ (B : Finset (ZMod N)), 1 ≤ B.card →
      ∀ (f : ZMod N → ℂ), (∀ r, r ∉ B → f r = 0) → (∀ r, ‖f r‖ ≤ 1) →
        PolynomialTransfer.E (fun x : ZMod N =>
          μ (x.val : ℤ) *
            ‖PolynomialTransfer.P f x‖ ^ 2) ≤
          C_set * (B.card : ℝ) ^ (13 / 10 : ℝ) := by
  let C_crude : ℝ := 16
  have hC_crude : (0 : ℝ) < C_crude := by norm_num
  let C_w : ℝ := 4
  have hC_w : (0 : ℝ) < C_w := by norm_num
  let C_log : ℝ := (331 : ℝ) ^ 11
  let C_set : ℝ := max C_crude (20 * C_w + 8 * C_w * C_log)
  refine ⟨C_set, lt_of_lt_of_le hC_crude (le_max_left _ _), ?_⟩
  intro d Q_max N inst hQ_le μ hμ_nn hcrude w hw_le hμ_exp B hB f hfsupp hfnorm
  have hN : 1 ≤ N := NeZero.pos N
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB
  let R : ℕ := ⌊(N : ℝ) ^ (1 / 20 : ℝ)⌋₊
  have hR1 : 1 ≤ R := Nat.le_floor (Real.one_le_rpow (by exact_mod_cast hN) (by norm_num))
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
  have hR_le : (R : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ) := Nat.floor_le (by positivity)
  by_cases hlarge : (R : ℝ) ^ (2 / 5 : ℝ) ≤ (B.card : ℝ)
  · -- Case 1: Large B, use crude bound on sieveBeta + Parseval
    have hR10 : (R : ℝ) ^ (1 / 10 : ℝ) ≤ (B.card : ℝ) ^ (3 / 10 : ℝ) := by
      calc
        (R : ℝ) ^ (1 / 10 : ℝ) = ((R : ℝ) ^ (2 / 5 : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul hRpos.le]; norm_num
        _ ≤ (B.card : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hlarge (by norm_num)
        _ ≤ (B.card : ℝ) ^ (3 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
    have hpt : ∀ x : ZMod N,
        μ (x.val : ℤ) * ‖PolynomialTransfer.P f x‖ ^ 2 ≤
        (C_crude * (B.card : ℝ) ^ (3 / 10 : ℝ)) * ‖PolynomialTransfer.P f x‖ ^ 2 := by
      intro x
      have hbx := hcrude (x.val : ℤ)
      have h1 : μ (x.val : ℤ) ≤ C_crude * (B.card : ℝ) ^ (3 / 10 : ℝ) :=
        hbx.trans (mul_le_mul_of_nonneg_left hR10 hC_crude.le)
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hparse : PolynomialTransfer.E (fun x : ZMod N => ‖PolynomialTransfer.P f x‖ ^ 2) ≤ (B.card : ℝ) := by
      rw [PolynomialTransfer.parseP]
      calc
        ∑ r : ZMod N, ‖f r‖ ^ 2 = ∑ r ∈ B, ‖f r‖ ^ 2 := by
          symm; apply sum_subset (subset_univ B)
          intro r _ hr; rw [hfsupp r hr, norm_zero, zero_pow (by decide)]
        _ ≤ ∑ _r ∈ B, (1 : ℝ) := sum_le_sum fun r _ => by
          have := pow_le_pow_left₀ (norm_nonneg _) (hfnorm r) 2; linarith
        _ = (B.card : ℝ) := by simp
    calc
      PolynomialTransfer.E (fun x : ZMod N => μ (x.val : ℤ) * ‖PolynomialTransfer.P f x‖ ^ 2)
          ≤ PolynomialTransfer.E (fun x : ZMod N => (C_crude * (B.card : ℝ) ^ (3 / 10 : ℝ)) * ‖PolynomialTransfer.P f x‖ ^ 2) :=
        PolynomialTransfer.Emono hpt
      _ = (C_crude * (B.card : ℝ) ^ (3 / 10 : ℝ)) *
          PolynomialTransfer.E (fun x : ZMod N => ‖PolynomialTransfer.P f x‖ ^ 2) :=
        PolynomialTransfer.Emul _ _
      _ ≤ (C_crude * (B.card : ℝ) ^ (3 / 10 : ℝ)) * (B.card : ℝ) :=
        mul_le_mul_of_nonneg_left hparse (by positivity)
      _ = C_crude * ((B.card : ℝ) ^ (3 / 10 : ℝ) * (B.card : ℝ) ^ (1 : ℝ)) := by
        rw [Real.rpow_one]; ring
      _ = C_crude * (B.card : ℝ) ^ (13 / 10 : ℝ) := by
        rw [← Real.rpow_add hBpos]; norm_num
      _ ≤ C_set * (B.card : ℝ) ^ (13 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · -- Case 2: Small B, |B| < R^(2/5). Use discrete Fejer weight at L = 2 * N
    have hB_lt : (B.card : ℝ) < (R : ℝ) ^ (2 / 5 : ℝ) := not_le.mp hlarge
    let w_ext : ℕ → ℕ → ℂ := fun q r => if q ≤ Q_max then w q r else 0
    have hβ_exp : ∀ n : ℤ, (μ n : ℂ) = ∑ q ∈ SF d (R ^ 2), ∑ r ∈ reducedRes q, w_ext q r * phase (-(r : ℝ) * (n : ℝ) / (q : ℝ)) := by
      intro n; rw [hμ_exp n]
      have hsub : SF d Q_max ⊆ SF d (R ^ 2) := fun q hq =>
        mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hq).1).1, (mem_Icc.mp (mem_filter.mp hq).1).2.trans hQ_le⟩, (mem_filter.mp hq).2⟩
      have hcongr : ∑ q ∈ SF d Q_max, ∑ r ∈ reducedRes q, w q r * phase (-(r : ℝ) * (n : ℝ) / (q : ℝ)) =
          ∑ q ∈ SF d Q_max, ∑ r ∈ reducedRes q, w_ext q r * phase (-(r : ℝ) * (n : ℝ) / (q : ℝ)) :=
        sum_congr rfl fun q hq => sum_congr rfl fun r _ => by
          dsimp [w_ext]; rw [ite_eq_left (mem_Icc.mp (mem_filter.mp hq).1).2]
      refine hcongr.trans (sum_subset hsub fun q hq hnq => sum_eq_zero fun r _ => ?_)
      have hgt : ¬ q ≤ Q_max := fun hle => hnq (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hq).1).1, hle⟩, (mem_filter.mp hq).2⟩)
      dsimp [w_ext]; rw [if_neg hgt, zero_mul]
    have hw_ext_le : ∀ q ∈ SF d (R ^ 2), ∀ r ∈ reducedRes q, ‖w_ext q r‖ ≤ C_w * (q : ℝ) ^ (-(9 / 10 : ℝ)) := by
      intro q hq r hr; dsimp [w_ext]; split_ifs with hle
      · exact hw_le q (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hq).1).1, hle⟩, (mem_filter.mp hq).2⟩) r hr
      · rw [norm_zero]; positivity
    let L : ℕ := 2 * N
    have hL1 : 1 ≤ L := by omega
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
    let trig : ℤ → ℂ := fun n => ∑ b ∈ B, f b * phase (-(b.val : ℝ) * (n : ℝ) / (N : ℝ))
    have htrig_eq : ∀ x : ZMod N, PolynomialTransfer.P f x = trig (x.val : ℤ) := by
      intro x
      unfold PolynomialTransfer.P trig
      symm
      rw [← sum_subset (subset_univ B) (fun r _ hr => by rw [hfsupp r hr, zero_mul])]
      refine sum_congr rfl fun r _ => by rw [ch_eq_phase, Int.cast_natCast]
    have hfejer_dom : PolynomialTransfer.E (fun x : ZMod N =>
          μ (x.val : ℤ) * ‖PolynomialTransfer.P f x‖ ^ 2) ≤
        4 * ((1 / (L : ℝ)) * ∑ n ∈ Ioo (-(L : ℤ)) (L : ℤ),
          fejerWeight L n * μ n * ‖trig n‖ ^ 2) := by
      unfold PolynomialTransfer.E
      have h1 : (∑ x : ZMod N, μ (x.val : ℤ) * ‖PolynomialTransfer.P f x‖ ^ 2) / (N : ℝ) ≤
          (2 / (N : ℝ)) * ∑ x : ZMod N,
            fejerWeight L (x.val : ℤ) * μ (x.val : ℤ) * ‖trig (x.val : ℤ)‖ ^ 2 := by
        rw [div_eq_mul_inv, mul_comm _ (N : ℝ)⁻¹, show (2 : ℝ) / (N : ℝ) = (N : ℝ)⁻¹ * 2 by ring,
          mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [mul_sum]
        refine sum_le_sum fun x _ => ?_
        rw [htrig_eq x]
        have hfw : (1 / 2 : ℝ) ≤ fejerWeight L (x.val : ℤ) := fejerWeight_ge_half hN x.val_lt
        have hβ0 : 0 ≤ μ (x.val : ℤ) := hμ_nn (x.val : ℤ)
        have ht0 : 0 ≤ ‖trig (x.val : ℤ)‖ ^ 2 := by positivity
        have hprod : 0 ≤ μ (x.val : ℤ) * ‖trig (x.val : ℤ)‖ ^ 2 := mul_nonneg hβ0 ht0
        nlinarith only [hfw, hprod]
      have h2 : ∑ x : ZMod N,
            fejerWeight L (x.val : ℤ) * μ (x.val : ℤ) * ‖trig (x.val : ℤ)‖ ^ 2 ≤
          ∑ n ∈ Ioo (-(L : ℤ)) (L : ℤ),
            fejerWeight L n * μ n * ‖trig n‖ ^ 2 := by
        let emb : ZMod N → ℤ := fun x => (x.val : ℤ)
        have hinj : ∀ x₁ ∈ (univ : Finset (ZMod N)), ∀ x₂ ∈ (univ : Finset (ZMod N)),
            emb x₁ = emb x₂ → x₁ = x₂ := by
          intro x₁ _ x₂ _ heq
          dsimp [emb] at heq
          exact ZMod.val_injective N (by exact_mod_cast heq)
        rw [← sum_image (f := fun n : ℤ => fejerWeight L n * μ n * ‖trig n‖ ^ 2) hinj]
        apply sum_le_sum_of_subset_of_nonneg
        · intro n hn
          obtain ⟨x, _, rfl⟩ := mem_image.mp hn
          have hlt := x.val_lt
          exact mem_Ioo.mpr ⟨by dsimp [emb, L]; omega, by dsimp [emb, L]; omega⟩
        · intro n _ _
          have hfw := fejerWeight_nonneg L n
          have hβ0 : 0 ≤ μ n := hμ_nn n
          positivity
      have h4L : 4 * (1 / (L : ℝ)) = 2 / (N : ℝ) := by
        dsimp [L]; push_cast; field_simp; ring
      rw [← mul_assoc, h4L]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    -- Expand via sieveBeta_fourier_expansion and fejer_identity
    have hexpand : ((1 / (L : ℝ)) * ∑ n ∈ Ioo (-(L : ℤ)) (L : ℤ),
          fejerWeight L n * μ n * ‖trig n‖ ^ 2) ≤
        C_w * ∑ q ∈ SF d (R ^ 2), (q : ℝ) ^ (-(9 / 10 : ℝ)) *
          ∑ r ∈ reducedRes q, ∑ b₁ ∈ B, ∑ b₂ ∈ B,
            fejerKernel L (-((b₁.val : ℝ) - (b₂.val : ℝ)) / (N : ℝ) - (r : ℝ) / (q : ℝ)) := by
      let LHS_R : ℝ := (1 / (L : ℝ)) * ∑ n ∈ Ioo (-(L : ℤ)) (L : ℤ),
        fejerWeight L n * μ n * ‖trig n‖ ^ 2
      have hLHS_nonneg : 0 ≤ LHS_R := by
        dsimp [LHS_R]
        apply mul_nonneg (by positivity)
        exact sum_nonneg fun n _ => mul_nonneg (mul_nonneg (fejerWeight_nonneg L n)
          (hμ_nn n)) (by positivity)
      have hC_eq : (LHS_R : ℂ) =
          ∑ q ∈ SF d (R ^ 2), ∑ r ∈ reducedRes q, ∑ b₁ ∈ B, ∑ b₂ ∈ B,
            w_ext q r * f b₁ * conj (f b₂) *
              (fejerKernel L (-((b₁.val : ℝ) - (b₂.val : ℝ)) / (N : ℝ) - (r : ℝ) / (q : ℝ)) : ℂ) := by
        have hstep1 : (LHS_R : ℂ) =
            ((1 / (L : ℝ) : ℝ) : ℂ) * ∑ n ∈ Ioo (-(L : ℤ)) (L : ℤ),
              ∑ q ∈ SF d (R ^ 2), ∑ r ∈ reducedRes q, ∑ b₁ ∈ B, ∑ b₂ ∈ B,
                w_ext q r * f b₁ * conj (f b₂) *
                  ((fejerWeight L n : ℂ) *
                    phase ((n : ℝ) * (-((b₁.val : ℝ) - (b₂.val : ℝ)) / (N : ℝ) - (r : ℝ) / (q : ℝ)))) := by
          dsimp [LHS_R]
          rw [Complex.ofReal_mul, Complex.ofReal_sum]
          congr 1
          refine sum_congr rfl fun n _ => ?_
          rw [Complex.ofReal_mul, Complex.ofReal_mul, hβ_exp n]
          have htrig_sq : ((‖trig n‖ ^ 2 : ℝ) : ℂ) =
              ∑ b₁ ∈ B, ∑ b₂ ∈ B, f b₁ * conj (f b₂) *
                phase ((n : ℝ) * (-((b₁.val : ℝ) - (b₂.val : ℝ)) / (N : ℝ))) := by
            rw [Complex.ofReal_pow, ← Complex.mul_conj']
            dsimp [trig]
            rw [map_sum, sum_mul_sum]
            refine sum_congr rfl fun b₁ _ => sum_congr rfl fun b₂ _ => ?_
            rw [map_mul, ← phase_neg]
            have hph : phase (-(b₁.val : ℝ) * (n : ℝ) / (N : ℝ)) *
                phase (-(-(b₂.val : ℝ) * (n : ℝ) / (N : ℝ))) =
                phase ((n : ℝ) * (-((b₁.val : ℝ) - (b₂.val : ℝ)) / (N : ℝ))) := by
              rw [← phase_add]; congr 1; ring
            calc
              f b₁ * phase (-(b₁.val : ℝ) * (n : ℝ) / (N : ℝ)) *
                  (conj (f b₂) * phase (-(-(b₂.val : ℝ) * (n : ℝ) / (N : ℝ))))
                  = f b₁ * conj (f b₂) *
                    (phase (-(b₁.val : ℝ) * (n : ℝ) / (N : ℝ)) *
                      phase (-(-(b₂.val : ℝ) * (n : ℝ) / (N : ℝ)))) := by ring
              _ = _ := by rw [hph]
          rw [htrig_sq, mul_sum (a := (fejerWeight L n : ℂ)), sum_mul]
          refine sum_congr rfl fun q _ => ?_
          rw [mul_sum (a := (fejerWeight L n : ℂ)), sum_mul]
          refine sum_congr rfl fun r _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun b₁ _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun b₂ _ => ?_
          have hph2 : phase (-(r : ℝ) * (n : ℝ) / (q : ℝ)) *
              phase ((n : ℝ) * (-((b₁.val : ℝ) - (b₂.val : ℝ)) / (N : ℝ))) =
              phase ((n : ℝ) * (-((b₁.val : ℝ) - (b₂.val : ℝ)) / (N : ℝ) - (r : ℝ) / (q : ℝ))) := by
            rw [← phase_add]; congr 1; ring
          calc
            (fejerWeight L n : ℂ) * (w_ext q r * phase (-(r : ℝ) * (n : ℝ) / (q : ℝ))) *
                (f b₁ * conj (f b₂) * phase ((n : ℝ) * (-((b₁.val : ℝ) - (b₂.val : ℝ)) / (N : ℝ))))
                = w_ext q r * f b₁ * conj (f b₂) * ((fejerWeight L n : ℂ) *
                  (phase (-(r : ℝ) * (n : ℝ) / (q : ℝ)) *
                    phase ((n : ℝ) * (-((b₁.val : ℝ) - (b₂.val : ℝ)) / (N : ℝ))))) := by ring
            _ = _ := by rw [hph2]
        rw [hstep1]
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun q _ => ?_
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun r _ => ?_
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun b₁ _ => ?_
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun b₂ _ => ?_
        rw [← mul_sum, ← mul_assoc, mul_comm (((1 / (L : ℝ) : ℝ) : ℂ)), mul_assoc,
          fejer_identity hL1]
      have hnorm : LHS_R = ‖(LHS_R : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hLHS_nonneg]
      rw [show (1 / (L : ℝ)) * ∑ n ∈ Ioo (-(L : ℤ)) (L : ℤ),
          fejerWeight L n * μ n * ‖trig n‖ ^ 2 = LHS_R from rfl,
        hnorm, hC_eq, mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
      have hq1 : 1 ≤ q := (mem_Icc.mp (mem_filter.mp hq).1).1
      have hqsq : Squarefree q := (mem_filter.mp hq).2.1
      rw [← mul_assoc, mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
      rw [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun b₁ _ => ?_)
      rw [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun b₂ _ => ?_)
      rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (fejerKernel_nonneg L _)]
      have hwb : ‖w_ext q r‖ ≤ C_w * (q : ℝ) ^ (-(9 / 10 : ℝ)) := hw_ext_le q hq r hr
      have hprod1 : ‖w_ext q r‖ * ‖f b₁‖ * ‖f b₂‖ ≤ C_w * (q : ℝ) ^ (-(9 / 10 : ℝ)) := by
        calc
          ‖w_ext q r‖ * ‖f b₁‖ * ‖f b₂‖ ≤ (C_w * (q : ℝ) ^ (-(9 / 10 : ℝ))) * 1 * 1 :=
            mul_le_mul (mul_le_mul hwb (hfnorm b₁) (norm_nonneg _) (by positivity))
              (hfnorm b₂) (norm_nonneg _) (by positivity)
          _ = C_w * (q : ℝ) ^ (-(9 / 10 : ℝ)) := by ring
      calc
        ‖w_ext q r‖ * ‖f b₁‖ * ‖f b₂‖ * fejerKernel L _
            ≤ (C_w * (q : ℝ) ^ (-(9 / 10 : ℝ))) * fejerKernel L _ :=
          mul_le_mul_of_nonneg_right hprod1 (fejerKernel_nonneg L _)
        _ = C_w * (q : ℝ) ^ (-(9 / 10 : ℝ)) * fejerKernel L _ := by ring
    -- Split SF d (R^2) into q > B.card (large q) and q ≤ B.card (small q)
    let Sbig := (SF d (R ^ 2)).filter (fun q => B.card < q)
    let Ssmall := (SF d (R ^ 2)).filter (fun q => ¬ B.card < q)
    have hsplit_q : ∑ q ∈ SF d (R ^ 2), (q : ℝ) ^ (-(9 / 10 : ℝ)) *
          ∑ r ∈ reducedRes q, ∑ b₁ ∈ B, ∑ b₂ ∈ B,
            fejerKernel L (-((b₁.val : ℝ) - (b₂.val : ℝ)) / (N : ℝ) - (r : ℝ) / (q : ℝ)) =
        (∑ q ∈ Sbig, (q : ℝ) ^ (-(9 / 10 : ℝ)) *
          ∑ r ∈ reducedRes q, ∑ b₁ ∈ B, ∑ b₂ ∈ B,
            fejerKernel L (-((b₁.val : ℝ) - (b₂.val : ℝ)) / (N : ℝ) - (r : ℝ) / (q : ℝ))) +
        (∑ q ∈ Ssmall, (q : ℝ) ^ (-(9 / 10 : ℝ)) *
          ∑ r ∈ reducedRes q, ∑ b₁ ∈ B, ∑ b₂ ∈ B,
            fejerKernel L (-((b₁.val : ℝ) - (b₂.val : ℝ)) / (N : ℝ) - (r : ℝ) / (q : ℝ))) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    -- Subcase 2a: Large q > B.card
    have hbig : ∑ q ∈ Sbig, (q : ℝ) ^ (-(9 / 10 : ℝ)) *
          ∑ r ∈ reducedRes q, ∑ b₁ ∈ B, ∑ b₂ ∈ B,
            fejerKernel L (-((b₁.val : ℝ) - (b₂.val : ℝ)) / (N : ℝ) - (r : ℝ) / (q : ℝ)) ≤
        4 * (B.card : ℝ) ^ (13 / 10 : ℝ) := by
      let Pairs := Sbig.sigma (fun q => reducedRes q)
      have hsep : ∀ x ∈ Pairs, ∀ y ∈ Pairs, x ≠ y →
          (1 / (R : ℝ) ^ 4) ≤ distInt ((x.2 : ℝ) / (x.1 : ℝ) - (y.2 : ℝ) / (y.1 : ℝ)) := by
        intro ⟨q₁, r₁⟩ hx ⟨q₂, r₂⟩ hy hne
        have hq1_sf := (mem_filter.mp (mem_sigma.mp hx).1).1
        have hq2_sf := (mem_filter.mp (mem_sigma.mp hy).1).1
        have hq1_1 : 1 ≤ q₁ := (mem_Icc.mp (mem_filter.mp hq1_sf).1).1
        have hq1_le : q₁ ≤ R ^ 2 := (mem_Icc.mp (mem_filter.mp hq1_sf).1).2
        have hq2_1 : 1 ≤ q₂ := (mem_Icc.mp (mem_filter.mp hq2_sf).1).1
        have hq2_le : q₂ ≤ R ^ 2 := (mem_Icc.mp (mem_filter.mp hq2_sf).1).2
        have hr1_lt : r₁ < q₁ := mem_range.mp (mem_filter.mp (mem_sigma.mp hx).2).1
        have hr1_cop : r₁.Coprime q₁ := (mem_filter.mp (mem_sigma.mp hx).2).2
        have hr2_lt : r₂ < q₂ := mem_range.mp (mem_filter.mp (mem_sigma.mp hy).2).1
        have hr2_cop : r₂.Coprime q₂ := (mem_filter.mp (mem_sigma.mp hy).2).2
        let k : ℤ := round ((r₁ : ℝ) / (q₁ : ℝ) - (r₂ : ℝ) / (q₂ : ℝ))
        unfold distInt
        have hnum_ne : (r₁ : ℤ) * (q₂ : ℤ) - (r₂ : ℤ) * (q₁ : ℤ) - k * ((q₁ : ℤ) * (q₂ : ℤ)) ≠ 0 := by
          intro h0
          have hrat : (r₁ : ℝ) / (q₁ : ℝ) - (r₂ : ℝ) / (q₂ : ℝ) = (k : ℝ) := by
            have hq1ne : (q₁ : ℝ) ≠ 0 := by exact_mod_cast (by omega : q₁ ≠ 0)
            have hq2ne : (q₂ : ℝ) ≠ 0 := by exact_mod_cast (by omega : q₂ ≠ 0)
            have h0r : (r₁ : ℝ) * (q₂ : ℝ) - (r₂ : ℝ) * (q₁ : ℝ) - (k : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) = 0 := by
              exact_mod_cast h0
            field_simp; linarith
          have hbound1 : (r₁ : ℝ) / (q₁ : ℝ) < 1 := (div_lt_one (by exact_mod_cast hq1_1)).mpr (by exact_mod_cast hr1_lt)
          have hbound2 : (r₂ : ℝ) / (q₂ : ℝ) < 1 := (div_lt_one (by exact_mod_cast hq2_1)).mpr (by exact_mod_cast hr2_lt)
          have hlo : (-1 : ℝ) < (k : ℝ) := by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) r₁) (Nat.cast_nonneg (α := ℝ) q₁)]
          have hhi : (k : ℝ) < 1 := by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) r₂) (Nat.cast_nonneg (α := ℝ) q₂)]
          have hk0 : k = 0 := by
            have h1 : (-1 : ℤ) < k := by exact_mod_cast hlo
            have h2 : k < (1 : ℤ) := by exact_mod_cast hhi
            omega
          rw [hk0, zero_mul, sub_zero] at h0
          have heq_nat : r₁ * q₂ = r₂ * q₁ := by exact_mod_cast (show (r₁ : ℤ) * (q₂ : ℤ) = (r₂ : ℤ) * (q₁ : ℤ) by linarith)
          have hq1_dvd : q₁ ∣ q₂ := hr1_cop.symm.dvd_of_dvd_mul_left ⟨r₂, by linarith⟩
          have hq2_dvd : q₂ ∣ q₁ := hr2_cop.symm.dvd_of_dvd_mul_left ⟨r₁, by linarith⟩
          have hq_eq : q₁ = q₂ := Nat.dvd_antisymm hq1_dvd hq2_dvd
          have hr_eq : r₁ = r₂ := Nat.eq_of_mul_eq_mul_right (by omega) (hq_eq ▸ heq_nat)
          exact hne (Sigma.ext hq_eq (heq_of_eq hr_eq))
        have habs_ge1 : (1 : ℝ) ≤ |((r₁ : ℤ) * (q₂ : ℤ) - (r₂ : ℤ) * (q₁ : ℤ) - k * ((q₁ : ℤ) * (q₂ : ℤ)) : ℝ)| := by
          have : (1 : ℤ) ≤ |(r₁ : ℤ) * (q₂ : ℤ) - (r₂ : ℤ) * (q₁ : ℤ) - k * ((q₁ : ℤ) * (q₂ : ℤ))| :=
            Int.one_le_abs hnum_ne
          exact_mod_cast this
        have hqprod : (q₁ : ℝ) * (q₂ : ℝ) ≤ (R : ℝ) ^ 4 := by
          have h1 : (q₁ : ℝ) ≤ (R : ℝ) ^ 2 := by exact_mod_cast hq1_le
          have h2 : (q₂ : ℝ) ≤ (R : ℝ) ^ 2 := by exact_mod_cast hq2_le
          calc
            (q₁ : ℝ) * (q₂ : ℝ) ≤ (R : ℝ) ^ 2 * (R : ℝ) ^ 2 :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = (R : ℝ) ^ 4 := by ring
        have heq_frac : |(r₁ : ℝ) / (q₁ : ℝ) - (r₂ : ℝ) / (q₂ : ℝ) - (k : ℝ)| =
            |((r₁ : ℤ) * (q₂ : ℤ) - (r₂ : ℤ) * (q₁ : ℤ) - k * ((q₁ : ℤ) * (q₂ : ℤ)) : ℝ)| /
              ((q₁ : ℝ) * (q₂ : ℝ)) := by
          have hq1pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq1_1
          have hq2pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq2_1
          rw [← abs_of_pos (mul_pos hq1pos hq2pos), ← abs_div]
          congr 1; push_cast; field_simp
        rw [heq_frac]
        exact (one_div_le_one_div_of_le (by positivity) hqprod).trans
          (div_le_div_of_nonneg_right habs_ge1 (by positivity))
      have hLδ : 1 ≤ (L : ℝ) * (1 / (R : ℝ) ^ 4) := by
        have hR4 : (R : ℝ) ^ 4 ≤ (L : ℝ) := by
          have h1 : (R : ℝ) ^ 4 ≤ ((N : ℝ) ^ (1 / 20 : ℝ)) ^ 4 := pow_le_pow_left₀ hRpos.le hR_le 4
          have h2 : ((N : ℝ) ^ (1 / 20 : ℝ)) ^ 4 = (N : ℝ) ^ (1 / 5 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
          have h3 : (N : ℝ) ^ (1 / 5 : ℝ) ≤ (N : ℝ) := by
            conv_rhs => rw [← Real.rpow_one (N : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)
          have h4 : (N : ℝ) ≤ (L : ℝ) := by dsimp [L]; push_cast; linarith
          linarith
        rw [mul_one_div, one_le_div (by positivity)]
        exact hR4
      have hbound_q : ∑ q ∈ Sbig, (q : ℝ) ^ (-(9 / 10 : ℝ)) *
            ∑ r ∈ reducedRes q, ∑ b₁ ∈ B, ∑ b₂ ∈ B,
              fejerKernel L (-((b₁.val : ℝ) - (b₂.val : ℝ)) / (N : ℝ) - (r : ℝ) / (q : ℝ)) ≤
          (B.card : ℝ) ^ (-(9 / 10 : ℝ)) *
            ∑ b₁ ∈ B, ∑ b₂ ∈ B, ∑ x ∈ Pairs,
              fejerKernel L (-((b₁.val : ℝ) - (b₂.val : ℝ)) / (N : ℝ) - (x.2 : ℝ) / (x.1 : ℝ)) := by
        have hstep : ∑ q ∈ Sbig, (q : ℝ) ^ (-(9 / 10 : ℝ)) *
              ∑ r ∈ reducedRes q, ∑ b₁ ∈ B, ∑ b₂ ∈ B,
                fejerKernel L (-((b₁.val : ℝ) - (b₂.val : ℝ)) / (N : ℝ) - (r : ℝ) / (q : ℝ)) ≤
            (B.card : ℝ) ^ (-(9 / 10 : ℝ)) *
              ∑ q ∈ Sbig, ∑ r ∈ reducedRes q, ∑ b₁ ∈ B, ∑ b₂ ∈ B,
                fejerKernel L (-((b₁.val : ℝ) - (b₂.val : ℝ)) / (N : ℝ) - (r : ℝ) / (q : ℝ)) := by
          rw [mul_sum]
          refine sum_le_sum fun q hq => ?_
          have hqgt : B.card < q := (mem_filter.mp hq).2
          have hqpow : (q : ℝ) ^ (-(9 / 10 : ℝ)) ≤ (B.card : ℝ) ^ (-(9 / 10 : ℝ)) := by
            rw [Real.rpow_neg (by positivity), Real.rpow_neg hBpos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hBpos _)
              (Real.rpow_le_rpow hBpos.le (by exact_mod_cast hqgt.le) (by norm_num))
          exact mul_le_mul_of_nonneg_right hqpow
            (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => fejerKernel_nonneg L _)
        refine hstep.trans_eq ?_
        congr 1
        rw [Finset.sum_sigma']
        rw [sum_comm]
        refine sum_congr rfl fun b₁ _ => sum_comm
      have hsep_all : ∑ b₁ ∈ B, ∑ b₂ ∈ B, ∑ x ∈ Pairs,
            fejerKernel L (-((b₁.val : ℝ) - (b₂.val : ℝ)) / (N : ℝ) - (x.2 : ℝ) / (x.1 : ℝ)) ≤
          (B.card : ℝ) ^ 2 * 4 := by
        calc
          ∑ b₁ ∈ B, ∑ b₂ ∈ B, ∑ x ∈ Pairs,
              fejerKernel L (-((b₁.val : ℝ) - (b₂.val : ℝ)) / (N : ℝ) - (x.2 : ℝ) / (x.1 : ℝ))
              ≤ ∑ _b₁ ∈ B, ∑ _b₂ ∈ B, (4 : ℝ) :=
            sum_le_sum fun b₁ _ => sum_le_sum fun b₂ _ =>
              fejer_separated_sum_le Pairs (fun x => (x.2 : ℝ) / (x.1 : ℝ)) hL1
                (by positivity) hLδ hsep (-((b₁.val : ℝ) - (b₂.val : ℝ)) / (N : ℝ))
          _ = (B.card : ℝ) ^ 2 * 4 := by simp [sq]; ring
      have hBexp : (B.card : ℝ) ^ (-(9 / 10 : ℝ)) * (B.card : ℝ) ^ 2 ≤ (B.card : ℝ) ^ (13 / 10 : ℝ) := by
        rw [← Real.rpow_natCast (B.card : ℝ) 2, ← Real.rpow_add hBpos]
        exact Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
      calc
        _ ≤ (B.card : ℝ) ^ (-(9 / 10 : ℝ)) * ((B.card : ℝ) ^ 2 * 4) :=
          hbound_q.trans (mul_le_mul_of_nonneg_left hsep_all (by positivity))
        _ = 4 * ((B.card : ℝ) ^ (-(9 / 10 : ℝ)) * (B.card : ℝ) ^ 2) := by ring
        _ ≤ 4 * (B.card : ℝ) ^ (13 / 10 : ℝ) := mul_le_mul_of_nonneg_left hBexp (by norm_num)
    -- Subcase 2b: Small q ≤ B.card
    have hsmall : ∑ q ∈ Ssmall, (q : ℝ) ^ (-(9 / 10 : ℝ)) *
          ∑ r ∈ reducedRes q, ∑ b₁ ∈ B, ∑ b₂ ∈ B,
            fejerKernel L (-((b₁.val : ℝ) - (b₂.val : ℝ)) / (N : ℝ) - (r : ℝ) / (q : ℝ)) ≤
        (1 + 2 * C_log) * (B.card : ℝ) ^ (13 / 10 : ℝ) := by
      let T : ℝ := ∑ q ∈ Icc 1 B.card, (1 / (q : ℝ)) *
        ∑ r ∈ range q, ∑ b₁ ∈ B, ∑ b₂ ∈ B,
          fejerKernel L (-((b₁.val : ℝ) - (b₂.val : ℝ)) / (N : ℝ) - (r : ℝ) / (q : ℝ))
      have hstep1 : ∑ q ∈ Ssmall, (q : ℝ) ^ (-(9 / 10 : ℝ)) *
            ∑ r ∈ reducedRes q, ∑ b₁ ∈ B, ∑ b₂ ∈ B,
              fejerKernel L (-((b₁.val : ℝ) - (b₂.val : ℝ)) / (N : ℝ) - (r : ℝ) / (q : ℝ)) ≤
          (B.card : ℝ) ^ (1 / 10 : ℝ) * T := by
        rw [mul_sum]
        have hsub_q : Ssmall ⊆ Icc 1 B.card := by
          intro q hq
          have hq1 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
          have hqB : q ≤ B.card := not_lt.mp (mem_filter.mp hq).2
          exact mem_Icc.mpr ⟨hq1, hqB⟩
        refine (sum_le_sum fun q hq => ?_).trans
          (sum_le_sum_of_subset_of_nonneg hsub_q fun q _ _ => by
            apply mul_nonneg (by positivity)
            exact mul_nonneg (by positivity)
              (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => fejerKernel_nonneg L _))
        have hq1 : 1 ≤ q := (mem_Icc.mp (hsub_q hq)).1
        have hqB : q ≤ B.card := (mem_Icc.mp (hsub_q hq)).2
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
        have hqpow : (q : ℝ) ^ (-(9 / 10 : ℝ)) ≤ (B.card : ℝ) ^ (1 / 10 : ℝ) * (1 / (q : ℝ)) := by
          have h1 : (q : ℝ) ^ (-(9 / 10 : ℝ)) = (q : ℝ) ^ (1 / 10 : ℝ) * (1 / (q : ℝ)) := by
            rw [one_div (q : ℝ), ← Real.rpow_neg_one (q : ℝ), ← Real.rpow_add hqpos]; norm_num
          rw [h1]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hqpos.le (by exact_mod_cast hqB) (by norm_num)) (by positivity)
        have hsub_r : ∑ r ∈ reducedRes q, ∑ b₁ ∈ B, ∑ b₂ ∈ B,
              fejerKernel L (-((b₁.val : ℝ) - (b₂.val : ℝ)) / (N : ℝ) - (r : ℝ) / (q : ℝ)) ≤
            ∑ r ∈ range q, ∑ b₁ ∈ B, ∑ b₂ ∈ B,
              fejerKernel L (-((b₁.val : ℝ) - (b₂.val : ℝ)) / (N : ℝ) - (r : ℝ) / (q : ℝ)) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
            sum_nonneg fun _ _ => sum_nonneg fun _ _ => fejerKernel_nonneg L _
        rw [← mul_assoc]
        exact mul_le_mul hqpow hsub_r
          (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => fejerKernel_nonneg L _)
          (by positivity)
      -- Reverse fejer_identity on T
      let divS : ℤ → ℝ := fun n => ∑ q ∈ Icc 1 B.card, if (q : ℤ) ∣ n then (1 : ℝ) else 0
      let trig1 : ℤ → ℂ := fun n => ∑ b ∈ B, phase (-(b.val : ℝ) * (n : ℝ) / (N : ℝ))
      have hT_eq : T = (1 / (L : ℝ)) * ∑ n ∈ Ioo (-(L : ℤ)) (L : ℤ),
          fejerWeight L n * ‖trig1 n‖ ^ 2 * divS n := by
        apply Complex.ofReal_injective
        change ((∑ q ∈ Icc 1 B.card, (1 / (q : ℝ)) *
          ∑ r ∈ range q, ∑ b₁ ∈ B, ∑ b₂ ∈ B,
            fejerKernel L (-((b₁.val : ℝ) - (b₂.val : ℝ)) / (N : ℝ) - (r : ℝ) / (q : ℝ)) : ℝ) : ℂ) = _
        rw [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sum]
        have hrhs : ((1 / (L : ℝ) : ℝ) : ℂ) * ∑ n ∈ Ioo (-(L : ℤ)) (L : ℤ),
              ((fejerWeight L n * ‖trig1 n‖ ^ 2 * divS n : ℝ) : ℂ) =
            ∑ q ∈ Icc 1 B.card, ((1 / (q : ℝ) : ℝ) : ℂ) *
              ∑ r ∈ range q, ∑ b₁ ∈ B, ∑ b₂ ∈ B,
                ((1 / (L : ℝ) : ℝ) : ℂ) * ∑ n ∈ Ioo (-(L : ℤ)) (L : ℤ),
                  (fejerWeight L n : ℂ) *
                    phase ((n : ℝ) * (-((b₁.val : ℝ) - (b₂.val : ℝ)) / (N : ℝ) - (r : ℝ) / (q : ℝ))) := by
          have hstep_n : ∀ n ∈ Ioo (-(L : ℤ)) (L : ℤ),
              ((fejerWeight L n * ‖trig1 n‖ ^ 2 * divS n : ℝ) : ℂ) =
              ∑ q ∈ Icc 1 B.card, ((1 / (q : ℝ) : ℝ) : ℂ) *
                ∑ r ∈ range q, ∑ b₁ ∈ B, ∑ b₂ ∈ B,
                  (fejerWeight L n : ℂ) *
                    phase ((n : ℝ) * (-((b₁.val : ℝ) - (b₂.val : ℝ)) / (N : ℝ) - (r : ℝ) / (q : ℝ))) := by
            intro n _
            rw [Complex.ofReal_mul, Complex.ofReal_mul]
            have hdivC : (divS n : ℂ) = ∑ q ∈ Icc 1 B.card, ((1 / (q : ℝ) : ℝ) : ℂ) *
                ∑ r ∈ range q, phase (-(r : ℝ) * (n : ℝ) / (q : ℝ)) := by
              dsimp [divS]
              rw [Complex.ofReal_sum]
              refine sum_congr rfl fun q hq => ?_
              rw [phase_orthog (mem_Icc.mp hq).1 n]
              by_cases hd : (q : ℤ) ∣ n <;> simp [hd]
            have htrig1_sq : ((‖trig1 n‖ ^ 2 : ℝ) : ℂ) =
                ∑ b₁ ∈ B, ∑ b₂ ∈ B, phase ((n : ℝ) * (-((b₁.val : ℝ) - (b₂.val : ℝ)) / (N : ℝ))) := by
              rw [Complex.ofReal_pow, ← Complex.mul_conj']
              dsimp [trig1]
              rw [map_sum, sum_mul_sum]
              refine sum_congr rfl fun b₁ _ => sum_congr rfl fun b₂ _ => ?_
              rw [← phase_neg, ← phase_add]; congr 1; ring
            rw [hdivC, htrig1_sq, mul_sum]
            refine sum_congr rfl fun q _ => ?_
            rw [mul_left_comm, mul_sum]
            congr 1
            refine sum_congr rfl fun r _ => ?_
            rw [mul_assoc, sum_mul, mul_sum]
            refine sum_congr rfl fun b₁ _ => ?_
            rw [sum_mul, mul_sum]
            refine sum_congr rfl fun b₂ _ => ?_
            rw [← phase_add]
            congr 1; congr 1; ring
          rw [sum_congr rfl hstep_n, sum_comm, mul_sum]
          refine sum_congr rfl fun q _ => ?_
          rw [← mul_sum, mul_left_comm]
          congr 1
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun r _ => ?_
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun b₁ _ => ?_
          rw [sum_comm, mul_sum]
        rw [hrhs]
        refine sum_congr rfl fun q _ => ?_
        rw [Complex.ofReal_mul, Complex.ofReal_sum]
        congr 1
        refine sum_congr rfl fun r _ => ?_
        rw [Complex.ofReal_sum]
        refine sum_congr rfl fun b₁ _ => ?_
        rw [Complex.ofReal_sum]
        refine sum_congr rfl fun b₂ _ => ?_
        exact (fejer_identity hL1 _).symm
      -- Split n = 0 vs n ≠ 0
      let I0 := (Ioo (-(L : ℤ)) (L : ℤ)).erase 0
      have h0mem : (0 : ℤ) ∈ Ioo (-(L : ℤ)) (L : ℤ) := mem_Ioo.mpr ⟨by omega, by omega⟩
      have hsplit_0 : T = (1 / (L : ℝ)) * (fejerWeight L 0 * ‖trig1 0‖ ^ 2 * divS 0) +
          (1 / (L : ℝ)) * ∑ n ∈ I0, fejerWeight L n * ‖trig1 n‖ ^ 2 * divS n := by
        rw [hT_eq, ← Finset.add_sum_erase _ _ h0mem, mul_add]
      have hterm0 : (1 / (L : ℝ)) * (fejerWeight L 0 * ‖trig1 0‖ ^ 2 * divS 0) ≤ (B.card : ℝ) := by
        have ht0 : ‖trig1 0‖ = (B.card : ℝ) := by
          dsimp [trig1]; simp [phase_zero]
        have hd0 : divS 0 = (B.card : ℝ) := by
          dsimp [divS]; simp
        rw [fejerWeight_zero, one_mul, ht0, hd0]
        have hB2_le : (B.card : ℝ) ^ 2 ≤ (L : ℝ) := by
          have h1 : (B.card : ℝ) ^ 2 ≤ ((R : ℝ) ^ (2 / 5 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hBpos.le hB_lt.le 2
          have h2 : ((R : ℝ) ^ (2 / 5 : ℝ)) ^ 2 ≤ (R : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hRpos.le]
            conv_rhs => rw [← Real.rpow_one (R : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR1) (by norm_num)
          have h3 : (R : ℝ) ≤ (N : ℝ) := by
            refine hR_le.trans ?_
            conv_rhs => rw [← Real.rpow_one (N : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)
          have h4 : (N : ℝ) ≤ (L : ℝ) := by dsimp [L]; push_cast; linarith
          linarith
        calc
          (1 / (L : ℝ)) * ((B.card : ℝ) ^ 2 * (B.card : ℝ))
              = ((B.card : ℝ) ^ 2 / (L : ℝ)) * (B.card : ℝ) := by ring
          _ ≤ 1 * (B.card : ℝ) :=
            mul_le_mul_of_nonneg_right ((div_le_one hLpos).mpr hB2_le) hBpos.le
          _ = (B.card : ℝ) := one_mul _
      -- Bound the nonzero sum by Holder (6/5, 6) + Parseval + Ruzsa LCM moment
      have hterm_nz : (1 / (L : ℝ)) * ∑ n ∈ I0, fejerWeight L n * ‖trig1 n‖ ^ 2 * divS n ≤
          2 * C_log * (B.card : ℝ) ^ (6 / 5 : ℝ) := by
        have hdrop : ∑ n ∈ I0, fejerWeight L n * ‖trig1 n‖ ^ 2 * divS n ≤
            ∑ n ∈ I0, ‖trig1 n‖ ^ 2 * divS n := by
          refine sum_le_sum fun n _ => ?_
          have h1 : fejerWeight L n * ‖trig1 n‖ ^ 2 ≤ 1 * ‖trig1 n‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (fejerWeight_le_one L n) (by positivity)
          have hdiv0 : 0 ≤ divS n := sum_nonneg fun q _ => by split_ifs <;> norm_num
          nlinarith
        have hconj : Real.HolderConjugate (6 / 5 : ℝ) (6 : ℝ) :=
          Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
        have hholder := Real.inner_le_Lp_mul_Lq I0 (fun n => ‖trig1 n‖ ^ 2) divS hconj
        -- Bound L^(6/5) of ‖trig1 n‖^2
        have htrig_parse : ∑ n ∈ I0, ‖trig1 n‖ ^ 2 ≤ 4 * (N : ℝ) * (B.card : ℝ) := by
          have hsub : I0 ⊆ Ico (-(2 * (N : ℤ))) (2 * (N : ℤ)) := by
            intro n hn
            have hm := mem_Ioo.mp (mem_erase.mp hn).2
            exact mem_Ico.mpr ⟨by dsimp [L] at hm; omega, by dsimp [L] at hm; omega⟩
          have h1 : ∑ n ∈ I0, ‖trig1 n‖ ^ 2 ≤ ∑ n ∈ Ico (-(2 * (N : ℤ))) (2 * (N : ℤ)), ‖trig1 n‖ ^ 2 :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          have hper : ∀ k : ℤ, ∑ j ∈ range N, ‖trig1 (k * (N : ℤ) + (j : ℤ))‖ ^ 2 = (N : ℝ) * (B.card : ℝ) := by
            intro k
            have hshift : ∀ j ∈ range N, ‖trig1 (k * (N : ℤ) + (j : ℤ))‖ ^ 2 =
                ‖PolynomialTransfer.P (fun r : ZMod N => if r ∈ B then (1 : ℂ) else 0) (j : ZMod N)‖ ^ 2 := by
              intro j hj
              have hval : ((j : ZMod N).val : ℤ) = (j : ℤ) := by
                rw [ZMod.val_natCast_of_lt (mem_range.mp hj)]
              congr 1; congr 1
              unfold PolynomialTransfer.P trig1
              rw [← sum_subset (subset_univ B) (fun r _ hr => by simp [hr])]
              refine sum_congr rfl fun r hr => ?_
              dsimp only
              rw [ite_eq_left hr, one_mul, ch_eq_phase]
              have hvalr : ((j : ZMod N).val : ℝ) = (j : ℝ) := by exact_mod_cast hval
              rw [hvalr]
              apply phase_eq_of_int_sub (k := -(r.val : ℤ) * k)
              push_cast; field_simp; ring
            rw [sum_congr rfl hshift]
            have hbi : ∑ j ∈ range N, ‖PolynomialTransfer.P (fun r : ZMod N => if r ∈ B then (1 : ℂ) else 0) (j : ZMod N)‖ ^ 2 =
                ∑ x : ZMod N, ‖PolynomialTransfer.P (fun r : ZMod N => if r ∈ B then (1 : ℂ) else 0) x‖ ^ 2 := by
              refine Finset.sum_bij (fun j _ => (j : ZMod N)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
              · intro j₁ hj₁ j₂ hj₂ heq
                have := congrArg ZMod.val heq
                rwa [ZMod.val_natCast_of_lt (mem_range.mp hj₁), ZMod.val_natCast_of_lt (mem_range.mp hj₂)] at this
              · intro x _
                exact ⟨x.val, mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
            rw [hbi]
            have hp := PolynomialTransfer.parseP (N := N) (fun r : ZMod N => if r ∈ B then (1 : ℂ) else 0)
            unfold PolynomialTransfer.E at hp
            have hsum_ind : ∑ r : ZMod N, ‖(if r ∈ B then (1 : ℂ) else 0)‖ ^ 2 = (B.card : ℝ) := by
              rw [← sum_subset (subset_univ B) (fun r _ hr => by simp [hr])]
              calc
                ∑ r ∈ B, ‖(if r ∈ B then (1 : ℂ) else 0)‖ ^ 2 = ∑ _r ∈ B, (1 : ℝ) :=
                  sum_congr rfl fun r hr => by simp [hr]
                _ = (B.card : ℝ) := by simp
            rw [hsum_ind, div_eq_iff hNpos.ne'] at hp
            linarith
          have h4blocks : ∑ n ∈ Ico (-(2 * (N : ℤ))) (2 * (N : ℤ)), ‖trig1 n‖ ^ 2 =
              ∑ k ∈ Ico (-2 : ℤ) 2, ∑ j ∈ range N, ‖trig1 (k * (N : ℤ) + (j : ℤ))‖ ^ 2 := by
            rw [← sum_product']
            symm
            refine Finset.sum_bij (fun x _ => x.1 * (N : ℤ) + (x.2 : ℤ)) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro ⟨k, j⟩ hx
              have hk := mem_Ico.mp (mem_product.mp hx).1
              have hj := mem_range.mp (mem_product.mp hx).2
              exact mem_Ico.mpr ⟨by nlinarith, by nlinarith⟩
            · intro ⟨k₁, j₁⟩ h₁ ⟨k₂, j₂⟩ h₂ heq
              have hj1 := mem_range.mp (mem_product.mp h₁).2
              have hj2 := mem_range.mp (mem_product.mp h₂).2
              dsimp only at heq
              have hk : k₁ = k₂ := by nlinarith
              subst hk
              exact Prod.ext rfl (by omega)
            · intro n hn
              have hm := mem_Ico.mp hn
              let k := n / (N : ℤ)
              let j := (Int.emod n (N : ℤ)).toNat
              have hrem0 : 0 ≤ Int.emod n (N : ℤ) := Int.emod_nonneg n (by omega)
              have hrem_lt : Int.emod n (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos n (by omega)
              have hj_eq : (j : ℤ) = Int.emod n (N : ℤ) := Int.toNat_of_nonneg hrem0
              have hkn : (N : ℤ) * k + (j : ℤ) = n := by rw [hj_eq]; exact Int.mul_ediv_add_emod n (N : ℤ)
              have hk_bounds : -2 ≤ k ∧ k < 2 := by constructor <;> nlinarith
              refine ⟨(k, j), mem_product.mpr ⟨mem_Ico.mpr hk_bounds, mem_range.mpr (by omega)⟩, ?_⟩
              dsimp only; linarith
          rw [h4blocks] at h1
          rw [sum_congr rfl fun k _ => hper k] at h1
          have hcard4 : (Ico (-2 : ℤ) 2).card = 4 := by decide
          rw [sum_const, hcard4, nsmul_eq_mul] at h1
          push_cast at h1
          linarith
        have hLp : (∑ n ∈ I0, |‖trig1 n‖ ^ 2| ^ (6 / 5 : ℝ)) ^ (1 / (6 / 5 : ℝ)) ≤
            (4 * (N : ℝ)) ^ (5 / 6 : ℝ) * (B.card : ℝ) ^ (7 / 6 : ℝ) := by
          have hpt_trig : ∀ n ∈ I0, |‖trig1 n‖ ^ 2| ^ (6 / 5 : ℝ) ≤
              (B.card : ℝ) ^ (2 / 5 : ℝ) * ‖trig1 n‖ ^ 2 := by
            intro n _
            have htn : ‖trig1 n‖ ≤ (B.card : ℝ) := by
              calc
                ‖trig1 n‖ ≤ ∑ b ∈ B, ‖phase (-(b.val : ℝ) * (n : ℝ) / (N : ℝ))‖ := norm_sum_le _ _
                _ = (B.card : ℝ) := by simp [norm_phase]
            have htsq : ‖trig1 n‖ ^ 2 ≤ (B.card : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htn 2
            rw [abs_of_nonneg (by positivity)]
            have hsplit_p : (‖trig1 n‖ ^ 2) ^ (6 / 5 : ℝ) =
                (‖trig1 n‖ ^ 2) ^ (1 / 5 : ℝ) * (‖trig1 n‖ ^ 2) := by
              by_cases hz : ‖trig1 n‖ ^ 2 = 0
              · rw [hz, Real.zero_rpow (by norm_num), mul_zero]
              · have hp : 0 < ‖trig1 n‖ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hz)
                conv_rhs => arg 2; rw [← Real.rpow_one (‖trig1 n‖ ^ 2)]
                rw [← Real.rpow_add hp]; norm_num
            rw [hsplit_p]
            have h15 : (‖trig1 n‖ ^ 2) ^ (1 / 5 : ℝ) ≤ (B.card : ℝ) ^ (2 / 5 : ℝ) := by
              calc
                (‖trig1 n‖ ^ 2) ^ (1 / 5 : ℝ) ≤ ((B.card : ℝ) ^ 2) ^ (1 / 5 : ℝ) :=
                  Real.rpow_le_rpow (by positivity) htsq (by norm_num)
                _ = (B.card : ℝ) ^ (2 / 5 : ℝ) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hBpos.le]; norm_num
            exact mul_le_mul_of_nonneg_right h15 (by positivity)
          have hsum_le : ∑ n ∈ I0, |‖trig1 n‖ ^ 2| ^ (6 / 5 : ℝ) ≤
              (4 * (N : ℝ)) * (B.card : ℝ) ^ (7 / 5 : ℝ) := by
            calc
              ∑ n ∈ I0, |‖trig1 n‖ ^ 2| ^ (6 / 5 : ℝ)
                  ≤ ∑ n ∈ I0, (B.card : ℝ) ^ (2 / 5 : ℝ) * ‖trig1 n‖ ^ 2 := sum_le_sum hpt_trig
              _ = (B.card : ℝ) ^ (2 / 5 : ℝ) * ∑ n ∈ I0, ‖trig1 n‖ ^ 2 := (mul_sum _ _ _).symm
              _ ≤ (B.card : ℝ) ^ (2 / 5 : ℝ) * (4 * (N : ℝ) * (B.card : ℝ)) :=
                mul_le_mul_of_nonneg_left htrig_parse (by positivity)
              _ = (4 * (N : ℝ)) * ((B.card : ℝ) ^ (2 / 5 : ℝ) * (B.card : ℝ) ^ (1 : ℝ)) := by
                rw [Real.rpow_one]; ring
              _ = (4 * (N : ℝ)) * (B.card : ℝ) ^ (7 / 5 : ℝ) := by
                rw [← Real.rpow_add hBpos]; norm_num
          have h56 : (1 : ℝ) / (6 / 5 : ℝ) = 5 / 6 := by norm_num
          rw [h56]
          calc
            (∑ n ∈ I0, |‖trig1 n‖ ^ 2| ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ)
                ≤ ((4 * (N : ℝ)) * (B.card : ℝ) ^ (7 / 5 : ℝ)) ^ (5 / 6 : ℝ) :=
              Real.rpow_le_rpow (sum_nonneg fun _ _ => by positivity) hsum_le (by norm_num)
            _ = (4 * (N : ℝ)) ^ (5 / 6 : ℝ) * ((B.card : ℝ) ^ (7 / 5 : ℝ)) ^ (5 / 6 : ℝ) :=
              Real.mul_rpow (by positivity) (by positivity)
            _ = (4 * (N : ℝ)) ^ (5 / 6 : ℝ) * (B.card : ℝ) ^ (7 / 6 : ℝ) := by
              rw [← Real.rpow_mul hBpos.le]; norm_num
        -- Bound L^6 of divS using ruzsa_lcm_sum 6 B.card
        have hLq : (∑ n ∈ I0, |divS n| ^ (6 : ℝ)) ^ (1 / (6 : ℝ)) ≤
            (4 * (N : ℝ)) ^ (1 / 6 : ℝ) * C_log * (B.card : ℝ) ^ (1 / 30 : ℝ) := by
          have hsum6 : ∑ n ∈ I0, |divS n| ^ (6 : ℝ) ≤
              4 * (N : ℝ) * (1 + Real.log (B.card : ℝ)) ^ 63 := by
            have hpow6 : ∀ n ∈ I0, |divS n| ^ (6 : ℝ) =
                ∑ q ∈ Fintype.piFinset (fun _ : Fin 6 => Icc 1 B.card),
                  if ((Finset.univ.lcm q : ℕ) : ℤ) ∣ n then (1 : ℝ) else 0 := by
              intro n _
              have hdiv0 : 0 ≤ divS n := sum_nonneg fun q _ => by split_ifs <;> norm_num
              rw [abs_of_nonneg hdiv0, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              dsimp [divS]
              have hpi := Finset.prod_univ_sum (t := fun _ : Fin 6 => Icc 1 B.card)
                (f := fun _ q => if (q : ℤ) ∣ n then (1 : ℝ) else 0)
              have hconst : (∑ q ∈ Icc 1 B.card, if (q : ℤ) ∣ n then (1 : ℝ) else 0) ^ 6 =
                  ∏ _i : Fin 6, ∑ q ∈ Icc 1 B.card, if (q : ℤ) ∣ n then (1 : ℝ) else 0 := by
                simp [prod_const]
              rw [hconst, hpi]
              refine sum_congr rfl fun q hq => ?_
              have hlcm_iff : ((Finset.univ.lcm q : ℕ) : ℤ) ∣ n ↔ ∀ i : Fin 6, (q i : ℤ) ∣ n := by
                rw [Int.ofNat_dvd_left, Finset.lcm_dvd_iff]
                simp [Int.ofNat_dvd_left]
              by_cases hall : ∀ i : Fin 6, (q i : ℤ) ∣ n
              · rw [ite_eq_left (hlcm_iff.mpr hall)]
                exact prod_eq_one fun i _ => ite_eq_left (hall i)
              · rw [ite_eq_right (fun h => hall (hlcm_iff.mp h))]
                push Not at hall
                obtain ⟨i, hi⟩ := hall
                exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
            rw [sum_congr rfl hpow6, sum_comm]
            have hcount : ∀ q ∈ Fintype.piFinset (fun _ : Fin 6 => Icc 1 B.card),
                ∑ n ∈ I0, (if ((Finset.univ.lcm q : ℕ) : ℤ) ∣ n then (1 : ℝ) else 0) ≤
                4 * (N : ℝ) * (1 / ((Finset.univ.lcm q : ℕ) : ℝ)) := by
              intro q hq
              have hlcm1 : 1 ≤ Finset.univ.lcm q := by
                apply Nat.pos_of_ne_zero
                have hnz : ∀ (s : Finset (Fin 6)), (∀ i ∈ s, q i ≠ 0) → s.lcm q ≠ 0 := by
                  intro s
                  induction s using Finset.induction_on with
                  | empty => intro _; simp
                  | @insert a s has ih =>
                    intro hs
                    rw [Finset.lcm_insert]
                    exact mt Nat.lcm_eq_zero_iff.mp (not_or.mpr ⟨hs a (mem_insert_self _ _),
                      ih fun i hi => hs i (mem_insert_of_mem hi)⟩)
                exact hnz Finset.univ (fun i _ => (by have := (mem_Icc.mp (Fintype.mem_piFinset.mp hq i)).1; omega))
              rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
              have hcard := card_multiples_nonzero_Ioo_le (N := N) (L := Finset.univ.lcm q) hlcm1
              have hcard_r : ((I0.filter (fun n : ℤ => ((Finset.univ.lcm q : ℕ) : ℤ) ∣ n)).card : ℝ) ≤
                  ((4 * N / Finset.univ.lcm q : ℕ) : ℝ) := by
                dsimp [I0, L] at hcard ⊢; exact_mod_cast hcard
              have hdiv_r : ((4 * N / Finset.univ.lcm q : ℕ) : ℝ) ≤
                  4 * (N : ℝ) * (1 / ((Finset.univ.lcm q : ℕ) : ℝ)) := by
                rw [mul_one_div, le_div_iff₀ (by exact_mod_cast hlcm1)]
                have hle := Nat.div_mul_le_self (4 * N) (Finset.univ.lcm q)
                exact_mod_cast hle
              exact hcard_r.trans hdiv_r
            calc
              ∑ q ∈ Fintype.piFinset (fun _ : Fin 6 => Icc 1 B.card),
                  ∑ n ∈ I0, (if ((Finset.univ.lcm q : ℕ) : ℤ) ∣ n then (1 : ℝ) else 0)
                  ≤ ∑ q ∈ Fintype.piFinset (fun _ : Fin 6 => Icc 1 B.card),
                    4 * (N : ℝ) * (1 / ((Finset.univ.lcm q : ℕ) : ℝ)) := sum_le_sum hcount
              _ = 4 * (N : ℝ) * ∑ q ∈ Fintype.piFinset (fun _ : Fin 6 => Icc 1 B.card),
                    (1 : ℝ) / ((Finset.univ.lcm q : ℕ) : ℝ) := (mul_sum _ _ _).symm
              _ ≤ 4 * (N : ℝ) * (1 + Real.log (B.card : ℝ)) ^ 63 := by
                have hr := ruzsa_lcm_sum 6 B.card hB
                have h63 : 2 ^ 6 - 1 = 63 := by decide
                rw [h63] at hr
                exact mul_le_mul_of_nonneg_left hr (by positivity)
          have hlog1 : 1 ≤ 1 + Real.log (B.card : ℝ) := by
            linarith [Real.log_nonneg hB1]
          have h63_66 : (1 + Real.log (B.card : ℝ)) ^ 63 ≤ (1 + Real.log (B.card : ℝ)) ^ 66 :=
            pow_le_pow_right₀ hlog1 (by decide)
          have hlog_b := one_add_log_le_rpow (1 / 330 : ℝ) (by norm_num) hB1
          have hlog_b' : 1 + Real.log (B.card : ℝ) ≤ 331 * (B.card : ℝ) ^ (1 / 330 : ℝ) := by
            norm_num at hlog_b; exact hlog_b
          have h11 : (1 + Real.log (B.card : ℝ)) ^ 11 ≤ C_log * (B.card : ℝ) ^ (1 / 30 : ℝ) := by
            calc
              (1 + Real.log (B.card : ℝ)) ^ 11 ≤ (331 * (B.card : ℝ) ^ (1 / 330 : ℝ)) ^ 11 :=
                pow_le_pow_left₀ (by linarith) hlog_b' 11
              _ = C_log * ((B.card : ℝ) ^ (1 / 330 : ℝ)) ^ 11 := by rw [mul_pow]
              _ = C_log * (B.card : ℝ) ^ (1 / 30 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hBpos.le]; norm_num
          calc
            (∑ n ∈ I0, |divS n| ^ (6 : ℝ)) ^ (1 / (6 : ℝ))
                ≤ (4 * (N : ℝ) * (1 + Real.log (B.card : ℝ)) ^ 66) ^ (1 / (6 : ℝ)) :=
              Real.rpow_le_rpow (sum_nonneg fun _ _ => by positivity)
                (hsum6.trans (mul_le_mul_of_nonneg_left h63_66 (by positivity))) (by norm_num)
            _ = (4 * (N : ℝ)) ^ (1 / 6 : ℝ) * ((1 + Real.log (B.card : ℝ)) ^ 66) ^ (1 / 6 : ℝ) :=
              Real.mul_rpow (by positivity) (by positivity)
            _ = (4 * (N : ℝ)) ^ (1 / 6 : ℝ) * (1 + Real.log (B.card : ℝ)) ^ 11 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
              norm_num
            _ ≤ (4 * (N : ℝ)) ^ (1 / 6 : ℝ) * (C_log * (B.card : ℝ) ^ (1 / 30 : ℝ)) :=
              mul_le_mul_of_nonneg_left h11 (by positivity)
            _ = (4 * (N : ℝ)) ^ (1 / 6 : ℝ) * C_log * (B.card : ℝ) ^ (1 / 30 : ℝ) := by ring
        have hmul_hl : ∑ n ∈ I0, ‖trig1 n‖ ^ 2 * divS n ≤
            4 * (N : ℝ) * C_log * (B.card : ℝ) ^ (6 / 5 : ℝ) := by
          have hN_pow : (4 * (N : ℝ)) ^ (5 / 6 : ℝ) * (4 * (N : ℝ)) ^ (1 / 6 : ℝ) = 4 * (N : ℝ) := by
            rw [← Real.rpow_add (by positivity)]; norm_num
          have hB_pow : (B.card : ℝ) ^ (7 / 6 : ℝ) * (B.card : ℝ) ^ (1 / 30 : ℝ) = (B.card : ℝ) ^ (6 / 5 : ℝ) := by
            rw [← Real.rpow_add hBpos]; norm_num
          calc
            ∑ n ∈ I0, ‖trig1 n‖ ^ 2 * divS n
                ≤ ((4 * (N : ℝ)) ^ (5 / 6 : ℝ) * (B.card : ℝ) ^ (7 / 6 : ℝ)) *
                  ((4 * (N : ℝ)) ^ (1 / 6 : ℝ) * C_log * (B.card : ℝ) ^ (1 / 30 : ℝ)) :=
              hholder.trans (mul_le_mul hLp hLq (Real.rpow_nonneg (sum_nonneg fun _ _ => by positivity) _)
                (by positivity))
            _ = ((4 * (N : ℝ)) ^ (5 / 6 : ℝ) * (4 * (N : ℝ)) ^ (1 / 6 : ℝ)) *
                C_log * ((B.card : ℝ) ^ (7 / 6 : ℝ) * (B.card : ℝ) ^ (1 / 30 : ℝ)) := by ring
            _ = 4 * (N : ℝ) * C_log * (B.card : ℝ) ^ (6 / 5 : ℝ) := by rw [hN_pow, hB_pow]
        calc
          (1 / (L : ℝ)) * ∑ n ∈ I0, fejerWeight L n * ‖trig1 n‖ ^ 2 * divS n
              ≤ (1 / (L : ℝ)) * (4 * (N : ℝ) * C_log * (B.card : ℝ) ^ (6 / 5 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hdrop.trans hmul_hl) (by positivity)
          _ = 2 * C_log * (B.card : ℝ) ^ (6 / 5 : ℝ) := by
            dsimp [L]; push_cast; field_simp; ring
      have hT_le : T ≤ (1 + 2 * C_log) * (B.card : ℝ) ^ (6 / 5 : ℝ) := by
        have hB_le_65 : (B.card : ℝ) ≤ (B.card : ℝ) ^ (6 / 5 : ℝ) := by
          conv_lhs => rw [← Real.rpow_one (B.card : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
        linarith
      have hB_exp : (B.card : ℝ) ^ (1 / 10 : ℝ) * (B.card : ℝ) ^ (6 / 5 : ℝ) = (B.card : ℝ) ^ (13 / 10 : ℝ) := by
        rw [← Real.rpow_add hBpos]; norm_num
      calc
        _ ≤ (B.card : ℝ) ^ (1 / 10 : ℝ) * ((1 + 2 * C_log) * (B.card : ℝ) ^ (6 / 5 : ℝ)) :=
          hstep1.trans (mul_le_mul_of_nonneg_left hT_le (by positivity))
        _ = (1 + 2 * C_log) * ((B.card : ℝ) ^ (1 / 10 : ℝ) * (B.card : ℝ) ^ (6 / 5 : ℝ)) := by ring
        _ = (1 + 2 * C_log) * (B.card : ℝ) ^ (13 / 10 : ℝ) := by rw [hB_exp]
    -- Combine large q and small q
    calc
      PolynomialTransfer.E (fun x : ZMod N => μ (x.val : ℤ) * ‖PolynomialTransfer.P f x‖ ^ 2)
          ≤ 4 * (C_w * (4 * (B.card : ℝ) ^ (13 / 10 : ℝ) + (1 + 2 * C_log) * (B.card : ℝ) ^ (13 / 10 : ℝ))) :=
        hfejer_dom.trans (mul_le_mul_of_nonneg_left
          (hexpand.trans (mul_le_mul_of_nonneg_left (hsplit_q ▸ add_le_add hbig hsmall) hC_w.le))
          (by norm_num))
      _ = (20 * C_w + 8 * C_w * C_log) * (B.card : ℝ) ^ (13 / 10 : ℝ) := by ring
      _ ≤ C_set * (B.card : ℝ) ^ (13 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)


set_option maxHeartbeats 1600000 in
lemma cluster_restriction_lq_29_19 :
    ∃ C_restr : ℝ, 0 < C_restr ∧
      ∀ (d Q_max N : ℕ) [NeZero N],
      Q_max ≤ ⌊(N : ℝ) ^ (1 / 20 : ℝ)⌋₊ ^ 2 →
      ∀ (μ : ℤ → ℝ), (∀ n, 0 ≤ μ n) →
      (∀ n, μ n ≤ 16 * ((⌊(N : ℝ) ^ (1 / 20 : ℝ)⌋₊ : ℕ) : ℝ) ^ (1 / 10 : ℝ)) →
      ∀ (w : ℕ → ℕ → ℂ),
      (∀ q ∈ SF d Q_max, ∀ r ∈ reducedRes q, ‖w q r‖ ≤ 4 * (q : ℝ) ^ (-(9 / 10 : ℝ))) →
      (∀ n : ℤ, (μ n : ℂ) =
        ∑ q ∈ SF d Q_max, ∑ r ∈ reducedRes q, w q r * phase (-(r : ℝ) * (n : ℝ) / (q : ℝ))) →
      ∀ f : ZMod N → ℂ,
        Real.sqrt (PolynomialTransfer.E (fun x : ZMod N =>
          μ (x.val : ℤ) *
            ‖PolynomialTransfer.P f x‖ ^ 2)) ≤
          C_restr * (∑ r : ZMod N, ‖f r‖ ^ (29 / 19 : ℝ)) ^ (19 / 29 : ℝ) := by
  obtain ⟨C_set, hC_set, hset⟩ := cluster_restriction_set_bound_13_10
  let ρ : ℝ := (2 : ℝ) ^ (-(3 / 380 : ℝ))
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hρ_lt1 : ρ < 1 := by
    dsimp [ρ]
    conv_rhs => rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  let C_restr : ℝ := Real.sqrt C_set * 2 / (1 - ρ)
  have hC_restr_pos : 0 < C_restr :=
    div_pos (mul_pos (Real.sqrt_pos.mpr hC_set) (by norm_num)) (by linarith)
  refine ⟨C_restr, hC_restr_pos, ?_⟩
  intro d Q_max N inst hQ_le μ hμ_nn hcrude w hw_le hμ_exp f
  let S : ℝ := (∑ r : ZMod N, ‖f r‖ ^ (29 / 19 : ℝ)) ^ (19 / 29 : ℝ)
  have hS_nonneg : 0 ≤ S := Real.rpow_nonneg (sum_nonneg fun _ _ => by positivity) _
  by_cases hS0 : S = 0
  · have hf0 : ∀ r : ZMod N, f r = 0 := by
      intro r
      have hsum0 : ∑ r : ZMod N, ‖f r‖ ^ (29 / 19 : ℝ) = 0 := by
        by_contra hne
        have hpos : 0 < ∑ r : ZMod N, ‖f r‖ ^ (29 / 19 : ℝ) :=
          lt_of_le_of_ne (sum_nonneg fun _ _ => by positivity) (Ne.symm hne)
        have : 0 < S := Real.rpow_pos_of_pos hpos _
        linarith
      have hterm0 : ‖f r‖ ^ (29 / 19 : ℝ) = 0 :=
        (sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp hsum0 r (mem_univ r)
      have hn0 : ‖f r‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖f r‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        have : 0 < ‖f r‖ ^ (29 / 19 : ℝ) := Real.rpow_pos_of_pos hpos _
        linarith
      exact norm_eq_zero.mp hn0
    have hP0 : ∀ x : ZMod N, PolynomialTransfer.P f x = 0 := fun x => by
      unfold PolynomialTransfer.P; simp [hf0]
    simp [hP0, PolynomialTransfer.E]
    exact mul_nonneg hC_restr_pos.le hS_nonneg
  · -- Scale to unit l^(15/11) norm
    have hSpos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
    let g : ZMod N → ℂ := fun r => ((1 / S : ℝ) : ℂ) * f r
    have hg_norm : ∑ r : ZMod N, ‖g r‖ ^ (29 / 19 : ℝ) = 1 := by
      have h1 : ∀ r : ZMod N, ‖g r‖ ^ (29 / 19 : ℝ) = (1 / S) ^ (29 / 19 : ℝ) * ‖f r‖ ^ (29 / 19 : ℝ) := by
        intro r
        dsimp [g]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
          Real.mul_rpow (by positivity) (norm_nonneg _)]
      simp_rw [h1, ← mul_sum]
      have hS29 : S ^ (29 / 19 : ℝ) = ∑ r : ZMod N, ‖f r‖ ^ (29 / 19 : ℝ) := by
        dsimp [S]
        rw [← Real.rpow_mul (sum_nonneg fun _ _ => by positivity)]
        norm_num
      rw [← hS29, one_div, Real.inv_rpow hSpos.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hSpos _).ne']
    have hg_le1 : ∀ r : ZMod N, ‖g r‖ ≤ 1 := by
      intro r
      have h1 : ‖g r‖ ^ (29 / 19 : ℝ) ≤ 1 := by
        rw [← hg_norm]
        exact single_le_sum (f := fun r => ‖g r‖ ^ (29 / 19 : ℝ))
          (fun _ _ => by positivity) (mem_univ r)
      by_contra hgt
      push Not at hgt
      have : 1 < ‖g r‖ ^ (29 / 19 : ℝ) := Real.one_lt_rpow hgt (by norm_num)
      linarith
    -- Find J such that every nonzero g r has ‖g r‖ > (1/2)^(J+1)
    have hexJ : ∃ J : ℕ, ∀ r : ZMod N, g r ≠ 0 → (1 / 2 : ℝ) ^ (J + 1) < ‖g r‖ := by
      let nz := (univ : Finset (ZMod N)).filter (fun r => g r ≠ 0)
      by_cases hne : nz.Nonempty
      · obtain ⟨r0, hr0, hmin⟩ := nz.exists_min_image (fun r => ‖g r‖) hne
        have hpos0 : 0 < ‖g r0‖ := norm_pos_iff.mpr (mem_filter.mp hr0).2
        obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one hpos0 (by norm_num : (1 / 2 : ℝ) < 1)
        refine ⟨J, fun r hr => ?_⟩
        have hmem : r ∈ nz := mem_filter.mpr ⟨mem_univ r, hr⟩
        have hlt : (1 / 2 : ℝ) ^ (J + 1) < (1 / 2 : ℝ) ^ J := by
          rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) J]
        exact hlt.trans (hJ.trans_le (hmin r hmem))
      · refine ⟨0, fun r hr => ?_⟩
        exfalso; exact hne ⟨r, mem_filter.mpr ⟨mem_univ r, hr⟩⟩
    obtain ⟨J, hJ⟩ := hexJ
    let Bj : ℕ → Finset (ZMod N) := fun j =>
      univ.filter (fun r => (1 / 2 : ℝ) ^ (j + 1) < ‖g r‖ ∧ ‖g r‖ ≤ (1 / 2 : ℝ) ^ j)
    let gj : ℕ → ZMod N → ℂ := fun j r => if r ∈ Bj j then g r else 0
    have hg_decomp : ∀ r : ZMod N, g r = ∑ j ∈ range (J + 1), gj j r := by
      intro r
      by_cases hr0 : g r = 0
      · rw [hr0]; symm; apply sum_eq_zero; intro j _
        dsimp [gj]; simp [hr0]
      · have hpos : 0 < ‖g r‖ := norm_pos_iff.mpr hr0
        have hgtJ : (1 / 2 : ℝ) ^ (J + 1) < ‖g r‖ := hJ r hr0
        -- Exists unique j ≤ J with (1/2)^(j+1) < ‖g r‖ ≤ (1/2)^j
        have hex_j : ∃ j ∈ range (J + 1), r ∈ Bj j := by
          have hex_k : ∃ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) < ‖g r‖ := ⟨J, hgtJ⟩
          let j0 := Nat.find hex_k
          have hj0_spec : (1 / 2 : ℝ) ^ (j0 + 1) < ‖g r‖ := Nat.find_spec hex_k
          have hj0_le : j0 ≤ J := Nat.find_min' hex_k hgtJ
          have hj0_up : ‖g r‖ ≤ (1 / 2 : ℝ) ^ j0 := by
            cases hj : j0 with
            | zero => simpa using hg_le1 r
            | succ k =>
              have hnot := Nat.find_min hex_k (show k < j0 by omega)
              exact not_lt.mp hnot
          exact ⟨j0, mem_range.mpr (by omega), mem_filter.mpr ⟨mem_univ r, hj0_spec, hj0_up⟩⟩
        obtain ⟨j0, hj0_mem, hj0_in⟩ := hex_j
        rw [Finset.sum_eq_single j0]
        · dsimp [gj]; rw [ite_eq_left hj0_in]
        · intro j _ hjne
          dsimp [gj]
          have hnotin : r ∉ Bj j := by
            intro hmem
            have h1 := (mem_filter.mp hj0_in).2
            have h2 := (mem_filter.mp hmem).2
            rcases lt_or_gt_of_ne hjne with hlt | hgt
            · have : (1 / 2 : ℝ) ^ j0 ≤ (1 / 2 : ℝ) ^ (j + 1) :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
              linarith
            · have : (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ (j0 + 1) :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
              linarith
          rw [ite_eq_right hnotin]
        · intro h; exact absurd hj0_mem h
    have hP_decomp : ∀ x : ZMod N, PolynomialTransfer.P g x =
        ∑ j ∈ range (J + 1), PolynomialTransfer.P (gj j) x := by
      intro x
      unfold PolynomialTransfer.P
      calc
        ∑ r : ZMod N, g r * PolynomialTransfer.ch r x
            = ∑ r : ZMod N, (∑ j ∈ range (J + 1), gj j r) * PolynomialTransfer.ch r x :=
          sum_congr rfl fun r _ => by rw [hg_decomp r]
        _ = ∑ r : ZMod N, ∑ j ∈ range (J + 1), gj j r * PolynomialTransfer.ch r x :=
          sum_congr rfl fun r _ => sum_mul _ _ _
        _ = ∑ j ∈ range (J + 1), ∑ r : ZMod N, gj j r * PolynomialTransfer.ch r x := sum_comm
    -- Bound E(sieveBeta * ‖P g‖^2)^(1/2) via Minkowski + restriction_set_bound_13_10 on each Bj
    have hPg_bound : Real.sqrt (PolynomialTransfer.E (fun x : ZMod N =>
          μ (x.val : ℤ) * ‖PolynomialTransfer.P g x‖ ^ 2)) ≤ C_restr := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
      have hw_nonneg : ∀ x ∈ (univ : Finset (ZMod N)), 0 ≤ μ (x.val : ℤ) / (N : ℝ) :=
        fun x _ => div_nonneg (hμ_nn (x.val : ℤ)) hNpos.le
      have hmink : Real.sqrt (PolynomialTransfer.E (fun x : ZMod N =>
            μ (x.val : ℤ) * ‖PolynomialTransfer.P g x‖ ^ 2)) ≤
          ∑ j ∈ range (J + 1), Real.sqrt (PolynomialTransfer.E (fun x : ZMod N =>
            μ (x.val : ℤ) * ‖PolynomialTransfer.P (gj j) x‖ ^ 2)) := by
        have hrew : ∀ (h : ZMod N → ℂ),
            PolynomialTransfer.E (fun x : ZMod N => μ (x.val : ℤ) * ‖h x‖ ^ 2) =
            ∑ x : ZMod N, (μ (x.val : ℤ) / (N : ℝ)) * ‖h x‖ ^ 2 := by
          intro h; unfold PolynomialTransfer.E; rw [sum_div]
          exact sum_congr rfl fun x _ => by ring
        rw [hrew (PolynomialTransfer.P g)]
        simp_rw [hP_decomp]
        have hrhs : ∑ j ∈ range (J + 1), Real.sqrt (PolynomialTransfer.E (fun x : ZMod N =>
              μ (x.val : ℤ) * ‖PolynomialTransfer.P (gj j) x‖ ^ 2)) =
            ∑ j ∈ range (J + 1), Real.sqrt (∑ x : ZMod N,
              (μ (x.val : ℤ) / (N : ℝ)) * ‖PolynomialTransfer.P (gj j) x‖ ^ 2) :=
          sum_congr rfl fun j _ => by rw [hrew (PolynomialTransfer.P (gj j))]
        rw [hrhs]
        exact l2_weighted_sum_le (univ : Finset (ZMod N)) (range (J + 1))
          (fun (x : ZMod N) => μ (x.val : ℤ) / (N : ℝ))
          hw_nonneg (fun j (x : ZMod N) => PolynomialTransfer.P (gj j) x)
      have hj_bound : ∀ j ∈ range (J + 1),
          Real.sqrt (PolynomialTransfer.E (fun x : ZMod N =>
            μ (x.val : ℤ) * ‖PolynomialTransfer.P (gj j) x‖ ^ 2)) ≤
          Real.sqrt C_set * 2 * ρ ^ j := by
        intro j _
        by_cases hBj : (Bj j).card = 0
        · have hgj0 : ∀ r : ZMod N, gj j r = 0 := by
            intro r; dsimp [gj]; rw [ite_eq_right]
            intro hmem; have := Finset.card_pos.mpr ⟨r, hmem⟩; omega
          have hP0 : ∀ x : ZMod N, PolynomialTransfer.P (gj j) x = 0 := fun x => by
            unfold PolynomialTransfer.P; simp [hgj0]
          simp only [hP0, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, PolynomialTransfer.E,
            sum_const_zero, zero_div, Real.sqrt_zero]
          positivity
        · have hBj1 : 1 ≤ (Bj j).card := by omega
          let fj : ZMod N → ℂ := fun r => ((2 ^ j : ℝ) : ℂ) * gj j r
          have hfj_supp : ∀ r, r ∉ Bj j → fj r = 0 := fun r hr => by
            dsimp [fj, gj]; rw [ite_eq_right hr, mul_zero]
          have hfj_norm : ∀ r, ‖fj r‖ ≤ 1 := by
            intro r; dsimp [fj, gj]
            by_cases hr : r ∈ Bj j
            · rw [ite_eq_left hr, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (by positivity)]
              have hup := (mem_filter.mp hr).2.2
              calc
                (2 : ℝ) ^ j * ‖g r‖ ≤ (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j :=
                  mul_le_mul_of_nonneg_left hup (by positivity)
                _ = 1 := by rw [← mul_pow]; norm_num
            · rw [ite_eq_right hr, mul_zero, norm_zero]; norm_num
          have hset_j := hset d Q_max N hQ_le μ hμ_nn hcrude w hw_le hμ_exp (Bj j) hBj1 fj hfj_supp hfj_norm
          have hP_scale : ∀ x : ZMod N, ‖PolynomialTransfer.P (gj j) x‖ ^ 2 =
              ((1 / 2 : ℝ) ^ j) ^ 2 * ‖PolynomialTransfer.P fj x‖ ^ 2 := by
            intro x
            have h1 : PolynomialTransfer.P fj x = ((2 ^ j : ℝ) : ℂ) * PolynomialTransfer.P (gj j) x := by
              unfold PolynomialTransfer.P; rw [mul_sum]
              exact sum_congr rfl fun r _ => by dsimp [fj]; ring
            rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
              mul_pow, ← mul_assoc, ← mul_pow]
            have : (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
            rw [this, one_pow, one_mul]
          have hE_scale : PolynomialTransfer.E (fun x : ZMod N =>
                μ (x.val : ℤ) * ‖PolynomialTransfer.P (gj j) x‖ ^ 2) ≤
              ((1 / 2 : ℝ) ^ j) ^ 2 * (C_set * ((Bj j).card : ℝ) ^ (13 / 10 : ℝ)) := by
            have heq : (fun x : ZMod N => μ (x.val : ℤ) * ‖PolynomialTransfer.P (gj j) x‖ ^ 2) =
                (fun x : ZMod N => ((1 / 2 : ℝ) ^ j) ^ 2 * (μ (x.val : ℤ) * ‖PolynomialTransfer.P fj x‖ ^ 2)) := by
              funext x; rw [hP_scale x]; ring
            rw [heq, PolynomialTransfer.Emul]
            exact mul_le_mul_of_nonneg_left hset_j (by positivity)
          have hcard_le : ((Bj j).card : ℝ) ≤ (2 : ℝ) ^ ((29 / 19 : ℝ) * ((j : ℝ) + 1)) := by
            have h1 : ((Bj j).card : ℝ) * ((1 / 2 : ℝ) ^ (j + 1)) ^ (29 / 19 : ℝ) ≤ 1 := by
              calc
                ((Bj j).card : ℝ) * ((1 / 2 : ℝ) ^ (j + 1)) ^ (29 / 19 : ℝ)
                    = ∑ _r ∈ Bj j, ((1 / 2 : ℝ) ^ (j + 1)) ^ (29 / 19 : ℝ) := by simp
                _ ≤ ∑ r ∈ Bj j, ‖g r‖ ^ (29 / 19 : ℝ) := sum_le_sum fun r hr =>
                    Real.rpow_le_rpow (by positivity) (mem_filter.mp hr).2.1.le (by norm_num)
                _ ≤ ∑ r : ZMod N, ‖g r‖ ^ (29 / 19 : ℝ) :=
                    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
                _ = 1 := hg_norm
            have h2 : ((1 / 2 : ℝ) ^ (j + 1)) ^ (29 / 19 : ℝ) =
                ((2 : ℝ) ^ ((29 / 19 : ℝ) * ((j : ℝ) + 1)))⁻¹ := by
              rw [one_div, inv_pow, Real.inv_rpow (by positivity),
                ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by positivity)]
              push_cast; ring_nf
            rw [h2] at h1
            have hpos2 : 0 < (2 : ℝ) ^ ((29 / 19 : ℝ) * ((j : ℝ) + 1)) := by positivity
            have h3 := mul_le_mul_of_nonneg_right h1 hpos2.le
            rwa [mul_assoc, inv_mul_cancel₀ hpos2.ne', mul_one, one_mul] at h3
          have hrt := Real.sqrt_le_sqrt hE_scale
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
            Real.sqrt_mul hC_set.le] at hrt
          have hB1320 : Real.sqrt (((Bj j).card : ℝ) ^ (13 / 10 : ℝ)) ≤
              2 * (2 : ℝ) ^ ((377 / 380 : ℝ) * (j : ℝ)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _)]
            calc
              ((Bj j).card : ℝ) ^ (13 / 10 * (1 / 2) : ℝ)
                  ≤ ((2 : ℝ) ^ ((29 / 19 : ℝ) * ((j : ℝ) + 1))) ^ (13 / 20 : ℝ) := by
                have : (13 / 10 : ℝ) * (1 / 2) = 13 / 20 := by norm_num
                rw [this]
                exact Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le (by norm_num)
              _ = (2 : ℝ) ^ ((377 / 380 : ℝ) + (377 / 380 : ℝ) * (j : ℝ)) := by
                rw [← Real.rpow_mul (by positivity)]; congr 1; ring
              _ = (2 : ℝ) ^ (377 / 380 : ℝ) * (2 : ℝ) ^ ((377 / 380 : ℝ) * (j : ℝ)) :=
                Real.rpow_add (by norm_num) _ _
              _ ≤ 2 * (2 : ℝ) ^ ((377 / 380 : ℝ) * (j : ℝ)) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
                exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          have hcomb : (1 / 2 : ℝ) ^ j * (2 * (2 : ℝ) ^ ((377 / 380 : ℝ) * (j : ℝ))) = 2 * ρ ^ j := by
            dsimp [ρ]
            rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_neg (by norm_num),
              ← Real.rpow_natCast ((2 : ℝ) ^ (-(3 / 380 : ℝ))) j, ← Real.rpow_mul (by positivity)]
            calc
              (2 : ℝ) ^ (-(j : ℝ)) * (2 * (2 : ℝ) ^ ((377 / 380 : ℝ) * (j : ℝ)))
                  = 2 * ((2 : ℝ) ^ (-(j : ℝ)) * (2 : ℝ) ^ ((377 / 380 : ℝ) * (j : ℝ))) := by ring
              _ = 2 * (2 : ℝ) ^ (-(j : ℝ) + (377 / 380 : ℝ) * (j : ℝ)) := by
                rw [← Real.rpow_add (by norm_num)]
              _ = 2 * (2 : ℝ) ^ (-(3 / 380 : ℝ) * (j : ℝ)) := by congr 2; ring
          calc
            Real.sqrt (PolynomialTransfer.E (fun x : ZMod N =>
                μ (x.val : ℤ) * ‖PolynomialTransfer.P (gj j) x‖ ^ 2))
                ≤ (1 / 2 : ℝ) ^ j * (Real.sqrt C_set * (2 * (2 : ℝ) ^ ((377 / 380 : ℝ) * (j : ℝ)))) :=
              hrt.trans (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hB1320 (Real.sqrt_nonneg _)) (by positivity))
            _ = Real.sqrt C_set * ((1 / 2 : ℝ) ^ j * (2 * (2 : ℝ) ^ ((377 / 380 : ℝ) * (j : ℝ)))) := by ring
            _ = Real.sqrt C_set * 2 * ρ ^ j := by rw [hcomb]; ring
      have hgeom : ∑ j ∈ range (J + 1), ρ ^ j ≤ 1 / (1 - ρ) := by
        rw [geom_sum_eq hρ_lt1.ne]
        have hden : 0 < 1 - ρ := by linarith
        have heq : (ρ ^ (J + 1) - 1) / (ρ - 1) = (1 - ρ ^ (J + 1)) / (1 - ρ) := by
          have : ρ - 1 ≠ 0 := by linarith
          rw [div_eq_div_iff this hden.ne']; ring
        rw [heq]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ_pos.le (J + 1)]) hden.le
      calc
        Real.sqrt (PolynomialTransfer.E (fun x : ZMod N =>
            μ (x.val : ℤ) * ‖PolynomialTransfer.P g x‖ ^ 2))
            ≤ ∑ j ∈ range (J + 1), Real.sqrt C_set * 2 * ρ ^ j :=
          hmink.trans (sum_le_sum hj_bound)
        _ = Real.sqrt C_set * 2 * ∑ j ∈ range (J + 1), ρ ^ j := (mul_sum _ _ _).symm
        _ ≤ Real.sqrt C_set * 2 * (1 / (1 - ρ)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = C_restr := by dsimp [C_restr]; ring
    -- Undo scaling from g = (1 / S) * f
    have hPf_eq : ∀ x : ZMod N, ‖PolynomialTransfer.P f x‖ ^ 2 = S ^ 2 * ‖PolynomialTransfer.P g x‖ ^ 2 := by
      intro x
      have h1 : PolynomialTransfer.P g x = ((1 / S : ℝ) : ℂ) * PolynomialTransfer.P f x := by
        unfold PolynomialTransfer.P; rw [mul_sum]
        exact sum_congr rfl fun r _ => by dsimp [g]; ring
      rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow]
      field_simp
    have hE_eq : PolynomialTransfer.E (fun x : ZMod N =>
          μ (x.val : ℤ) * ‖PolynomialTransfer.P f x‖ ^ 2) =
        S ^ 2 * PolynomialTransfer.E (fun x : ZMod N =>
          μ (x.val : ℤ) * ‖PolynomialTransfer.P g x‖ ^ 2) := by
      have : (fun x : ZMod N => μ (x.val : ℤ) * ‖PolynomialTransfer.P f x‖ ^ 2) =
          (fun x : ZMod N => S ^ 2 * (μ (x.val : ℤ) * ‖PolynomialTransfer.P g x‖ ^ 2)) := by
        funext x; rw [hPf_eq x]; ring
      rw [this, PolynomialTransfer.Emul]
    rw [hE_eq, Real.sqrt_mul (by positivity), Real.sqrt_sq hSpos.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hPg_bound hSpos.le


set_option maxHeartbeats 1600000 in
theorem cluster_extension_29_10 :
    ∃ M_abs : ℝ, 1 ≤ M_abs ∧
      ∀ (d Q_max N : ℕ) [NeZero N],
      Q_max ≤ ⌊(N : ℝ) ^ (1 / 20 : ℝ)⌋₊ ^ 2 →
      (Q_max : ℝ) ^ (11 / 10 : ℝ) ≤ 4 * ((⌊(N : ℝ) ^ (1 / 20 : ℝ)⌋₊ : ℕ) : ℝ) ^ (1 / 10 : ℝ) →
      ∀ (μ : ℤ → ℝ), (∀ n, 0 ≤ μ n) →
      ∀ (w : ℕ → ℕ → ℂ),
      (∀ q ∈ SF d Q_max, ∀ r ∈ reducedRes q, ‖w q r‖ ≤ 4 * (q : ℝ) ^ (-(9 / 10 : ℝ))) →
      (∀ n : ℤ, (μ n : ℂ) =
        ∑ q ∈ SF d Q_max, ∑ r ∈ reducedRes q, w q r * phase (-(r : ℝ) * (n : ℝ) / (q : ℝ))) →
      ∀ g : ZMod N → ℝ, (∀ x, 0 ≤ g x) →
        (∀ x, g x ≤ 4400 * μ (x.val : ℤ)) →
        ∑ r : ZMod N, ‖PolynomialTransfer.F g r‖ ^ (29 / 10 : ℝ) ≤ M_abs ^ (29 / 10 : ℝ) := by
  obtain ⟨C_set, hC_set, hset⟩ := cluster_restriction_set_bound_13_10
  obtain ⟨C_restr, hC_restr, hrestr⟩ := cluster_restriction_lq_29_19
  let M_abs : ℝ := max 1 (4400 * Real.sqrt C_set * C_restr)
  refine ⟨M_abs, le_max_left _ _, ?_⟩
  intro d Q_max N inst hQ_le hQ_crude μ hμ_nn w hw_le hμ_exp g hg0 hgle
  have hcrude : ∀ n : ℤ, μ n ≤ 16 * ((⌊(N : ℝ) ^ (1 / 20 : ℝ)⌋₊ : ℕ) : ℝ) ^ (1 / 10 : ℝ) :=
    mu_crude_of_fourier (NeZero.pos N) hQ_crude hμ_nn hw_le hμ_exp
  let S : ℝ := ∑ r : ZMod N, ‖PolynomialTransfer.F g r‖ ^ (29 / 10 : ℝ)
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => by positivity
  by_cases hSzero : S = 0
  · change S ≤ M_abs ^ (29 / 10 : ℝ)
    rw [hSzero]; positivity
  · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hSzero)
    -- Average bound on sieveBeta via B = {0}, f = δ_0
    have hbeta_avg : PolynomialTransfer.E (fun x : ZMod N => μ (x.val : ℤ)) ≤ C_set := by
      let f0 : ZMod N → ℂ := fun r => if r = 0 then 1 else 0
      have hP0 : ∀ x : ZMod N, ‖PolynomialTransfer.P f0 x‖ ^ 2 = 1 := by
        intro x
        have h1 : PolynomialTransfer.P f0 x = 1 := by
          unfold PolynomialTransfer.P
          rw [Finset.sum_eq_single 0]
          · simp [f0, PolynomialTransfer.ch]
          · intro r _ hr; simp [f0, hr]
          · intro h; exact absurd (mem_univ 0) h
        rw [h1, norm_one, one_pow]
      have hset0 := hset d Q_max N hQ_le μ hμ_nn hcrude w hw_le hμ_exp ({0} : Finset (ZMod N)) (by simp) f0
        (fun r hr => by simp [f0, mem_singleton.not.mp hr])
        (fun r => by dsimp [f0]; split_ifs <;> norm_num)
      simpa [hP0] using hset0
    -- Duality test function f r = ‖F g r‖^(7/4) * conj (F g r)
    let f : ZMod N → ℂ := fun r =>
      ((‖PolynomialTransfer.F g r‖ ^ (9 / 10 : ℝ) : ℝ) : ℂ) * conj (PolynomialTransfer.F g r)
    have hpair_val : (S : ℂ) = PolynomialTransfer.C (fun x : ZMod N => (g x : ℂ) * PolynomialTransfer.P f x) := by
      rw [PolynomialTransfer.pair]
      dsimp [S]
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun r _ => ?_
      dsimp [f]
      rw [mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
      congr 1
      by_cases hz : ‖PolynomialTransfer.F g r‖ = 0
      · rw [hz, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), zero_mul]
      · have hp : 0 < ‖PolynomialTransfer.F g r‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
        rw [← Real.rpow_natCast ‖PolynomialTransfer.F g r‖ 2, ← Real.rpow_add hp]; norm_num
    have hf_lq : ∑ r : ZMod N, ‖f r‖ ^ (29 / 19 : ℝ) = S := by
      dsimp [S]
      refine sum_congr rfl fun r _ => ?_
      dsimp [f]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        RCLike.norm_conj]
      by_cases hz : ‖PolynomialTransfer.F g r‖ = 0
      · rw [hz, Real.zero_rpow (by norm_num), zero_mul, Real.zero_rpow (by norm_num),
          Real.zero_rpow (by norm_num)]
      · have hp : 0 < ‖PolynomialTransfer.F g r‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
        have h1 : ‖PolynomialTransfer.F g r‖ ^ (9 / 10 : ℝ) * ‖PolynomialTransfer.F g r‖ =
            ‖PolynomialTransfer.F g r‖ ^ (19 / 10 : ℝ) := by
          conv_lhs => arg 2; rw [← Real.rpow_one ‖PolynomialTransfer.F g r‖]
          rw [← Real.rpow_add hp]; norm_num
        rw [h1, ← Real.rpow_mul hp.le]; norm_num
    have hS_cs : S ≤ Real.sqrt (PolynomialTransfer.E g) *
        Real.sqrt (PolynomialTransfer.E (fun x : ZMod N => g x * ‖PolynomialTransfer.P f x‖ ^ 2)) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
      have h1 : S ≤ PolynomialTransfer.E (fun x : ZMod N => g x * ‖PolynomialTransfer.P f x‖) := by
        have hnorm : S = ‖(S : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS0]
        rw [hnorm, hpair_val]
        unfold PolynomialTransfer.C PolynomialTransfer.E
        rw [norm_div, Complex.norm_natCast]
        apply div_le_div_of_nonneg_right _ hNpos.le
        refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg0 x)]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod N))
        (fun x => Real.sqrt (g x)) (fun x => Real.sqrt (g x) * ‖PolynomialTransfer.P f x‖)
      have hl : ∑ x : ZMod N, Real.sqrt (g x) * (Real.sqrt (g x) * ‖PolynomialTransfer.P f x‖) =
          ∑ x : ZMod N, g x * ‖PolynomialTransfer.P f x‖ := by
        refine sum_congr rfl fun x _ => by
          rw [← mul_assoc, Real.mul_self_sqrt (hg0 x)]
      have hr1 : ∑ x : ZMod N, Real.sqrt (g x) ^ 2 = ∑ x : ZMod N, g x :=
        sum_congr rfl fun x _ => Real.sq_sqrt (hg0 x)
      have hr2 : ∑ x : ZMod N, (Real.sqrt (g x) * ‖PolynomialTransfer.P f x‖) ^ 2 =
          ∑ x : ZMod N, g x * ‖PolynomialTransfer.P f x‖ ^ 2 :=
        sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (hg0 x)]
      rw [hl, hr1, hr2] at hcs
      have hnon : 0 ≤ ∑ x : ZMod N, g x * ‖PolynomialTransfer.P f x‖ :=
        sum_nonneg fun x _ => mul_nonneg (hg0 x) (norm_nonneg _)
      have hrt := Real.sqrt_le_sqrt hcs
      rw [Real.sqrt_sq hnon, Real.sqrt_mul (sum_nonneg fun x _ => hg0 x)] at hrt
      have hE_cs : PolynomialTransfer.E (fun x : ZMod N => g x * ‖PolynomialTransfer.P f x‖) ≤
          Real.sqrt (PolynomialTransfer.E g) *
          Real.sqrt (PolynomialTransfer.E (fun x : ZMod N => g x * ‖PolynomialTransfer.P f x‖ ^ 2)) := by
        unfold PolynomialTransfer.E
        rw [Real.sqrt_div (sum_nonneg fun x _ => hg0 x),
          Real.sqrt_div (sum_nonneg fun x _ => mul_nonneg (hg0 x) (by positivity)),
          div_mul_div_comm, Real.mul_self_sqrt hNpos.le]
        exact div_le_div_of_nonneg_right hrt hNpos.le
      exact h1.trans hE_cs
    have hEg_le : Real.sqrt (PolynomialTransfer.E g) ≤ Real.sqrt 4400 * Real.sqrt C_set := by
      have h1 : PolynomialTransfer.E g ≤ 4400 * C_set := by
        calc
          PolynomialTransfer.E g ≤ PolynomialTransfer.E (fun x : ZMod N => 4400 * μ (x.val : ℤ)) :=
            PolynomialTransfer.Emono hgle
          _ = 4400 * PolynomialTransfer.E (fun x : ZMod N => μ (x.val : ℤ)) :=
            PolynomialTransfer.Emul _ _
          _ ≤ 4400 * C_set := mul_le_mul_of_nonneg_left hbeta_avg (by norm_num)
      have hrt := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_mul (by norm_num)] at hrt
    have hEgP_le : Real.sqrt (PolynomialTransfer.E (fun x : ZMod N => g x * ‖PolynomialTransfer.P f x‖ ^ 2)) ≤
        Real.sqrt 4400 * (C_restr * S ^ (19 / 29 : ℝ)) := by
      have h1 : PolynomialTransfer.E (fun x : ZMod N => g x * ‖PolynomialTransfer.P f x‖ ^ 2) ≤
          4400 * PolynomialTransfer.E (fun x : ZMod N => μ (x.val : ℤ) * ‖PolynomialTransfer.P f x‖ ^ 2) := by
        rw [← PolynomialTransfer.Emul]
        exact PolynomialTransfer.Emono fun x => by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hgle x) (by positivity)
      have hrt := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul (by norm_num)] at hrt
      have hr := hrestr d Q_max N hQ_le μ hμ_nn hcrude w hw_le hμ_exp f
      rw [hf_lq] at hr
      exact hrt.trans (mul_le_mul_of_nonneg_left hr (by positivity))
    have hS_bound : S ≤ M_abs * S ^ (19 / 29 : ℝ) := by
      have h4400 : Real.sqrt 4400 * Real.sqrt 4400 = 4400 := Real.mul_self_sqrt (by norm_num)
      calc
        S ≤ (Real.sqrt 4400 * Real.sqrt C_set) * (Real.sqrt 4400 * (C_restr * S ^ (19 / 29 : ℝ))) :=
          hS_cs.trans (mul_le_mul hEg_le hEgP_le (Real.sqrt_nonneg _) (by positivity))
        _ = (Real.sqrt 4400 * Real.sqrt 4400 * Real.sqrt C_set * C_restr) * S ^ (19 / 29 : ℝ) := by ring
        _ = (4400 * Real.sqrt C_set * C_restr) * S ^ (19 / 29 : ℝ) := by rw [h4400]
        _ ≤ M_abs * S ^ (19 / 29 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hS1029 : S ^ (10 / 29 : ℝ) ≤ M_abs := by
      have hdiv := div_le_div_of_nonneg_right hS_bound (Real.rpow_pos_of_pos hSpos (19 / 29 : ℝ)).le
      have hl : S / S ^ (19 / 29 : ℝ) = S ^ (10 / 29 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one S]
        rw [← Real.rpow_sub hSpos]; norm_num
      have hr : M_abs * S ^ (19 / 29 : ℝ) / S ^ (19 / 29 : ℝ) = M_abs :=
        mul_div_cancel_right₀ M_abs (Real.rpow_pos_of_pos hSpos _).ne'
      rw [hl, hr] at hdiv
      exact hdiv
    change S ≤ M_abs ^ (29 / 10 : ℝ)
    have hpow := Real.rpow_le_rpow (by positivity) hS1029 (by norm_num : (0 : ℝ) ≤ 29 / 10)
    rw [← Real.rpow_mul hSpos.le] at hpow
    norm_num at hpow
    exact hpow


end

end MatomakiShao2017

import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1Type2S1Aux

/-!
`Part1Type2S1H0`: Stage-1 `h = 0` difference bound `‖type2S1H0 - type2S1Main0‖`
via `P₀`-roughness of `N_set`, small-conductor `hβ_grh`, and `multiplicative_large_sieve_Icc`.
-/

namespace MaynardPascadi.Part1Type2S1

open Finset Filter MeasureTheory Set Real Complex
open scoped ContDiff SchwartzMap FourierTransform BigOperators Classical
open Goldbach.Dyadic2k.HighModulus
open MaynardPascadi
open MaynardPascadi.Smooth
open MaynardPascadi.Part2Stage1A
open MaynardPascadi.Part2Stage1B
open MaynardPascadi.Part1Type1
open MaynardPascadi.Part1Type2S1Core

noncomputable section

/-- Stage-1 `h = 0` error bound `‖type2S1H0 - type2S1Main0‖`. -/
theorem type2S1_h0_err {C0 : ℝ} (hC0 : 0 < C0)
    (hF0_bd : ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ ≤ C0)
    {D R P₀ F₀ : ℕ} {M N D_q E_grh : ℝ} {D_set N_set : Finset ℕ} {R_set : ℕ → Finset ℕ}
    {β : ℕ → ℂ} {a : ℕ → ℕ → ℤ} {c : ℕ → ℕ → ℂ}
    (hD : 1 ≤ D) (hR : 1 ≤ R) (hP0 : 2 ≤ P₀) (hF0 : 1 ≤ F₀)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hDq : 1 ≤ D_q) (hEgrh : 0 ≤ E_grh)
    (hDsub : D_set ⊆ Finset.Icc D (2 * D))
    (hRsub : ∀ d ∈ D_set, R_set d ⊆ (Finset.Icc R (2 * R)).filter (fun r : ℕ => Squarefree r ∧ d.Coprime r))
    (hτD : ∀ d ∈ D_set, (d.divisors.card : ℝ) ≤ D_q)
    (hτR : ∀ d ∈ D_set, ∀ r ∈ R_set d, (r.divisors.card : ℝ) ≤ D_q)
    (hac : ∀ d ∈ D_set, ∀ r ∈ R_set d, (a d r).natAbs.Coprime (d * r) ∧ ‖c d r‖ ≤ 1)
    (hNset : ∀ n ∈ N_set, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ ‖β n‖ ≤ 1)
    (hNrough : ∀ n ∈ N_set, ∀ p ∈ n.primeFactors, P₀ ≤ p)
    (hβ_grh : ∀ f ∈ Finset.Icc 2 F₀, ∀ ψ : DirichletCharacter ℂ f, ψ.IsPrimitive →
      ‖∑ n ∈ N_set, β n * ψ (n : ZMod f)‖ ≤ E_grh) :
    ‖type2S1H0 D_set N_set R_set β a c M - type2S1Main0 D_set N_set R_set β c M‖ ≤
      128 * C0 * M * N ^ 2 * D_q ^ 3 / ((D : ℝ) * (P₀ : ℝ)) +
      32 * C0 * M * N * D_q ^ 2 / (P₀ : ℝ) +
      256 * C0 * M * D_q ^ 4 * (F₀ : ℝ) / (D : ℝ) * (E_grh ^ 2 + D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2) +
      8192 * C0 * M * D_q ^ 6 * N ^ 2 / ((D : ℝ) * (F₀ : ℝ)) +
      4096 * C0 * M * D_q ^ 6 * N * ((Nat.log 2 (2 * R) + 1 : ℕ) : ℝ) := by

  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hMpos : (0 : ℝ) < M := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hDcard : (D_set.card : ℝ) ≤ 2 * (D : ℝ) := by
    have : D_set.card ≤ 2 * D := (Finset.card_le_card hDsub).trans (by rw [Nat.card_Icc]; omega)
    exact_mod_cast this
  have hRcard : ∀ d ∈ D_set, ((R_set d).card : ℝ) ≤ 2 * (R : ℝ) := fun d hd => by
    have : (R_set d).card ≤ 2 * R :=
      (Finset.card_le_card ((hRsub d hd).trans (Finset.filter_subset _ _))).trans (by rw [Nat.card_Icc]; omega)
    exact_mod_cast this
  have hNcard : (N_set.card : ℝ) ≤ 2 * N := by
    have hsub : N_set ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := fun n hn =>
      Finset.mem_Icc.mpr ⟨by have : (1 : ℝ) ≤ (n : ℝ) := hN.trans (hNset n hn).1; exact_mod_cast this,
        Nat.le_floor (hNset n hn).2.1⟩
    have hcN : N_set.card ≤ ⌊2 * N⌋₊ := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    exact (by exact_mod_cast hcN : (N_set.card : ℝ) ≤ (⌊2 * N⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  let N_sum : ℕ → ℕ → ℂ := fun d r => type2S1Nsum N_set β (d * r)
  have hN_sum_bd : ∀ d r, ‖N_sum d r‖ ≤ 2 * N := fun d r => by
    dsimp only [N_sum, type2S1Nsum]
    calc ‖∑ n ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r)), β n‖
        ≤ ∑ n ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r)), ‖β n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r)), (1 : ℝ) :=
          Finset.sum_le_sum fun n hn => (hNset n (Finset.mem_filter.mp hn).1).2.2
      _ = ((N_set.filter (fun n : ℕ => n.Coprime (d * r))).card : ℝ) := by simp
      _ ≤ (N_set.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      _ ≤ 2 * N := hNcard
  have hinv_tot_dr : ∀ d ∈ D_set, ∀ r ∈ R_set d,
      1 / (Nat.totient (d * r) : ℝ) ≤ D_q ^ 2 / ((D : ℝ) * (R : ℝ)) := fun d hd r hr => by
    have hdI := Finset.mem_Icc.mp (hDsub hd)
    have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub d hd hr)).1
    have hq1 : 1 ≤ d * r := Nat.mul_pos (by omega) (by omega)
    have h1 := div_totient_le_divisor_card hq1
    have hτdr : ((d * r).divisors.card : ℝ) ≤ D_q ^ 2 := by
      have hle : ((d * r).divisors.card : ℝ) ≤ (d.divisors.card : ℝ) * (r.divisors.card : ℝ) := by
        exact_mod_cast card_divisors_mul_le d r
      calc _ ≤ D_q * D_q := hle.trans (mul_le_mul (hτD d hd) (hτR d hd r hr) (Nat.cast_nonneg _) (by positivity))
        _ = D_q ^ 2 := by ring
    have hphi_pos : (0 : ℝ) < (Nat.totient (d * r) : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
    have hq_lo : (D : ℝ) * (R : ℝ) ≤ ((d * r : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; exact mul_le_mul (by exact_mod_cast hdI.1) (by exact_mod_cast hrI.1) (by positivity) (by positivity)
    rw [div_le_div_iff₀ hphi_pos (by positivity)]
    have h2 := (div_le_iff₀ hphi_pos).mp (h1.trans hτdr)
    linarith only [h2, hq_lo]

  have hF0pos : (0 : ℝ) < (F₀ : ℝ) := Nat.cast_pos.mpr hF0
  have hP0pos : (0 : ℝ) < (P₀ : ℝ) := by exact_mod_cast (show 0 < P₀ by omega)
  set J_R : ℕ := Nat.log 2 (2 * R) + 1
  let S1_h0_star : ℂ := ∑ d ∈ D_set, ∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
    let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
    c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
      ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * g)),
        ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * g) ∧
            ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
          β n₁ * starRingEnd ℂ (β n₂)
  let N_sum_dg : ℕ → ℕ → ℂ := fun d g => ∑ n ∈ N_set.filter (fun n : ℕ => n.Coprime (d * g)), β n
  let M0_star : ℂ := ∑ d ∈ D_set, ∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
    let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
    c d r₁ * starRingEnd ℂ (c d r₂) *
      (((M / ((W : ℝ) * (Nat.totient (d * g) : ℝ)) : ℝ) : ℂ)) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
      N_sum_dg d g * starRingEnd ℂ (N_sum_dg d g)
  have hS1_diff_star : ‖type2S1H0 D_set N_set R_set β a c M - S1_h0_star‖ ≤
      64 * C0 * M * N ^ 2 * D_q / ((D : ℝ) * (P₀ : ℝ)) + 32 * C0 * M * N * D_q ^ 2 / (P₀ : ℝ) := by
    dsimp only [type2S1H0, S1_h0_star]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ d ∈ D_set, ∀ r₁ ∈ R_set d, ∀ r₂ ∈ R_set d,
        let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
        ‖c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
            (∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
              ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                  ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))), β n₁ * starRingEnd ℂ (β n₂)) -
          c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
            (∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * g)),
              ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * g) ∧
                  ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))), β n₁ * starRingEnd ℂ (β n₂))‖ ≤
        8 * C0 * M * N ^ 2 * D_q / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2 * (P₀ : ℝ)) +
        4 * C0 * M * N * D_q / (P₀ : ℝ) * (1 / (W : ℝ)) := by
      intro d hd r₁ hr₁ r₂ hr₂
      have hdI := Finset.mem_Icc.mp (hDsub hd)
      have hd1 : 1 ≤ d := by omega
      obtain ⟨hr1I, hsq1, hdr1⟩ := Finset.mem_filter.mp (hRsub d hd hr₁)
      obtain ⟨hr2I, hsq2, hdr2⟩ := Finset.mem_filter.mp (hRsub d hd hr₂)
      have hr1_pos : 1 ≤ r₁ := by have := (Finset.mem_Icc.mp hr1I).1; omega
      have hr2_pos : 1 ≤ r₂ := by have := (Finset.mem_Icc.mp hr2I).1; omega
      have hdec := coprime_sqf_decomp hd1 hr1_pos hr2_pos hsq1 hsq2 hdr1 hdr2
      set g := Nat.gcd r₁ r₂; set s₁ := r₁ / g; set s₂ := r₂ / g; set W := d * g * s₁ * s₂
      have hg1 : 1 ≤ g := hdec.1
      have hdg1 : 1 ≤ d * g := Nat.mul_pos hd1 hg1
      have hW1 : 1 ≤ W := Nat.mul_pos (Nat.mul_pos hdg1 hdec.2.1) hdec.2.2.1
      dsimp only
      rw [← mul_sub, norm_mul]
      have hcoef : ‖c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0‖ ≤
          C0 * M / (W : ℝ) := by
        simp only [norm_mul, starRingEnd_apply, norm_star, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg hMpos.le (Nat.cast_nonneg W))]
        have hc12 : ‖c d r₁‖ * ‖c d r₂‖ ≤ 1 :=
          (mul_le_mul (hac d hd r₁ hr₁).2 (hac d hd r₂ hr₂).2 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
        calc ‖c d r₁‖ * ‖c d r₂‖ * (M / (W : ℝ)) * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖
            ≤ 1 * (M / (W : ℝ)) * C0 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hc12 (by positivity)) hF0_bd (norm_nonneg _) (by positivity)
          _ = C0 * M / (W : ℝ) := by ring
      -- Bound difference of double `(n₁, n₂)` sums by `(τ(s₁) + τ(s₂)) * (2 N / P₀) * (2 N / (d * g) + 1)`!
      set Bad1 := (N_set.filter (fun n₁ : ℕ => ¬ n₁.Coprime s₁) ×ˢ N_set).filter
        (fun nn : ℕ × ℕ => ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (nn.2 : ℤ) - a d r₂ * (nn.1 : ℤ)))
      set Bad2 := (N_set.filter (fun n₂ : ℕ => ¬ n₂.Coprime s₂) ×ˢ N_set).filter
        (fun nn : ℕ × ℕ => ((d * g : ℕ) : ℤ) ∣ (a d r₂ * (nn.2 : ℤ) - a d r₁ * (nn.1 : ℤ)))
      have hdiff_nn : ‖(∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
            ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))), β n₁ * starRingEnd ℂ (β n₂)) -
          (∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * g)),
            ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * g) ∧
                ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))), β n₁ * starRingEnd ℂ (β n₂))‖ ≤
          (Bad1.card : ℝ) + (Bad2.card : ℝ) := by
        have hrew1 : (∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
              ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                  ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))), β n₁ * starRingEnd ℂ (β n₂)) =
            ∑ nn ∈ N_set ×ˢ N_set,
              if nn.1.Coprime (d * r₁) ∧ nn.2.Coprime (d * r₂) ∧
                  ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (nn.2 : ℤ) - a d r₂ * (nn.1 : ℤ)) then
                β nn.1 * starRingEnd ℂ (β nn.2) else 0 := by
          rw [Finset.sum_product, Finset.sum_filter]
          refine Finset.sum_congr rfl fun n₁ _ => ?_
          by_cases h1 : n₁.Coprime (d * r₁)
          · rw [ite_eq_left h1, Finset.sum_filter]
            refine Finset.sum_congr rfl fun n₂ _ => ?_
            by_cases h2 : n₂.Coprime (d * r₂) ∧ ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))
            · rw [ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]
            · rw [ite_eq_right h2, ite_eq_right (fun h => h2 h.2)]
          · rw [ite_eq_right h1]; symm; exact Finset.sum_eq_zero fun n₂ _ => by simp only [h1, false_and, ↓reduceIte]
        have hrew2 : (∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * g)),
              ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * g) ∧
                  ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))), β n₁ * starRingEnd ℂ (β n₂)) =
            ∑ nn ∈ N_set ×ˢ N_set,
              if nn.1.Coprime (d * g) ∧ nn.2.Coprime (d * g) ∧
                  ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (nn.2 : ℤ) - a d r₂ * (nn.1 : ℤ)) then
                β nn.1 * starRingEnd ℂ (β nn.2) else 0 := by
          rw [Finset.sum_product, Finset.sum_filter]
          refine Finset.sum_congr rfl fun n₁ _ => ?_
          by_cases h1 : n₁.Coprime (d * g)
          · rw [ite_eq_left h1, Finset.sum_filter]
            refine Finset.sum_congr rfl fun n₂ _ => ?_
            by_cases h2 : n₂.Coprime (d * g) ∧ ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))
            · rw [ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]
            · rw [ite_eq_right h2, ite_eq_right (fun h => h2 h.2)]
          · rw [ite_eq_right h1]; symm; exact Finset.sum_eq_zero fun n₂ _ => by simp only [h1, false_and, ↓reduceIte]
        rw [hrew1, hrew2, ← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ nn ∈ N_set ×ˢ N_set,
            ‖(if nn.1.Coprime (d * r₁) ∧ nn.2.Coprime (d * r₂) ∧
                  ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (nn.2 : ℤ) - a d r₂ * (nn.1 : ℤ)) then
                β nn.1 * starRingEnd ℂ (β nn.2) else 0) -
              (if nn.1.Coprime (d * g) ∧ nn.2.Coprime (d * g) ∧
                  ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (nn.2 : ℤ) - a d r₂ * (nn.1 : ℤ)) then
                β nn.1 * starRingEnd ℂ (β nn.2) else 0)‖ ≤
            (if nn ∈ Bad1 then (1 : ℝ) else 0) + (if (nn.2, nn.1) ∈ Bad2 then (1 : ℝ) else 0) := by
          intro nn hnn
          obtain ⟨h1N, h2N⟩ := Finset.mem_product.mp hnn
          have hβ12 : ‖β nn.1 * starRingEnd ℂ (β nn.2)‖ ≤ 1 := by
            rw [norm_mul, starRingEnd_apply, norm_star]
            exact (mul_le_mul (hNset nn.1 h1N).2.2 (hNset nn.2 h2N).2.2 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
          have hcop1_iff : nn.1.Coprime (d * r₁) ↔ nn.1.Coprime (d * g) ∧ nn.1.Coprime s₁ := by
            rw [← hdec.2.2.2.1, ← mul_assoc, Nat.coprime_mul_iff_right]
          have hcop2_iff : nn.2.Coprime (d * r₂) ↔ nn.2.Coprime (d * g) ∧ nn.2.Coprime s₂ := by
            rw [← hdec.2.2.2.2.1, ← mul_assoc, Nat.coprime_mul_iff_right]
          by_cases hdg_c : nn.1.Coprime (d * g) ∧ nn.2.Coprime (d * g) ∧
              ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (nn.2 : ℤ) - a d r₂ * (nn.1 : ℤ))
          · by_cases hs12 : nn.1.Coprime s₁ ∧ nn.2.Coprime s₂
            · have hL : nn.1.Coprime (d * r₁) ∧ nn.2.Coprime (d * r₂) ∧
                  ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (nn.2 : ℤ) - a d r₂ * (nn.1 : ℤ)) :=
                ⟨hcop1_iff.mpr ⟨hdg_c.1, hs12.1⟩, hcop2_iff.mpr ⟨hdg_c.2.1, hs12.2⟩, hdg_c.2.2⟩
              rw [ite_eq_left hL, ite_eq_left hdg_c, sub_self, norm_zero]; positivity
            · have hnotL : ¬ (nn.1.Coprime (d * r₁) ∧ nn.2.Coprime (d * r₂) ∧
                  ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (nn.2 : ℤ) - a d r₂ * (nn.1 : ℤ))) :=
                fun h => hs12 ⟨(hcop1_iff.mp h.1).2, (hcop2_iff.mp h.2.1).2⟩
              rw [ite_eq_right hnotL, ite_eq_left hdg_c, zero_sub, norm_neg]
              by_cases hs1c : nn.1.Coprime s₁
              · have hns2 : ¬ nn.2.Coprime s₂ := fun h2 => hs12 ⟨hs1c, h2⟩
                have hmem2 : (nn.2, nn.1) ∈ Bad2 := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h2N, hns2⟩, h1N⟩, ?_⟩
                  have : a d r₂ * (nn.1 : ℤ) - a d r₁ * (nn.2 : ℤ) = -(a d r₁ * (nn.2 : ℤ) - a d r₂ * (nn.1 : ℤ)) := by ring
                  rw [this]; exact dvd_neg.mpr hdg_c.2.2
                rw [ite_eq_left hmem2]; linarith [show (0 : ℝ) ≤ if nn ∈ Bad1 then 1 else 0 by split_ifs <;> norm_num]
              · have hmem1 : nn ∈ Bad1 :=
                  Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h1N, hs1c⟩, h2N⟩, hdg_c.2.2⟩
                rw [ite_eq_left hmem1]; linarith [show (0 : ℝ) ≤ if (nn.2, nn.1) ∈ Bad2 then 1 else 0 by split_ifs <;> norm_num]
          · have hnotL : ¬ (nn.1.Coprime (d * r₁) ∧ nn.2.Coprime (d * r₂) ∧
                ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (nn.2 : ℤ) - a d r₂ * (nn.1 : ℤ))) :=
              fun h => hdg_c ⟨(hcop1_iff.mp h.1).1, (hcop2_iff.mp h.2.1).1, h.2.2⟩
            rw [ite_eq_right hnotL, ite_eq_right hdg_c, sub_self, norm_zero]; positivity
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_add_distrib]
        have hB1 : ∑ nn ∈ N_set ×ˢ N_set, (if nn ∈ Bad1 then (1 : ℝ) else 0) = (Bad1.card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext nn; simp only [Finset.mem_filter, Bad1, Finset.mem_product]
          tauto
        have hB2 : ∑ nn ∈ N_set ×ˢ N_set, (if (nn.2, nn.1) ∈ Bad2 then (1 : ℝ) else 0) = (Bad2.card : ℝ) := by
          have hswap_b : (∑ nn ∈ N_set ×ˢ N_set, (if (nn.2, nn.1) ∈ Bad2 then (1 : ℝ) else 0)) =
              ∑ nn ∈ N_set ×ˢ N_set, (if nn ∈ Bad2 then (1 : ℝ) else 0) :=
            Finset.sum_bij (fun nn _ => (nn.2, nn.1)) (fun nn hnn => Finset.mem_product.mpr (Finset.mem_product.mp hnn).symm)
              (fun x _ y _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
              (fun nn hnn => ⟨(nn.2, nn.1), Finset.mem_product.mpr (Finset.mem_product.mp hnn).symm, rfl⟩)
              (fun _ _ => rfl)
          rw [hswap_b, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext nn; simp only [Finset.mem_filter, Bad2, Finset.mem_product]; tauto
        rw [hB1, hB2]
      have ha1_dg : (a d r₁).natAbs.Coprime (d * g) :=
        (hac d hd r₁ hr₁).1.coprime_dvd_right (Nat.mul_dvd_mul_left d (Nat.gcd_dvd_left r₁ r₂))
      have ha2_dg : (a d r₂).natAbs.Coprime (d * g) :=
        (hac d hd r₂ hr₂).1.coprime_dvd_right (Nat.mul_dvd_mul_left d (Nat.gcd_dvd_right r₁ r₂))
      have hB1_le : (Bad1.card : ℝ) ≤ D_q * (2 * N / (P₀ : ℝ)) * (2 * N / ((d * g : ℕ) : ℝ) + 1) := by
        have hτs1 : (s₁.divisors.card : ℝ) ≤ D_q :=
          (by exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.ne_of_gt hr1_pos) (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left r₁ r₂))) :
            (s₁.divisors.card : ℝ) ≤ (r₁.divisors.card : ℝ)).trans (hτR d hd r₁ hr₁)
        refine (card_bad_pair_cong_le hN hP0 hdg1 hdec.2.1 ha1_dg (fun n hn => ⟨(hNset n hn).1, (hNset n hn).2.1⟩) hNrough).trans ?_
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτs1 (by positivity)) (by positivity)
      have hB2_le : (Bad2.card : ℝ) ≤ D_q * (2 * N / (P₀ : ℝ)) * (2 * N / ((d * g : ℕ) : ℝ) + 1) := by
        have hτs2 : (s₂.divisors.card : ℝ) ≤ D_q :=
          (by exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.ne_of_gt hr2_pos) (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right r₁ r₂))) :
            (s₂.divisors.card : ℝ) ≤ (r₂.divisors.card : ℝ)).trans (hτR d hd r₂ hr₂)
        refine (card_bad_pair_cong_le hN hP0 hdg1 hdec.2.2.1 ha2_dg (fun n hn => ⟨(hNset n hn).1, (hNset n hn).2.1⟩) hNrough).trans ?_
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτs2 (by positivity)) (by positivity)
      have hWdg_ge : (D : ℝ) ^ 2 * (R : ℝ) ^ 2 ≤ (W : ℝ) * ((d * g : ℕ) : ℝ) := by
        have heqN : W * (d * g) = d * d * r₁ * r₂ := by
          calc W * (d * g) = d * d * (g * s₁) * (g * s₂) := by dsimp only [W]; ring
            _ = d * d * r₁ * r₂ := by rw [hdec.2.2.2.1, hdec.2.2.2.2.1]
        have h1 : D * D * R * R ≤ d * d * r₁ * r₂ :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hdI.1 hdI.1) (Finset.mem_Icc.mp hr1I).1) (Finset.mem_Icc.mp hr2I).1
        have hcast : ((D * D * R * R : ℕ) : ℝ) ≤ ((W * (d * g) : ℕ) : ℝ) := by exact_mod_cast (heqN ▸ h1)
        have hL : (D : ℝ) ^ 2 * (R : ℝ) ^ 2 = ((D * D * R * R : ℕ) : ℝ) := by push_cast; ring
        have hR' : (W : ℝ) * ((d * g : ℕ) : ℝ) = ((W * (d * g) : ℕ) : ℝ) := by push_cast; ring
        linarith only [hcast, hL, hR']
      have hinv_Wdg : 1 / ((W : ℝ) * ((d * g : ℕ) : ℝ)) ≤ 1 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) hWdg_ge
      calc _ ≤ (C0 * M / (W : ℝ)) * (2 * (D_q * (2 * N / (P₀ : ℝ)) * (2 * N / ((d * g : ℕ) : ℝ) + 1))) :=
            mul_le_mul hcoef (hdiff_nn.trans (by linarith only [hB1_le, hB2_le])) (norm_nonneg _) (by positivity)
        _ = (8 * C0 * M * N ^ 2 * D_q / (P₀ : ℝ)) * (1 / ((W : ℝ) * ((d * g : ℕ) : ℝ))) +
            4 * C0 * M * N * D_q / (P₀ : ℝ) * (1 / (W : ℝ)) := by ring
        _ ≤ (8 * C0 * M * N ^ 2 * D_q / (P₀ : ℝ)) * (1 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2)) +
            4 * C0 * M * N * D_q / (P₀ : ℝ) * (1 / (W : ℝ)) := by
            exact add_le_add (mul_le_mul_of_nonneg_left hinv_Wdg
              (by positivity : 0 ≤ 8 * C0 * M * N ^ 2 * D_q / (P₀ : ℝ))) le_rfl
        _ = 8 * C0 * M * N ^ 2 * D_q / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2 * (P₀ : ℝ)) +
            4 * C0 * M * N * D_q / (P₀ : ℝ) * (1 / (W : ℝ)) := by ring
    -- Sum `hpt` over `(d, r₁, r₂)` using `sum_inv_W_le`!
    have hsum_all : (∑ d ∈ D_set,
          ‖(∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
              let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
              c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
                ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                  ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                      ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                    β n₁ * starRingEnd ℂ (β n₂)) -
            (∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
              let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
              c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
                ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * g)),
                  ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * g) ∧
                      ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                    β n₁ * starRingEnd ℂ (β n₂))‖) ≤
        (∑ d ∈ D_set, ∑ _r₁ ∈ R_set d, ∑ _r₂ ∈ R_set d,
          (8 * C0 * M * N ^ 2 * D_q / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2 * (P₀ : ℝ)))) +
        (4 * C0 * M * N * D_q / (P₀ : ℝ)) *
          ∑ d ∈ D_set, ∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
            1 / ((d * Nat.gcd r₁ r₂ * (r₁ / Nat.gcd r₁ r₂) * (r₂ / Nat.gcd r₁ r₂) : ℕ) : ℝ) := by
      calc _ ≤ ∑ d ∈ D_set, ∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
            (8 * C0 * M * N ^ 2 * D_q / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2 * (P₀ : ℝ)) +
              4 * C0 * M * N * D_q / (P₀ : ℝ) *
                (1 / ((d * Nat.gcd r₁ r₂ * (r₁ / Nat.gcd r₁ r₂) * (r₂ / Nat.gcd r₁ r₂) : ℕ) : ℝ))) := by
            refine Finset.sum_le_sum fun d hd => ?_
            rw [← Finset.sum_sub_distrib]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁ hr₁ => ?_)
            rw [← Finset.sum_sub_distrib]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₂ hr₂ => hpt d hd r₁ hr₁ r₂ hr₂)
        _ = _ := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine hsum_all.trans ?_
    have hA : (∑ d ∈ D_set, ∑ _r₁ ∈ R_set d, ∑ _r₂ ∈ R_set d,
          (8 * C0 * M * N ^ 2 * D_q / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2 * (P₀ : ℝ)))) ≤
        64 * C0 * M * N ^ 2 * D_q / ((D : ℝ) * (P₀ : ℝ)) := by
      have hd_b : ∀ d ∈ D_set, (∑ _r₁ ∈ R_set d, ∑ _r₂ ∈ R_set d,
            (8 * C0 * M * N ^ 2 * D_q / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2 * (P₀ : ℝ)))) ≤
          32 * C0 * M * N ^ 2 * D_q / ((D : ℝ) ^ 2 * (P₀ : ℝ)) := fun d hd => by
        simp only [Finset.sum_const, nsmul_eq_mul]
        have hR2 : ((R_set d).card : ℝ) * ((R_set d).card : ℝ) ≤ 4 * (R : ℝ) ^ 2 := by
          calc _ ≤ (2 * (R : ℝ)) * (2 * (R : ℝ)) := mul_le_mul (hRcard d hd) (hRcard d hd) (Nat.cast_nonneg _) (by positivity)
            _ = 4 * (R : ℝ) ^ 2 := by ring
        rw [← mul_assoc]
        calc _ ≤ (4 * (R : ℝ) ^ 2) * (8 * C0 * M * N ^ 2 * D_q / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2 * (P₀ : ℝ))) :=
              mul_le_mul_of_nonneg_right hR2 (by positivity)
          _ = 32 * C0 * M * N ^ 2 * D_q / ((D : ℝ) ^ 2 * (P₀ : ℝ)) := by field_simp [hDpos.ne', hRpos.ne', hP0pos.ne']; ring
      calc _ ≤ ∑ _d ∈ D_set, (32 * C0 * M * N ^ 2 * D_q / ((D : ℝ) ^ 2 * (P₀ : ℝ))) := Finset.sum_le_sum hd_b
        _ = (D_set.card : ℝ) * (32 * C0 * M * N ^ 2 * D_q / ((D : ℝ) ^ 2 * (P₀ : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (D : ℝ)) * (32 * C0 * M * N ^ 2 * D_q / ((D : ℝ) ^ 2 * (P₀ : ℝ))) := mul_le_mul_of_nonneg_right hDcard (by positivity)
        _ = 64 * C0 * M * N ^ 2 * D_q / ((D : ℝ) * (P₀ : ℝ)) := by field_simp [hDpos.ne', hP0pos.ne']; ring
    have hB : (4 * C0 * M * N * D_q / (P₀ : ℝ)) *
          ∑ d ∈ D_set, ∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
            1 / ((d * Nat.gcd r₁ r₂ * (r₁ / Nat.gcd r₁ r₂) * (r₂ / Nat.gcd r₁ r₂) : ℕ) : ℝ) ≤
        32 * C0 * M * N * D_q ^ 2 / (P₀ : ℝ) := by
      calc _ ≤ (4 * C0 * M * N * D_q / (P₀ : ℝ)) * (8 * D_q) :=
            mul_le_mul_of_nonneg_left (sum_inv_W_le hD hR hDq hDsub hRsub hτR) (by positivity)
        _ = 32 * C0 * M * N * D_q ^ 2 / (P₀ : ℝ) := by ring
    exact add_le_add hA hB
  have hM0_diff_star : ‖type2S1Main0 D_set N_set R_set β c M - M0_star‖ ≤ 64 * C0 * M * N ^ 2 * D_q ^ 3 / ((D : ℝ) * (P₀ : ℝ)) := by
    dsimp only [type2S1Main0, M0_star]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hper_d : ∀ d ∈ D_set,
        ‖(∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
            let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
            c d r₁ * starRingEnd ℂ (c d r₂) * (((M / ((W : ℝ) * (Nat.totient (d * g) : ℝ)) : ℝ) : ℂ)) *
              𝓕 (dispPhiS : ℝ → ℂ) 0 * N_sum d r₁ * starRingEnd ℂ (N_sum d r₂)) -
          (∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
            let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
            c d r₁ * starRingEnd ℂ (c d r₂) * (((M / ((W : ℝ) * (Nat.totient (d * g) : ℝ)) : ℝ) : ℂ)) *
              𝓕 (dispPhiS : ℝ → ℂ) 0 * N_sum_dg d g * starRingEnd ℂ (N_sum_dg d g))‖ ≤
        32 * C0 * M * N ^ 2 * D_q ^ 3 / ((D : ℝ) ^ 2 * (P₀ : ℝ)) := by
      intro d hd
      have hdI := Finset.mem_Icc.mp (hDsub hd)
      have hd1 : 1 ≤ d := by omega
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hper_r1 : ∀ r₁ ∈ R_set d,
          ‖(∑ r₂ ∈ R_set d,
              let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
              c d r₁ * starRingEnd ℂ (c d r₂) * (((M / ((W : ℝ) * (Nat.totient (d * g) : ℝ)) : ℝ) : ℂ)) *
                𝓕 (dispPhiS : ℝ → ℂ) 0 * N_sum d r₁ * starRingEnd ℂ (N_sum d r₂)) -
            (∑ r₂ ∈ R_set d,
              let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
              c d r₁ * starRingEnd ℂ (c d r₂) * (((M / ((W : ℝ) * (Nat.totient (d * g) : ℝ)) : ℝ) : ℂ)) *
                𝓕 (dispPhiS : ℝ → ℂ) 0 * N_sum_dg d g * starRingEnd ℂ (N_sum_dg d g))‖ ≤
          16 * C0 * M * (R : ℝ) * N ^ 2 * D_q ^ 3 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2 * (P₀ : ℝ)) := by
        intro r₁ hr₁
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ?_
        have hper_r2 : ∀ r₂ ∈ R_set d,
            ‖(let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
              c d r₁ * starRingEnd ℂ (c d r₂) * (((M / ((W : ℝ) * (Nat.totient (d * g) : ℝ)) : ℝ) : ℂ)) *
                𝓕 (dispPhiS : ℝ → ℂ) 0 * N_sum d r₁ * starRingEnd ℂ (N_sum d r₂)) -
             (let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
              c d r₁ * starRingEnd ℂ (c d r₂) * (((M / ((W : ℝ) * (Nat.totient (d * g) : ℝ)) : ℝ) : ℂ)) *
                𝓕 (dispPhiS : ℝ → ℂ) 0 * N_sum_dg d g * starRingEnd ℂ (N_sum_dg d g))‖ ≤
            8 * C0 * M * N ^ 2 * D_q ^ 3 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2 * (P₀ : ℝ)) := by
          intro r₂ hr₂
          obtain ⟨hr1I, hsq1, hdr1⟩ := Finset.mem_filter.mp (hRsub d hd hr₁)
          obtain ⟨hr2I, hsq2, hdr2⟩ := Finset.mem_filter.mp (hRsub d hd hr₂)
          have hr1_pos : 1 ≤ r₁ := by have := (Finset.mem_Icc.mp hr1I).1; omega
          have hr2_pos : 1 ≤ r₂ := by have := (Finset.mem_Icc.mp hr2I).1; omega
          have hdec := coprime_sqf_decomp hd1 hr1_pos hr2_pos hsq1 hsq2 hdr1 hdr2
          set g := Nat.gcd r₁ r₂; set s₁ := r₁ / g; set s₂ := r₂ / g; set W := d * g * s₁ * s₂
          have hdg1 : 1 ≤ d * g := Nat.mul_pos hd1 hdec.1
          have hW1 : 1 ≤ W := Nat.mul_pos (Nat.mul_pos hdg1 hdec.2.1) hdec.2.2.1
          dsimp only
          have hfac : c d r₁ * starRingEnd ℂ (c d r₂) * (((M / ((W : ℝ) * (Nat.totient (d * g) : ℝ)) : ℝ) : ℂ)) *
                𝓕 (dispPhiS : ℝ → ℂ) 0 * N_sum d r₁ * starRingEnd ℂ (N_sum d r₂) -
              c d r₁ * starRingEnd ℂ (c d r₂) * (((M / ((W : ℝ) * (Nat.totient (d * g) : ℝ)) : ℝ) : ℂ)) *
                𝓕 (dispPhiS : ℝ → ℂ) 0 * N_sum_dg d g * starRingEnd ℂ (N_sum_dg d g) =
              (c d r₁ * starRingEnd ℂ (c d r₂) * (((M / ((W : ℝ) * (Nat.totient (d * g) : ℝ)) : ℝ) : ℂ)) *
                𝓕 (dispPhiS : ℝ → ℂ) 0) *
              ((N_sum d r₁ - N_sum_dg d g) * starRingEnd ℂ (N_sum d r₂) +
                N_sum_dg d g * starRingEnd ℂ (N_sum d r₂ - N_sum_dg d g)) := by rw [map_sub]; ring
          rw [hfac, norm_mul]
          have hWdg_ge : (D : ℝ) ^ 2 * (R : ℝ) ^ 2 ≤ (W : ℝ) * ((d * g : ℕ) : ℝ) := by
            have heqN : W * (d * g) = d * d * r₁ * r₂ := by
              calc W * (d * g) = d * d * (g * s₁) * (g * s₂) := by dsimp only [W]; ring
                _ = d * d * r₁ * r₂ := by rw [hdec.2.2.2.1, hdec.2.2.2.2.1]
            have h1 : D * D * R * R ≤ d * d * r₁ * r₂ :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hdI.1 hdI.1) (Finset.mem_Icc.mp hr1I).1) (Finset.mem_Icc.mp hr2I).1
            have hcast : ((D * D * R * R : ℕ) : ℝ) ≤ ((W * (d * g) : ℕ) : ℝ) := by exact_mod_cast (heqN ▸ h1)
            have hL : (D : ℝ) ^ 2 * (R : ℝ) ^ 2 = ((D * D * R * R : ℕ) : ℝ) := by push_cast; ring
            have hR' : (W : ℝ) * ((d * g : ℕ) : ℝ) = ((W * (d * g) : ℕ) : ℝ) := by push_cast; ring
            linarith only [hcast, hL, hR']
          have hτdg : ((d * g).divisors.card : ℝ) ≤ D_q ^ 2 := by
            have h1 : (d * g).divisors.card ≤ (d * r₁).divisors.card :=
              Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.mul_pos hd1 hr1_pos).ne' (Nat.mul_dvd_mul_left d (Nat.gcd_dvd_left r₁ r₂)))
            have h2 : ((d * r₁).divisors.card : ℝ) ≤ (d.divisors.card : ℝ) * (r₁.divisors.card : ℝ) := by
              exact_mod_cast card_divisors_mul_le d r₁
            calc ((d * g).divisors.card : ℝ) ≤ ((d * r₁).divisors.card : ℝ) := by exact_mod_cast h1
              _ ≤ D_q * D_q := h2.trans (mul_le_mul (hτD d hd) (hτR d hd r₁ hr₁) (Nat.cast_nonneg _) (by positivity))
              _ = D_q ^ 2 := by ring
          have hcoef : ‖c d r₁ * starRingEnd ℂ (c d r₂) * (((M / ((W : ℝ) * (Nat.totient (d * g) : ℝ)) : ℝ) : ℂ)) *
                𝓕 (dispPhiS : ℝ → ℂ) 0‖ ≤ C0 * M * D_q ^ 2 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2) := by
            simp only [norm_mul, starRingEnd_apply, norm_star, Complex.norm_real,
              Real.norm_of_nonneg (by positivity : 0 ≤ M / ((W : ℝ) * (Nat.totient (d * g) : ℝ)))]
            have hc12 : ‖c d r₁‖ * ‖c d r₂‖ ≤ 1 :=
              (mul_le_mul (hac d hd r₁ hr₁).2 (hac d hd r₂ hr₂).2 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
            have hphi_dg : 1 / (Nat.totient (d * g) : ℝ) ≤ D_q ^ 2 / ((d * g : ℕ) : ℝ) := by
              have h1 := div_totient_le_divisor_card hdg1
              have hp : (0 : ℝ) < (Nat.totient (d * g) : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hdg1)
              have hq : (0 : ℝ) < ((d * g : ℕ) : ℝ) := Nat.cast_pos.mpr hdg1
              rw [div_le_div_iff₀ hp hq]
              have h2 := (div_le_iff₀ hp).mp (h1.trans hτdg); linarith only [h2]
            have hrat : M / ((W : ℝ) * (Nat.totient (d * g) : ℝ)) ≤ M * D_q ^ 2 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2) := by
              calc M / ((W : ℝ) * (Nat.totient (d * g) : ℝ))
                  = (M / (W : ℝ)) * (1 / (Nat.totient (d * g) : ℝ)) := by ring
                _ ≤ (M / (W : ℝ)) * (D_q ^ 2 / ((d * g : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hphi_dg (by positivity)
                _ = M * D_q ^ 2 / ((W : ℝ) * ((d * g : ℕ) : ℝ)) := by ring
                _ ≤ M * D_q ^ 2 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hWdg_ge
            calc _ ≤ 1 * (M * D_q ^ 2 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2)) * C0 :=
                  mul_le_mul (mul_le_mul hc12 hrat (by positivity) zero_le_one) hF0_bd (norm_nonneg _) (by positivity)
              _ = C0 * M * D_q ^ 2 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2) := by ring
          have hdiff_N : ∀ r ∈ R_set d, g ∣ r → ‖N_sum d r - N_sum_dg d g‖ ≤ D_q * (2 * N / (P₀ : ℝ)) := fun r hr hgr => by
            dsimp only [N_sum, type2S1Nsum, N_sum_dg]
            have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub d hd hr)).1
            have hr_pos : 1 ≤ r := by omega
            have hs_pos : 1 ≤ r / g := Nat.div_pos (Nat.le_of_dvd hr_pos hgr) hdec.1
            have hsub_f : N_set.filter (fun n : ℕ => n.Coprime (d * r)) ⊆ N_set.filter (fun n : ℕ => n.Coprime (d * g)) :=
              fun n hn => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1,
                (Finset.mem_filter.mp hn).2.coprime_dvd_right (Nat.mul_dvd_mul_left d hgr)⟩
            have hsub_eq : (∑ n ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r)), β n) -
                (∑ n ∈ N_set.filter (fun n : ℕ => n.Coprime (d * g)), β n) =
                -(∑ n ∈ (N_set.filter (fun n : ℕ => n.Coprime (d * g))) \ (N_set.filter (fun n : ℕ => n.Coprime (d * r))), β n) := by
              rw [← Finset.sum_sdiff hsub_f]; ring
            rw [hsub_eq, norm_neg]
            have hsub_nc : (N_set.filter (fun n : ℕ => n.Coprime (d * g))) \ (N_set.filter (fun n : ℕ => n.Coprime (d * r))) ⊆
                N_set.filter (fun n : ℕ => ¬ n.Coprime (r / g)) := by
              intro n hn
              obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hn
              obtain ⟨hnN, hncdg⟩ := Finset.mem_filter.mp h1
              refine Finset.mem_filter.mpr ⟨hnN, fun hncs => h2 (Finset.mem_filter.mpr ⟨hnN, ?_⟩)⟩
              have hmul : d * r = d * g * (r / g) := by rw [mul_assoc, Nat.mul_div_cancel' hgr]
              rw [hmul]; exact hncdg.mul_right hncs
            calc ‖∑ n ∈ (N_set.filter (fun n : ℕ => n.Coprime (d * g))) \ (N_set.filter (fun n : ℕ => n.Coprime (d * r))), β n‖
                ≤ ∑ n ∈ (N_set.filter (fun n : ℕ => n.Coprime (d * g))) \ (N_set.filter (fun n : ℕ => n.Coprime (d * r))), ‖β n‖ := norm_sum_le _ _
              _ ≤ ∑ _n ∈ (N_set.filter (fun n : ℕ => n.Coprime (d * g))) \ (N_set.filter (fun n : ℕ => n.Coprime (d * r))), (1 : ℝ) :=
                  Finset.sum_le_sum fun n hn => (hNset n (Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1).1).2.2
              _ = (((N_set.filter (fun n : ℕ => n.Coprime (d * g)) \ N_set.filter (fun n : ℕ => n.Coprime (d * r))).card : ℝ)) := by simp
              _ ≤ ((N_set.filter (fun n : ℕ => ¬ n.Coprime (r / g))).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub_nc
              _ ≤ ((r / g).divisors.card : ℝ) * (2 * N / (P₀ : ℝ)) :=
                  card_Nset_not_coprime_le hN hP0 hs_pos (fun n hn => ⟨(hNset n hn).1, (hNset n hn).2.1⟩) hNrough
              _ ≤ D_q * (2 * N / (P₀ : ℝ)) := mul_le_mul_of_nonneg_right
                  ((by exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.ne_of_gt hr_pos) (Nat.div_dvd_of_dvd hgr)) :
                    ((r / g).divisors.card : ℝ) ≤ (r.divisors.card : ℝ)).trans (hτR d hd r hr)) (by positivity)
          have hNdg : ‖N_sum_dg d g‖ ≤ 2 * N := by
            dsimp only [N_sum_dg]
            calc ‖∑ n ∈ N_set.filter (fun n : ℕ => n.Coprime (d * g)), β n‖
                ≤ ∑ n ∈ N_set.filter (fun n : ℕ => n.Coprime (d * g)), ‖β n‖ := norm_sum_le _ _
              _ ≤ ∑ _n ∈ N_set.filter (fun n : ℕ => n.Coprime (d * g)), (1 : ℝ) :=
                  Finset.sum_le_sum fun n hn => (hNset n (Finset.mem_filter.mp hn).1).2.2
              _ = ((N_set.filter (fun n : ℕ => n.Coprime (d * g))).card : ℝ) := by simp
              _ ≤ (N_set.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
              _ ≤ 2 * N := hNcard
          have hmid : ‖(N_sum d r₁ - N_sum_dg d g) * starRingEnd ℂ (N_sum d r₂) +
              N_sum_dg d g * starRingEnd ℂ (N_sum d r₂ - N_sum_dg d g)‖ ≤ 8 * N ^ 2 * D_q / (P₀ : ℝ) := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, starRingEnd_apply, norm_star, starRingEnd_apply, norm_star]
            have h1 := mul_le_mul (hdiff_N r₁ hr₁ (Nat.gcd_dvd_left r₁ r₂)) (hN_sum_bd d r₂) (norm_nonneg _) (by positivity)
            have h2 := mul_le_mul hNdg (hdiff_N r₂ hr₂ (Nat.gcd_dvd_right r₁ r₂)) (norm_nonneg _) (by positivity)
            have hsum_eq : D_q * (2 * N / (P₀ : ℝ)) * (2 * N) + 2 * N * (D_q * (2 * N / (P₀ : ℝ))) =
                8 * N ^ 2 * D_q / (P₀ : ℝ) := by ring
            linarith only [h1, h2, hsum_eq]
          calc _ ≤ (C0 * M * D_q ^ 2 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2)) * (8 * N ^ 2 * D_q / (P₀ : ℝ)) :=
                mul_le_mul hcoef hmid (norm_nonneg _) (by positivity)
            _ = 8 * C0 * M * N ^ 2 * D_q ^ 3 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2 * (P₀ : ℝ)) := by ring
        calc _ ≤ ∑ _r₂ ∈ R_set d, (8 * C0 * M * N ^ 2 * D_q ^ 3 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2 * (P₀ : ℝ))) := Finset.sum_le_sum hper_r2
          _ = ((R_set d).card : ℝ) * (8 * C0 * M * N ^ 2 * D_q ^ 3 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2 * (P₀ : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (R : ℝ)) * (8 * C0 * M * N ^ 2 * D_q ^ 3 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2 * (P₀ : ℝ))) := mul_le_mul_of_nonneg_right (hRcard d hd) (by positivity)
          _ = 16 * C0 * M * (R : ℝ) * N ^ 2 * D_q ^ 3 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2 * (P₀ : ℝ)) := by ring
      calc _ ≤ ∑ _r₁ ∈ R_set d, (16 * C0 * M * (R : ℝ) * N ^ 2 * D_q ^ 3 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2 * (P₀ : ℝ))) := Finset.sum_le_sum hper_r1
        _ = ((R_set d).card : ℝ) * (16 * C0 * M * (R : ℝ) * N ^ 2 * D_q ^ 3 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2 * (P₀ : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (R : ℝ)) * (16 * C0 * M * (R : ℝ) * N ^ 2 * D_q ^ 3 / ((D : ℝ) ^ 2 * (R : ℝ) ^ 2 * (P₀ : ℝ))) := mul_le_mul_of_nonneg_right (hRcard d hd) (by positivity)
        _ = 32 * C0 * M * N ^ 2 * D_q ^ 3 / ((D : ℝ) ^ 2 * (P₀ : ℝ)) := by field_simp [hDpos.ne', hRpos.ne', hP0pos.ne']; ring
    calc _ ≤ ∑ _d ∈ D_set, (32 * C0 * M * N ^ 2 * D_q ^ 3 / ((D : ℝ) ^ 2 * (P₀ : ℝ))) := Finset.sum_le_sum hper_d
      _ = (D_set.card : ℝ) * (32 * C0 * M * N ^ 2 * D_q ^ 3 / ((D : ℝ) ^ 2 * (P₀ : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (D : ℝ)) * (32 * C0 * M * N ^ 2 * D_q ^ 3 / ((D : ℝ) ^ 2 * (P₀ : ℝ))) := mul_le_mul_of_nonneg_right hDcard (by positivity)
      _ = 64 * C0 * M * N ^ 2 * D_q ^ 3 / ((D : ℝ) * (P₀ : ℝ)) := by field_simp [hDpos.ne', hP0pos.ne']; ring
  -- Now bound `‖S1_h0_star - M0_star‖` via `indicator_lin_cong_eq_char_sum` + `type2_s1_h0_nonprincipal_block_bound`!
  have hS1_star_nonprinc : ‖S1_h0_star - M0_star‖ ≤
      64 * C0 * M * D_q ^ 4 * (F₀ : ℝ) / (D : ℝ) * (E_grh ^ 2 + 4 * D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2) +
      8192 * C0 * M * D_q ^ 6 * N ^ 2 / ((D : ℝ) * (F₀ : ℝ)) +
      4096 * C0 * M * D_q ^ 6 * N * (J_R : ℝ) := by
    -- Express each `(d, r₁, r₂)` term of `S1_h0_star - M0_star` as non-principal character sum mod `d * g`!
    have hterm_char : ∀ d ∈ D_set, ∀ r₁ ∈ R_set d, ∀ r₂ ∈ R_set d,
        let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
        ‖c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
            (∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * g)),
              ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * g) ∧
                  ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))), β n₁ * starRingEnd ℂ (β n₂)) -
          c d r₁ * starRingEnd ℂ (c d r₂) * (((M / ((W : ℝ) * (Nat.totient (d * g) : ℝ)) : ℝ) : ℂ)) *
            𝓕 (dispPhiS : ℝ → ℂ) 0 * N_sum_dg d g * starRingEnd ℂ (N_sum_dg d g)‖ ≤
        C0 * M * (1 / ((s₁ : ℝ) * (s₂ : ℝ))) *
          (if hpos : 1 ≤ d * g then
            let : NeZero (d * g) := ⟨by omega⟩
            (1 / (((d * g : ℕ) : ℝ) * (Nat.totient (d * g) : ℝ))) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (d * g))).filter (· ≠ 1),
                ‖∑ n ∈ N_set, β n * χ (n : ZMod (d * g))‖ ^ 2
          else 0) := by
      intro d hd r₁ hr₁ r₂ hr₂
      have hdI := Finset.mem_Icc.mp (hDsub hd)
      have hd1 : 1 ≤ d := by omega
      obtain ⟨hr1I, hsq1, hdr1⟩ := Finset.mem_filter.mp (hRsub d hd hr₁)
      obtain ⟨hr2I, hsq2, hdr2⟩ := Finset.mem_filter.mp (hRsub d hd hr₂)
      have hr1_pos : 1 ≤ r₁ := by have := (Finset.mem_Icc.mp hr1I).1; omega
      have hr2_pos : 1 ≤ r₂ := by have := (Finset.mem_Icc.mp hr2I).1; omega
      have hdec := coprime_sqf_decomp hd1 hr1_pos hr2_pos hsq1 hsq2 hdr1 hdr2
      set g := Nat.gcd r₁ r₂; set s₁ := r₁ / g; set s₂ := r₂ / g; set W := d * g * s₁ * s₂
      have hdg1 : 1 ≤ d * g := Nat.mul_pos hd1 hdec.1
      let : NeZero (d * g) := ⟨by omega⟩
      have ha1_dg : (a d r₁).natAbs.Coprime (d * g) :=
        (hac d hd r₁ hr₁).1.coprime_dvd_right (Nat.mul_dvd_mul_left d (Nat.gcd_dvd_left r₁ r₂))
      have ha2_dg : (a d r₂).natAbs.Coprime (d * g) :=
        (hac d hd r₂ hr₂).1.coprime_dvd_right (Nat.mul_dvd_mul_left d (Nat.gcd_dvd_right r₁ r₂))
      have hinner_eq : (∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * g)),
            ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * g) ∧
                ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))), β n₁ * starRingEnd ℂ (β n₂)) -
          (((1 / (Nat.totient (d * g) : ℝ) : ℝ) : ℂ)) * (N_sum_dg d g * starRingEnd ℂ (N_sum_dg d g)) =
          (((1 / (Nat.totient (d * g) : ℝ) : ℝ) : ℂ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (d * g))).filter (· ≠ 1),
              χ (a d r₁ : ZMod (d * g)) * starRingEnd ℂ (χ (a d r₂ : ZMod (d * g))) *
                ((∑ n₁ ∈ N_set, β n₁ * χ⁻¹ (n₁ : ZMod (d * g))) *
                 starRingEnd ℂ (∑ n₂ ∈ N_set, β n₂ * χ⁻¹ (n₂ : ZMod (d * g)))) := by
        have hstep1 : (∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * g)),
              ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * g) ∧
                  ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))), β n₁ * starRingEnd ℂ (β n₂)) =
            (((1 / (Nat.totient (d * g) : ℝ) : ℝ) : ℂ)) *
              ((N_sum_dg d g * starRingEnd ℂ (N_sum_dg d g)) +
                ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (d * g))).filter (· ≠ 1),
                  χ (a d r₁ : ZMod (d * g)) * starRingEnd ℂ (χ (a d r₂ : ZMod (d * g))) *
                    ((∑ n₁ ∈ N_set, β n₁ * χ⁻¹ (n₁ : ZMod (d * g))) *
                     starRingEnd ℂ (∑ n₂ ∈ N_set, β n₂ * χ⁻¹ (n₂ : ZMod (d * g))))) := by
          have hrew_n : ∀ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * g)),
              (∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * g) ∧
                  ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))), β n₁ * starRingEnd ℂ (β n₂)) =
              ∑ n₂ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * g)),
                (β n₁ * starRingEnd ℂ (β n₂)) *
                  (((1 / (Nat.totient (d * g) : ℝ) : ℝ) : ℂ)) *
                    (1 + ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (d * g))).filter (· ≠ 1),
                      χ (a d r₁ : ZMod (d * g)) * starRingEnd ℂ (χ (a d r₂ : ZMod (d * g))) *
                        starRingEnd ℂ (χ (n₁ : ZMod (d * g))) * χ (n₂ : ZMod (d * g))) := by
            intro n₁ hn₁
            have hn1c := (Finset.mem_filter.mp hn₁).2
            have hfilt_eq : N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * g) ∧
                ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))) =
                (N_set.filter (fun n : ℕ => n.Coprime (d * g))).filter
                  (fun n : ℕ => ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n : ℤ) - a d r₂ * (n₁ : ℤ))) := by
              ext x; simp only [Finset.mem_filter]; tauto
            rw [hfilt_eq, Finset.sum_filter]
            refine Finset.sum_congr rfl fun n₂ hn₂ => ?_
            have hn2c := (Finset.mem_filter.mp hn₂).2
            rw [mul_assoc (β n₁ * starRingEnd ℂ (β n₂)),
              ← indicator_lin_cong_eq_char_sum hn1c hn2c ha1_dg ha2_dg]
            split_ifs <;> ring
          rw [Finset.sum_congr rfl hrew_n]
          have hχ_zero : ∀ (χ : DirichletCharacter ℂ (d * g)),
              (∑ n ∈ N_set.filter (fun n : ℕ => n.Coprime (d * g)), β n * starRingEnd ℂ (χ (n : ZMod (d * g)))) =
              ∑ n ∈ N_set, β n * χ⁻¹ (n : ZMod (d * g)) := fun χ => by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [char_inv_apply_eq_conj]
            by_cases hnc : n.Coprime (d * g)
            · rw [ite_eq_left hnc]
            · rw [ite_eq_right hnc, MulChar.map_nonunit _ (fun hu => hnc ((ZMod.isUnit_iff_coprime n (d * g)).mp hu)),
                map_zero, mul_zero]
          have hχ_conj : ∀ (χ : DirichletCharacter ℂ (d * g)),
              (∑ n ∈ N_set.filter (fun n : ℕ => n.Coprime (d * g)), starRingEnd ℂ (β n) * χ (n : ZMod (d * g))) =
              starRingEnd ℂ (∑ n ∈ N_set, β n * χ⁻¹ (n : ZMod (d * g))) := fun χ => by
            rw [← hχ_zero χ, map_sum]
            refine Finset.sum_congr rfl fun n _ => by simp
          calc _ = (((1 / (Nat.totient (d * g) : ℝ) : ℝ) : ℂ)) *
                ((∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * g)),
                    ∑ n₂ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * g)), β n₁ * starRingEnd ℂ (β n₂)) +
                  ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * g)),
                    ∑ n₂ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * g)),
                      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (d * g))).filter (· ≠ 1),
                        (χ (a d r₁ : ZMod (d * g)) * starRingEnd ℂ (χ (a d r₂ : ZMod (d * g)))) *
                          ((β n₁ * starRingEnd ℂ (χ (n₁ : ZMod (d * g)))) *
                           (starRingEnd ℂ (β n₂) * χ (n₂ : ZMod (d * g))))) := by
                rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun n₁ _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun n₂ _ => ?_
                rw [mul_add, mul_one, Finset.mul_sum, Finset.mul_sum]
                refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun χ _ => by ring)
            _ = _ := by
                refine congrArg (_ * ·) (congrArg₂ (· + ·) ?_ ?_)
                · dsimp only [N_sum_dg]; rw [map_sum, Finset.sum_mul]
                  exact Finset.sum_congr rfl fun n₁ _ => (Finset.mul_sum _ _ _).symm
                · calc _ = ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * g)),
                          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (d * g))).filter (· ≠ 1),
                            ∑ n₂ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * g)), _ :=
                        Finset.sum_congr rfl fun n₁ _ => Finset.sum_comm
                    _ = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (d * g))).filter (· ≠ 1),
                          ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * g)),
                            ∑ n₂ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * g)), _ := Finset.sum_comm
                    _ = _ := by
                        refine Finset.sum_congr rfl fun χ _ => ?_
                        rw [← hχ_conj χ, ← hχ_zero χ, Finset.sum_mul, Finset.mul_sum]
                        refine Finset.sum_congr rfl fun n₁ _ => ?_
                        rw [Finset.mul_sum, Finset.mul_sum]
        rw [hstep1, mul_add, add_sub_cancel_left]
      dsimp only
      rw [dite_eq_left hdg1]
      have hsub_fac : c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
            (∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * g)),
              ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * g) ∧
                  ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))), β n₁ * starRingEnd ℂ (β n₂)) -
          c d r₁ * starRingEnd ℂ (c d r₂) * (((M / ((W : ℝ) * (Nat.totient (d * g) : ℝ)) : ℝ) : ℂ)) *
            𝓕 (dispPhiS : ℝ → ℂ) 0 * N_sum_dg d g * starRingEnd ℂ (N_sum_dg d g) =
          (c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0) *
          ((∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * g)),
              ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * g) ∧
                  ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))), β n₁ * starRingEnd ℂ (β n₂)) -
            (((1 / (Nat.totient (d * g) : ℝ) : ℝ) : ℂ)) * (N_sum_dg d g * starRingEnd ℂ (N_sum_dg d g))) := by
        have hMW : (((M / (W : ℝ)) : ℝ) : ℂ) * (((1 / (Nat.totient (d * g) : ℝ) : ℝ) : ℂ)) =
            (((M / ((W : ℝ) * (Nat.totient (d * g) : ℝ)) : ℝ) : ℂ)) := by
          rw [← Complex.ofReal_mul]; congr 1; ring
        rw [mul_sub, ← mul_assoc, ← mul_assoc]
        calc _ = c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 * _ -
              c d r₁ * starRingEnd ℂ (c d r₂) * ((((M / (W : ℝ)) : ℝ) : ℂ) * (((1 / (Nat.totient (d * g) : ℝ) : ℝ) : ℂ))) *
                𝓕 (dispPhiS : ℝ → ℂ) 0 * N_sum_dg d g * starRingEnd ℂ (N_sum_dg d g) := by rw [hMW]
          _ = _ := by ring
      rw [hsub_fac, hinner_eq, norm_mul, norm_mul]
      have hcoef : ‖c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0‖ ≤
          C0 * M / (W : ℝ) := by
        simp only [norm_mul, starRingEnd_apply, norm_star, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg hMpos.le (Nat.cast_nonneg W))]
        have hc12 : ‖c d r₁‖ * ‖c d r₂‖ ≤ 1 :=
          (mul_le_mul (hac d hd r₁ hr₁).2 (hac d hd r₂ hr₂).2 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
        calc _ ≤ 1 * (M / (W : ℝ)) * C0 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hc12 (by positivity)) hF0_bd (norm_nonneg _) (by positivity)
          _ = C0 * M / (W : ℝ) := by ring
      have hsum_χ : ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (d * g))).filter (· ≠ 1),
            χ (a d r₁ : ZMod (d * g)) * starRingEnd ℂ (χ (a d r₂ : ZMod (d * g))) *
              ((∑ n₁ ∈ N_set, β n₁ * χ⁻¹ (n₁ : ZMod (d * g))) *
               starRingEnd ℂ (∑ n₂ ∈ N_set, β n₂ * χ⁻¹ (n₂ : ZMod (d * g))))‖ ≤
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (d * g))).filter (· ≠ 1),
            ‖∑ n ∈ N_set, β n * χ (n : ZMod (d * g))‖ ^ 2 := by
        refine (norm_sum_le _ _).trans ?_
        have hstep : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (d * g))).filter (· ≠ 1),
            ‖χ (a d r₁ : ZMod (d * g)) * starRingEnd ℂ (χ (a d r₂ : ZMod (d * g))) *
              ((∑ n₁ ∈ N_set, β n₁ * χ⁻¹ (n₁ : ZMod (d * g))) *
               starRingEnd ℂ (∑ n₂ ∈ N_set, β n₂ * χ⁻¹ (n₂ : ZMod (d * g))))‖ ≤
            ‖∑ n ∈ N_set, β n * χ⁻¹ (n : ZMod (d * g))‖ ^ 2 := fun χ _ => by
          rw [norm_mul, norm_mul, norm_mul, starRingEnd_apply, norm_star, starRingEnd_apply, norm_star, ← sq]
          have h12 : ‖χ (a d r₁ : ZMod (d * g))‖ * ‖χ (a d r₂ : ZMod (d * g))‖ ≤ 1 :=
            (mul_le_mul (χ.norm_le_one _) (χ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
          exact (mul_le_mul_of_nonneg_right h12 (sq_nonneg _)).trans_eq (one_mul _)
        refine (Finset.sum_le_sum hstep).trans_eq ?_
        refine Finset.sum_bij (fun χ _ => χ⁻¹) ?_ (fun _ _ _ _ h => inv_injective h) ?_ (fun _ _ => rfl)
        · intro χ hχ; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, inv_ne_one.mpr (Finset.mem_filter.mp hχ).2⟩
        · intro χ hχ; exact ⟨χ⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, inv_ne_one.mpr (Finset.mem_filter.mp hχ).2⟩, inv_inv χ⟩
      have hphi_norm : ‖(((1 / (Nat.totient (d * g) : ℝ) : ℝ) : ℂ))‖ = 1 / (Nat.totient (d * g) : ℝ) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [← norm_mul (c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ)),
        norm_mul ((((1 / (Nat.totient (d * g) : ℝ) : ℝ) : ℂ))), hphi_norm]
      have hW_cast : (W : ℝ) = ((d * g : ℕ) : ℝ) * ((s₁ : ℝ) * (s₂ : ℝ)) := by
        dsimp only [W]; push_cast; ring
      calc _ ≤ (C0 * M / (W : ℝ)) * ((1 / (Nat.totient (d * g) : ℝ)) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (d * g))).filter (· ≠ 1),
                ‖∑ n ∈ N_set, β n * χ (n : ZMod (d * g))‖ ^ 2) :=
            mul_le_mul hcoef (mul_le_mul_of_nonneg_left hsum_χ (by positivity)) (by positivity) (by positivity)
        _ = C0 * M * (1 / ((s₁ : ℝ) * (s₂ : ℝ))) *
              ((1 / (((d * g : ℕ) : ℝ) * (Nat.totient (d * g) : ℝ))) *
                ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (d * g))).filter (· ≠ 1),
                  ‖∑ n ∈ N_set, β n * χ (n : ZMod (d * g))‖ ^ 2) := by rw [hW_cast]; ring
    -- Apply `hterm_char`, group by dyadic `j ∈ range J_R` (`G = 2^j`), sum `1 / (s₁ * s₂) ≤ 4`, call `type2_s1_h0_nonprincipal_block_bound`!
    dsimp only [S1_h0_star, M0_star]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    set F_dg : ℕ → ℕ → ℝ := fun d g =>
      if hpos : 1 ≤ d * g then
        let : NeZero (d * g) := ⟨by omega⟩
        (1 / (((d * g : ℕ) : ℝ) * (Nat.totient (d * g) : ℝ))) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (d * g))).filter (· ≠ 1),
            ‖∑ n ∈ N_set, β n * χ (n : ZMod (d * g))‖ ^ 2
      else 0
    have hF_nn : ∀ d g, 0 ≤ F_dg d g := fun d g => by
      dsimp only [F_dg]; split_ifs
      · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      · exact le_rfl
    have hgroup_j : (∑ d ∈ D_set,
          ‖(∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
              let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
              c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
                ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * g)),
                  ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * g) ∧
                      ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                    β n₁ * starRingEnd ℂ (β n₂)) -
            (∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
              let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
              c d r₁ * starRingEnd ℂ (c d r₂) * (((M / ((W : ℝ) * (Nat.totient (d * g) : ℝ)) : ℝ) : ℂ)) *
                𝓕 (dispPhiS : ℝ → ℂ) 0 * N_sum_dg d g * starRingEnd ℂ (N_sum_dg d g))‖) ≤
        4 * C0 * M * ∑ j ∈ Finset.range J_R,
          ∑ dg ∈ (D_set ×ˢ Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter (fun dg : ℕ × ℕ => ∃ r ∈ R_set dg.1, dg.2 ∣ r),
            F_dg dg.1 dg.2 := by
      have h1 : ∀ d ∈ D_set,
          ‖(∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
              let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
              c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
                ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * g)),
                  ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * g) ∧
                      ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                    β n₁ * starRingEnd ℂ (β n₂)) -
            (∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
              let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
              c d r₁ * starRingEnd ℂ (c d r₂) * (((M / ((W : ℝ) * (Nat.totient (d * g) : ℝ)) : ℝ) : ℂ)) *
                𝓕 (dispPhiS : ℝ → ℂ) 0 * N_sum_dg d g * starRingEnd ℂ (N_sum_dg d g))‖ ≤
          4 * C0 * M * ∑ j ∈ Finset.range J_R,
            ∑ g ∈ (Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter (fun g : ℕ => ∃ r ∈ R_set d, g ∣ r), F_dg d g := by
        intro d hd
        rw [← Finset.sum_sub_distrib]
        have htri_d : ‖∑ r₁ ∈ R_set d,
              ((∑ r₂ ∈ R_set d,
                  let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
                  c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
                    ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * g)),
                      ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * g) ∧
                          ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                        β n₁ * starRingEnd ℂ (β n₂)) -
                (∑ r₂ ∈ R_set d,
                  let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
                  c d r₁ * starRingEnd ℂ (c d r₂) * (((M / ((W : ℝ) * (Nat.totient (d * g) : ℝ)) : ℝ) : ℂ)) *
                    𝓕 (dispPhiS : ℝ → ℂ) 0 * N_sum_dg d g * starRingEnd ℂ (N_sum_dg d g)))‖ ≤
            C0 * M * ∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
              (1 / (((r₁ / Nat.gcd r₁ r₂ : ℕ) : ℝ) * ((r₂ / Nat.gcd r₁ r₂ : ℕ) : ℝ))) * F_dg d (Nat.gcd r₁ r₂) := by
          rw [Finset.mul_sum]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁ hr₁ => ?_)
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₂ hr₂ => ?_)
          have h := hterm_char d hd r₁ hr₁ r₂ hr₂
          simpa only [mul_assoc] using h
        refine htri_d.trans ?_
        -- Fiber `(r₁, r₂)` by `g = gcd(r₁, r₂) ∈ Ico 1 (2 ^ J_R)` and bound `∑ 1/(s₁ s₂) ≤ 4`!
        have hdisj : Set.PairwiseDisjoint (Finset.range J_R : Set ℕ) (fun j => Finset.Ico (2 ^ j) (2 * 2 ^ j)) := by
          intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro g hgi hgj
          obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hgi; obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hgj
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have : 2 * 2 ^ i ≤ 2 ^ j := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hlt
            omega
          · have : 2 * 2 ^ j ≤ 2 ^ i := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hgt
            omega
        have hbi : (Finset.range J_R).biUnion (fun j => Finset.Ico (2 ^ j) (2 * 2 ^ j)) = Finset.Ico 1 (2 ^ J_R) := by
          ext g; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico]
          constructor
          · rintro ⟨j, hj, h1, h2⟩
            have h2j : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
            have hlt : 2 * 2 ^ j ≤ 2 ^ J_R := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hj
            omega
          · rintro ⟨h1, h2⟩
            refine ⟨Nat.log 2 g, Nat.log_lt_of_lt_pow (by omega) h2,
              Nat.pow_log_le_self 2 (by omega), ?_⟩
            rw [← pow_succ']; exact Nat.lt_pow_succ_log_self (by norm_num) g
        have hfib_sum : (∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
              (1 / (((r₁ / Nat.gcd r₁ r₂ : ℕ) : ℝ) * ((r₂ / Nat.gcd r₁ r₂ : ℕ) : ℝ))) * F_dg d (Nat.gcd r₁ r₂)) ≤
            4 * ∑ g ∈ (Finset.Ico 1 (2 ^ J_R)).filter (fun g : ℕ => ∃ r ∈ R_set d, g ∣ r), F_dg d g := by
          rw [← Finset.sum_product']
          have hmaps : ∀ rr ∈ R_set d ×ˢ R_set d, Nat.gcd rr.1 rr.2 ∈
              (Finset.Ico 1 (2 ^ J_R)).filter (fun g : ℕ => ∃ r ∈ R_set d, g ∣ r) := fun rr hrr => by
            have hr1 := (Finset.mem_product.mp hrr).1
            have hr1I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub d hd hr1)).1
            have hg1 : 1 ≤ Nat.gcd rr.1 rr.2 := Nat.gcd_pos_of_pos_left rr.2 (by omega)
            have hgle : Nat.gcd rr.1 rr.2 ≤ 2 * R := (Nat.gcd_le_left rr.2 (by omega)).trans hr1I.2
            have hlt : 2 * R < 2 ^ J_R := Nat.lt_pow_succ_log_self (by norm_num) (2 * R)
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hg1, by omega⟩, ⟨rr.1, hr1, Nat.gcd_dvd_left _ _⟩⟩
          rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
          refine Finset.sum_le_sum fun g hg => ?_
          have hg1 : 1 ≤ g := (Finset.mem_Ico.mp (Finset.mem_filter.mp hg).1).1
          have hsum_s : (∑ r ∈ (R_set d).filter (fun r : ℕ => g ∣ r), (1 / ((r / g : ℕ) : ℝ))) ≤ 2 := by
            have hcard_f : (((R_set d).filter (fun r : ℕ => g ∣ r)).card : ℝ) ≤ 2 * (R : ℝ) / (g : ℝ) := by
              have hsub : (R_set d).filter (fun r : ℕ => g ∣ r) ⊆ (Finset.Icc 1 (2 * R / g)).image (fun k => g * k) := by
                intro r hr; obtain ⟨hrm, hgr⟩ := Finset.mem_filter.mp hr
                have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub d hd hrm)).1
                refine Finset.mem_image.mpr ⟨r / g, Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hgr) hg1, ?_⟩,
                  Nat.mul_div_cancel' hgr⟩
                exact (Nat.le_div_iff_mul_le hg1).mpr (by rw [mul_comm, Nat.mul_div_cancel' hgr]; exact hrI.2)
              have hcN : ((R_set d).filter (fun r : ℕ => g ∣ r)).card ≤ 2 * R / g :=
                (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Nat.card_Icc, Nat.add_sub_cancel]))
              exact (by exact_mod_cast hcN : _ ≤ ((2 * R / g : ℕ) : ℝ)).trans
                (by simpa [Nat.cast_mul] using (Nat.cast_div_le (m := 2 * R) (n := g) (α := ℝ)))
            calc ∑ r ∈ (R_set d).filter (fun r : ℕ => g ∣ r), (1 / ((r / g : ℕ) : ℝ))
                ≤ ∑ _r ∈ (R_set d).filter (fun r : ℕ => g ∣ r), ((g : ℝ) / (R : ℝ)) := by
                  refine Finset.sum_le_sum fun r hr => ?_
                  obtain ⟨hrm, hgr⟩ := Finset.mem_filter.mp hr
                  have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub d hd hrm)).1
                  have hge : (R : ℝ) / (g : ℝ) ≤ ((r / g : ℕ) : ℝ) := by
                    rw [div_le_iff₀ (Nat.cast_pos.mpr hg1)]
                    have : R ≤ r / g * g := by rw [Nat.div_mul_cancel hgr]; exact hrI.1
                    exact_mod_cast this
                  calc 1 / ((r / g : ℕ) : ℝ) ≤ 1 / ((R : ℝ) / (g : ℝ)) :=
                        one_div_le_one_div_of_le (div_pos hRpos (Nat.cast_pos.mpr hg1)) hge
                    _ = (g : ℝ) / (R : ℝ) := one_div_div _ _
              _ = (((R_set d).filter (fun r : ℕ => g ∣ r)).card : ℝ) * ((g : ℝ) / (R : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (2 * (R : ℝ) / (g : ℝ)) * ((g : ℝ) / (R : ℝ)) := mul_le_mul_of_nonneg_right hcard_f (by positivity)
              _ = 2 := by field_simp [hRpos.ne', (Nat.cast_pos.mpr hg1 : (0 : ℝ) < (g : ℝ)).ne']
          have hsub_rr : (R_set d ×ˢ R_set d).filter (fun rr : ℕ × ℕ => Nat.gcd rr.1 rr.2 = g) ⊆
              (R_set d).filter (fun r : ℕ => g ∣ r) ×ˢ (R_set d).filter (fun r : ℕ => g ∣ r) := by
            intro rr hrr; obtain ⟨hrrP, hgeq⟩ := Finset.mem_filter.mp hrr
            obtain ⟨h1, h2⟩ := Finset.mem_product.mp hrrP
            exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h1, hgeq ▸ Nat.gcd_dvd_left _ _⟩,
              Finset.mem_filter.mpr ⟨h2, hgeq ▸ Nat.gcd_dvd_right _ _⟩⟩
          calc ∑ rr ∈ (R_set d ×ˢ R_set d).filter (fun rr : ℕ × ℕ => Nat.gcd rr.1 rr.2 = g),
                (1 / (((rr.1 / Nat.gcd rr.1 rr.2 : ℕ) : ℝ) * ((rr.2 / Nat.gcd rr.1 rr.2 : ℕ) : ℝ))) * F_dg d (Nat.gcd rr.1 rr.2)
              = ∑ rr ∈ (R_set d ×ˢ R_set d).filter (fun rr : ℕ × ℕ => Nat.gcd rr.1 rr.2 = g),
                  ((1 / ((rr.1 / g : ℕ) : ℝ)) * (1 / ((rr.2 / g : ℕ) : ℝ))) * F_dg d g := by
                refine Finset.sum_congr rfl fun rr hrr => ?_
                rw [(Finset.mem_filter.mp hrr).2]; ring
            _ ≤ ∑ rr ∈ (R_set d).filter (fun r : ℕ => g ∣ r) ×ˢ (R_set d).filter (fun r : ℕ => g ∣ r),
                  ((1 / ((rr.1 / g : ℕ) : ℝ)) * (1 / ((rr.2 / g : ℕ) : ℝ))) * F_dg d g :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_rr (fun _ _ _ => mul_nonneg (by positivity) (hF_nn d g))
            _ = ((∑ r₁ ∈ (R_set d).filter (fun r : ℕ => g ∣ r), (1 / ((r₁ / g : ℕ) : ℝ))) *
                  (∑ r₂ ∈ (R_set d).filter (fun r : ℕ => g ∣ r), (1 / ((r₂ / g : ℕ) : ℝ)))) * F_dg d g := by
                rw [← Finset.sum_mul, Finset.sum_product]
                refine congrArg (· * F_dg d g) ?_
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun r₁ _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm
            _ ≤ (2 * 2) * F_dg d g :=
                mul_le_mul_of_nonneg_right (mul_le_mul hsum_s hsum_s (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)) (hF_nn d g)
            _ = 4 * F_dg d g := by ring
        have hbi_filt : ∑ g ∈ (Finset.Ico 1 (2 ^ J_R)).filter (fun g : ℕ => ∃ r ∈ R_set d, g ∣ r), F_dg d g =
            ∑ j ∈ Finset.range J_R, ∑ g ∈ (Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter (fun g : ℕ => ∃ r ∈ R_set d, g ∣ r), F_dg d g := by
          rw [← hbi, Finset.filter_biUnion, Finset.sum_biUnion]
          intro i hi j hj hij
          exact (hdisj hi hj hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        calc C0 * M * _ ≤ C0 * M * (4 * ∑ g ∈ (Finset.Ico 1 (2 ^ J_R)).filter (fun g : ℕ => ∃ r ∈ R_set d, g ∣ r), F_dg d g) :=
              mul_le_mul_of_nonneg_left hfib_sum (by positivity)
          _ = 4 * C0 * M * ∑ j ∈ Finset.range J_R, ∑ g ∈ (Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter (fun g : ℕ => ∃ r ∈ R_set d, g ∣ r), F_dg d g := by
              rw [hbi_filt]; ring
      refine (Finset.sum_le_sum h1).trans_eq ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_)
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_filter _ _
    refine hgroup_j.trans ?_
    -- Apply `type2_s1_h0_nonprincipal_block_bound` to each `j ∈ range J_R` and sum over `j`!
    have hper_j : ∀ j ∈ Finset.range J_R,
        (∑ dg ∈ (D_set ×ˢ Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter (fun dg : ℕ × ℕ => ∃ r ∈ R_set dg.1, dg.2 ∣ r),
          F_dg dg.1 dg.2) ≤
        (8 * D_q ^ 4 * (F₀ : ℝ) / ((D : ℝ) * ((2 ^ j : ℕ) : ℝ))) *
          (E_grh ^ 2 + 4 * D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2) +
        (1024 * D_q ^ 6 * N ^ 2 / ((D : ℝ) * ((2 ^ j : ℕ) : ℝ) * (F₀ : ℝ)) + 1024 * D_q ^ 6 * N) := by
      intro j _
      set G_j : ℕ := 2 ^ j
      have hGj : 1 ≤ G_j := Nat.one_le_pow j 2 (by norm_num)
      set Q_j := (D_set ×ˢ Finset.Ico G_j (2 * G_j)).filter (fun dg : ℕ × ℕ => ∃ r ∈ R_set dg.1, dg.2 ∣ r)
      have hQsub : Q_j ⊆ Finset.Icc D (2 * D) ×ˢ Finset.Icc G_j (2 * G_j) := fun dg hdg => by
        obtain ⟨hd, hg⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hdg).1
        obtain ⟨hg1, hg2⟩ := Finset.mem_Ico.mp hg
        exact Finset.mem_product.mpr ⟨hDsub hd, Finset.mem_Icc.mpr ⟨hg1, hg2.le⟩⟩
      have hQτ : ∀ dg ∈ Q_j, ((dg.1 * dg.2).divisors.card : ℝ) ≤ D_q ^ 2 := fun dg hdg => by
        obtain ⟨hdgP, r, hr, hgr⟩ := Finset.mem_filter.mp hdg
        have hd := (Finset.mem_product.mp hdgP).1
        have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub dg.1 hd hr)).1
        have h1 : (dg.1 * dg.2).divisors.card ≤ dg.1.divisors.card * r.divisors.card :=
          (card_divisors_mul_le dg.1 dg.2).trans (Nat.mul_le_mul_left _
            (Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hgr)))
        have h1R : ((dg.1 * dg.2).divisors.card : ℝ) ≤ (dg.1.divisors.card : ℝ) * (r.divisors.card : ℝ) := by
          exact_mod_cast h1
        calc _ ≤ D_q * D_q := h1R.trans (mul_le_mul (hτD dg.1 hd) (hτR dg.1 hd r hr) (Nat.cast_nonneg _) (by positivity))
          _ = D_q ^ 2 := by ring
      exact type2_s1_h0_nonprincipal_block_bound hD hGj hP0 hF0 hN hDq hEgrh hQsub hQτ
        (fun n hn => ⟨(hNset n hn).1, (hNset n hn).2.1⟩) hNrough (fun n hn => (hNset n hn).2.2) hβ_grh
    have hgeom : ∑ j ∈ Finset.range J_R, (1 / ((2 ^ j : ℕ) : ℝ)) ≤ 2 := by
      have heq : ∑ j ∈ Finset.range J_R, (1 / ((2 ^ j : ℕ) : ℝ)) = ∑ j ∈ Finset.range J_R, (1 / 2 : ℝ) ^ j :=
        Finset.sum_congr rfl fun j _ => by rw [one_div_pow, Nat.cast_pow, Nat.cast_ofNat]
      rw [heq, geom_sum_eq (by norm_num)]
      have hrew : ((1 / 2 : ℝ) ^ J_R - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ J_R := by ring
      rw [hrew]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) J_R]
    calc 4 * C0 * M * ∑ j ∈ Finset.range J_R, _
        ≤ 4 * C0 * M * ∑ j ∈ Finset.range J_R,
            (((8 * D_q ^ 4 * (F₀ : ℝ) / (D : ℝ)) * (E_grh ^ 2 + 4 * D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2) +
              1024 * D_q ^ 6 * N ^ 2 / ((D : ℝ) * (F₀ : ℝ))) * (1 / ((2 ^ j : ℕ) : ℝ)) +
              1024 * D_q ^ 6 * N) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => (hper_j j hj).trans_eq ?_) (by positivity)
          ring
      _ = 4 * C0 * M * (((8 * D_q ^ 4 * (F₀ : ℝ) / (D : ℝ)) * (E_grh ^ 2 + 4 * D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2) +
            1024 * D_q ^ 6 * N ^ 2 / ((D : ℝ) * (F₀ : ℝ))) * (∑ j ∈ Finset.range J_R, (1 / ((2 ^ j : ℕ) : ℝ))) +
            (J_R : ℝ) * (1024 * D_q ^ 6 * N)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ 4 * C0 * M * (((8 * D_q ^ 4 * (F₀ : ℝ) / (D : ℝ)) * (E_grh ^ 2 + 4 * D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2) +
            1024 * D_q ^ 6 * N ^ 2 / ((D : ℝ) * (F₀ : ℝ))) * 2 +
            (J_R : ℝ) * (1024 * D_q ^ 6 * N)) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hgeom (by positivity)) le_rfl) (by positivity)
      _ = 64 * C0 * M * D_q ^ 4 * (F₀ : ℝ) / (D : ℝ) * (E_grh ^ 2 + 4 * D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2) +
          8192 * C0 * M * D_q ^ 6 * N ^ 2 / ((D : ℝ) * (F₀ : ℝ)) +
          4096 * C0 * M * D_q ^ 6 * N * (J_R : ℝ) := by ring
  have htri : ‖type2S1H0 D_set N_set R_set β a c M - type2S1Main0 D_set N_set R_set β c M‖ ≤
      ‖type2S1H0 D_set N_set R_set β a c M - S1_h0_star‖ + ‖S1_h0_star - M0_star‖ +
      ‖type2S1Main0 D_set N_set R_set β c M - M0_star‖ := by
    have hid : type2S1H0 D_set N_set R_set β a c M - type2S1Main0 D_set N_set R_set β c M =
        (type2S1H0 D_set N_set R_set β a c M - S1_h0_star) + (S1_h0_star - M0_star) +
          (M0_star - type2S1Main0 D_set N_set R_set β c M) := by ring
    rw [hid]
    have h1 := norm_add_le ((type2S1H0 D_set N_set R_set β a c M - S1_h0_star) + (S1_h0_star - M0_star))
      (M0_star - type2S1Main0 D_set N_set R_set β c M)
    have h2 := norm_add_le (type2S1H0 D_set N_set R_set β a c M - S1_h0_star) (S1_h0_star - M0_star)
    have h3 : ‖M0_star - type2S1Main0 D_set N_set R_set β c M‖ =
        ‖type2S1Main0 D_set N_set R_set β c M - M0_star‖ := norm_sub_rev _ _
    linarith only [h1, h2, h3]
  have hDq13 : D_q ≤ D_q ^ 3 := le_self_pow₀ hDq (by norm_num)
  have hP0_1 : 64 * C0 * M * N ^ 2 * D_q / ((D : ℝ) * (P₀ : ℝ)) ≤
      64 * C0 * M * N ^ 2 * D_q ^ 3 / ((D : ℝ) * (P₀ : ℝ)) := by
    have h1 : 64 * C0 * M * N ^ 2 * D_q / ((D : ℝ) * (P₀ : ℝ)) = (64 * C0 * M * N ^ 2 / ((D : ℝ) * (P₀ : ℝ))) * D_q := by ring
    have h2 : 64 * C0 * M * N ^ 2 * D_q ^ 3 / ((D : ℝ) * (P₀ : ℝ)) = (64 * C0 * M * N ^ 2 / ((D : ℝ) * (P₀ : ℝ))) * D_q ^ 3 := by ring
    rw [h1, h2]; exact mul_le_mul_of_nonneg_left hDq13 (by positivity)
  have hE_4 : 64 * C0 * M * D_q ^ 4 * (F₀ : ℝ) / (D : ℝ) * (E_grh ^ 2 + 4 * D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2) ≤
      256 * C0 * M * D_q ^ 4 * (F₀ : ℝ) / (D : ℝ) * (E_grh ^ 2 + D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2) := by
    have hdiff_nn : 0 ≤ 192 * C0 * M * D_q ^ 4 * (F₀ : ℝ) / (D : ℝ) * E_grh ^ 2 := by positivity
    have heq : 256 * C0 * M * D_q ^ 4 * (F₀ : ℝ) / (D : ℝ) * (E_grh ^ 2 + D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2) -
        64 * C0 * M * D_q ^ 4 * (F₀ : ℝ) / (D : ℝ) * (E_grh ^ 2 + 4 * D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2) =
        192 * C0 * M * D_q ^ 4 * (F₀ : ℝ) / (D : ℝ) * E_grh ^ 2 := by ring
    linarith only [hdiff_nn, heq]
  have hadd : 64 * C0 * M * N ^ 2 * D_q ^ 3 / ((D : ℝ) * (P₀ : ℝ)) +
      64 * C0 * M * N ^ 2 * D_q ^ 3 / ((D : ℝ) * (P₀ : ℝ)) =
      128 * C0 * M * N ^ 2 * D_q ^ 3 / ((D : ℝ) * (P₀ : ℝ)) := by ring
  linarith only [htri, hS1_diff_star, hM0_diff_star, hS1_star_nonprinc, hP0_1, hE_4, hadd]

end
end MaynardPascadi.Part1Type2S1

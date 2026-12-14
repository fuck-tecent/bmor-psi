import Mathlib
import Mathlib.NumberTheory.Chebyshev
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionLattice

/-!
# Fejer Kernel, 1D Linear/Quadratic Torus-Distance Bootstraps, and Leng Lemmas 7.1-7.2

Pure Mathlib module proving:
- `fejerKernel` and `fejer_extract_mode`,
- `linear_torusDist_bootstrap` (1D linear bootstrap for dense small `torusDist (m * θ + γ)`),
- `quad_torusDist_major_arc` (1D quadratic Fejer + `quad_phase_major_arc`),
- `bohr_divisible_card_ge` (Leng Lemma 7.1),
- `primes_in_dyadic_card_ge` (via Mathlib `Chebyshev.tendsto_theta_div_atTop`),
- `bohr_prime_union_card_ge` (Leng Lemma 7.2, parameterized by `W ≥ 1`).
-/

namespace MrtTt2018

open Finset

noncomputable section

/-! ## Fejer Kernel and Mode Extraction -/

/-- Nonnegative Fejer kernel `J⁻¹ * ‖∑_{m < J} eR (m t)‖^2`. -/
def fejerKernel (J : ℕ) (t : ℝ) : ℝ :=
  (J : ℝ)⁻¹ * ‖∑ m ∈ Finset.range J, eR ((m : ℝ) * t)‖ ^ 2

lemma fejerKernel_nonneg (J : ℕ) (t : ℝ) : 0 ≤ fejerKernel J t := by
  unfold fejerKernel; positivity

lemma fejerKernel_ge_of_torusDist_le {J : ℕ} (hJ : 1 ≤ J) {t : ℝ}
    (ht : torusDist t ≤ 1 / (16 * (J : ℝ))) : (J : ℝ) / 4 ≤ fejerKernel J t := by
  have hJR : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hdiff : ‖(∑ m ∈ Finset.range J, eR ((m : ℝ) * t)) - (J : ℂ)‖ ≤ (J : ℝ) / 2 := by
    have hrew : (∑ m ∈ Finset.range J, eR ((m : ℝ) * t)) - (J : ℂ) =
        ∑ m ∈ Finset.range J, (eR ((m : ℝ) * t) - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hrew]
    calc ‖∑ m ∈ Finset.range J, (eR ((m : ℝ) * t) - 1)‖
        ≤ ∑ m ∈ Finset.range J, ‖eR ((m : ℝ) * t) - 1‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.range J, (1 / 2 : ℝ) := Finset.sum_le_sum fun m hm => by
          have hmJ : (m : ℝ) ≤ (J : ℝ) := by exact_mod_cast (Finset.mem_range.mp hm).le
          have htd : torusDist ((m : ℝ) * t) ≤ 1 / 16 := by
            calc torusDist ((m : ℝ) * t) ≤ (m : ℝ) * torusDist t := torusDist_nat_mul_le m t
              _ ≤ (J : ℝ) * (1 / (16 * (J : ℝ))) := mul_le_mul hmJ ht (torusDist_nonneg t) hJR.le
              _ = 1 / 16 := by field_simp [hJR.ne']
          have hpi : Real.pi < 4 := Real.pi_lt_four
          calc ‖eR ((m : ℝ) * t) - 1‖ ≤ 2 * Real.pi * torusDist ((m : ℝ) * t) := norm_eR_sub_one_le _
            _ ≤ 2 * Real.pi * (1 / 16) := mul_le_mul_of_nonneg_left htd (by positivity)
            _ ≤ 1 / 2 := by linarith
      _ = (J : ℝ) / 2 := by simp [div_eq_mul_inv]
  have hnorm_ge : (J : ℝ) / 2 ≤ ‖∑ m ∈ Finset.range J, eR ((m : ℝ) * t)‖ := by
    have htri := norm_sub_norm_le (J : ℂ) (∑ m ∈ Finset.range J, eR ((m : ℝ) * t))
    rw [Complex.norm_natCast, norm_sub_rev] at htri
    linarith
  unfold fejerKernel
  have hsq : ((J : ℝ) / 2) ^ 2 ≤ ‖∑ m ∈ Finset.range J, eR ((m : ℝ) * t)‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hnorm_ge 2
  calc (J : ℝ) / 4 = (J : ℝ)⁻¹ * ((J : ℝ) / 2) ^ 2 := by field_simp [hJR.ne']; ring
    _ ≤ (J : ℝ)⁻¹ * ‖∑ m ∈ Finset.range J, eR ((m : ℝ) * t)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)

lemma fejerKernel_eq_sum {J : ℕ} (hJ : 1 ≤ J) (t : ℝ) :
    (fejerKernel J t : ℂ) =
      1 + ∑ j ∈ Icc 1 (J - 1),
        (((1 - (j : ℝ) / (J : ℝ)) : ℝ) : ℂ) * (eR ((j : ℝ) * t) + eR (-((j : ℝ) * t))) := by
  have hJR : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hJC : (J : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let g : ℕ → ℕ → ℂ := fun m₁ m₂ => eR (((m₁ : ℝ) - (m₂ : ℝ)) * t)
  have hsq : ((‖∑ m ∈ Finset.range J, eR ((m : ℝ) * t)‖ ^ 2 : ℝ) : ℂ) =
      ∑ m₁ ∈ Finset.range J, ∑ m₂ ∈ Finset.range J, g m₁ m₂ := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
    rw [star_eR, ← eR_add]; dsimp only [g]; congr 1; ring
  have hsplit : ∑ m₁ ∈ Finset.range J, ∑ m₂ ∈ Finset.range J, g m₁ m₂ =
      (J : ℂ) +
      (∑ j ∈ Icc 1 (J - 1), ((J - j : ℕ) : ℂ) * eR ((j : ℝ) * t)) +
      (∑ j ∈ Icc 1 (J - 1), ((J - j : ℕ) : ℂ) * eR (-((j : ℝ) * t))) := by
    have h3 : ∑ m₁ ∈ Finset.range J, ∑ m₂ ∈ Finset.range J, g m₁ m₂ =
        (∑ m₁ ∈ Finset.range J, ∑ m₂ ∈ (Finset.range J).filter (fun m₂ => m₁ = m₂), g m₁ m₂) +
        (∑ m₁ ∈ Finset.range J, ∑ m₂ ∈ (Finset.range J).filter (fun m₂ => m₂ < m₁), g m₁ m₂) +
        (∑ m₁ ∈ Finset.range J, ∑ m₂ ∈ (Finset.range J).filter (fun m₂ => m₁ < m₂), g m₁ m₂) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range J) (fun m₂ => m₁ = m₂), add_assoc]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not ((Finset.range J).filter (fun m₂ => ¬ m₁ = m₂))
        (fun m₂ => m₂ < m₁)]
      congr 1 <;> refine Finset.sum_congr (by ext m₂; simp; omega) fun _ _ => rfl
    have hdiag : ∑ m₁ ∈ Finset.range J, ∑ m₂ ∈ (Finset.range J).filter (fun m₂ => m₁ = m₂), g m₁ m₂ = (J : ℂ) := by
      calc _ = ∑ _m₁ ∈ Finset.range J, (1 : ℂ) := Finset.sum_congr rfl fun m₁ hm₁ => by
            rw [Finset.sum_eq_single m₁ (fun m₂ hm₂ hne => (hne (Finset.mem_filter.mp hm₂).2.symm).elim)
              (fun h => (h (Finset.mem_filter.mpr ⟨hm₁, rfl⟩)).elim)]
            simp [g, eR_zero]
        _ = (J : ℂ) := by simp
    have hgt : ∑ m₁ ∈ Finset.range J, ∑ m₂ ∈ (Finset.range J).filter (fun m₂ => m₂ < m₁), g m₁ m₂ =
        ∑ j ∈ Icc 1 (J - 1), ((J - j : ℕ) : ℂ) * eR ((j : ℝ) * t) := by
      have h1 : ∑ m₁ ∈ Finset.range J, ∑ m₂ ∈ (Finset.range J).filter (fun m₂ => m₂ < m₁), g m₁ m₂ =
          ∑ p ∈ (Finset.range J ×ˢ Finset.range J).filter (fun p => p.2 < p.1), g p.1 p.2 := by
        rw [Finset.sum_filter, Finset.sum_product]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
      have h2 : ∑ j ∈ Icc 1 (J - 1), ((J - j : ℕ) : ℂ) * eR ((j : ℝ) * t) =
          ∑ q ∈ (Icc 1 (J - 1)).sigma (fun j => Finset.range (J - j)), eR ((q.1 : ℝ) * t) := by
        rw [Finset.sum_sigma]; simp [Finset.sum_const, nsmul_eq_mul]
      rw [h1, h2]
      refine Finset.sum_bij (fun p _ => (⟨p.1 - p.2, p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        exact Finset.mem_sigma.mpr ⟨mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩,
          Finset.mem_range.mpr (by dsimp only; omega)⟩
      · intro p₁ hp₁ p₂ hp₂ hEq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
        exact Prod.ext (by omega) hEq.2
      · intro q hq
        rcases Finset.mem_sigma.mp hq with ⟨hq1, hq2⟩
        have hI := mem_Icc.mp hq1; have hR := Finset.mem_range.mp hq2
        exact ⟨(q.2 + q.1, q.2),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
            Finset.mem_range.mpr (by omega)⟩, by omega⟩,
          Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)⟩
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        dsimp only [g]; congr 1; rw [Nat.cast_sub hp.2.le]
    have hlt : ∑ m₁ ∈ Finset.range J, ∑ m₂ ∈ (Finset.range J).filter (fun m₂ => m₁ < m₂), g m₁ m₂ =
        ∑ j ∈ Icc 1 (J - 1), ((J - j : ℕ) : ℂ) * eR (-((j : ℝ) * t)) := by
      have hswap : ∑ m₁ ∈ Finset.range J, ∑ m₂ ∈ (Finset.range J).filter (fun m₂ => m₁ < m₂), g m₁ m₂ =
          starRingEnd ℂ (∑ m₁ ∈ Finset.range J, ∑ m₂ ∈ (Finset.range J).filter (fun m₂ => m₂ < m₁), g m₁ m₂) := by
        rw [map_sum]; simp_rw [map_sum]
        calc _ = ∑ m₁ ∈ Finset.range J, ∑ m₂ ∈ Finset.range J, if m₁ < m₂ then g m₁ m₂ else 0 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
          _ = ∑ m₂ ∈ Finset.range J, ∑ m₁ ∈ Finset.range J, if m₁ < m₂ then starRingEnd ℂ (g m₂ m₁) else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m₂ _ => Finset.sum_congr rfl fun m₁ _ => ?_
              split_ifs
              · simp only [g, star_eR]; congr 1; ring
              · rfl
          _ = _ := Finset.sum_congr rfl fun _ _ => (Finset.sum_filter _ _).symm
      rw [hswap, hgt, map_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [map_mul, Complex.conj_natCast, star_eR]
    rw [h3, hdiag, hgt, hlt]
  unfold fejerKernel
  rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, hsq, hsplit]
  rw [mul_add, mul_add, inv_mul_cancel₀ hJC, add_assoc, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun j hj => ?_
  have hjJ : j ≤ J := by have := (mem_Icc.mp hj).2; omega
  rw [← mul_add, ← mul_assoc]
  congr 1
  have hcast : ((J - j : ℕ) : ℝ) = (J : ℝ) - (j : ℝ) := Nat.cast_sub hjJ
  have hreal : (J : ℝ)⁻¹ * ((J - j : ℕ) : ℝ) = 1 - (j : ℝ) / (J : ℝ) := by
    rw [hcast]; field_simp [hJR.ne']
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, hreal]

private lemma fejer_extract_mode_aux {ι : Type*} (I G : Finset ι) (hGI : G ⊆ I) (hI : I.Nonempty)
    {J : ℕ} (hJ2 : 2 ≤ J) {α Δ : ℝ} (hα : 0 < α) (hJ_ge : 16 / α ≤ (J : ℝ))
    (p : ι → ℝ) (hGcard : α * (I.card : ℝ) ≤ (G.card : ℝ))
    (hΔ_le : Δ ≤ 1 / (16 * (J : ℝ))) (hG : ∀ x ∈ G, torusDist (p x) ≤ Δ) :
    ∃ j : ℕ, 1 ≤ j ∧ j < J ∧
      (α / 16) * (I.card : ℝ) ≤ ‖∑ x ∈ I, eR ((j : ℝ) * p x)‖ := by
  have hJ1 : 1 ≤ J := by omega
  have hJR : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ1
  have hIpos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
  have hlb : (α / 4) * (I.card : ℝ) * (J : ℝ) ≤ ∑ x ∈ I, fejerKernel J (p x) := by
    calc (α / 4) * (I.card : ℝ) * (J : ℝ)
        = (α * (I.card : ℝ)) * ((J : ℝ) / 4) := by ring
      _ ≤ (G.card : ℝ) * ((J : ℝ) / 4) := mul_le_mul_of_nonneg_right hGcard (by positivity)
      _ = ∑ _x ∈ G, ((J : ℝ) / 4) := by simp
      _ ≤ ∑ x ∈ G, fejerKernel J (p x) :=
          Finset.sum_le_sum fun x hx => fejerKernel_ge_of_torusDist_le hJ1 ((hG x hx).trans hΔ_le)
      _ ≤ ∑ x ∈ I, fejerKernel J (p x) :=
          Finset.sum_le_sum_of_subset_of_nonneg hGI (fun _ _ _ => fejerKernel_nonneg J _)
  have hexp : ((∑ x ∈ I, fejerKernel J (p x) : ℝ) : ℂ) =
      (I.card : ℂ) + ∑ j ∈ Icc 1 (J - 1),
        (((1 - (j : ℝ) / (J : ℝ)) : ℝ) : ℂ) *
          ((∑ x ∈ I, eR ((j : ℝ) * p x)) + starRingEnd ℂ (∑ x ∈ I, eR ((j : ℝ) * p x))) := by
    have hterm : ∀ x ∈ I, (fejerKernel J (p x) : ℂ) =
        1 + ∑ j ∈ Icc 1 (J - 1),
          (((1 - (j : ℝ) / (J : ℝ)) : ℝ) : ℂ) * (eR ((j : ℝ) * p x) + starRingEnd ℂ (eR ((j : ℝ) * p x))) :=
      fun x _ => by
        rw [fejerKernel_eq_sum hJ1]
        refine congrArg (1 + ·) (Finset.sum_congr rfl fun j _ => ?_)
        rw [star_eR]
    calc ((∑ x ∈ I, fejerKernel J (p x) : ℝ) : ℂ)
        = ∑ x ∈ I, (fejerKernel J (p x) : ℂ) := Complex.ofReal_sum I _
      _ = ∑ x ∈ I, (1 + ∑ j ∈ Icc 1 (J - 1),
            (((1 - (j : ℝ) / (J : ℝ)) : ℝ) : ℂ) * (eR ((j : ℝ) * p x) + starRingEnd ℂ (eR ((j : ℝ) * p x)))) :=
          Finset.sum_congr rfl hterm
      _ = (I.card : ℂ) + ∑ j ∈ Icc 1 (J - 1), ∑ x ∈ I,
            (((1 - (j : ℝ) / (J : ℝ)) : ℝ) : ℂ) * (eR ((j : ℝ) * p x) + starRingEnd ℂ (eR ((j : ℝ) * p x))) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_comm]
      _ = _ := by
          refine congrArg ((I.card : ℂ) + ·) (Finset.sum_congr rfl fun j _ => ?_)
          rw [← Finset.mul_sum, Finset.sum_add_distrib, map_sum]
  have hub : ∑ x ∈ I, fejerKernel J (p x) ≤
      (I.card : ℝ) + 2 * ∑ j ∈ Icc 1 (J - 1), ‖∑ x ∈ I, eR ((j : ℝ) * p x)‖ := by
    have hnn : 0 ≤ ∑ x ∈ I, fejerKernel J (p x) := Finset.sum_nonneg fun _ _ => fejerKernel_nonneg J _
    rw [← abs_of_nonneg hnn, ← Real.norm_eq_abs, ← Complex.norm_real, hexp]
    calc ‖(I.card : ℂ) + _‖
        ≤ ‖(I.card : ℂ)‖ + ‖∑ j ∈ Icc 1 (J - 1), _‖ := norm_add_le _ _
      _ ≤ (I.card : ℝ) + ∑ j ∈ Icc 1 (J - 1),
            ‖(((1 - (j : ℝ) / (J : ℝ)) : ℝ) : ℂ) *
              ((∑ x ∈ I, eR ((j : ℝ) * p x)) + starRingEnd ℂ (∑ x ∈ I, eR ((j : ℝ) * p x)))‖ := by
          rw [Complex.norm_natCast]; exact add_le_add le_rfl (norm_sum_le _ _)
      _ ≤ (I.card : ℝ) + ∑ j ∈ Icc 1 (J - 1), (2 * ‖∑ x ∈ I, eR ((j : ℝ) * p x)‖) := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun j hj => ?_)
          have hjI := mem_Icc.mp hj
          have hwt0 : 0 ≤ 1 - (j : ℝ) / (J : ℝ) := by
            rw [sub_nonneg, div_le_one hJR]; exact_mod_cast (by omega : j ≤ J)
          have hwt1 : 1 - (j : ℝ) / (J : ℝ) ≤ 1 := by linarith [show (0 : ℝ) ≤ (j : ℝ) / (J : ℝ) by positivity]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwt0]
          have h2 : ‖(∑ x ∈ I, eR ((j : ℝ) * p x)) + starRingEnd ℂ (∑ x ∈ I, eR ((j : ℝ) * p x))‖ ≤
              2 * ‖∑ x ∈ I, eR ((j : ℝ) * p x)‖ := by
            calc _ ≤ ‖∑ x ∈ I, eR ((j : ℝ) * p x)‖ + ‖starRingEnd ℂ (∑ x ∈ I, eR ((j : ℝ) * p x))‖ :=
                  norm_add_le _ _
              _ = 2 * ‖∑ x ∈ I, eR ((j : ℝ) * p x)‖ := by rw [starRingEnd_apply, norm_star]; ring
          exact (mul_le_mul hwt1 h2 (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
      _ = (I.card : ℝ) + 2 * ∑ j ∈ Icc 1 (J - 1), ‖∑ x ∈ I, eR ((j : ℝ) * p x)‖ := by
          rw [← Finset.mul_sum]
  have hsum_lb : (α / 16) * (I.card : ℝ) * (J : ℝ) ≤ ∑ j ∈ Icc 1 (J - 1), ‖∑ x ∈ I, eR ((j : ℝ) * p x)‖ := by
    have hI_le : (I.card : ℝ) ≤ (α / 16) * (I.card : ℝ) * (J : ℝ) := by
      have h1 : (1 : ℝ) ≤ (α / 16) * (J : ℝ) := by
        have := (div_le_iff₀ hα).mp hJ_ge; linarith
      nlinarith
    linarith
  by_contra hno; push Not at hno
  have hne : (Icc 1 (J - 1)).Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hlt : ∑ j ∈ Icc 1 (J - 1), ‖∑ x ∈ I, eR ((j : ℝ) * p x)‖ <
      (α / 16) * (I.card : ℝ) * (J : ℝ) := by
    have hcard_le : ((Icc 1 (J - 1)).card : ℝ) ≤ (J : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : J - 1 + 1 - 1 ≤ J)
    calc ∑ j ∈ Icc 1 (J - 1), ‖∑ x ∈ I, eR ((j : ℝ) * p x)‖
        < ∑ _j ∈ Icc 1 (J - 1), ((α / 16) * (I.card : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty hne fun j hj =>
            hno j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)
      _ = ((Icc 1 (J - 1)).card : ℝ) * ((α / 16) * (I.card : ℝ)) := by simp
      _ ≤ (J : ℝ) * ((α / 16) * (I.card : ℝ)) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (α / 16) * (I.card : ℝ) * (J : ℝ) := by ring
  linarith

/-- Fejer mode extraction: if `torusDist (p x) ≤ Δ` on a subset `G ⊆ I` of density `≥ α`,
with `16 * ⌈16 / α⌉₊ * Δ ≤ 1`, then some harmonic `1 ≤ j < ⌈16 / α⌉₊` satisfies
`‖∑ x ∈ I, eR (j * p x)‖ ≥ (α / 16) * |I|`. -/
theorem fejer_extract_mode {ι : Type*} (I G : Finset ι) (hGI : G ⊆ I) (hI : I.Nonempty)
    {α Δ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (p : ι → ℝ)
    (hGcard : α * (I.card : ℝ) ≤ (G.card : ℝ))
    (hsmall : 16 * ((⌈16 / α⌉₊ : ℕ) : ℝ) * Δ ≤ 1)
    (hG : ∀ x ∈ G, torusDist (p x) ≤ Δ) :
    ∃ j : ℕ, 1 ≤ j ∧ j < ⌈16 / α⌉₊ ∧ (j : ℝ) ≤ 17 / α ∧
      (α / 16) * (I.card : ℝ) ≤ ‖∑ x ∈ I, eR ((j : ℝ) * p x)‖ := by
  have h16α : (16 : ℝ) ≤ 16 / α := (le_div_iff₀ hα).mpr (by nlinarith)
  have hJ_ge : 16 / α ≤ ((⌈16 / α⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hJ_le : ((⌈16 / α⌉₊ : ℕ) : ℝ) ≤ 17 / α := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 16 / α by positivity)
    have h1 : (1 : ℝ) ≤ 1 / α := (one_le_div hα).mpr hα1
    linarith [show (17 : ℝ) / α = 16 / α + 1 / α by ring]
  have hJ2 : 2 ≤ ⌈16 / α⌉₊ := by exact_mod_cast (by linarith : (2 : ℝ) ≤ ((⌈16 / α⌉₊ : ℕ) : ℝ))
  have hΔ_le : Δ ≤ 1 / (16 * ((⌈16 / α⌉₊ : ℕ) : ℝ)) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨j, hj1, hj_lt, hsum⟩ := fejer_extract_mode_aux I G hGI hI hJ2 hα hJ_ge p hGcard hΔ_le hG
  exact ⟨j, hj1, hj_lt, (by exact_mod_cast hj_lt.le : (j : ℝ) ≤ ((⌈16 / α⌉₊ : ℕ) : ℝ)).trans hJ_le, hsum⟩

/-! ## 1D Linear and Quadratic Torus-Distance Bootstraps -/

/-- 1D Linear Bootstrap: if `torusDist (m * θ + γ) ≤ Δ` on `≥ α * L` integers `m ∈ Icc a b`
(length `L = (b + 1 - a).toNat ≥ 42 / α^2`), with `16 * ⌈16 / α⌉₊ * Δ ≤ 1`, then
`∃ 1 ≤ j ≤ 17 / α` with `torusDist (j * θ) ≤ 1500 * Δ / (α^3 * L)`. -/
theorem linear_torusDist_bootstrap {a b : ℤ} (hab : a ≤ b) (G : Finset ℤ) (hGI : G ⊆ Icc a b)
    {α θ γ Δ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hΔ : 0 ≤ Δ)
    (hGcard : α * ((Icc a b).card : ℝ) ≤ (G.card : ℝ))
    (hsmall : 16 * ((⌈16 / α⌉₊ : ℕ) : ℝ) * Δ ≤ 1)
    (hL_big : 42 / α ^ 2 ≤ ((Icc a b).card : ℝ))
    (hG : ∀ m ∈ G, torusDist ((m : ℝ) * θ + γ) ≤ Δ) :
    ∃ j : ℕ, 1 ≤ j ∧ (j : ℝ) ≤ 17 / α ∧
      torusDist ((j : ℝ) * θ) ≤ 1500 * Δ / (α ^ 3 * ((Icc a b).card : ℝ)) := by
  set L : ℕ := (Icc a b).card
  have hIne : (Icc a b).Nonempty := ⟨a, mem_Icc.mpr ⟨le_rfl, hab⟩⟩
  have hLpos : 1 ≤ L := hIne.card_pos
  have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
  have hL_eq : (L : ℤ) = b + 1 - a := by
    dsimp only [L]; rw [Int.card_Icc]; omega
  obtain ⟨j, hj1, _, hj_le, hsum_j⟩ :=
    fejer_extract_mode (Icc a b) G hGI hIne hα hα1 (fun m => (m : ℝ) * θ + γ) hGcard hsmall hG
  have hnorm_eq : ‖∑ m ∈ Icc a b, eR ((j : ℝ) * ((m : ℝ) * θ + γ))‖ =
      ‖∑ k ∈ Icc 1 L, eR (((j : ℝ) * θ) * (k : ℝ) + ((j : ℝ) * (((a : ℝ) - 1) * θ + γ)))‖ := by
    have hbij : ∑ m ∈ Icc a b, eR ((j : ℝ) * ((m : ℝ) * θ + γ)) =
        ∑ k ∈ Icc 1 L, eR (((j : ℝ) * θ) * (k : ℝ) + ((j : ℝ) * (((a : ℝ) - 1) * θ + γ))) := by
      refine Finset.sum_nbij (fun m : ℤ => (m - a + 1).toNat)
        (fun m hm => mem_Icc.mpr (by have := mem_Icc.mp hm; omega))
        (fun m₁ hm₁ m₂ hm₂ hEq => by
          dsimp only at hEq; have := mem_Icc.mp hm₁; have := mem_Icc.mp hm₂; omega)
        (fun k hk => ⟨a + (k : ℤ) - 1, mem_Icc.mpr (by have := mem_Icc.mp hk; omega),
          by dsimp only; have := mem_Icc.mp hk; omega⟩)
        (fun m hm => by
          have hma := (mem_Icc.mp hm).1
          have hcast : (((m - a + 1).toNat : ℕ) : ℝ) = (m : ℝ) - (a : ℝ) + 1 := by
            have hz : (((m - a + 1).toNat : ℕ) : ℤ) = m - a + 1 := Int.toNat_of_nonneg (by omega)
            exact_mod_cast hz
          rw [hcast]; congr 1; ring)
    rw [hbij]
  have htd_coarse : torusDist ((j : ℝ) * θ) ≤ 8 / (α * (L : ℝ)) := by
    have hwb := norm_sum_eR_linear_Icc_le 1 L ((j : ℝ) * θ) ((j : ℝ) * (((a : ℝ) - 1) * θ + γ))
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hwb
    rw [hnorm_eq] at hsum_j
    by_cases h0 : torusDist ((j : ℝ) * θ) = 0
    · rw [h0]; positivity
    · have hpos : 0 < torusDist ((j : ℝ) * θ) := lt_of_le_of_ne (torusDist_nonneg _) (Ne.symm h0)
      have hinv := weylLinearBound_le_inv (M := (L : ℝ)) hpos
      have hcomb : (α / 16) * (L : ℝ) ≤ 1 / (2 * torusDist ((j : ℝ) * θ)) :=
        hsum_j.trans (hwb.trans hinv)
      have hmul : (α / 16) * (L : ℝ) * (2 * torusDist ((j : ℝ) * θ)) ≤ 1 :=
        (le_div_iff₀ (by positivity)).mp hcomb
      rw [le_div_iff₀ (mul_pos hα hLR)]; linarith
  set β : ℝ := (j : ℝ) * θ - (round ((j : ℝ) * θ) : ℝ)
  have hβ_abs : |β| ≤ 8 / (α * (L : ℝ)) := htd_coarse
  set γ' : ℝ := (j : ℝ) * ((a : ℝ) * θ + γ) - (round ((j : ℝ) * ((a : ℝ) * θ + γ)) : ℝ)
  have hγ'_abs : |γ'| ≤ 1 / 2 := abs_sub_round _
  set K_int : ℕ := ⌈8 / α⌉₊ + 1
  set Kbox : Finset ℤ := Icc (-(K_int : ℤ)) (K_int : ℤ)
  have hKbox_card : (Kbox.card : ℝ) ≤ 21 / α := by
    have hcard : Kbox.card = 2 * K_int + 1 := by
      dsimp only [Kbox]; rw [Int.card_Icc]; omega
    have hceil : (⌈8 / α⌉₊ : ℝ) < 8 / α + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1α : (1 : ℝ) ≤ 1 / α := (one_le_div hα).mpr hα1
    rw [hcard]; dsimp only [K_int]; push_cast
    have h21 : (21 : ℝ) / α = 2 * (8 / α) + 5 * (1 / α) := by ring
    linarith
  let f_rd : ℤ → ℤ := fun m => round (((m - a : ℤ) : ℝ) * β + γ')
  have hmaps : ∀ m ∈ G, f_rd m ∈ Kbox := by
    intro m hm
    have hmI := mem_Icc.mp (hGI hm)
    have hma_nn : 0 ≤ ((m - a : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ m - a)
    have hma_le : ((m - a : ℤ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : m - a ≤ L)
    have hval_le : |((m - a : ℤ) : ℝ) * β + γ'| ≤ 8 / α + 1 / 2 := by
      calc |((m - a : ℤ) : ℝ) * β + γ'|
          ≤ |((m - a : ℤ) : ℝ) * β| + |γ'| := abs_add_le _ _
        _ = ((m - a : ℤ) : ℝ) * |β| + |γ'| := by rw [abs_mul, abs_of_nonneg hma_nn]
        _ ≤ (L : ℝ) * (8 / (α * (L : ℝ))) + 1 / 2 := by
            exact add_le_add (mul_le_mul hma_le hβ_abs (abs_nonneg _) hLR.le) hγ'_abs
        _ = 8 / α + 1 / 2 := by field_simp [hLR.ne']
    have hrd_le : |(f_rd m : ℝ)| ≤ (K_int : ℝ) := by
      have h1 : |(f_rd m : ℝ)| ≤ |((m - a : ℤ) : ℝ) * β + γ'| +
          |(((m - a : ℤ) : ℝ) * β + γ') - (f_rd m : ℝ)| := by
        have := abs_sub (((m - a : ℤ) : ℝ) * β + γ') (f_rd m : ℝ)
        have htri := abs_add_le (((m - a : ℤ) : ℝ) * β + γ')
          ((f_rd m : ℝ) - (((m - a : ℤ) : ℝ) * β + γ'))
        rw [add_sub_cancel, abs_sub_comm] at htri; exact htri
      have h2 : |(((m - a : ℤ) : ℝ) * β + γ') - (f_rd m : ℝ)| ≤ 1 / 2 := abs_sub_round _
      have h3 : 8 / α ≤ (⌈8 / α⌉₊ : ℝ) := Nat.le_ceil _
      dsimp only [K_int]; push_cast; linarith
    rcases abs_le.mp hrd_le with ⟨hlo, hhi⟩
    exact mem_Icc.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  have hKbox_pos : (0 : ℝ) < (Kbox.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  have hex_k : ∃ k ∈ Kbox, (α ^ 2 / 21) * (L : ℝ) ≤ ((G.filter (fun m => f_rd m = k)).card : ℝ) := by
    by_contra hno; push Not at hno
    have hsum_card : (G.card : ℝ) = ∑ k ∈ Kbox, ((G.filter (fun m => f_rd m = k)).card : ℝ) := by
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise hmaps)
    have hlt : (G.card : ℝ) < α * (L : ℝ) := by
      rw [hsum_card]
      calc ∑ k ∈ Kbox, ((G.filter (fun m => f_rd m = k)).card : ℝ)
          < ∑ _k ∈ Kbox, ((α ^ 2 / 21) * (L : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty ⟨0, mem_Icc.mpr ⟨by omega, by omega⟩⟩ hno
        _ = (Kbox.card : ℝ) * ((α ^ 2 / 21) * (L : ℝ)) := by simp
        _ ≤ (21 / α) * ((α ^ 2 / 21) * (L : ℝ)) := mul_le_mul_of_nonneg_right hKbox_card (by positivity)
        _ = α * (L : ℝ) := by field_simp [hα.ne']
    linarith
  obtain ⟨k, _, hk_card⟩ := hex_k
  set F : Finset ℤ := G.filter (fun m => f_rd m = k)
  have hF_ge2 : (2 : ℝ) ≤ (F.card : ℝ) := by
    have h1 : (42 : ℝ) ≤ (L : ℝ) * α ^ 2 := (div_le_iff₀ (sq_pos_of_pos hα)).mp hL_big
    nlinarith
  have hFne : F.Nonempty := Finset.card_pos.mp (by exact_mod_cast (by linarith : (0 : ℝ) < (F.card : ℝ)))
  set m_min : ℤ := F.min' hFne
  set m_max : ℤ := F.max' hFne
  have hmin_mem : m_min ∈ F := Finset.min'_mem F hFne
  have hmax_mem : m_max ∈ F := Finset.max'_mem F hFne
  have hF_sub : F ⊆ Icc m_min m_max := fun m hm =>
    mem_Icc.mpr ⟨Finset.min'_le F m hm, Finset.le_max' F m hm⟩
  have hgap : (α ^ 2 / 42) * (L : ℝ) ≤ ((m_max - m_min : ℤ) : ℝ) := by
    have hcard_le : F.card ≤ (Icc m_min m_max).card := Finset.card_le_card hF_sub
    have hle : m_min ≤ m_max := Finset.min'_le F m_max hmax_mem
    have hIcc_card : ((Icc m_min m_max).card : ℝ) = ((m_max - m_min : ℤ) : ℝ) + 1 := by
      rw [Int.card_Icc]; have hz : (((m_max + 1 - m_min).toNat : ℕ) : ℤ) = m_max - m_min + 1 := by omega
      exact_mod_cast hz
    have h1 : (F.card : ℝ) ≤ ((m_max - m_min : ℤ) : ℝ) + 1 := by
      rw [← hIcc_card]; exact_mod_cast hcard_le
    linarith
  have hclose : ∀ m ∈ F, |(((m - a : ℤ) : ℝ) * β + γ') - (k : ℝ)| ≤ (j : ℝ) * Δ := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmG, hfrd⟩
    rw [← hfrd]
    have htd_eq : torusDist (((m - a : ℤ) : ℝ) * β + γ') = torusDist ((j : ℝ) * ((m : ℝ) * θ + γ)) := by
      have heq : ((m - a : ℤ) : ℝ) * β + γ' = (j : ℝ) * ((m : ℝ) * θ + γ) -
          (((m - a) * round ((j : ℝ) * θ) + round ((j : ℝ) * ((a : ℝ) * θ + γ)) : ℤ) : ℝ) := by
        dsimp only [β, γ']; push_cast; ring
      rw [heq, torusDist_sub_int]
    change torusDist (((m - a : ℤ) : ℝ) * β + γ') ≤ (j : ℝ) * Δ
    rw [htd_eq]
    exact (torusDist_nat_mul_le j _).trans (mul_le_mul_of_nonneg_left (hG m hmG) (Nat.cast_nonneg j))
  have hdiff_β : ((m_max - m_min : ℤ) : ℝ) * |β| ≤ 2 * (j : ℝ) * Δ := by
    have h1 := hclose m_max hmax_mem
    have h2 := hclose m_min hmin_mem
    have htri : |(((m_max - a : ℤ) : ℝ) * β + γ' - (k : ℝ)) -
        (((m_min - a : ℤ) : ℝ) * β + γ' - (k : ℝ))| ≤ 2 * (j : ℝ) * Δ := by
      have := abs_sub (((m_max - a : ℤ) : ℝ) * β + γ' - (k : ℝ))
        (((m_min - a : ℤ) : ℝ) * β + γ' - (k : ℝ))
      linarith
    have hrew : (((m_max - a : ℤ) : ℝ) * β + γ' - (k : ℝ)) -
        (((m_min - a : ℤ) : ℝ) * β + γ' - (k : ℝ)) = ((m_max - m_min : ℤ) : ℝ) * β := by
      push_cast; ring
    rw [hrew, abs_mul, abs_of_nonneg (by linarith [show (0 : ℝ) < (α ^ 2 / 42) * (L : ℝ) by positivity])] at htri
    exact htri
  refine ⟨j, hj1, hj_le, ?_⟩
  change |β| ≤ 1500 * Δ / (α ^ 3 * (L : ℝ))
  have h1 : (α ^ 2 / 42) * (L : ℝ) * |β| ≤ 2 * (17 / α) * Δ := by
    calc (α ^ 2 / 42) * (L : ℝ) * |β|
        ≤ ((m_max - m_min : ℤ) : ℝ) * |β| := mul_le_mul_of_nonneg_right hgap (abs_nonneg β)
      _ ≤ 2 * (j : ℝ) * Δ := hdiff_β
      _ ≤ 2 * (17 / α) * Δ := by gcongr
  rw [le_div_iff₀ (by positivity)]
  have h2 : (α ^ 2 * (L : ℝ)) * |β| ≤ 42 * (2 * (17 / α) * Δ) := by linarith
  have h3 : α * ((α ^ 2 * (L : ℝ)) * |β|) ≤ α * (42 * (2 * (17 / α) * Δ)) :=
    mul_le_mul_of_nonneg_left h2 hα.le
  have h4 : α * (42 * (2 * (17 / α) * Δ)) = 1428 * Δ := by field_simp [hα.ne']; ring
  have h5 : α * ((α ^ 2 * (L : ℝ)) * |β|) = |β| * (α ^ 3 * (L : ℝ)) := by ring
  linarith

/-- 1D Quadratic Major-Arc Extraction: if `torusDist (θ m^2 + β₁ m + β₀) ≤ Δ` on `≥ α * L`
integers `m ∈ Icc 1 L`, with `16 * ⌈16 / α⌉₊ * Δ ≤ 1`, then `∃ 1 ≤ Q ≤ 1500000000 / α^5`
such that `torusDist (Q * θ) ≤ 90000000 / (α^4 * L^2)`. -/
theorem quad_torusDist_major_arc {L : ℕ} (hL : 1 ≤ L) (G : Finset ℕ) (hGI : G ⊆ Icc 1 L)
    {α θ β₁ β₀ Δ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hGcard : α * (L : ℝ) ≤ (G.card : ℝ))
    (hsmall : 16 * ((⌈16 / α⌉₊ : ℕ) : ℝ) * Δ ≤ 1)
    (hG : ∀ m ∈ G, torusDist (θ * (m : ℝ) ^ 2 + β₁ * (m : ℝ) + β₀) ≤ Δ) :
    ∃ Q : ℕ, 1 ≤ Q ∧ (Q : ℝ) ≤ 1500000000 / α ^ 5 ∧
      torusDist ((Q : ℝ) * θ) ≤ 90000000 / (α ^ 4 * (L : ℝ) ^ 2) := by
  have hIcard : ((Icc 1 L).card : ℝ) = (L : ℝ) := by simp
  have hIne : (Icc 1 L).Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, hL⟩⟩
  obtain ⟨j, hj1, _, hj_le, hsum_j⟩ := fejer_extract_mode (Icc 1 L) G hGI hIne hα hα1
    (fun m => θ * (m : ℝ) ^ 2 + β₁ * (m : ℝ) + β₀) (hIcard.symm ▸ hGcard) hsmall hG
  rw [hIcard] at hsum_j
  have hpull : ‖∑ m ∈ Icc 1 L, eR ((j : ℝ) * (θ * (m : ℝ) ^ 2 + β₁ * (m : ℝ) + β₀))‖ =
      ‖∑ m ∈ Icc 1 L, eR (((j : ℝ) * θ) * (m : ℝ) ^ 2 + ((j : ℝ) * β₁) * (m : ℝ))‖ := by
    have h1 : ∑ m ∈ Icc 1 L, eR ((j : ℝ) * (θ * (m : ℝ) ^ 2 + β₁ * (m : ℝ) + β₀)) =
        eR ((j : ℝ) * β₀) * ∑ m ∈ Icc 1 L, eR (((j : ℝ) * θ) * (m : ℝ) ^ 2 + ((j : ℝ) * β₁) * (m : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      rw [← eR_add]; congr 1; ring
    rw [h1, norm_mul, norm_eR, one_mul]
  rw [hpull] at hsum_j
  obtain ⟨q', hq'1, hq'_le, htd_le⟩ := quad_phase_major_arc hL (by positivity : 0 < α / 16) hsum_j
  refine ⟨q' * j, by nlinarith, ?_, ?_⟩
  · push_cast
    calc (q' : ℝ) * (j : ℝ)
        ≤ (1280 / (α / 16) ^ 4) * (17 / α) := mul_le_mul hq'_le hj_le (Nat.cast_nonneg j) (by positivity)
      _ = 1280 * 17 * 16 ^ 4 / α ^ 5 := by field_simp [hα.ne']
      _ ≤ 1500000000 / α ^ 5 := div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hα.le 5)
  · have heq : ((q' * j : ℕ) : ℝ) * θ = (q' : ℝ) * ((j : ℝ) * θ) := by push_cast; ring
    rw [heq]
    calc torusDist ((q' : ℝ) * ((j : ℝ) * θ))
        ≤ 1280 / ((α / 16) ^ 4 * (L : ℝ) ^ 2) := htd_le
      _ = 1280 * 16 ^ 4 / (α ^ 4 * (L : ℝ) ^ 2) := by
          have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hα.ne', hLne]
      _ ≤ 90000000 / (α ^ 4 * (L : ℝ) ^ 2) := div_le_div_of_nonneg_right (by norm_num) (by positivity)

end

end MrtTt2018

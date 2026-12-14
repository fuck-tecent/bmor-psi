import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.EntropyFunctionalEqPrep

/-!
# Prime-Power Tails, Coprime Dyadic Sums, and Reindexing for Tao-Teravainen (2018)

Pure-Mathlib helper lemmas (importing EntropyFunctionalEqPrep, no Main):
- Non-prime prime-power tails on dyadic intervals,
- Coprime dyadic weight sums and inverse-square prime tails,
- Exact reindexing `a = p * a'` on `(2^m₁, 2^m₂]`.
-/

namespace MrtTt2018

open scoped BigOperators
open Finset Real Tao2016Chowla

noncomputable section
/-! ### Section 3: Non-prime tails, coprime dyadic sums, and `a = p * a'` reindexing -/

lemma sum_vonMangoldt_nonprime_uWeight_dyadic {m : ℕ} (hm : 2 ≤ m)
    (f : ℕ → ℝ) (hf : ∀ a, |f a| ≤ 2) :
    |∑ a ∈ Finset.Ioc (2 ^ m) (2 ^ (m + 1)), ArithmeticFunction.vonMangoldt a * f a * uWeight a -
      ∑ p ∈ dyadicPrimes m, (1 / (p : ℝ)) * f p| ≤
      2 * (((Nat.sqrt (2 ^ (m + 1)) : ℝ) + 1) * ((m : ℝ) + 2)) / ((2 ^ m : ℕ) : ℝ) := by
  have h2m_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  let Snp := (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter (fun a => ¬ a.Prime ∧ IsPrimePow a)
  have hsplit :
      ∑ a ∈ Finset.Ioc (2 ^ m) (2 ^ (m + 1)), ArithmeticFunction.vonMangoldt a * f a * uWeight a -
        ∑ p ∈ dyadicPrimes m, (1 / (p : ℝ)) * f p =
      ∑ a ∈ Snp, ArithmeticFunction.vonMangoldt a * f a * uWeight a := by
    have hunion : Finset.Ioc (2 ^ m) (2 ^ (m + 1)) =
        dyadicPrimes m ∪ (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter (fun a => ¬ a.Prime) := by
      ext a; simp only [dyadicPrimes, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint (dyadicPrimes m)
        ((Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter (fun a => ¬ a.Prime)) := by
      rw [Finset.disjoint_left]; intro a h1 h2
      exact (Finset.mem_filter.mp h2).2 (mem_dyadicPrimes.mp h1).2.2
    rw [hunion, Finset.sum_union hdisj]
    have hpr_eq : ∑ p ∈ dyadicPrimes m, ArithmeticFunction.vonMangoldt p * f p * uWeight p =
        ∑ p ∈ dyadicPrimes m, (1 / (p : ℝ)) * f p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpr := (mem_dyadicPrimes.mp hp).2.2
      have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
      have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hpr.ne_zero
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]; unfold uWeight
      field_simp [hp_ne, hlogp]
    rw [hpr_eq, add_sub_cancel_left]
    symm
    refine Finset.sum_subset
      (fun a ha => by simp only [Snp, Finset.mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.1⟩)
      (fun a ha hnot => by
        simp only [Finset.mem_filter] at ha
        simp only [Snp, Finset.mem_filter, not_and] at hnot
        rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (fun hpp => hnot ha.1 ha.2 hpp),
          zero_mul, zero_mul])
  rw [hsplit]
  have hcard : Snp.card ≤ (Nat.sqrt (2 ^ (m + 1)) + 1) * (m + 2) := by
    let T := (Finset.range (Nat.sqrt (2 ^ (m + 1)) + 1)) ×ˢ (Finset.range (m + 2))
    have hinj : Snp ⊆ T.image (fun pk : ℕ × ℕ => pk.1 ^ pk.2) := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨hI, hnp, hpp⟩
      rcases Finset.mem_Ioc.mp hI with ⟨_, ha_hi⟩
      obtain ⟨p, k, hp_irr, hk, rfl⟩ := (isPrimePow_nat_iff a).mp hpp
      have hp : p.Prime := Nat.prime_iff.mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr)
      have hk2 : 2 ≤ k := by
        by_contra hlt; have hk1 : k = 1 := by omega
        subst hk1; rw [pow_one] at hnp; exact hnp hp
      have hp_le : p ≤ Nat.sqrt (2 ^ (m + 1)) := Nat.le_sqrt.mpr (by
        have h1 : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
        rw [sq] at h1; exact h1.trans ha_hi)
      have hk_le : k ≤ m + 1 := by
        have h2k : 2 ^ k ≤ 2 ^ (m + 1) := (Nat.pow_le_pow_left hp.two_le k).trans ha_hi
        exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2k
      exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, rfl⟩
    calc
      Snp.card ≤ (T.image (fun pk : ℕ × ℕ => pk.1 ^ pk.2)).card := Finset.card_le_card hinj
      _ ≤ T.card := Finset.card_image_le
      _ = (Nat.sqrt (2 ^ (m + 1)) + 1) * (m + 2) := by simp [T, Finset.card_product]
  calc
    |∑ a ∈ Snp, ArithmeticFunction.vonMangoldt a * f a * uWeight a|
      ≤ ∑ a ∈ Snp, |ArithmeticFunction.vonMangoldt a * f a * uWeight a| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ Snp, (2 / ((2 ^ m : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have hlo : 2 ^ m < a := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1).1
        have ha2 : 2 ≤ a := by have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hm; omega
        have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
        have hlog_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
        rw [abs_mul, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          abs_of_nonneg (uWeight_nonneg ha2)]
        have hlu : ArithmeticFunction.vonMangoldt a * uWeight a ≤ 1 / ((2 ^ m : ℕ) : ℝ) := by
          unfold uWeight
          have h1 : ArithmeticFunction.vonMangoldt a * (1 / ((a : ℝ) * Real.log (a : ℝ))) ≤
              Real.log (a : ℝ) * (1 / ((a : ℝ) * Real.log (a : ℝ))) :=
            mul_le_mul_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (by positivity)
          have h2 : Real.log (a : ℝ) * (1 / ((a : ℝ) * Real.log (a : ℝ))) = 1 / (a : ℝ) := by
            field_simp [ha_pos.ne', hlog_pos.ne']
          have h3 : 1 / (a : ℝ) ≤ 1 / ((2 ^ m : ℕ) : ℝ) :=
            one_div_le_one_div_of_le h2m_pos (by exact_mod_cast hlo.le)
          linarith
        have h2 : ArithmeticFunction.vonMangoldt a * |f a| * uWeight a =
            (ArithmeticFunction.vonMangoldt a * uWeight a) * |f a| := by ring
        rw [h2]
        have h3 : (ArithmeticFunction.vonMangoldt a * uWeight a) * |f a| ≤
            (1 / ((2 ^ m : ℕ) : ℝ)) * 2 :=
          mul_le_mul hlu (hf a) (abs_nonneg _) (by positivity)
        have h4 : (1 / ((2 ^ m : ℕ) : ℝ)) * 2 = 2 / ((2 ^ m : ℕ) : ℝ) := by ring
        linarith
    _ = (Snp.card : ℝ) * (2 / ((2 ^ m : ℕ) : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((Nat.sqrt (2 ^ (m + 1)) + 1) * (m + 2) : ℕ) : ℝ) * (2 / ((2 ^ m : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = 2 * (((Nat.sqrt (2 ^ (m + 1)) : ℝ) + 1) * ((m : ℝ) + 2)) / ((2 ^ m : ℕ) : ℝ) := by
        push_cast; ring

lemma coprime_dvd_dyadic_uWeight_sum_le {W d m : ℕ} (hW : 1 ≤ W) (hd : 1 ≤ d)
    (hcop : Nat.Coprime d W) (hm : 2 ≤ m)
    (hMbig : W * (W + 1) * d ≤ Nat.totient W * 2 ^ m) :
    ∑ a ∈ (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter (fun a => Nat.Coprime a W ∧ d ∣ a),
      ((W : ℝ) / (Nat.totient W : ℝ)) * uWeight a ≤ 4 / ((m : ℝ) * (d : ℝ)) := by
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
  have hφ_pos : (0 : ℝ) < (Nat.totient W : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h2m_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  have h2succ : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  have hcard_le :
      (((Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter (fun a => Nat.Coprime a W ∧ d ∣ a)).card : ℝ) ≤
        2 * ((Nat.totient W : ℝ) / (W : ℝ)) * (((2 ^ m : ℕ) : ℝ) / (d : ℝ)) := by
    rw [h2succ]
    have h1 := (abs_le.mp (card_Ioc_coprime_dvd_approx W d (2 ^ m) hW hd hcop)).2
    have hbig : ((W : ℝ) + 1) ≤ ((Nat.totient W : ℝ) / (W : ℝ)) * (((2 ^ m : ℕ) : ℝ) / (d : ℝ)) := by
      have hR : (W : ℝ) * ((W : ℝ) + 1) * (d : ℝ) ≤ (Nat.totient W : ℝ) * ((2 ^ m : ℕ) : ℝ) := by
        exact_mod_cast hMbig
      rw [div_mul_div_comm, le_div_iff₀ (mul_pos hW_pos hd_pos)]
      nlinarith
    linarith
  calc
    ∑ a ∈ (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter (fun a => Nat.Coprime a W ∧ d ∣ a),
        ((W : ℝ) / (Nat.totient W : ℝ)) * uWeight a
      ≤ ∑ _a ∈ (Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter (fun a => Nat.Coprime a W ∧ d ∣ a),
          (((W : ℝ) / (Nat.totient W : ℝ)) * (2 / ((m : ℝ) * ((2 ^ m : ℕ) : ℝ)))) :=
        Finset.sum_le_sum fun a ha =>
          mul_le_mul_of_nonneg_left (uWeight_le_dyadic hm (Finset.mem_filter.mp ha).1) (by positivity)
    _ = (((Finset.Ioc (2 ^ m) (2 ^ (m + 1))).filter (fun a => Nat.Coprime a W ∧ d ∣ a)).card : ℝ) *
          (((W : ℝ) / (Nat.totient W : ℝ)) * (2 / ((m : ℝ) * ((2 ^ m : ℕ) : ℝ)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * ((Nat.totient W : ℝ) / (W : ℝ)) * (((2 ^ m : ℕ) : ℝ) / (d : ℝ))) *
          (((W : ℝ) / (Nat.totient W : ℝ)) * (2 / ((m : ℝ) * ((2 ^ m : ℕ) : ℝ)))) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = 4 / ((m : ℝ) * (d : ℝ)) := by field_simp [hW_pos.ne', hφ_pos.ne', hm_pos.ne', hd_pos.ne', h2m_pos.ne']; ring

lemma sum_inv_sq_dyadic_le {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm : m₁ ≤ m₂) :
    ∑ p ∈ (Finset.Ico m₁ m₂).biUnion dyadicPrimes, (1 : ℝ) / ((p : ℝ) ^ 2) ≤
      2 / ((2 ^ m₁ : ℕ) : ℝ) := by
  have hsub : (Finset.Ico m₁ m₂).biUnion dyadicPrimes ⊆ Finset.Ioc (2 ^ m₁) (2 ^ m₂) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨m, hmI, hpm⟩
    rcases Finset.mem_Ico.mp hmI with ⟨hlo, hhi⟩
    rcases mem_dyadicPrimes.mp hpm with ⟨hp1, hp2, _⟩
    have h1 : 2 ^ m₁ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hlo
    have h2 : 2 ^ (m + 1) ≤ 2 ^ m₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / ((p : ℝ) ^ 2))
    hsub (fun _ _ _ => by positivity)
  have h2 : ∑ n ∈ Finset.Ioc (2 ^ m₁ : ℕ) (2 ^ m₂ : ℕ), (1 : ℝ) / ((n : ℝ) ^ 2) ≤
      ∑ k ∈ Finset.Ioc (2 ^ m₁ - 1 : ℕ) (2 ^ m₂ - 1 : ℕ), ((k : ℝ) * ((k : ℝ) + 1))⁻¹ := by
    have hshift : ∑ k ∈ Finset.Ioc (2 ^ m₁ - 1 : ℕ) (2 ^ m₂ - 1 : ℕ), ((k : ℝ) * ((k : ℝ) + 1))⁻¹ =
        ∑ n ∈ Finset.Ioc (2 ^ m₁ : ℕ) (2 ^ m₂ : ℕ), (((n : ℝ) - 1) * (n : ℝ))⁻¹ := by
      refine Finset.sum_nbij (fun k => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rcases Finset.mem_Ioc.mp hk with ⟨a, b⟩
        have hpos1 : 1 ≤ 2 ^ m₁ := Nat.one_le_pow m₁ 2 (by norm_num)
        have hpos2 : 1 ≤ 2 ^ m₂ := Nat.one_le_pow m₂ 2 (by norm_num)
        exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      · intro a _ b _ hab; dsimp only at hab; omega
      · intro n hn; rcases Finset.mem_Ioc.mp hn with ⟨a, b⟩
        have hpos1 : 1 ≤ 2 ^ m₁ := Nat.one_le_pow m₁ 2 (by norm_num)
        exact ⟨n - 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro k _; push_cast; ring
    rw [hshift]
    refine Finset.sum_le_sum fun n hn => ?_
    have hgt : 2 ^ m₁ < n := (Finset.mem_Ioc.mp hn).1
    have hn2 : 2 ≤ n := by have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hm₁; omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    rw [one_div]
    exact inv_anti₀ (mul_pos hn1_pos hn_pos) (by nlinarith)
  have htel := sum_inv_mul_succ_Ioc (2 ^ m₁ - 1) (2 ^ m₂ - 1)
    (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) hm) 1)
  have hs1 : 2 ^ m₁ - 1 + 1 = 2 ^ m₁ := Nat.sub_add_cancel (Nat.one_le_pow m₁ 2 (by norm_num))
  rw [hs1] at htel
  have hle : (((2 ^ m₁ : ℕ) : ℝ)⁻¹ - (((2 ^ m₂ - 1 + 1 : ℕ) : ℝ)⁻¹)) ≤ 2 / ((2 ^ m₁ : ℕ) : ℝ) := by
    have hnn1 : 0 ≤ (((2 ^ m₂ - 1 + 1 : ℕ) : ℝ)⁻¹) := inv_nonneg.mpr (Nat.cast_nonneg _)
    have hnn2 : 0 ≤ ((2 ^ m₁ : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    rw [div_eq_mul_inv]; linarith
  linarith

lemma uWeight_mul_prime_diff {p a' m₁ m₂ : ℕ} (hp : 2 ≤ p) (hm : m₂ + 2 ≤ m₁)
    (hp_le : p ≤ 2 ^ m₂) (ha_ge : 2 ^ (m₁ - m₂) ≤ a') :
    |uWeight (p * a') - (1 / (p : ℝ)) * uWeight a'| ≤
      ((m₂ : ℝ) / ((m₁ - m₂ : ℕ) : ℝ)) * ((1 / (p : ℝ)) * uWeight a') := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have ha2 : 2 ≤ a' := le_trans (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 1 ≤ m₁ - m₂)) ha_ge
  have ha_pos : (0 : ℝ) < (a' : ℝ) := by exact_mod_cast (by omega : 0 < a')
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hloga_pos : 0 < Real.log (a' : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a'))
  have hlogpa_pos : 0 < Real.log ((p * a' : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul hp_pos.ne' ha_pos.ne']; linarith
  have hrew : uWeight (p * a') - (1 / (p : ℝ)) * uWeight a' =
      -((Real.log (p : ℝ) / Real.log ((p * a' : ℕ) : ℝ)) * ((1 / (p : ℝ)) * uWeight a')) := by
    unfold uWeight
    rw [Nat.cast_mul, Real.log_mul hp_pos.ne' ha_pos.ne']
    have hsum_ne : Real.log (p : ℝ) + Real.log (a' : ℝ) ≠ 0 := by linarith
    field_simp [hp_pos.ne', ha_pos.ne', hloga_pos.ne', hsum_ne]; ring
  rw [hrew, abs_neg, abs_of_nonneg (by have := uWeight_nonneg ha2; positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (by have := uWeight_nonneg ha2; positivity)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogp_le : Real.log (p : ℝ) ≤ (m₂ : ℝ) * Real.log 2 := by
    have h1 := Real.log_le_log hp_pos (by exact_mod_cast hp_le : (p : ℝ) ≤ ((2 ^ m₂ : ℕ) : ℝ))
    rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
  have hloga_ge : ((m₁ - m₂ : ℕ) : ℝ) * Real.log 2 ≤ Real.log ((p * a' : ℕ) : ℝ) := by
    have h1 : ((2 ^ (m₁ - m₂) : ℕ) : ℝ) ≤ (a' : ℝ) := by exact_mod_cast ha_ge
    have h2 := Real.log_le_log (by positivity) h1
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h2
    rw [Nat.cast_mul, Real.log_mul hp_pos.ne' ha_pos.ne']; linarith
  have hden_pos : (0 : ℝ) < ((m₁ - m₂ : ℕ) : ℝ) * Real.log 2 := by
    have : 0 < m₁ - m₂ := by omega
    positivity
  calc
    Real.log (p : ℝ) / Real.log ((p * a' : ℕ) : ℝ)
      ≤ ((m₂ : ℝ) * Real.log 2) / (((m₁ - m₂ : ℕ) : ℝ) * Real.log 2) :=
        div_le_div₀ (by positivity) hlogp_le hden_pos hloga_ge
    _ = (m₂ : ℝ) / ((m₁ - m₂ : ℕ) : ℝ) := by field_simp [hlog2_pos.ne']

/-- Reindexes `∑_{a ∈ (2^m₁, 2^m₂], Coprime a W, p ∣ a} (W/φ(W)) f(a) uWeight(a)` as
`(1/p) * ∑_{a' ∈ (2^m₁, 2^m₂], Coprime a' W} (W/φ(W)) f(p*a') uWeight(a')` with explicit error. -/
lemma reindexed_prime_shift_diff {W m₁ m₂ mP p : ℕ} (hW : 1 ≤ W) (hm : mP + 2 ≤ m₁)
    (hm12 : m₁ < m₂) (hp2 : 2 ≤ p) (hp_le : p ≤ 2 ^ mP) (hcop : Nat.Coprime p W)
    (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 2) :
    |∑ a ∈ (Finset.Ioc (2 ^ m₁) (2 ^ m₂)).filter (fun a => Nat.Coprime a W ∧ p ∣ a),
        ((W : ℝ) / (Nat.totient W : ℝ)) * f a * uWeight a -
      (1 / (p : ℝ)) * ∑ a' ∈ (Finset.Ioc (2 ^ m₁) (2 ^ m₂)).filter (fun a' => Nat.Coprime a' W),
        ((W : ℝ) / (Nat.totient W : ℝ)) * f (p * a') * uWeight a'| ≤
      (1 / (p : ℝ)) * (2 * ((W : ℝ) / (Nat.totient W : ℝ)) *
        (((mP : ℝ) / ((m₁ - mP : ℕ) : ℝ)) * UWeight (2 ^ (m₁ - mP)) (2 ^ m₂) +
          4 * ((mP : ℝ) / ((m₁ - mP : ℕ) : ℝ)))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
  have hφ_pos : (0 : ℝ) < (Nat.totient W : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hM1_div : 2 ^ (m₁ - mP) ≤ 2 ^ m₁ / p := by
    refine (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr ?_
    have hpow : 2 ^ (m₁ - mP) * 2 ^ mP = 2 ^ m₁ := by rw [← pow_add]; congr 1; omega
    exact (Nat.mul_le_mul_left _ hp_le).trans (le_of_eq hpow)
  have hM2_div : 2 ^ (m₂ - mP) ≤ 2 ^ m₂ / p := by
    refine (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr ?_
    have hpow : 2 ^ (m₂ - mP) * 2 ^ mP = 2 ^ m₂ := by rw [← pow_add]; congr 1; omega
    exact (Nat.mul_le_mul_left _ hp_le).trans (le_of_eq hpow)
  have hbij :
      ∑ a ∈ (Finset.Ioc (2 ^ m₁) (2 ^ m₂)).filter (fun a => Nat.Coprime a W ∧ p ∣ a),
        ((W : ℝ) / (Nat.totient W : ℝ)) * f a * uWeight a =
      ∑ a' ∈ (Finset.Ioc (2 ^ m₁ / p) (2 ^ m₂ / p)).filter (fun a' => Nat.Coprime a' W),
        ((W : ℝ) / (Nat.totient W : ℝ)) * f (p * a') * uWeight (p * a') := by
    symm
    refine Finset.sum_nbij (fun a' => p * a') ?_ ?_ ?_ (fun _ _ => rfl)
    · intro a' ha'
      rcases Finset.mem_filter.mp ha' with ⟨hI, hcop'⟩
      rcases Finset.mem_Ioc.mp hI with ⟨hlo, hhi⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ⟨hcop.mul_left hcop', ⟨a', rfl⟩⟩⟩
      · have h1 := Nat.lt_div_mul_add (a := 2 ^ m₁) (by omega : 0 < p)
        have h2 : 2 ^ m₁ / p + 1 ≤ a' := by omega
        nlinarith [Nat.mul_le_mul_left p h2]
      · exact (Nat.mul_le_mul_left p hhi).trans (Nat.mul_div_le (2 ^ m₂) p)
    · intro a1 _ a2 _ heq; dsimp only at heq; exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) heq
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨hI, hacop, ⟨a', rfl⟩⟩
      rcases Finset.mem_Ioc.mp hI with ⟨hlo, hhi⟩
      refine ⟨a', Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩,
        (Nat.coprime_mul_iff_left.mp hacop).2⟩, rfl⟩
      · by_contra hle; push Not at hle
        have := (Nat.mul_le_mul_left p hle).trans (Nat.mul_div_le (2 ^ m₁) p); omega
      · exact (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by linarith)
  rw [hbij]
  set Idiv := (Finset.Ioc (2 ^ m₁ / p) (2 ^ m₂ / p)).filter (fun a' => Nat.Coprime a' W)
  set Iorig := (Finset.Ioc (2 ^ m₁) (2 ^ m₂)).filter (fun a' => Nat.Coprime a' W)
  have hstep1 :
      |∑ a' ∈ Idiv, ((W : ℝ) / (Nat.totient W : ℝ)) * f (p * a') * uWeight (p * a') -
        (1 / (p : ℝ)) * ∑ a' ∈ Idiv, ((W : ℝ) / (Nat.totient W : ℝ)) * f (p * a') * uWeight a'| ≤
      (1 / (p : ℝ)) * (2 * ((W : ℝ) / (Nat.totient W : ℝ)) *
        ((mP : ℝ) / ((m₁ - mP : ℕ) : ℝ)) * UWeight (2 ^ (m₁ - mP)) (2 ^ m₂)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsubI : Idiv ⊆ Finset.Ioc (2 ^ (m₁ - mP)) (2 ^ m₂) := by
      intro a' ha'
      rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp ha').1 with ⟨hlo, hhi⟩
      exact Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt hM1_div hlo, hhi.trans (Nat.div_le_self _ _)⟩
    calc
      ∑ a' ∈ Idiv,
          |((W : ℝ) / (Nat.totient W : ℝ)) * f (p * a') * uWeight (p * a') -
            (1 / (p : ℝ)) * (((W : ℝ) / (Nat.totient W : ℝ)) * f (p * a') * uWeight a')|
        ≤ ∑ a' ∈ Idiv,
            ((1 / (p : ℝ)) * (2 * ((W : ℝ) / (Nat.totient W : ℝ)) *
              ((mP : ℝ) / ((m₁ - mP : ℕ) : ℝ))) * uWeight a') := by
          refine Finset.sum_le_sum fun a' ha' => ?_
          have hlo : 2 ^ (m₁ - mP) < a' := (Finset.mem_Ioc.mp (hsubI ha')).1
          have hfac :
              ((W : ℝ) / (Nat.totient W : ℝ)) * f (p * a') * uWeight (p * a') -
                (1 / (p : ℝ)) * (((W : ℝ) / (Nat.totient W : ℝ)) * f (p * a') * uWeight a') =
              (((W : ℝ) / (Nat.totient W : ℝ)) * f (p * a')) *
                (uWeight (p * a') - (1 / (p : ℝ)) * uWeight a') := by ring
          rw [hfac, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (W : ℝ) / (Nat.totient W : ℝ))]
          have hdiff := uWeight_mul_prime_diff hp2 hm hp_le hlo.le
          have hmul := mul_le_mul
            (mul_le_mul_of_nonneg_left (hf (p * a')) (by positivity : 0 ≤ (W : ℝ) / (Nat.totient W : ℝ)))
            hdiff (abs_nonneg _) (by positivity : 0 ≤ ((W : ℝ) / (Nat.totient W : ℝ)) * 2)
          have hring1 : ((W : ℝ) / (Nat.totient W : ℝ)) * 2 *
              ((mP : ℝ) / ((m₁ - mP : ℕ) : ℝ) * (1 / (p : ℝ) * uWeight a')) =
            1 / (p : ℝ) * (2 * ((W : ℝ) / (Nat.totient W : ℝ)) * ((mP : ℝ) / ((m₁ - mP : ℕ) : ℝ))) *
              uWeight a' := by ring
          linarith
      _ ≤ ∑ a' ∈ Finset.Ioc (2 ^ (m₁ - mP)) (2 ^ m₂),
            ((1 / (p : ℝ)) * (2 * ((W : ℝ) / (Nat.totient W : ℝ)) *
              ((mP : ℝ) / ((m₁ - mP : ℕ) : ℝ))) * uWeight a') :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubI fun a' ha' _ => by
            have hlo : 2 ^ (m₁ - mP) < a' := (Finset.mem_Ioc.mp ha').1
            have ha2 : 2 ≤ a' := by
              have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 1 ≤ m₁ - mP); omega
            have := uWeight_nonneg ha2; positivity
      _ = (1 / (p : ℝ)) * (2 * ((W : ℝ) / (Nat.totient W : ℝ)) *
            ((mP : ℝ) / ((m₁ - mP : ℕ) : ℝ)) * UWeight (2 ^ (m₁ - mP)) (2 ^ m₂)) := by
          rw [← Finset.mul_sum]; unfold UWeight; ring
  have hstep2 :
      |(1 / (p : ℝ)) * ∑ a' ∈ Idiv, ((W : ℝ) / (Nat.totient W : ℝ)) * f (p * a') * uWeight a' -
        (1 / (p : ℝ)) * ∑ a' ∈ Iorig, ((W : ℝ) / (Nat.totient W : ℝ)) * f (p * a') * uWeight a'| ≤
      (1 / (p : ℝ)) * (2 * ((W : ℝ) / (Nat.totient W : ℝ)) *
        (4 * ((mP : ℝ) / ((m₁ - mP : ℕ) : ℝ)))) := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / (p : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let g : ℕ → ℝ := fun a' => ((W : ℝ) / (Nat.totient W : ℝ)) * f (p * a') * uWeight a'
    have hsplit_sym :
        ∑ a' ∈ Idiv, g a' - ∑ a' ∈ Iorig, g a' =
          (∑ a' ∈ Idiv \ Iorig, g a') - ∑ a' ∈ Iorig \ Idiv, g a' := by
      have h1 : ∑ a' ∈ Idiv, g a' = (∑ a' ∈ Idiv \ Iorig, g a') + ∑ a' ∈ Idiv ∩ Iorig, g a' := by
        conv_lhs => rw [← Finset.sdiff_union_inter Idiv Iorig]
        exact Finset.sum_union (Finset.disjoint_sdiff_inter Idiv Iorig)
      have h2 : ∑ a' ∈ Iorig, g a' = (∑ a' ∈ Iorig \ Idiv, g a') + ∑ a' ∈ Iorig ∩ Idiv, g a' := by
        conv_lhs => rw [← Finset.sdiff_union_inter Iorig Idiv]
        exact Finset.sum_union (Finset.disjoint_sdiff_inter Iorig Idiv)
      rw [h1, h2, Finset.inter_comm Iorig Idiv]
      ring
    rw [hsplit_sym]
    have hsub1 : Idiv \ Iorig ⊆ Finset.Ioc (2 ^ (m₁ - mP)) (2 ^ m₁) := by
      intro a' ha'
      rcases Finset.mem_sdiff.mp ha' with ⟨h1, h2⟩
      rcases Finset.mem_filter.mp h1 with ⟨hI1, hcop1⟩
      rcases Finset.mem_Ioc.mp hI1 with ⟨hlo1, hhi1⟩
      have hhi2 : a' ≤ 2 ^ m₁ := by
        by_contra hgt; push Not at hgt
        exact h2 (Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨hgt, hhi1.trans (Nat.div_le_self _ _)⟩, hcop1⟩)
      exact Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt hM1_div hlo1, hhi2⟩
    have hsub2 : Iorig \ Idiv ⊆ Finset.Ioc (2 ^ (m₂ - mP)) (2 ^ m₂) := by
      intro a' ha'
      rcases Finset.mem_sdiff.mp ha' with ⟨h1, h2⟩
      rcases Finset.mem_filter.mp h1 with ⟨hI1, hcop1⟩
      rcases Finset.mem_Ioc.mp hI1 with ⟨hlo1, hhi1⟩
      have hlo2 : 2 ^ m₂ / p < a' := by
        by_contra hle; push Not at hle
        exact h2 (Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.div_le_self _ _) hlo1, hle⟩, hcop1⟩)
      exact Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt hM2_div hlo2, hhi1⟩
    have hbd_box : ∀ (S : Finset ℕ) (u v : ℕ), 2 ≤ u → u ≤ v → S ⊆ Finset.Ioc (2 ^ u) (2 ^ v) →
        |∑ a' ∈ S, g a'| ≤ 2 * ((W : ℝ) / (Nat.totient W : ℝ)) * (2 * ((v - u : ℕ) : ℝ) / (u : ℝ)) := by
      intro S u v hu huv hS
      have hU_le : UWeight (2 ^ u) (2 ^ v) ≤ 2 * ((v - u : ℕ) : ℝ) / (u : ℝ) := by
        have h1 := (UWeight_bounds hu huv).2
        have h2 : harmIco u v ≤ ((v - u : ℕ) : ℝ) / (u : ℝ) := by
          unfold harmIco
          calc
            ∑ m ∈ Finset.Ico u v, (1 : ℝ) / (m : ℝ)
              ≤ ∑ _m ∈ Finset.Ico u v, (1 : ℝ) / (u : ℝ) :=
                Finset.sum_le_sum fun m hmI =>
                  one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < u))
                    (by exact_mod_cast (Finset.mem_Ico.mp hmI).1)
            _ = ((v - u : ℕ) : ℝ) / (u : ℝ) := by
                rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
        have hring : 2 * (((v - u : ℕ) : ℝ) / (u : ℝ)) = 2 * ((v - u : ℕ) : ℝ) / (u : ℝ) := by ring
        linarith
      calc
        |∑ a' ∈ S, g a'| ≤ ∑ a' ∈ S, |g a'| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a' ∈ S, (2 * ((W : ℝ) / (Nat.totient W : ℝ)) * uWeight a') := by
            refine Finset.sum_le_sum fun a' ha' => ?_
            have hlo : 2 ^ u < a' := (Finset.mem_Ioc.mp (hS ha')).1
            have ha2 : 2 ≤ a' := by have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hu; omega
            dsimp [g]
            rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (W : ℝ) / (Nat.totient W : ℝ)),
              abs_of_nonneg (uWeight_nonneg ha2)]
            have h := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hf (p * a')) (by positivity : 0 ≤ (W : ℝ) / (Nat.totient W : ℝ)))
              (uWeight_nonneg ha2)
            linarith
        _ ≤ ∑ a' ∈ Finset.Ioc (2 ^ u) (2 ^ v),
              (2 * ((W : ℝ) / (Nat.totient W : ℝ)) * uWeight a') :=
            Finset.sum_le_sum_of_subset_of_nonneg hS fun a' ha' _ => by
              have hlo : 2 ^ u < a' := (Finset.mem_Ioc.mp ha').1
              have ha2 : 2 ≤ a' := by have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hu; omega
              have := uWeight_nonneg ha2; positivity
        _ = 2 * ((W : ℝ) / (Nat.totient W : ℝ)) * UWeight (2 ^ u) (2 ^ v) := by
            rw [← Finset.mul_sum]; rfl
        _ ≤ 2 * ((W : ℝ) / (Nat.totient W : ℝ)) * (2 * ((v - u : ℕ) : ℝ) / (u : ℝ)) :=
            mul_le_mul_of_nonneg_left hU_le (by positivity)
    have hb1 := hbd_box (Idiv \ Iorig) (m₁ - mP) m₁ (by omega) (by omega) hsub1
    have hb2 := hbd_box (Iorig \ Idiv) (m₂ - mP) m₂ (by omega) (by omega) hsub2
    have hsub_eq1 : m₁ - (m₁ - mP) = mP := by omega
    have hsub_eq2 : m₂ - (m₂ - mP) = mP := by omega
    rw [hsub_eq1] at hb1; rw [hsub_eq2] at hb2
    have hmono : 2 * (mP : ℝ) / ((m₂ - mP : ℕ) : ℝ) ≤ 2 * (mP : ℝ) / ((m₁ - mP : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (by omega : 0 < m₁ - mP))
        (by exact_mod_cast (by omega : m₁ - mP ≤ m₂ - mP))
    have htri := abs_sub (∑ a' ∈ Idiv \ Iorig, g a') (∑ a' ∈ Iorig \ Idiv, g a')
    have hcomb : 2 * ((W : ℝ) / (Nat.totient W : ℝ)) * (2 * (mP : ℝ) / ((m₂ - mP : ℕ) : ℝ)) ≤
        2 * ((W : ℝ) / (Nat.totient W : ℝ)) * (2 * (mP : ℝ) / ((m₁ - mP : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hmono (by positivity)
    have hring :
        2 * ((W : ℝ) / (Nat.totient W : ℝ)) * (2 * (mP : ℝ) / ((m₁ - mP : ℕ) : ℝ)) +
        2 * ((W : ℝ) / (Nat.totient W : ℝ)) * (2 * (mP : ℝ) / ((m₁ - mP : ℕ) : ℝ)) =
        2 * ((W : ℝ) / (Nat.totient W : ℝ)) * (4 * ((mP : ℝ) / ((m₁ - mP : ℕ) : ℝ))) := by ring
    linarith
  have htri := abs_sub_le
    (∑ a' ∈ Idiv, ((W : ℝ) / (Nat.totient W : ℝ)) * f (p * a') * uWeight (p * a'))
    ((1 / (p : ℝ)) * ∑ a' ∈ Idiv, ((W : ℝ) / (Nat.totient W : ℝ)) * f (p * a') * uWeight a')
    ((1 / (p : ℝ)) * ∑ a' ∈ Iorig, ((W : ℝ) / (Nat.totient W : ℝ)) * f (p * a') * uWeight a')
  have hring :
      (1 / (p : ℝ)) * (2 * ((W : ℝ) / (Nat.totient W : ℝ)) *
        ((mP : ℝ) / ((m₁ - mP : ℕ) : ℝ)) * UWeight (2 ^ (m₁ - mP)) (2 ^ m₂)) +
      (1 / (p : ℝ)) * (2 * ((W : ℝ) / (Nat.totient W : ℝ)) *
        (4 * ((mP : ℝ) / ((m₁ - mP : ℕ) : ℝ)))) =
      (1 / (p : ℝ)) * (2 * ((W : ℝ) / (Nat.totient W : ℝ)) *
        (((mP : ℝ) / ((m₁ - mP : ℕ) : ℝ)) * UWeight (2 ^ (m₁ - mP)) (2 ^ m₂) +
          4 * ((mP : ℝ) / ((m₁ - mP : ℕ) : ℝ)))) := by ring
  linarith

end

end MrtTt2018

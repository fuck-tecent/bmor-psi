import Mathlib
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.RichertP2

/-!
# Richert Logarithmic Weight and Prime-Sum Riemann Evaluation

1. `richert_weight_le_zero_of_not_P2`: any squarefree `n ≥ 2` with all prime factors `≥ z`
   and `log n / log y ≤ 3 - λ_R` that is neither prime nor a product of two primes has
   Richert weight `1 - (1 / λ_R) * ∑_{p ∣ n, p < y} (1 - log p / log y) ≤ 0`.
2. `richert_prime_sum_le_integral`: evaluates
   `∑_{z ≤ q < y} (1 - log q / log y) * omegaQuad g q * richertFUb (log (D₁ / q) / log z)`
   up to `+ 1 / 10000` via a uniform partition of `[1/u, 1/v]` and `quad_mertens_sum_Ico`.
-/

noncomputable section

open Finset Real
open scoped BigOperators Classical

namespace Iwaniec1978

/-- A squarefree positive integer equals the product of its prime factors. -/
lemma prod_primeFactors_eq_of_squarefree {n : ℕ} (hn : 1 ≤ n) (hsf : Squarefree n) :
    ∏ p ∈ n.primeFactors, p = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp
    have hge2 : 2 ≤ n := by omega
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ n := Nat.minFac_dvd n
    obtain ⟨m, hm_eq⟩ := hpdvd
    have hm_pos : 1 ≤ m := by
      by_contra h0; have : m = 0 := by omega
      rw [this, mul_zero] at hm_eq; omega
    have hm_lt : m < n := by
      have hp2 := hp.two_le; nlinarith
    have hp_not_m : ¬(p ∣ m) := by
      intro hpm
      have hsq : p * p ∣ n := by rw [hm_eq]; exact mul_dvd_mul_left p hpm
      have hp1 : p = 1 := Nat.isUnit_iff.mp (hsf p hsq)
      have := hp.two_le; omega
    have hsf_m : Squarefree m := fun x hx => hsf x (dvd_trans hx ⟨p, by rw [hm_eq, mul_comm]⟩)
    have hpf : n.primeFactors = insert p m.primeFactors := by
      rw [hm_eq, Nat.primeFactors_mul hp.ne_zero (by omega), hp.primeFactors]
      ext q; simp
    have hp_not_mem : p ∉ m.primeFactors := fun h => hp_not_m (Nat.dvd_of_mem_primeFactors h)
    rw [hpf, Finset.prod_insert hp_not_mem, ih m hm_lt hm_pos hsf_m, hm_eq]

/-- Richert logarithmic weight inequality: any squarefree `n ≥ 2` with `log n / log y ≤ 3 - lamR`
that is not a `P₂` almost-prime has non-positive Richert weight. -/
lemma richert_weight_le_zero_of_not_P2 {n : ℕ} (hn : 2 ≤ n) (hsf : Squarefree n)
    {y lamR : ℝ} (hy : 1 < y) (hlam : 0 < lamR)
    (hlog_le : Real.log (n : ℝ) / Real.log y ≤ 3 - lamR)
    (hnotP2 : ¬(n.Prime ∨ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ * p₂ = n)) :
    1 - (1 / lamR) *
      ∑ p ∈ n.primeFactors.filter (fun (p : ℕ) => (p : ℝ) < y), (1 - Real.log (p : ℝ) / Real.log y) ≤ 0 := by
  have hlogy : 0 < Real.log y := Real.log_pos hy
  have hprod : ∏ p ∈ n.primeFactors, p = n := prod_primeFactors_eq_of_squarefree (by omega) hsf
  have hcard3 : 3 ≤ n.primeFactors.card := by
    by_contra hlt
    have hle2 : n.primeFactors.card ≤ 2 := by omega
    rcases Nat.lt_or_eq_of_le hle2 with hlt2 | h2
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt2) with h0 | h1
      · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hemp, Finset.prod_empty] at hprod; omega
      · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
        have hp_mem : p ∈ n.primeFactors := hp ▸ Finset.mem_singleton_self p
        rw [hp, Finset.prod_singleton] at hprod
        exact hnotP2 (Or.inl (hprod ▸ Nat.prime_of_mem_primeFactors hp_mem))
    · obtain ⟨p₁, p₂, hne, hpair⟩ := Finset.card_eq_two.mp h2
      have hp1 : p₁ ∈ n.primeFactors := hpair ▸ Finset.mem_insert_self p₁ {p₂}
      have hp2 : p₂ ∈ n.primeFactors := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂)
      rw [hpair, Finset.prod_pair hne] at hprod
      exact hnotP2 (Or.inr ⟨p₁, p₂, Nat.prime_of_mem_primeFactors hp1, Nat.prime_of_mem_primeFactors hp2, hprod⟩)
  have hsum_log : ∑ p ∈ n.primeFactors, Real.log (p : ℝ) = Real.log (n : ℝ) := by
    have hcast : ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hprod
    rw [← hcast, Nat.cast_prod, Real.log_prod]
    intro p hp; exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hfull_eq : ∑ p ∈ n.primeFactors, (1 - Real.log (p : ℝ) / Real.log y) =
      (n.primeFactors.card : ℝ) - Real.log (n : ℝ) / Real.log y := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div, hsum_log]
  have hfilt_ge : ∑ p ∈ n.primeFactors, (1 - Real.log (p : ℝ) / Real.log y) ≤
      ∑ p ∈ n.primeFactors.filter (fun (p : ℕ) => (p : ℝ) < y), (1 - Real.log (p : ℝ) / Real.log y) := by
    have hpart : n.primeFactors = n.primeFactors.filter (fun (p : ℕ) => (p : ℝ) < y) ∪
        n.primeFactors.filter (fun (p : ℕ) => ¬((p : ℝ) < y)) := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint (n.primeFactors.filter (fun (p : ℕ) => (p : ℝ) < y))
        (n.primeFactors.filter (fun (p : ℕ) => ¬((p : ℝ) < y))) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    conv_lhs => rw [hpart, Finset.sum_union hdisj]
    have hnonpos : ∑ p ∈ n.primeFactors.filter (fun (p : ℕ) => ¬((p : ℝ) < y)), (1 - Real.log (p : ℝ) / Real.log y) ≤ 0 := by
      refine Finset.sum_nonpos fun p hp => ?_
      have hge : y ≤ (p : ℝ) := not_lt.mp (Finset.mem_filter.mp hp).2
      have h1 : Real.log y ≤ Real.log (p : ℝ) := Real.log_le_log (by linarith) hge
      have h2 : 1 ≤ Real.log (p : ℝ) / Real.log y := (one_le_div hlogy).mpr h1
      linarith
    linarith
  have hge_lam : lamR ≤ ∑ p ∈ n.primeFactors.filter (fun (p : ℕ) => (p : ℝ) < y), (1 - Real.log (p : ℝ) / Real.log y) := by
    have hc3 : (3 : ℝ) ≤ (n.primeFactors.card : ℝ) := by exact_mod_cast hcard3
    linarith
  have hmul := mul_le_mul_of_nonneg_left hge_lam (by positivity : (0 : ℝ) ≤ 1 / lamR)
  rw [one_div_mul_cancel hlam.ne'] at hmul
  linarith

/-- Lipschitz bound for `richertFUb` on `[1/3, 4]`: `|richertFUb s₁ - richertFUb s₂| ≤ 12 * |s₁ - s₂|`. -/
lemma abs_richertFUb_sub_le {s₁ s₂ : ℝ} (h1 : 1 / 3 ≤ s₁) (h1' : s₁ ≤ 4)
    (h2 : 1 / 3 ≤ s₂) (h2' : s₂ ≤ 4) :
    |richertFUb s₁ - richertFUb s₂| ≤ 12 * |s₁ - s₂| := by
  have hinv_lip : ∀ a b : ℝ, 1 / 3 ≤ a → 1 / 3 ≤ b → |1 / a - 1 / b| ≤ 9 * |a - b| := by
    intro a b ha hb
    have ha_pos : (0 : ℝ) < a := by linarith
    have hb_pos : (0 : ℝ) < b := by linarith
    have hdiff : 1 / a - 1 / b = (b - a) / (a * b) := by
      field_simp [ha_pos.ne', hb_pos.ne']
    rw [hdiff, abs_div, abs_sub_comm, abs_of_pos (mul_pos ha_pos hb_pos)]
    rw [div_le_iff₀ (mul_pos ha_pos hb_pos)]
    have hab : (1 / 9 : ℝ) ≤ a * b := by nlinarith
    nlinarith [abs_nonneg (a - b)]
  have hex_lip : ∀ a b : ℝ, 3 ≤ a → a ≤ 4 → 3 ≤ b → b ≤ 4 →
      |(a - 3) ^ 2 / (4 * a) - (b - 3) ^ 2 / (4 * b)| ≤ |a - b| := by
    intro a b ha ha4 hb hb4
    have hdiff : (a - 3) ^ 2 / (4 * a) - (b - 3) ^ 2 / (4 * b) =
        (a - b) * (a * b - 9) / (4 * a * b) := by
      field_simp [ne_of_gt (by linarith : (0 : ℝ) < a), ne_of_gt (by linarith : (0 : ℝ) < b)]; ring
    rw [hdiff, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 4 * a * b)]
    have hnum : |a * b - 9| ≤ 4 * a * b := by
      rw [abs_of_nonneg (by nlinarith)]; nlinarith
    rw [div_le_iff₀ (by positivity : 0 < 4 * a * b)]
    nlinarith [abs_nonneg (a - b)]
  have hsplit : ∀ s : ℝ, 3 ≤ s → richertFUb s = 1 / s + (s - 3) ^ 2 / (4 * s) := by
    intro s hs; unfold richertFUb
    by_cases h3 : s ≤ 3
    · have : s = 3 := le_antisymm h3 hs
      subst this; rw [if_pos le_rfl]; ring
    · rw [if_neg h3]; field_simp [ne_of_gt (by linarith : (0 : ℝ) < s)]
  by_cases hs1 : s₁ ≤ 3 <;> by_cases hs2 : s₂ ≤ 3
  · unfold richertFUb; rw [if_pos hs1, if_pos hs2]
    exact (hinv_lip s₁ s₂ h1 h2).trans (by nlinarith [abs_nonneg (s₁ - s₂)])
  · push Not at hs2
    have hA : richertFUb s₁ = 1 / s₁ := by unfold richertFUb; rw [if_pos hs1]
    have hB : richertFUb s₂ = 1 / s₂ + (s₂ - 3) ^ 2 / (4 * s₂) := hsplit s₂ hs2.le
    rw [hA, hB]
    have h12 : |1 / s₁ - (1 / s₂ + (s₂ - 3) ^ 2 / (4 * s₂))| ≤ |1 / s₁ - 1 / s₂| + |(s₂ - 3) ^ 2 / (4 * s₂)| := by
      have : 1 / s₁ - (1 / s₂ + (s₂ - 3) ^ 2 / (4 * s₂)) = (1 / s₁ - 1 / s₂) - (s₂ - 3) ^ 2 / (4 * s₂) := by ring
      rw [this]; exact abs_sub _ _
    have hrem : |(s₂ - 3) ^ 2 / (4 * s₂)| ≤ |s₁ - s₂| := by
      rw [abs_of_nonneg (by positivity)]
      have h1 : (s₂ - 3) ^ 2 ≤ s₂ - 3 := by nlinarith
      have h2 : s₂ - 3 ≤ s₂ - s₁ := by linarith
      have h3 : (s₂ - 3) ^ 2 / (4 * s₂) ≤ (s₂ - s₁) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have h4 : s₂ - s₁ ≤ |s₁ - s₂| := by rw [abs_sub_comm]; exact le_abs_self _
      linarith
    have hi := hinv_lip s₁ s₂ h1 h2
    nlinarith [abs_nonneg (s₁ - s₂)]
  · push Not at hs1
    have hA : richertFUb s₁ = 1 / s₁ + (s₁ - 3) ^ 2 / (4 * s₁) := hsplit s₁ hs1.le
    have hB : richertFUb s₂ = 1 / s₂ := by unfold richertFUb; rw [if_pos hs2]
    rw [hA, hB]
    have h12 : |(1 / s₁ + (s₁ - 3) ^ 2 / (4 * s₁)) - 1 / s₂| ≤ |1 / s₁ - 1 / s₂| + |(s₁ - 3) ^ 2 / (4 * s₁)| := by
      have : (1 / s₁ + (s₁ - 3) ^ 2 / (4 * s₁)) - 1 / s₂ = (1 / s₁ - 1 / s₂) + (s₁ - 3) ^ 2 / (4 * s₁) := by ring
      rw [this]; exact abs_add_le _ _
    have hrem : |(s₁ - 3) ^ 2 / (4 * s₁)| ≤ |s₁ - s₂| := by
      rw [abs_of_nonneg (by positivity)]
      have h1 : (s₁ - 3) ^ 2 ≤ s₁ - 3 := by nlinarith
      have h2 : s₁ - 3 ≤ s₁ - s₂ := by linarith
      have h3 : (s₁ - 3) ^ 2 / (4 * s₁) ≤ s₁ - s₂ := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      exact h3.trans (le_abs_self _)
    have hi := hinv_lip s₁ s₂ h1 h2
    nlinarith [abs_nonneg (s₁ - s₂)]
  · push Not at hs1 hs2
    rw [hsplit s₁ hs1.le, hsplit s₂ hs2.le]
    have htri : |(1 / s₁ + (s₁ - 3) ^ 2 / (4 * s₁)) - (1 / s₂ + (s₂ - 3) ^ 2 / (4 * s₂))| ≤
        |1 / s₁ - 1 / s₂| + |(s₁ - 3) ^ 2 / (4 * s₁) - (s₂ - 3) ^ 2 / (4 * s₂)| := by
      have : (1 / s₁ + (s₁ - 3) ^ 2 / (4 * s₁)) - (1 / s₂ + (s₂ - 3) ^ 2 / (4 * s₂)) =
          (1 / s₁ - 1 / s₂) + ((s₁ - 3) ^ 2 / (4 * s₁) - (s₂ - 3) ^ 2 / (4 * s₂)) := by ring
      rw [this]; exact abs_add_le _ _
    have hi := hinv_lip s₁ s₂ h1 h2
    have he := hex_lip s₁ s₂ hs1.le h1' hs2.le h2'
    nlinarith [abs_nonneg (s₁ - s₂)]

lemma richertFUb_bounds {s : ℝ} (hs1 : 1 / 3 ≤ s) (hs4 : s ≤ 4) :
    0 ≤ richertFUb s ∧ richertFUb s ≤ 3 := by
  have hs_pos : 0 < s := by linarith
  unfold richertFUb
  split_ifs with h3
  · exact ⟨by positivity, (div_le_iff₀ hs_pos).mpr (by linarith)⟩
  · exact ⟨by positivity, (div_le_iff₀ hs_pos).mpr (by nlinarith)⟩

/-- Evaluates the Richert prime sum over `q ∈ [z, y)` by its Riemann integral on `[1/u, 1/v]`
up to an explicit error `+ 1 / 20000`, using a uniform partition of `[1/u, 1/v]` and `quad_mertens_sum_Ico`. -/
theorem richert_prime_sum_le_integral (g : QuadPoly) :
    ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let D₁ : ℝ := (X : ℝ) ^ (1081 / 1000 : ℝ)
      let z : ℝ := (X : ℝ) ^ (1081 / 4500 : ℝ)
      let y : ℝ := (X : ℝ) ^ (1081 / 1090 : ℝ)
      let u : ℝ := 9 / 2
      let v : ℝ := 109 / 100
      ∑ q ∈ (Finset.Ico ⌈z⌉₊ ⌈y⌉₊).filter Nat.Prime,
        (1 - Real.log (q : ℝ) / Real.log y) * omegaQuad g q *
          richertFUb (Real.log (D₁ / (q : ℝ)) / Real.log z) ≤
      (∫ α in (1 / u)..(1 / v), (1 - v * α) * richertFUb ((1 - α) * u) / α) + 1 / 20000 := by
  obtain ⟨Cm, hCm, hmert⟩ := quad_mertens_sum_Ico g
  set u : ℝ := 9 / 2
  set v : ℝ := 109 / 100
  set M : ℕ := 10 ^ 8
  set h : ℝ := (1 / v - 1 / u) / (M : ℝ)
  have hu_pos : 0 < u := by dsimp only [u]; norm_num
  have hv_pos : 0 < v := by dsimp only [v]; norm_num
  have hM_pos : (0 : ℝ) < (M : ℝ) := by dsimp only [M]; positivity
  have hh_pos : 0 < h := by dsimp only [h, u, v, M]; norm_num
  have hh_le : h ≤ 1 / 100000000 := by dsimp only [h, u, v, M]; norm_num
  let φ : ℝ → ℝ := fun α => (1 - v * α) * richertFUb ((1 - α) * u)
  have hφ_bds : ∀ α ∈ Set.Icc (1 / u) (1 / v),
      0 ≤ φ α ∧ φ α ≤ 3 ∧ 1 / 3 ≤ (1 - α) * u ∧ (1 - α) * u ≤ 4 := by
    intro α hα
    have hα1 : 1 / u ≤ α := hα.1
    have hα2 : α ≤ 1 / v := hα.2
    have hs1 : 1 / 3 ≤ (1 - α) * u := by
      have : (1 / 3 : ℝ) ≤ (1 - α) * (9 / 2) := by dsimp only [u, v] at hα1 hα2; linarith
      simpa only [u] using this
    have hs4 : (1 - α) * u ≤ 4 := by
      have : (1 - α) * (9 / 2) ≤ 4 := by dsimp only [u, v] at hα1 hα2; linarith
      simpa only [u] using this
    have h1v0 : 0 ≤ 1 - v * α := by dsimp only [v] at hα2 ⊢; linarith
    have h1v1 : 1 - v * α ≤ 1 := by dsimp only [u, v] at hα1 ⊢; linarith
    obtain ⟨hF_nn, hF_le3⟩ := richertFUb_bounds hs1 hs4
    exact ⟨mul_nonneg h1v0 hF_nn, by nlinarith, hs1, hs4⟩
  have hφ_lip : ∀ α₁ ∈ Set.Icc (1 / u) (1 / v), ∀ α₂ ∈ Set.Icc (1 / u) (1 / v),
      |φ α₁ - φ α₂| ≤ 60 * |α₁ - α₂| := by
    intro α₁ h1 α₂ h2
    have hb1 := hφ_bds α₁ h1
    have hb2 := hφ_bds α₂ h2
    have hF_lip := abs_richertFUb_sub_le hb1.2.2.1 hb1.2.2.2 hb2.2.2.1 hb2.2.2.2
    have h1v1 : |1 - v * α₁| ≤ 1 := by
      rw [abs_of_nonneg (by dsimp only [v] at h1 ⊢; linarith [h1.2])]; dsimp only [u, v] at h1 ⊢; linarith [h1.1]
    have hF2 : |richertFUb ((1 - α₂) * u)| ≤ 3 := by
      obtain ⟨hnn, hle3⟩ := richertFUb_bounds hb2.2.2.1 hb2.2.2.2
      rwa [abs_of_nonneg hnn]
    have hrew : φ α₁ - φ α₂ = (1 - v * α₁) * (richertFUb ((1 - α₁) * u) - richertFUb ((1 - α₂) * u)) -
        v * (α₁ - α₂) * richertFUb ((1 - α₂) * u) := by dsimp only [φ]; ring
    rw [hrew]
    have hs_eq : |(1 - α₁) * u - (1 - α₂) * u| = u * |α₁ - α₂| := by
      have : (1 - α₁) * u - (1 - α₂) * u = -(u * (α₁ - α₂)) := by ring
      rw [this, abs_neg, abs_mul, abs_of_pos hu_pos]
    calc |(1 - v * α₁) * (richertFUb ((1 - α₁) * u) - richertFUb ((1 - α₂) * u)) -
            v * (α₁ - α₂) * richertFUb ((1 - α₂) * u)|
        ≤ |(1 - v * α₁) * (richertFUb ((1 - α₁) * u) - richertFUb ((1 - α₂) * u))| +
            |v * (α₁ - α₂) * richertFUb ((1 - α₂) * u)| := abs_sub _ _
      _ = |1 - v * α₁| * |richertFUb ((1 - α₁) * u) - richertFUb ((1 - α₂) * u)| +
            v * |α₁ - α₂| * |richertFUb ((1 - α₂) * u)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hv_pos]
      _ ≤ 1 * (12 * (u * |α₁ - α₂|)) + v * |α₁ - α₂| * 3 := by
          refine add_le_add (mul_le_mul h1v1 (hs_eq ▸ hF_lip) (abs_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left hF2 (mul_nonneg hv_pos.le (abs_nonneg _)))
      _ ≤ 60 * |α₁ - α₂| := by dsimp only [u, v]; nlinarith [abs_nonneg (α₁ - α₂)]
  have hφ_cont : ContinuousOn φ (Set.Icc (1 / u) (1 / v)) := by
    rw [Metric.continuousOn_iff]
    intro a ha ε hε
    refine ⟨ε / 60, by positivity, fun x hx hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    calc |φ x - φ a| ≤ 60 * |x - a| := hφ_lip x hx a ha
      _ < 60 * (ε / 60) := mul_lt_mul_of_pos_left hdist (by norm_num)
      _ = ε := by ring
  have hφdiv_cont : ContinuousOn (fun α : ℝ => φ α / α) (Set.Icc (1 / u) (1 / v)) :=
    hφ_cont.div continuousOn_id fun α hα => by dsimp only [u] at hα; linarith [hα.1]
  let α : ℕ → ℝ := fun j => 1 / u + (j : ℝ) * h
  have hα_mem : ∀ j ≤ M, α j ∈ Set.Icc (1 / u) (1 / v) := by
    intro j hj
    have hjR : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj
    constructor
    · dsimp only [α]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    · dsimp only [α, h]
      have h1 : (j : ℝ) * ((1 / v - 1 / u) / (M : ℝ)) ≤ (M : ℝ) * ((1 / v - 1 / u) / (M : ℝ)) :=
        mul_le_mul_of_nonneg_right hjR (by positivity)
      rw [mul_div_cancel₀ _ hM_pos.ne'] at h1; linarith
  have hα0 : α 0 = 1 / u := by simp [α]
  have hαM : α M = 1 / v := by dsimp only [α, h]; field_simp [hM_pos.ne']; ring
  -- Choose X₀ large enough so w 0 = z ≥ 2 and M * 4 * u * Cm / log D₁ ≤ 1 / 40000
  obtain ⟨X₀, hX₀⟩ := exists_nat_gt (max (Real.exp (200000 * (M : ℝ) * u * Cm)) (Real.exp 20))
  refine ⟨max X₀ 4, le_max_right _ _, ?_⟩
  intro X hX D₁ z y u' v'
  change ∑ q ∈ (Finset.Ico ⌈z⌉₊ ⌈y⌉₊).filter Nat.Prime,
        (1 - Real.log (q : ℝ) / Real.log y) * omegaQuad g q *
          richertFUb (Real.log (D₁ / (q : ℝ)) / Real.log z) ≤
      (∫ t in (1 / u)..(1 / v), φ t / t) + 1 / 20000
  have hX_ge4 : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (le_trans (le_max_right X₀ 4) hX)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hX_gt_exp : Real.exp (200000 * (M : ℝ) * u * Cm) < (X : ℝ) ∧ Real.exp 20 < (X : ℝ) := by
    have h1 : (X₀ : ℝ) ≤ (X : ℝ) := by exact_mod_cast (le_trans (le_max_left X₀ 4) hX)
    exact ⟨lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hX₀ h1),
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hX₀ h1)⟩
  have hlogX_ge20 : 20 ≤ Real.log (X : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos 20) hX_gt_exp.2; rw [Real.log_exp] at this; exact this.le
  have hlogX_big : 200000 * (M : ℝ) * u * Cm ≤ Real.log (X : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hX_gt_exp.1; rw [Real.log_exp] at this; exact this.le
  have hlogD1 : Real.log D₁ = (1081 / 1000 : ℝ) * Real.log (X : ℝ) := by
    dsimp only [D₁]; rw [Real.log_rpow hX_pos]
  have hlogD1_pos : 0 < Real.log D₁ := by rw [hlogD1]; linarith
  have hD1_pos : 0 < D₁ := by dsimp only [D₁]; positivity
  have hlogz : Real.log z = (1 / u) * Real.log D₁ := by
    dsimp only [z, u]; rw [Real.log_rpow hX_pos, hlogD1]; ring
  have hlogy : Real.log y = (1 / v) * Real.log D₁ := by
    dsimp only [y, v]; rw [Real.log_rpow hX_pos, hlogD1]; ring
  let w : ℕ → ℝ := fun j => D₁ ^ (α j)
  have hw0 : w 0 = z := by
    dsimp only [w, D₁, z]; rw [hα0, ← Real.rpow_mul hX_pos.le]; congr 1; dsimp only [u]; norm_num
  have hwM : w M = y := by
    dsimp only [w, D₁, y]; rw [hαM, ← Real.rpow_mul hX_pos.le]; congr 1; dsimp only [v]; norm_num
  have hw_ge2 : ∀ j ≤ M, 2 ≤ w j := by
    intro j hj
    have hαj := (hα_mem j hj).1
    have hlog_wj : Real.log (w j) = α j * Real.log D₁ := Real.log_rpow hD1_pos _
    have hge1 : 1 ≤ Real.log (w j) := by
      rw [hlog_wj, hlogD1]; dsimp only [u] at hαj; nlinarith
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1 := Real.exp_le_exp.mpr hge1
    rw [Real.exp_log (by dsimp only [w]; positivity)] at h1; linarith
  have hw_mono : ∀ j : ℕ, w j ≤ w (j + 1) := by
    intro j
    have hD1_ge1 : 1 ≤ D₁ := Real.one_le_rpow (by linarith) (by norm_num)
    exact Real.rpow_le_rpow_of_exponent_le hD1_ge1 (by dsimp only [α]; push_cast; linarith)
  -- Partition sum over [⌈z⌉₊, ⌈y⌉₊) into M subintervals
  let Fterm : ℕ → ℝ := fun q => (1 - Real.log (q : ℝ) / Real.log y) * omegaQuad g q *
    richertFUb (Real.log (D₁ / (q : ℝ)) / Real.log z)
  have hpart : ∀ n : ℕ, ∑ q ∈ (Finset.Ico ⌈w 0⌉₊ ⌈w n⌉₊).filter Nat.Prime, Fterm q =
      ∑ j ∈ Finset.range n, ∑ q ∈ (Finset.Ico ⌈w j⌉₊ ⌈w (j + 1)⌉₊).filter Nat.Prime, Fterm q := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      have h0k : ⌈w 0⌉₊ ≤ ⌈w k⌉₊ := Nat.ceil_mono (by
        have hD1_ge1 : 1 ≤ D₁ := Real.one_le_rpow (by linarith) (by norm_num)
        exact Real.rpow_le_rpow_of_exponent_le hD1_ge1 (by dsimp only [α]; simp; positivity))
      have hk1 : ⌈w k⌉₊ ≤ ⌈w (k + 1)⌉₊ := Nat.ceil_mono (hw_mono k)
      have hunion : (Finset.Ico ⌈w 0⌉₊ ⌈w (k + 1)⌉₊).filter Nat.Prime =
          (Finset.Ico ⌈w 0⌉₊ ⌈w k⌉₊).filter Nat.Prime ∪ (Finset.Ico ⌈w k⌉₊ ⌈w (k + 1)⌉₊).filter Nat.Prime := by
        ext q; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
        constructor
        · rintro ⟨⟨h1, h2⟩, hp⟩
          by_cases hq : q < ⌈w k⌉₊
          · exact Or.inl ⟨⟨h1, hq⟩, hp⟩
          · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
        · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
      have hdisj : Disjoint ((Finset.Ico ⌈w 0⌉₊ ⌈w k⌉₊).filter Nat.Prime)
          ((Finset.Ico ⌈w k⌉₊ ⌈w (k + 1)⌉₊).filter Nat.Prime) := by
        rw [Finset.disjoint_left]; intro q h1 h2
        have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1).2
        have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1; omega
      rw [hunion, Finset.sum_union hdisj]
  -- Subinterval bound for each j ∈ range M
  have hsub_bd : ∀ j ∈ Finset.range M,
      ∑ q ∈ (Finset.Ico ⌈w j⌉₊ ⌈w (j + 1)⌉₊).filter Nat.Prime, Fterm q ≤
        (∫ t in (α j)..(α (j + 1)), φ t / t) +
        120 * h * (Real.log (α (j + 1)) - Real.log (α j)) +
        4 * u * Cm / Real.log D₁ := by
    intro j hj
    have hj_lt : j < M := Finset.mem_range.mp hj
    have hαj := hα_mem j hj_lt.le
    have hαj1 := hα_mem (j + 1) hj_lt
    have hα_lt : α j < α (j + 1) := by dsimp only [α]; push_cast; linarith
    have hαj_pos : 0 < α j := by dsimp only [u] at hαj; linarith [hαj.1]
    have hαj1_pos : 0 < α (j + 1) := lt_trans hαj_pos hα_lt
    have hpt : ∀ q ∈ (Finset.Ico ⌈w j⌉₊ ⌈w (j + 1)⌉₊).filter Nat.Prime,
        Fterm q ≤ (φ (α j) + 60 * h) * omegaQuad g q := by
      intro q hq
      have hqI := Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1
      have hq_lo : w j ≤ (q : ℝ) := (Nat.le_ceil (w j)).trans (by exact_mod_cast hqI.1)
      have hq_hi : (q : ℝ) < w (j + 1) := Nat.lt_ceil.mp hqI.2
      have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (by linarith [hw_ge2 j hj_lt.le]) hq_lo
      set β : ℝ := Real.log (q : ℝ) / Real.log D₁
      have hβ_lo : α j ≤ β := by
        dsimp only [β]; rw [le_div_iff₀ hlogD1_pos, ← Real.log_rpow hD1_pos]
        exact Real.log_le_log (Real.rpow_pos_of_pos hD1_pos _) hq_lo
      have hβ_hi : β ≤ α (j + 1) := by
        dsimp only [β]; rw [div_le_iff₀ hlogD1_pos, ← Real.log_rpow hD1_pos]
        exact Real.log_le_log hq_pos hq_hi.le
      have hβ_mem : β ∈ Set.Icc (1 / u) (1 / v) := ⟨hαj.1.trans hβ_lo, hβ_hi.trans hαj1.2⟩
      have hF_eq : Fterm q = φ β * omegaQuad g q := by
        dsimp only [Fterm, φ]
        have h1 : Real.log (q : ℝ) / Real.log y = v * β := by
          rw [hlogy]; dsimp only [β]; field_simp [hlogD1_pos.ne', hv_pos.ne']
        have h2 : Real.log (D₁ / (q : ℝ)) / Real.log z = (1 - β) * u := by
          rw [Real.log_div hD1_pos.ne' hq_pos.ne', hlogz]; dsimp only [β]
          field_simp [hlogD1_pos.ne', hu_pos.ne']
        rw [h1, h2]; ring
      rw [hF_eq]
      have hφ_le : φ β ≤ φ (α j) + 60 * h := by
        have hlip := (abs_le.mp (hφ_lip β hβ_mem (α j) hαj)).2
        have habs : |β - α j| ≤ h := by
          rw [abs_of_nonneg (by linarith)]; dsimp only [α] at hβ_hi ⊢; push_cast at hβ_hi; linarith
        linarith
      exact mul_le_mul_of_nonneg_right hφ_le (omegaQuad_nonneg g q)
    have hsum_ω : ∑ q ∈ (Finset.Ico ⌈w j⌉₊ ⌈w (j + 1)⌉₊).filter Nat.Prime, omegaQuad g q ≤
        (Real.log (α (j + 1)) - Real.log (α j)) + u * Cm / Real.log D₁ := by
      have hm := (abs_le.mp (hmert (w j) (w (j + 1)) (hw_ge2 j hj_lt.le) (hw_mono j))).2
      have hlog_rat : Real.log (Real.log (w (j + 1)) / Real.log (w j)) = Real.log (α (j + 1)) - Real.log (α j) := by
        rw [Real.log_rpow hD1_pos, Real.log_rpow hD1_pos,
          mul_div_mul_right _ _ hlogD1_pos.ne', Real.log_div hαj1_pos.ne' hαj_pos.ne']
      have hcm_le : Cm / Real.log (w j) ≤ u * Cm / Real.log D₁ := by
        rw [Real.log_rpow hD1_pos]
        have h1 : (1 / u) * Real.log D₁ ≤ α j * Real.log D₁ :=
          mul_le_mul_of_nonneg_right hαj.1 hlogD1_pos.le
        have h2 := div_le_div_of_nonneg_left hCm.le (by positivity : 0 < (1 / u) * Real.log D₁) h1
        have hrew : Cm / ((1 / u) * Real.log D₁) = u * Cm / Real.log D₁ := by
          field_simp [hu_pos.ne', hlogD1_pos.ne']
        linarith
      linarith
    have hφ_nn : 0 ≤ φ (α j) + 60 * h := by linarith [(hφ_bds (α j) hαj).1, hh_pos]
    have hφ_le4 : φ (α j) + 60 * h ≤ 4 := by
      have h1 := (hφ_bds (α j) hαj).2.1
      have h2 : 60 * h ≤ 1 := (mul_le_mul_of_nonneg_left hh_le (by norm_num)).trans (by norm_num)
      linarith only [h1, h2]
    have hsub_cc : Set.Icc (α j) (α (j + 1)) ⊆ Set.Icc (1 / u) (1 / v) :=
      fun t ht => ⟨hαj.1.trans ht.1, ht.2.trans hαj1.2⟩
    have hInt_inv : ∫ t in (α j)..(α (j + 1)), (1 : ℝ) / t = Real.log (α (j + 1)) - Real.log (α j) := by
      have hderiv : ∀ t ∈ Set.uIcc (α j) (α (j + 1)), HasDerivAt Real.log (1 / t) t := by
        intro t ht; rw [Set.uIcc_of_le hα_lt.le] at ht
        have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le hαj_pos ht.1)
        simpa [one_div] using Real.hasDerivAt_log ht0
      have hcont : ContinuousOn (fun t : ℝ => (1 : ℝ) / t) (Set.uIcc (α j) (α (j + 1))) := by
        rw [Set.uIcc_of_le hα_lt.le]
        exact continuousOn_const.div continuousOn_id fun t ht => ne_of_gt (lt_of_lt_of_le hαj_pos ht.1)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    have hInt_cmp : φ (α j) * (Real.log (α (j + 1)) - Real.log (α j)) ≤
        (∫ t in (α j)..(α (j + 1)), φ t / t) + 60 * h * (Real.log (α (j + 1)) - Real.log (α j)) := by
      have hI_φ : IntervalIntegrable (fun t => φ t / t) MeasureTheory.volume (α j) (α (j + 1)) :=
        (hφdiv_cont.mono hsub_cc).intervalIntegrable_of_Icc hα_lt.le
      have hI_1 : IntervalIntegrable (fun t => (1 : ℝ) / t) MeasureTheory.volume (α j) (α (j + 1)) := by
        have hc : ContinuousOn (fun t : ℝ => (1 : ℝ) / t) (Set.Icc (α j) (α (j + 1))) :=
          continuousOn_const.div continuousOn_id fun t ht => ne_of_gt (lt_of_lt_of_le hαj_pos ht.1)
        exact hc.intervalIntegrable_of_Icc hα_lt.le
      have hI_l : IntervalIntegrable (fun t => (φ (α j) - 60 * h) * (1 / t)) MeasureTheory.volume (α j) (α (j + 1)) :=
        hI_1.const_mul _
      have hmono : ∫ t in (α j)..(α (j + 1)), (φ (α j) - 60 * h) * (1 / t) ≤
          ∫ t in (α j)..(α (j + 1)), φ t / t := by
        refine intervalIntegral.integral_mono_on hα_lt.le hI_l hI_φ fun t ht => ?_
        have ht_pos : 0 < t := lt_of_lt_of_le hαj_pos ht.1
        have hlip := (abs_le.mp (hφ_lip (α j) hαj t (hsub_cc ht))).2
        have habs : |α j - t| ≤ h := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.1])]
          dsimp only [α] at ht ⊢; push_cast at ht; linarith [ht.2]
        have hnum : φ (α j) - 60 * h ≤ φ t := by linarith
        rw [mul_one_div]; exact div_le_div_of_nonneg_right hnum ht_pos.le
      rw [intervalIntegral.integral_const_mul, hInt_inv] at hmono
      linarith
    calc ∑ q ∈ (Finset.Ico ⌈w j⌉₊ ⌈w (j + 1)⌉₊).filter Nat.Prime, Fterm q
        ≤ ∑ q ∈ (Finset.Ico ⌈w j⌉₊ ⌈w (j + 1)⌉₊).filter Nat.Prime, (φ (α j) + 60 * h) * omegaQuad g q :=
          Finset.sum_le_sum hpt
      _ = (φ (α j) + 60 * h) * ∑ q ∈ (Finset.Ico ⌈w j⌉₊ ⌈w (j + 1)⌉₊).filter Nat.Prime, omegaQuad g q := by
          rw [← Finset.mul_sum]
      _ ≤ (φ (α j) + 60 * h) * ((Real.log (α (j + 1)) - Real.log (α j)) + u * Cm / Real.log D₁) :=
          mul_le_mul_of_nonneg_left hsum_ω hφ_nn
      _ = φ (α j) * (Real.log (α (j + 1)) - Real.log (α j)) +
            60 * h * (Real.log (α (j + 1)) - Real.log (α j)) +
            (φ (α j) + 60 * h) * (u * Cm / Real.log D₁) := by ring
      _ ≤ (∫ t in (α j)..(α (j + 1)), φ t / t) + 120 * h * (Real.log (α (j + 1)) - Real.log (α j)) +
            4 * u * Cm / Real.log D₁ := by
          have hcm_nn : 0 ≤ u * Cm / Real.log D₁ := by positivity
          have hlast : (φ (α j) + 60 * h) * (u * Cm / Real.log D₁) ≤ 4 * u * Cm / Real.log D₁ := by
            have h1 := mul_le_mul_of_nonneg_right hφ_le4 hcm_nn
            have h2 : 4 * (u * Cm / Real.log D₁) = 4 * u * Cm / Real.log D₁ := by ring
            linarith only [h1, h2]
          linarith only [hInt_cmp, hlast]
  -- Sum subinterval bounds over j ∈ range M
  have hInt_sum : ∑ j ∈ Finset.range M, ∫ t in (α j)..(α (j + 1)), φ t / t =
      ∫ t in (1 / u)..(1 / v), φ t / t := by
    rw [← hα0, ← hαM]
    refine intervalIntegral.sum_integral_adjacent_intervals fun j hj => ?_
    have hαj := hα_mem j hj.le
    have hαj1 := hα_mem (j + 1) hj
    have hα_le : α j ≤ α (j + 1) := by dsimp only [α]; push_cast; linarith
    have hsub : Set.Icc (α j) (α (j + 1)) ⊆ Set.Icc (1 / u) (1 / v) :=
      fun t ht => ⟨hαj.1.trans ht.1, ht.2.trans hαj1.2⟩
    exact (hφdiv_cont.mono hsub).intervalIntegrable_of_Icc hα_le
  have hlog_sum : ∑ j ∈ Finset.range M, (Real.log (α (j + 1)) - Real.log (α j)) =
      Real.log (1 / v) - Real.log (1 / u) := by
    rw [Finset.sum_range_sub (fun j => Real.log (α j)), hα0, hαM]
  have hlog_le5 : Real.log (1 / v) - Real.log (1 / u) ≤ 5 := by
    rw [← Real.log_div (by positivity) (by positivity)]
    have := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < 1 / v) (by positivity : 0 < 1 / u))
    dsimp only [u, v] at this ⊢; linarith
  have herr1 : 120 * h * (Real.log (1 / v) - Real.log (1 / u)) ≤ 1 / 40000 := by
    have hlog_nn : 0 ≤ Real.log (1 / v) - Real.log (1 / u) :=
      sub_nonneg.mpr (Real.log_le_log (by positivity) (by dsimp only [u, v]; norm_num))
    have h1 : 120 * h * (Real.log (1 / v) - Real.log (1 / u)) ≤ 120 * (1 / 100000000) * 5 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hh_le (by norm_num)) hlog_le5 hlog_nn (by positivity)
    linarith only [h1, show 120 * (1 / 100000000 : ℝ) * 5 ≤ 1 / 40000 by norm_num]
  have herr2 : (M : ℝ) * (4 * u * Cm / Real.log D₁) ≤ 1 / 40000 := by
    have hrew : (M : ℝ) * (4 * u * Cm / Real.log D₁) = (4 * (M : ℝ) * u * Cm) / Real.log D₁ := by ring
    rw [hrew, div_le_iff₀ hlogD1_pos, hlogD1]
    have h1 : 4 * (M : ℝ) * u * Cm ≤ (1 / 40000 : ℝ) * ((1081 / 1000 : ℝ) * (200000 * (M : ℝ) * u * Cm)) := by
      have hrew1 : 4 * (M : ℝ) * u * Cm = 4 * ((M : ℝ) * u * Cm) := by ring
      have hrew2 : (1 / 40000 : ℝ) * ((1081 / 1000 : ℝ) * (200000 * (M : ℝ) * u * Cm)) =
          (5405 / 1000 : ℝ) * ((M : ℝ) * u * Cm) := by ring
      rw [hrew1, hrew2]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have h2 : (1 / 40000 : ℝ) * ((1081 / 1000 : ℝ) * (200000 * (M : ℝ) * u * Cm)) ≤
        (1 / 40000 : ℝ) * ((1081 / 1000 : ℝ) * Real.log (X : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogX_big (by norm_num)) (by norm_num)
    linarith only [h1, h2]
  change ∑ q ∈ (Finset.Ico ⌈z⌉₊ ⌈y⌉₊).filter Nat.Prime, Fterm q ≤ _
  rw [← hw0, ← hwM, hpart M]
  calc ∑ j ∈ Finset.range M, ∑ q ∈ (Finset.Ico ⌈w j⌉₊ ⌈w (j + 1)⌉₊).filter Nat.Prime, Fterm q
      ≤ ∑ j ∈ Finset.range M, ((∫ t in (α j)..(α (j + 1)), φ t / t) +
          120 * h * (Real.log (α (j + 1)) - Real.log (α j)) + 4 * u * Cm / Real.log D₁) :=
        Finset.sum_le_sum hsub_bd
    _ = (∑ j ∈ Finset.range M, ∫ t in (α j)..(α (j + 1)), φ t / t) +
          120 * h * (∑ j ∈ Finset.range M, (Real.log (α (j + 1)) - Real.log (α j))) +
          (M : ℝ) * (4 * u * Cm / Real.log D₁) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
    _ = (∫ t in (1 / u)..(1 / v), φ t / t) +
          120 * h * (Real.log (1 / v) - Real.log (1 / u)) +
          (M : ℝ) * (4 * u * Cm / Real.log D₁) := by rw [hInt_sum, hlog_sum]
    _ ≤ (∫ t in (1 / u)..(1 / v), φ t / t) + 1 / 20000 := by linarith

end Iwaniec1978

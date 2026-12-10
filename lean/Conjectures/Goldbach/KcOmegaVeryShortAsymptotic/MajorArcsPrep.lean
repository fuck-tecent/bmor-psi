import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.Basic
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.ShortParseval
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.MinorArcsChar
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.KcOmegaSingularSeriesV2

/-!
# Major-Arc Preparatory Lemmas and Pointwise GRH Bounds

Contains:
- `sum_divisors_sq_le`: `∑_{m=1}^M τ(m)^2 ≤ M * (1 + log M)^3`.
- `sum_inv_sqrt_le`: `∑_{e=1}^K 1 / √e ≤ 2 √K`.
- `Sbe_eq_Sstar_mul_rfun`, `Sstar_mul_rfun_le`, `rfun_mul_prime_of_gt`.
- Factorized exponential sum `S_j`, `S_Q`, `V_Q`, `E_set`, `Q_set`, `M_good`,
  `S_j_eq_sum_m`, `L2_norm_S_j`, and `fourier_coeff_S_total_mul_S_j`.
- Pointwise GRH approximations (`grh_exp_sum_vonMangoldt_approx`, `grh_S_tent_pointwise`,
  `grh_S_Q_pointwise`, `grh_prime_count_vs_inv_log`) derived from `GrhProgressionError`.
-/

namespace KcOmegaVeryShortAsymptotic.MajorArcs

open Finset Real Complex MeasureTheory Set
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.ShortParseval KcOmegaVeryShortAsymptotic.MinorArcs
open scoped BigOperators Classical

noncomputable section

/-! ### Elementary arithmetic sums -/

/-- Second moment of the divisor function: `∑_{m=1}^M τ(m)^2 ≤ M * (1 + log M)^3`. -/
lemma sum_divisors_sq_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, ((m.divisors.card : ℝ) ^ 2) ≤ (M : ℝ) * (1 + Real.log (M : ℝ)) ^ 3 := by
  have hswap : ∑ m ∈ Finset.Icc 1 M, ((m.divisors.card : ℝ) ^ 2) =
      ∑ d₁ ∈ Finset.Icc 1 M, ∑ d₂ ∈ Finset.Icc 1 M,
        (((Finset.Icc 1 M).filter (fun m => d₁ ∣ m ∧ d₂ ∣ m)).card : ℝ) := by
    have hpt : ∀ m ∈ Finset.Icc 1 M, ((m.divisors.card : ℝ) ^ 2) =
        ∑ d₁ ∈ Finset.Icc 1 M, ∑ d₂ ∈ Finset.Icc 1 M, (if d₁ ∣ m ∧ d₂ ∣ m then (1 : ℝ) else 0) := by
      intro m hm
      have hm1 := (Finset.mem_Icc.mp hm).1
      have hmM := (Finset.mem_Icc.mp hm).2
      have hdiv_sub : m.divisors = (Finset.Icc 1 M).filter (fun d => d ∣ m) := by
        ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hd, _⟩
          have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by omega)
          have hdM : d ≤ M := le_trans (Nat.le_of_dvd (by omega) hd) hmM
          exact ⟨⟨hd1, hdM⟩, hd⟩
        · rintro ⟨_, hd⟩; exact ⟨hd, by omega⟩
      have hsq : ((m.divisors.card : ℝ) ^ 2) =
          (∑ d₁ ∈ Finset.Icc 1 M, if d₁ ∣ m then (1 : ℝ) else 0) *
          (∑ d₂ ∈ Finset.Icc 1 M, if d₂ ∣ m then (1 : ℝ) else 0) := by
        rw [← Finset.sum_filter, ← hdiv_sub, Finset.sum_const, nsmul_eq_mul, mul_one, sq]
      rw [hsq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hswap]
  -- Bound card {m ∈ [1, M] : d₁ ∣ m ∧ d₂ ∣ m} ≤ M / lcm d₁ d₂
  have hmult : ∀ d₁ d₂ : ℕ, 1 ≤ d₁ → 1 ≤ d₂ →
      (((Finset.Icc 1 M).filter (fun m => d₁ ∣ m ∧ d₂ ∣ m)).card : ℝ) ≤
        (M : ℝ) / (Nat.lcm d₁ d₂ : ℝ) := by
    intro d₁ d₂ hd₁ hd₂
    let L := Nat.lcm d₁ d₂
    have hLpos : 0 < L := Nat.lcm_pos (by omega) (by omega)
    have hLposR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
    have hsub : (Finset.Icc 1 M).filter (fun m => d₁ ∣ m ∧ d₂ ∣ m) ⊆
        (Finset.Icc 1 (M / L)).image (fun k => k * L) := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      have hLdvd : L ∣ m := Nat.lcm_dvd hm.2.1 hm.2.2
      obtain ⟨k, hk⟩ := hLdvd
      rw [Finset.mem_image]
      refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, by linarith⟩
      · by_contra h0; push Not at h0
        have : k = 0 := by omega
        rw [this, mul_zero] at hk; omega
      · exact (Nat.le_div_iff_mul_le hLpos).mpr (by linarith)
    have hcard : ((Finset.Icc 1 M).filter (fun m => d₁ ∣ m ∧ d₂ ∣ m)).card ≤ M / L := by
      calc _ ≤ ((Finset.Icc 1 (M / L)).image (fun k => k * L)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (M / L)).card := Finset.card_image_le
        _ = M / L := by simp [Nat.card_Icc]
    have hdiv_le : ((M / L : ℕ) : ℝ) ≤ (M : ℝ) / (L : ℝ) := by
      rw [le_div_iff₀ hLposR]
      exact_mod_cast Nat.div_mul_le_self M L
    exact (Nat.cast_le.mpr hcard).trans hdiv_le
  -- Map (d₁, d₂) injectively to (g, a, b) = (gcd d₁ d₂, d₁/g, d₂/g) ∈ (Icc 1 M)^3 with lcm = g*a*b
  have h1 : ∑ d₁ ∈ Finset.Icc 1 M, ∑ d₂ ∈ Finset.Icc 1 M,
        (((Finset.Icc 1 M).filter (fun m => d₁ ∣ m ∧ d₂ ∣ m)).card : ℝ) ≤
      (M : ℝ) * ∑ p ∈ (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M), (1 : ℝ) / (Nat.lcm p.1 p.2 : ℝ) := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun d₁ hd₁ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d₂ hd₂ => ?_
    rw [mul_one_div]
    exact hmult d₁ d₂ (Finset.mem_Icc.mp hd₁).1 (Finset.mem_Icc.mp hd₂).1
  let f : ℕ × ℕ → ℕ × ℕ × ℕ := fun p =>
    (Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2)
  have hf_inj : Set.InjOn f ↑((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [f, Prod.mk.injEq] at heq
    rcases heq with ⟨hg, ha, hb⟩
    have hp1_1 : p₁.1 / Nat.gcd p₁.1 p₁.2 * Nat.gcd p₁.1 p₁.2 = p₁.1 :=
      Nat.div_mul_cancel (Nat.gcd_dvd_left p₁.1 p₁.2)
    have hp1_2 : p₁.2 / Nat.gcd p₁.1 p₁.2 * Nat.gcd p₁.1 p₁.2 = p₁.2 :=
      Nat.div_mul_cancel (Nat.gcd_dvd_right p₁.1 p₁.2)
    have hp2_1 : p₂.1 / Nat.gcd p₂.1 p₂.2 * Nat.gcd p₂.1 p₂.2 = p₂.1 :=
      Nat.div_mul_cancel (Nat.gcd_dvd_left p₂.1 p₂.2)
    have hp2_2 : p₂.2 / Nat.gcd p₂.1 p₂.2 * Nat.gcd p₂.1 p₂.2 = p₂.2 :=
      Nat.div_mul_cancel (Nat.gcd_dvd_right p₂.1 p₂.2)
    ext
    · exact hp1_1.symm.trans (by rw [ha, hg, hp2_1])
    · exact hp1_2.symm.trans (by rw [hb, hg, hp2_2])
  have hf_mem : ∀ p ∈ (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M),
      f p ∈ (Finset.Icc 1 M) ×ˢ ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)) := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    have hg_pos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left _ (by omega)
    have hg_le : Nat.gcd p.1 p.2 ≤ M := le_trans (Nat.gcd_le_left _ (by omega)) hp.1.2
    have ha_pos : 1 ≤ p.1 / Nat.gcd p.1 p.2 :=
      Nat.div_pos (Nat.gcd_le_left _ (by omega)) hg_pos
    have hb_pos : 1 ≤ p.2 / Nat.gcd p.1 p.2 :=
      Nat.div_pos (Nat.gcd_le_right _ (by omega)) hg_pos
    have ha_le : p.1 / Nat.gcd p.1 p.2 ≤ M := le_trans (Nat.div_le_self _ _) hp.1.2
    have hb_le : p.2 / Nat.gcd p.1 p.2 ≤ M := le_trans (Nat.div_le_self _ _) hp.2.2
    simp only [f, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨hg_pos, hg_le⟩, ⟨ha_pos, ha_le⟩, ⟨hb_pos, hb_le⟩⟩
  have hlcm_eq : ∀ p ∈ (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M),
      Nat.lcm p.1 p.2 = (f p).1 * (f p).2.1 * (f p).2.2 := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    have hg_pos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left _ (by omega)
    have hmul := Nat.gcd_mul_lcm p.1 p.2
    have h1' := Nat.div_mul_cancel (Nat.gcd_dvd_left p.1 p.2)
    have h2' := Nat.div_mul_cancel (Nat.gcd_dvd_right p.1 p.2)
    dsimp [f]
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    calc Nat.gcd p.1 p.2 * Nat.lcm p.1 p.2 = p.1 * p.2 := hmul
      _ = (p.1 / Nat.gcd p.1 p.2 * Nat.gcd p.1 p.2) * (p.2 / Nat.gcd p.1 p.2 * Nat.gcd p.1 p.2) := by
          rw [h1', h2']
      _ = Nat.gcd p.1 p.2 * (Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) * (p.2 / Nat.gcd p.1 p.2)) := by
          ring
  have h2 : ∑ p ∈ (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M), (1 : ℝ) / (Nat.lcm p.1 p.2 : ℝ) ≤
      (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ)) ^ 3 := by
    have heq_img : ∑ p ∈ (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M), (1 : ℝ) / (Nat.lcm p.1 p.2 : ℝ) =
        ∑ q ∈ ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).image f,
          (1 : ℝ) / ((q.1 : ℝ) * (q.2.1 : ℝ) * (q.2.2 : ℝ)) := by
      rw [Finset.sum_image hf_inj]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [hlcm_eq p hp]; push_cast; rfl
    rw [heq_img]
    have hsub_img : ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).image f ⊆
        (Finset.Icc 1 M) ×ˢ ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)) := by
      intro q hq; rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩; exact hf_mem p hp
    have h3 : ∑ q ∈ ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).image f,
          (1 : ℝ) / ((q.1 : ℝ) * (q.2.1 : ℝ) * (q.2.2 : ℝ)) ≤
        ∑ q ∈ (Finset.Icc 1 M) ×ˢ ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)),
          (1 : ℝ) / ((q.1 : ℝ) * (q.2.1 : ℝ) * (q.2.2 : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => by positivity)
    have hcube : ∑ q ∈ (Finset.Icc 1 M) ×ˢ ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)),
          (1 : ℝ) / ((q.1 : ℝ) * (q.2.1 : ℝ) * (q.2.2 : ℝ)) =
        (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ)) ^ 3 := by
      rw [Finset.sum_product]
      simp_rw [Finset.sum_product]
      have hfactor : ∀ g : ℕ, ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 M,
            (1 : ℝ) / ((g : ℝ) * (a : ℝ) * (b : ℝ)) =
          ((1 : ℝ) / (g : ℝ)) * (∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / (a : ℝ)) *
            (∑ b ∈ Finset.Icc 1 M, (1 : ℝ) / (b : ℝ)) := by
        intro g
        have hinner : ∀ a : ℕ, ∑ b ∈ Finset.Icc 1 M, (1 : ℝ) / ((g : ℝ) * (a : ℝ) * (b : ℝ)) =
            ((1 : ℝ) / (g : ℝ)) * ((1 : ℝ) / (a : ℝ)) * ∑ b ∈ Finset.Icc 1 M, (1 : ℝ) / (b : ℝ) := by
          intro a; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum]
      simp_rw [hfactor, ← Finset.sum_mul]
      ring
    linarith
  have hharm := sum_inv_Icc_le_one_add_log M hM
  have hharm_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  calc ∑ d₁ ∈ Finset.Icc 1 M, ∑ d₂ ∈ Finset.Icc 1 M,
        (((Finset.Icc 1 M).filter (fun m => d₁ ∣ m ∧ d₂ ∣ m)).card : ℝ)
      ≤ (M : ℝ) * (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ)) ^ 3 :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg M))
    _ ≤ (M : ℝ) * (1 + Real.log (M : ℝ)) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hharm_nn hharm 3) (Nat.cast_nonneg M)

/-- Elementary reciprocal square-root sum: `∑_{e=1}^K 1 / √e ≤ 2 √K`. -/
lemma sum_inv_sqrt_le (K : ℕ) :
    ∑ e ∈ Finset.Icc 1 K, 1 / Real.sqrt (e : ℝ) ≤ 2 * Real.sqrt (K : ℝ) := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext e; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega)]
    have hstep : 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ 2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
      have hk1pos : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hkle : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
      have hsum_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) := by
        linarith [Real.sqrt_nonneg (k : ℝ)]
      have hdiff : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
        have hsq1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) + 1 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; rfl
        have hsq0 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
        nlinarith
      rw [div_le_iff₀ hk1pos]
      nlinarith
    linarith

/-! ### Singular series identities and upper bounds -/

/-- The Euler product `Sbe e N` from `KcOmegaSingularSeriesV2` equals `Sstar N * rfun N e`. -/
lemma Sbe_eq_Sstar_mul_rfun {N e : ℕ} (hN : 1 ≤ N) (he : 1 ≤ e) :
    (if Nat.Coprime e N ∧ Even (N * e) then
      ∏' p : ℕ, if Nat.Prime p then
        (if p ∣ N * e then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2) else 1
    else 0) = Sstar N * rfun N e := by
  by_cases hcond : Nat.Coprime e N ∧ Even (N * e)
  · rw [ite_eq_left_iff.mpr fun hc => (hc hcond).elim]
    rcases hcond with ⟨hcop, heven⟩
    unfold Sstar rfun rho
    rw [ite_eq_left_iff.mpr fun hc => (hc ⟨hcop, heven⟩).elim]
    let f : ℕ → ℝ := fun p => if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
    let S : Finset ℕ := (N * e).primeFactors.filter (fun p => 2 < p)
    let h : ℕ → ℝ := fun p => if p = 2 then 2 else if p ∈ S then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1
    have hpt : ∀ p : ℕ, (if Nat.Prime p then
          (if p ∣ N * e then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2) else 1) =
        f p * h p := by
      intro p
      by_cases hp : Nat.Prime p
      · by_cases hp2 : p = 2
        · subst hp2
          have h2dvd : 2 ∣ N * e := even_iff_two_dvd.mp heven
          simp only [hp, h2dvd, ↓reduceIte, f, h, lt_irrefl, and_false, one_mul]
          norm_num
        · have hgt2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
          by_cases hdvd : p ∣ N * e
          · have hmemS : p ∈ S := Finset.mem_filter.mpr
              ⟨Nat.mem_primeFactors.mpr ⟨hp, hdvd, by positivity⟩, hgt2⟩
            simp only [hp, hdvd, hgt2, hp2, hmemS, and_self, ↓reduceIte, f, h]
            have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
            have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
            have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
            field_simp [h1, h2]; ring
          · have hnotS : p ∉ S := fun hm => hdvd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hm).1)
            simp only [hp, hdvd, hgt2, hp2, hnotS, and_self, ↓reduceIte, f, h, mul_one]
      · have hp2 : p ≠ 2 := fun h2 => hp (h2 ▸ Nat.prime_two)
        have hnotS : p ∉ S := fun hm => hp (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hm).1)
        simp only [hp, hp2, hnotS, false_and, ↓reduceIte, f, h, mul_one]
    simp_rw [hpt]
    have hmul_f : Multipliable f := multipliable_C2_factor
    have hsupp : ∀ p : ℕ, p ∉ insert 2 S → h p = 1 := by
      intro p hp
      rw [Finset.mem_insert] at hp; push Not at hp
      simp only [h, hp.1, hp.2, ↓reduceIte]
    have hmul_h : Multipliable h := multipliable_of_ne_finset_one hsupp
    rw [hmul_f.tprod_mul hmul_h, tprod_eq_prod hsupp]
    have h2notS : 2 ∉ S := by simp [S]
    rw [Finset.prod_insert h2notS]
    have hh2 : h 2 = 2 := by simp [h]
    rw [hh2]
    have hprodS : ∏ p ∈ S, h p = ∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hgt2 : 2 < p := (Finset.mem_filter.mp hp).2
      have hne2 : p ≠ 2 := by omega
      simp only [h, hne2, hp, ↓reduceIte]
    rw [hprodS]
    have hSunion : S = N.primeFactors.filter (fun p => 2 < p) ∪ e.primeFactors.filter (fun p => 2 < p) := by
      dsimp [S]
      rw [Nat.primeFactors_mul (by omega) (by omega), Finset.filter_union]
    have hSdisj : Disjoint (N.primeFactors.filter (fun p => 2 < p)) (e.primeFactors.filter (fun p => 2 < p)) := by
      rw [Finset.disjoint_left]
      intro p hpN hpe
      have hd1 : p ∣ N := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpN).1
      have hd2 : p ∣ e := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpe).1
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpN).1
      have hgcd : p ∣ Nat.gcd e N := Nat.dvd_gcd hd2 hd1
      rw [hcop.gcd_eq_one] at hgcd
      exact hp.not_dvd_one hgcd
    rw [hSunion, Finset.prod_union hSdisj]
    change C2 * (2 * ((∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        ∏ p ∈ e.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2))) = _
    ring
  · rw [ite_eq_right_iff.mpr fun h => (hcond h).elim]
    unfold rfun
    rw [ite_eq_right_iff.mpr fun h => (hcond h).elim, mul_zero]

/-- Uniform upper bound `Sstar N * rfun N e ≤ 1800 * (log(N * e + 2))^4`. -/
lemma Sstar_mul_rfun_le {N e : ℕ} (hN : 1 ≤ N) (he : 1 ≤ e) :
    Sstar N * rfun N e ≤ 1800 * (Real.log ((N * e : ℕ) + 2 : ℝ)) ^ 4 := by
  by_cases hcond : Nat.Coprime e N ∧ Even (N * e)
  · rcases hcond with ⟨hcop, heven⟩
    unfold Sstar rfun rho
    rw [ite_eq_left_iff.mpr fun hc => (hc ⟨hcop, heven⟩).elim]
    have hSunion : (N * e).primeFactors.filter (fun p => 2 < p) =
        N.primeFactors.filter (fun p => 2 < p) ∪ e.primeFactors.filter (fun p => 2 < p) := by
      rw [Nat.primeFactors_mul (by omega) (by omega), Finset.filter_union]
    have hSdisj : Disjoint (N.primeFactors.filter (fun p => 2 < p)) (e.primeFactors.filter (fun p => 2 < p)) := by
      rw [Finset.disjoint_left]
      intro p hpN hpe
      have hd1 : p ∣ N := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpN).1
      have hd2 : p ∣ e := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpe).1
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpN).1
      have hgcd : p ∣ Nat.gcd e N := Nat.dvd_gcd hd2 hd1
      rw [hcop.gcd_eq_one] at hgcd
      exact hp.not_dvd_one hgcd
    have hprod_comb : (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (∏ p ∈ e.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) =
        ∏ p ∈ (N * e).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      rw [hSunion, Finset.prod_union hSdisj]
    have hprod_le : ∏ p ∈ (N * e).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤
        ((N * e : ℕ) / (Nat.totient (N * e) : ℝ)) ^ 2 := by
      -- For every prime p ≥ 3, (p - 1) / (p - 2) ≤ (p / (p - 1))^2
      have h1 : ∏ p ∈ (N * e).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤
          ∏ p ∈ (N * e).primeFactors.filter (fun p => 2 < p), ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := by
        refine prod_le_prod_real _ _ _ (fun p hp => ?_) (fun p hp => ?_)
        · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (Finset.mem_filter.mp hp).2; omega)
          have h1' : (0 : ℝ) < (p : ℝ) - 2 := by linarith
          have h2' : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          positivity
        · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (Finset.mem_filter.mp hp).2; omega)
          have h1' : (0 : ℝ) < (p : ℝ) - 2 := by linarith
          have h2' : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          rw [div_pow, div_le_div_iff₀ h1' (by positivity)]
          nlinarith
      have h2 : ∏ p ∈ (N * e).primeFactors.filter (fun p => 2 < p), ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 ≤
          ∏ p ∈ (N * e).primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := by
        have hsub : (N * e).primeFactors.filter (fun p => 2 < p) ⊆ (N * e).primeFactors :=
          Finset.filter_subset _ _
        rw [← Finset.prod_sdiff hsub]
        have hge1 : 1 ≤ ∏ p ∈ (N * e).primeFactors \ (N * e).primeFactors.filter (fun p => 2 < p),
            ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := by
          refine one_le_prod_real _ _ fun p hp => ?_
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).two_le
          have h1' : (1 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
            rw [one_le_div (by linarith)]; linarith
          nlinarith
        have hnn : 0 ≤ ∏ p ∈ (N * e).primeFactors.filter (fun p => 2 < p), ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 :=
          Finset.prod_nonneg fun _ _ => sq_nonneg _
        nlinarith
      have htot_eq : ∏ p ∈ (N * e).primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 =
          (((N * e : ℕ) : ℝ) / (Nat.totient (N * e) : ℝ)) ^ 2 := by
        rw [Finset.prod_pow]
        congr 1
        have hphi := Nat.totient_eq_mul_prod_factors (N * e)
        have hphiR : (Nat.totient (N * e) : ℝ) = ((N * e : ℕ) : ℝ) *
            ∏ p ∈ (N * e).primeFactors, (1 - ((p : ℝ))⁻¹) := by
          have h1' : (Nat.totient (N * e) : ℚ) = ((N * e : ℕ) : ℚ) *
              ∏ p ∈ (N * e).primeFactors, (1 - ((p : ℚ))⁻¹) := hphi
          simpa [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_inv] using
            congrArg (fun x : ℚ => (x : ℝ)) h1'
        rw [hphiR]
        have hne : ((N * e : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show N * e ≠ 0 by positivity)
        rw [div_mul_eq_div_div, div_self hne, one_div, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        field_simp [hp0, hp1]
      exact (h1.trans h2).trans (le_of_eq htot_eq)
    have hdt := div_totient_le (q := N * e) (by nlinarith)
    have hdt2 : (((N * e : ℕ) : ℝ) / (Nat.totient (N * e) : ℝ)) ^ 2 ≤
        (30 * (Real.log ((N * e : ℕ) + 2 : ℝ)) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdt 2
    have hC2 := C2_le_one
    have hC2_nn : 0 ≤ C2 := le_trans (by norm_num) C2_ge_half
    have hprod_nn : 0 ≤ ∏ p ∈ (N * e).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
      Finset.prod_nonneg fun p hp => by
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (Finset.mem_filter.mp hp).2; omega)
        have h1' : (0 : ℝ) < (p : ℝ) - 2 := by linarith
        have h2' : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        positivity
    calc 2 * C2 * (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          (∏ p ∈ e.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2))
        = 2 * C2 * ∏ p ∈ (N * e).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
          rw [mul_assoc, hprod_comb]
      _ ≤ 2 * 1 * (30 * (Real.log ((N * e : ℕ) + 2 : ℝ)) ^ 2) ^ 2 := by
          have h1' : 2 * C2 ≤ 2 * 1 := by linarith
          exact mul_le_mul h1' (hprod_le.trans hdt2) hprod_nn (by norm_num)
      _ = 1800 * (Real.log ((N * e : ℕ) + 2 : ℝ)) ^ 4 := by ring
  · unfold rfun
    rw [ite_eq_right_iff.mpr fun h => (hcond h).elim, mul_zero]
    positivity

/-- Splitting `rfun N (e * q)` when `q > maxPrimeFactor e`, `q > 2`, and `¬ (q ∣ N)`. -/
lemma rfun_mul_prime_of_gt {N e q : ℕ} (he : 1 ≤ e) (hq : q.Prime) (hq2 : 2 < q)
    (hgt : maxPrimeFactor e < q) (hndvd : ¬ (q ∣ N)) :
    rfun N (e * q) = rfun N e * (1 + 1 / ((q : ℝ) - 2)) := by
  have hcop_iff : (Nat.Coprime (e * q) N ∧ Even (N * (e * q))) ↔ (Nat.Coprime e N ∧ Even (N * e)) := by
    have hcop_q : Nat.Coprime q N := hq.coprime_iff_not_dvd.mpr hndvd
    have hcop_eq : Nat.Coprime (e * q) N ↔ Nat.Coprime e N :=
      ⟨fun h => h.coprime_mul_right, fun h => h.mul_left hcop_q⟩
    have hodd_q : Odd q := hq.odd_of_ne_two (by omega)
    have heven_eq : Even (N * (e * q)) ↔ Even (N * e) := by
      rw [← mul_assoc, Nat.even_mul]; simp [Nat.not_even_iff_odd.mpr hodd_q]
    exact and_congr hcop_eq heven_eq
  unfold rfun
  by_cases hcond : Nat.Coprime e N ∧ Even (N * e)
  · rw [ite_eq_left_iff.mpr fun hc => (hc (hcop_iff.mpr hcond)).elim,
        ite_eq_left_iff.mpr fun hc => (hc hcond).elim]
    unfold rho
    have hnot_mem : q ∉ e.primeFactors := by
      intro hm; have := le_maxPrimeFactor hm; omega
    have hpf : (e * q).primeFactors = insert q e.primeFactors := by
      rw [Nat.primeFactors_mul (by omega) hq.ne_zero, hq.primeFactors, Finset.union_comm, Finset.singleton_union]
    rw [hpf, Finset.filter_insert, ite_eq_left_iff.mpr fun hc => (hc hq2).elim,
        Finset.prod_insert (by intro hm; exact hnot_mem (Finset.mem_filter.mp hm).1), mul_comm]
    congr 1
    have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 3 ≤ q by omega)
    have hne : (q : ℝ) - 2 ≠ 0 := by linarith
    field_simp [hne]; ring
  · rw [ite_eq_right_iff.mpr fun h => (hcond (hcop_iff.mp h)).elim,
        ite_eq_right_iff.mpr fun h => (hcond h).elim, zero_mul]

/-! ### Factorized exponential sum `S_j` and exact Fourier coefficient -/

/-- Set of cofactors `e ≤ 2X / Y_sm` with `Ω(e) = j - 1` (and squarefree if `sqfree = true`). -/
def E_set (X : ℕ) (Y_sm : ℝ) (j : ℕ) (sqfree : Bool) : Finset ℕ :=
  (Finset.Icc 1 ⌊2 * (X : ℝ) / Y_sm⌋₊).filter (fun e =>
    ArithmeticFunction.cardFactors e = j - 1 ∧ (sqfree = true → Squarefree e))

/-- Set of large prime factors `q ∈ (max(P^+(e), Y_sm), 2X / e]`. -/
def Q_set (X : ℕ) (Y_sm : ℝ) (e : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 * X / e)).filter (fun q =>
    Nat.Prime q ∧ (maxPrimeFactor e : ℝ) < (q : ℝ) ∧ Y_sm < (q : ℝ))

/-- Integer range corresponding to `Q_set`: `n ∈ (max(P^+(e), Y_sm), 2X / e]`. -/
def Q_int (X : ℕ) (Y_sm : ℝ) (e : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 * X / e)).filter (fun n =>
    (maxPrimeFactor e : ℝ) < (n : ℝ) ∧ Y_sm < (n : ℝ))

/-- Set of good integers `m ∈ [1, 2X]` with `Ω(m) = j`, `P^+(m) > Y_sm`, `¬ P^+(m)^2 ∣ m`
(and squarefree if `sqfree = true`). -/
def M_good (X : ℕ) (Y_sm : ℝ) (j : ℕ) (sqfree : Bool) : Finset ℕ :=
  (Finset.Icc 1 (2 * X)).filter (fun m =>
    ArithmeticFunction.cardFactors m = j ∧
    (sqfree = true → Squarefree m) ∧
    Y_sm < (maxPrimeFactor m : ℝ) ∧
    ¬ ((maxPrimeFactor m) ^ 2 ∣ m))

/-- Prime exponential sum `S_Q(X, Y_sm, e, θ) = ∑_{q ∈ Q_set} ee(θ * q)`. -/
def S_Q (X : ℕ) (Y_sm : ℝ) (e : ℕ) (θ : ℝ) : ℂ :=
  ∑ q ∈ Q_set X Y_sm e, ee (θ * (q : ℝ))

/-- Logarithmic smooth sum `V_Q(X, Y_sm, e, η) = ∑_{n ∈ Q_int} (1 / log n) * ee(η * n)`. -/
def V_Q (X : ℕ) (Y_sm : ℝ) (e : ℕ) (η : ℝ) : ℂ :=
  ∑ n ∈ Q_int X Y_sm e, ((1 / Real.log (n : ℝ) : ℝ) : ℂ) * ee (η * (n : ℝ))

/-- Factorized exponential sum `S_j(X, Y_sm, j, sqfree, θ) = ∑_{e ∈ E_set} S_Q e (θ * e)`. -/
def S_j (X : ℕ) (Y_sm : ℝ) (j : ℕ) (sqfree : Bool) (θ : ℝ) : ℂ :=
  ∑ e ∈ E_set X Y_sm j sqfree, S_Q X Y_sm e (θ * (e : ℝ))

/-- Exact bijection between `{(e, q) : e ∈ E_set, q ∈ Q_set e}` and `M_good`. -/
lemma S_j_eq_sum_m {X j : ℕ} {Y_sm : ℝ} {sqfree : Bool} (hj : 1 ≤ j) (hY : 2 ≤ Y_sm) (θ : ℝ) :
    S_j X Y_sm j sqfree θ = ∑ m ∈ M_good X Y_sm j sqfree, ee (θ * (m : ℝ)) := by
  unfold S_j S_Q
  have hsig : ∑ e ∈ E_set X Y_sm j sqfree, ∑ q ∈ Q_set X Y_sm e, ee (θ * (e : ℝ) * (q : ℝ)) =
      ∑ p ∈ (E_set X Y_sm j sqfree).sigma (fun e => Q_set X Y_sm e),
        ee (θ * ((p.1 * p.2 : ℕ) : ℝ)) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun q _ => ?_
    congr 1; push_cast; ring
  rw [hsig]
  refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_sigma] at hp
    have he := Finset.mem_filter.mp hp.1
    have hq := Finset.mem_filter.mp hp.2
    have he1 : 1 ≤ p.1 := (Finset.mem_Icc.mp he.1).1
    have hq1 : 1 ≤ p.2 := (Finset.mem_Icc.mp hq.1).1
    have hq_le : p.2 ≤ 2 * X / p.1 := (Finset.mem_Icc.mp hq.1).2
    have hprod_le : p.1 * p.2 ≤ 2 * X := by
      calc p.1 * p.2 ≤ p.1 * (2 * X / p.1) := Nat.mul_le_mul_left p.1 hq_le
        _ ≤ 2 * X := Nat.mul_div_le (2 * X) p.1
    have hmax_lt : maxPrimeFactor p.1 < p.2 := by exact_mod_cast hq.2.2.1
    have hmax_eq : maxPrimeFactor (p.1 * p.2) = p.2 :=
      maxPrimeFactor_mul_eq_right he1 hq.2.1 hmax_lt
    have hndvd : ¬ (p.2 ∣ p.1) := not_dvd_of_maxPrimeFactor_lt he1 hq.2.1 hmax_lt
    have hnsq : ¬ (p.2 ^ 2 ∣ p.1 * p.2) := by
      intro hd
      rw [sq] at hd
      have : p.2 ∣ p.1 := (mul_dvd_mul_iff_right hq.2.1.ne_zero).mp (by simpa [mul_comm] using hd)
      exact hndvd this
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hprod_le⟩, ?_, ?_, ?_, ?_⟩
    · rw [cardFactors_mul_prime he1 hq.2.1, he.2.1]; omega
    · intro hsf
      exact (squarefree_mul_prime_iff he1 hq.2.1 hmax_lt).mpr (he.2.2 hsf)
    · rw [hmax_eq]; exact hq.2.2.2
    · rw [hmax_eq]; exact hnsq
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_sigma] at hp₁ hp₂
    have he1 := Finset.mem_filter.mp hp₁.1
    have hq1 := Finset.mem_filter.mp hp₁.2
    have he2 := Finset.mem_filter.mp hp₂.1
    have hq2 := Finset.mem_filter.mp hp₂.2
    have hlt1 : maxPrimeFactor p₁.1 < p₁.2 := by exact_mod_cast hq1.2.2.1
    have hlt2 : maxPrimeFactor p₂.1 < p₂.2 := by exact_mod_cast hq2.2.2.1
    have hpair := eq_of_mul_maxPrimeFactor (Finset.mem_Icc.mp he1.1).1 (Finset.mem_Icc.mp he2.1).1
      hq1.2.1 hq2.2.1 hlt1 hlt2 heq
    cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at hpair ⊢
    exact hpair
  · intro m hm
    rw [M_good, Finset.mem_filter, Finset.mem_Icc] at hm
    rcases hm with ⟨⟨hm1, hm2X⟩, hΩ, hsf, hYlt, hnsq⟩
    have hm2 : 2 ≤ m := by
      by_contra hlt; push Not at hlt
      have hm_eq : m = 1 := by omega
      subst hm_eq
      have : maxPrimeFactor 1 = 0 := by simp [maxPrimeFactor]
      rw [this] at hYlt; norm_num at hYlt; linarith
    let q := maxPrimeFactor m
    have hq : q.Prime := maxPrimeFactor_prime hm2
    have hqdvd : q ∣ m := maxPrimeFactor_dvd hm2
    let e := m / q
    have heq_mul : e * q = m := Nat.div_mul_cancel hqdvd
    have he1 : 1 ≤ e := Nat.div_pos (Nat.le_of_dvd (by omega) hqdvd) hq.pos
    have hndvd : ¬ (q ∣ e) := by
      intro hd
      have h1 : q ^ 2 ∣ m := by rw [sq, ← heq_mul]; exact mul_dvd_mul_right hd q
      exact hnsq h1
    have hmax_lt : maxPrimeFactor e < q := by
      by_cases he2 : 2 ≤ e
      · have hp_mem : maxPrimeFactor e ∈ e.primeFactors := maxPrimeFactor_mem he2
        have hpm_mem : maxPrimeFactor e ∈ m.primeFactors := by
          rw [← heq_mul, Nat.primeFactors_mul (by omega) hq.ne_zero]
          exact Finset.mem_union_left _ hp_mem
        have hle : maxPrimeFactor e ≤ q := le_maxPrimeFactor hpm_mem
        have hne : maxPrimeFactor e ≠ q := fun heq => hndvd (heq ▸ maxPrimeFactor_dvd he2)
        omega
      · have : e = 1 := by omega
        rw [this]; simp [maxPrimeFactor]; exact hq.pos
    have he_le : e ≤ ⌊2 * (X : ℝ) / Y_sm⌋₊ := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ (by linarith)]
      have h1 : (e : ℝ) * Y_sm ≤ (e : ℝ) * (q : ℝ) :=
        mul_le_mul_of_nonneg_left hYlt.le (Nat.cast_nonneg e)
      have h2 : (e : ℝ) * (q : ℝ) = (m : ℝ) := by exact_mod_cast heq_mul
      have h3 : (m : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hm2X
      linarith
    have hΩe : ArithmeticFunction.cardFactors e = j - 1 := by
      have := cardFactors_mul_prime he1 hq
      rw [heq_mul, hΩ] at this; omega
    have hsfe : sqfree = true → Squarefree e := fun hs =>
      (squarefree_mul_prime_iff he1 hq hmax_lt).mp (heq_mul.symm ▸ hsf hs)
    have hq_le : q ≤ 2 * X / e := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    refine ⟨⟨e, q⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, heq_mul⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he1, he_le⟩, hΩe, hsfe⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.pos, hq_le⟩, hq, by exact_mod_cast hmax_lt, hYlt⟩
  · intro _ _; rfl

lemma continuous_S_j (X j : ℕ) (Y_sm : ℝ) (sqfree : Bool) : Continuous (S_j X Y_sm j sqfree) := by
  unfold S_j S_Q
  refine continuous_sum_helper _ _ fun e _ => continuous_sum_helper _ _ fun q _ => ?_
  exact (continuous_ee_mul ((e : ℝ) * (q : ℝ))).congr fun θ => by congr 1; ring

lemma periodic_S_j (X j : ℕ) (Y_sm : ℝ) (sqfree : Bool) : Function.Periodic (S_j X Y_sm j sqfree) 1 := by
  intro θ; unfold S_j S_Q
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun q _ => ?_
  rw [show (θ + 1) * (e : ℝ) * (q : ℝ) = θ * (e : ℝ) * (q : ℝ) + (((e * q : ℕ) : ℤ) : ℝ) by
        push_cast; ring, ee_add_int]

lemma norm_S_j_le {X j : ℕ} {Y_sm : ℝ} {sqfree : Bool} (hj : 1 ≤ j) (hY : 2 ≤ Y_sm) (θ : ℝ) :
    ‖S_j X Y_sm j sqfree θ‖ ≤ 2 * (X : ℝ) := by
  rw [S_j_eq_sum_m hj hY]
  calc ‖∑ m ∈ M_good X Y_sm j sqfree, ee (θ * (m : ℝ))‖
      ≤ ∑ m ∈ M_good X Y_sm j sqfree, ‖ee (θ * (m : ℝ))‖ := norm_sum_le _ _
    _ = ((M_good X Y_sm j sqfree).card : ℝ) := by simp [norm_ee]
    _ ≤ ((Finset.Icc 1 (2 * X)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    _ = 2 * (X : ℝ) := by rw [Nat.card_Icc]; push_cast; ring

/-- Parseval L² norm of `S_j`: `∫_0^1 ‖S_j θ‖^2 dθ ≤ 2 * X`. -/
lemma L2_norm_S_j {X j : ℕ} {Y_sm : ℝ} {sqfree : Bool} (hj : 1 ≤ j) (hY : 2 ≤ Y_sm) :
    ∫ θ in (0 : ℝ)..1, ‖S_j X Y_sm j sqfree θ‖ ^ 2 ≤ 2 * (X : ℝ) := by
  let I : Finset ℤ := (Finset.Icc 1 (2 * X)).image Int.ofNat
  let c : ℤ → ℂ := fun k => if k.toNat ∈ M_good X Y_sm j sqfree then (1 : ℂ) else 0
  have h1 : ∀ θ : ℝ, S_j X Y_sm j sqfree θ = ∑ k ∈ I, c k * ee ((k : ℝ) * θ) := by
    intro θ
    rw [S_j_eq_sum_m hj hY]
    dsimp [I, c]
    rw [Finset.sum_image (fun x _ y _ h => Int.ofNat.inj h)]
    simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun m _ => by simp [mul_comm])
    ext m; simp only [Finset.mem_filter, M_good, Int.ofNat_eq_natCast, Int.toNat_natCast]; tauto
  have hP := parseval_trig_poly_unit (I := I) c
  have hP' : ∫ θ in (0 : ℝ)..1, ‖S_j X Y_sm j sqfree θ‖ ^ 2 =
      ∑ m ∈ Finset.Icc 1 (2 * X), ‖if m ∈ M_good X Y_sm j sqfree then (1 : ℂ) else 0‖ ^ 2 := by
    simp_rw [h1]
    rw [hP]
    dsimp [I, c]
    rw [Finset.sum_image (fun x _ y _ h => Int.ofNat.inj h)]
    simp
  rw [hP']
  calc ∑ m ∈ Finset.Icc 1 (2 * X), ‖if m ∈ M_good X Y_sm j sqfree then (1 : ℂ) else 0‖ ^ 2
      ≤ ∑ _m ∈ Finset.Icc 1 (2 * X), (1 : ℝ) := by
        refine Finset.sum_le_sum fun m _ => ?_
        split_ifs <;> norm_num
    _ = 2 * (X : ℝ) := by rw [Finset.sum_const, Nat.card_Icc]; simp

set_option maxHeartbeats 800000 in
/-- Exact Fourier coefficient of `S_total M₀ R_tent * S_j`:
for `N ≤ 2 * X` and `2 * X ≤ 4 * (2 ^ R_tent * M₀)`,
`∫_0^1 S_total(θ) S_j(θ) e(-N θ) dθ = ∑_{m ∈ M_good, m < N} phiTotal(N - m) * Λ(N - m)`. -/
lemma fourier_coeff_S_total_mul_S_j {X M₀ R_tent j N : ℕ} {Y_sm : ℝ} {sqfree : Bool}
    (hj : 1 ≤ j) (hY : 2 ≤ Y_sm) (hNX : N ≤ 2 * X) (hcov : 2 * X ≤ 4 * (2 ^ R_tent * M₀)) :
    ∫ θ in (0 : ℝ)..1, S_total M₀ R_tent θ * S_j X Y_sm j sqfree θ * ee (-(N : ℝ) * θ) =
      ∑ m ∈ (M_good X Y_sm j sqfree).filter (fun m => m < N),
        ((phiTotal M₀ R_tent (N - m) * ArithmeticFunction.vonMangoldt (N - m) : ℝ) : ℂ) := by
  let Mmax : ℕ := 4 * (2 ^ R_tent * M₀)
  have hStot_eq : ∀ θ : ℝ, S_total M₀ R_tent θ =
      ∑ n ∈ Finset.Icc 1 Mmax,
        ((phiTotal M₀ R_tent n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (θ * (n : ℝ)) := by
    intro θ
    unfold S_total S_tent phiTotal
    have h1 : ∀ r ∈ Finset.range (R_tent + 1),
        ∑ n ∈ Finset.Icc 1 (4 * (2 ^ r * M₀)),
          ((tent (2 ^ r * M₀) n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (θ * (n : ℝ)) =
        ∑ n ∈ Finset.Icc 1 Mmax,
          ((tent (2 ^ r * M₀) n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (θ * (n : ℝ)) := by
      intro r hr
      rw [Finset.mem_range] at hr
      have hpow : 2 ^ r ≤ 2 ^ R_tent := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hsub : Finset.Icc 1 (4 * (2 ^ r * M₀)) ⊆ Finset.Icc 1 Mmax :=
        Finset.Icc_subset_Icc_right (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right M₀ hpow))
      refine Finset.sum_subset hsub fun n hn hnot => ?_
      rw [Finset.mem_Icc] at hn hnot
      have hge : 4 * (2 ^ r * M₀) ≤ n := by omega
      rw [tent_eq_zero_of_ge _ n hge]; simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_mul]
    simp_rw [Complex.ofReal_sum, Finset.sum_mul]
  have hexpand : ∀ θ : ℝ, S_total M₀ R_tent θ * S_j X Y_sm j sqfree θ * ee (-(N : ℝ) * θ) =
      ∑ m ∈ M_good X Y_sm j sqfree, ∑ n ∈ Finset.Icc 1 Mmax,
        ((phiTotal M₀ R_tent n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          ee ((((n : ℤ) + (m : ℤ) - (N : ℤ) : ℤ) : ℝ) * θ) := by
    intro θ
    rw [hStot_eq θ, S_j_eq_sum_m hj hY θ, Finset.sum_mul, Finset.sum_comm]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_assoc, mul_assoc]
    congr 1
    rw [← ee_add, ← ee_add]
    congr 1; push_cast; ring
  simp_rw [hexpand]
  rw [intervalIntegral_finset_sum_helper (M_good X Y_sm j sqfree) _ (fun m _ => by
    refine (continuous_sum_helper _ _ fun n _ =>
      (continuous_ee_mul _).const_mul _).intervalIntegrable _ _)]
  have hinner : ∀ m ∈ M_good X Y_sm j sqfree,
      (∫ θ in (0 : ℝ)..1, ∑ n ∈ Finset.Icc 1 Mmax,
          ((phiTotal M₀ R_tent n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            ee ((((n : ℤ) + (m : ℤ) - (N : ℤ) : ℤ) : ℝ) * θ)) =
      if m < N then ((phiTotal M₀ R_tent (N - m) * ArithmeticFunction.vonMangoldt (N - m) : ℝ) : ℂ) else 0 := by
    intro m _
    rw [intervalIntegral_finset_sum_helper (Finset.Icc 1 Mmax) _ (fun n _ =>
      ((continuous_ee_mul _).const_mul _).intervalIntegrable _ _)]
    have hterm : ∀ n ∈ Finset.Icc 1 Mmax,
        (∫ θ in (0 : ℝ)..1,
          ((phiTotal M₀ R_tent n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            ee ((((n : ℤ) + (m : ℤ) - (N : ℤ) : ℤ) : ℝ) * θ)) =
        if n + m = N then ((phiTotal M₀ R_tent n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) else 0 := by
      intro n _
      rw [intervalIntegral.integral_const_mul, integral_ee_int]
      have hiff : ((n : ℤ) + (m : ℤ) - (N : ℤ) = 0) ↔ n + m = N := by omega
      split_ifs with h1 h2 h2
      · rw [mul_one]
      · exact (h2 (hiff.mp h1)).elim
      · exact (h1 (hiff.mpr h2)).elim
      · rw [mul_zero]
    rw [Finset.sum_congr rfl hterm]
    by_cases hlt : m < N
    · rw [ite_eq_left_iff.mpr fun hc => (hc hlt).elim]
      have hmem : N - m ∈ Finset.Icc 1 Mmax := by rw [Finset.mem_Icc]; omega
      rw [Finset.sum_eq_single (N - m)]
      · rw [ite_eq_left_iff.mpr fun hc => (hc (by omega)).elim]
      · intro n _ hne; exact ite_eq_right_iff.mpr fun h => (hne (by omega)).elim
      · intro hnot; exact (hnot hmem).elim
    · rw [ite_eq_right_iff.mpr fun h => (hlt h).elim]
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      exact ite_eq_right_iff.mpr fun h => by omega
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]

/-! ### Pointwise GRH bounds from `GrhProgressionError` -/

/-- Norm of `ee x - ee y` is at most `2 π |x - y|`. -/
lemma norm_ee_sub_le (x y : ℝ) : ‖ee x - ee y‖ ≤ 2 * Real.pi * |x - y| := by
  have hfac : ee x - ee y = ee y * (ee (x - y) - 1) := by
    rw [mul_sub, mul_one, ← ee_add, show y + (x - y) = x by ring]
  rw [hfac, norm_mul, norm_ee, one_mul]
  let t : ℝ := 2 * Real.pi * (x - y)
  have heq : ee (x - y) - 1 = Complex.exp ((t : ℂ) * Complex.I) - 1 := by
    unfold ee; congr 1; dsimp [t]; push_cast; ring
  rw [heq]
  have htrig : Complex.exp ((t : ℂ) * Complex.I) - 1 =
      (((Real.cos t - 1 : ℝ) : ℂ) + ((Real.sin t : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I]; push_cast; ring
  have hnorm_sq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 ≤ t ^ 2 := by
    rw [htrig, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    have h1 : (Real.cos t - 1) * (Real.cos t - 1) + Real.sin t * Real.sin t =
        4 * (Real.sin (t / 2)) ^ 2 := by
      have hsc : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
      have hhalf : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
        have h := Real.cos_two_mul (t / 2)
        rw [show 2 * (t / 2) = t by ring] at h
        have hsc2 := Real.sin_sq_add_cos_sq (t / 2)
        linarith
      nlinarith
    rw [h1]
    have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hsin 2
    rw [sq_abs, sq_abs] at hsq
    nlinarith
  have habs_t : |t| = 2 * Real.pi * |x - y| := by
    dsimp [t]; rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  rw [← habs_t]
  have h2 : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |t| ^ 2 := by rwa [sq_abs]
  nlinarith [norm_nonneg (Complex.exp ((t : ℂ) * Complex.I) - 1), abs_nonneg t]

/-- Pointwise GRH bound for `∑_{n=1}^B Λ(n) e(a n / d) - (μ(d)/φ(d)) B`. -/
lemma grh_exp_sum_vonMangoldt_approx (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ C_1 : ℝ, 0 < C_1 ∧ ∀ (d B : ℕ) (a : ℤ), 1 ≤ d → Nat.Coprime a.natAbs d → 2 ≤ B →
      ‖(∑ n ∈ Finset.Icc 1 B, (ArithmeticFunction.vonMangoldt n : ℂ) * ee ((a : ℝ) * (n : ℝ) / (d : ℝ))) -
        (((ArithmeticFunction.moebius d : ℤ) : ℂ) / (Nat.totient d : ℂ)) * (B : ℂ)‖ ≤
      C_1 * (d : ℝ) * Real.sqrt (B : ℝ) * (Real.log (2 * (d : ℝ) * (B : ℝ) + 2)) ^ 2 := by
  obtain ⟨C_G, hCG, hProg⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  refine ⟨C_G + 20, by positivity, ?_⟩
  intro d B a hd1 hcop hB2
  have hsplit : ∑ n ∈ Finset.Icc 1 B, (ArithmeticFunction.vonMangoldt n : ℂ) * ee ((a : ℝ) * (n : ℝ) / (d : ℝ)) =
      (∑ n ∈ (Finset.Icc 1 B).filter (fun n => ¬ Nat.Coprime n d),
        (ArithmeticFunction.vonMangoldt n : ℂ) * ee ((a : ℝ) * (n : ℝ) / (d : ℝ))) +
      ∑ r ∈ (Finset.range d).filter (fun r => Nat.Coprime r d),
        ee ((a : ℝ) * (r : ℝ) / (d : ℝ)) *
          ((∑ k ∈ (Finset.range (B + 1)).filter (fun k => k % d = r % d), ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) := by
    rw [add_comm, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 B) (fun n => Nat.Coprime n d)]
    congr 1
    -- Partition coprime n ∈ Icc 1 B by residue r = n % d
    have hpart : ∑ n ∈ (Finset.Icc 1 B).filter (fun n => Nat.Coprime n d),
          (ArithmeticFunction.vonMangoldt n : ℂ) * ee ((a : ℝ) * (n : ℝ) / (d : ℝ)) =
        ∑ r ∈ (Finset.range d).filter (fun r => Nat.Coprime r d),
          ∑ k ∈ (Finset.range (B + 1)).filter (fun k => k % d = r % d),
            (ArithmeticFunction.vonMangoldt k : ℂ) * ee ((a : ℝ) * (r : ℝ) / (d : ℝ)) := by
      have h1 : ∀ r ∈ (Finset.range d).filter (fun r => Nat.Coprime r d),
          ∑ k ∈ (Finset.range (B + 1)).filter (fun k => k % d = r % d),
            (ArithmeticFunction.vonMangoldt k : ℂ) * ee ((a : ℝ) * (r : ℝ) / (d : ℝ)) =
          ∑ k ∈ ((Finset.Icc 1 B).filter (fun n => Nat.Coprime n d)).filter (fun k => k % d = r),
            (ArithmeticFunction.vonMangoldt k : ℂ) * ee ((a : ℝ) * (k : ℝ) / (d : ℝ)) := by
        intro r hr
        rw [Finset.mem_filter, Finset.mem_range] at hr
        have hrmod : r % d = r := Nat.mod_eq_of_lt hr.1
        have hset : ((Finset.range (B + 1)).filter (fun k => k % d = r % d)).filter (fun k => k ≠ 0) =
            ((Finset.Icc 1 B).filter (fun n => Nat.Coprime n d)).filter (fun k => k % d = r) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, hrmod]
          constructor
          · rintro ⟨⟨hkB, hkmod⟩, hk0⟩
            refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, hkmod⟩
            refine Nat.coprime_iff_gcd_eq_one.mpr ?_
            rw [Nat.gcd_comm, Nat.gcd_rec, hkmod]
            exact hr.2.gcd_eq_one
          · rintro ⟨⟨⟨hk1, hkB⟩, _⟩, hkmod⟩
            exact ⟨⟨by omega, hkmod⟩, by omega⟩
        rw [← Finset.sum_filter_of_ne (p := fun k => k ≠ 0) (fun k _ hne h0 => by
          subst h0; simp at hne)]
        rw [hset]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkmod : k % d = r := (Finset.mem_filter.mp hk).2
        congr 1
        let qk : ℕ := k / d
        have hdiv : (k : ℝ) = (r : ℝ) + (qk : ℝ) * (d : ℝ) := by
          have := (Nat.div_add_mod k d).symm
          rw [hkmod] at this
          have hR : (k : ℝ) = (d : ℝ) * (qk : ℝ) + (r : ℝ) := by exact_mod_cast this
          linarith
        rw [hdiv]
        have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
        have hrew : (a : ℝ) * ((r : ℝ) + (qk : ℝ) * (d : ℝ)) / (d : ℝ) =
            (a : ℝ) * (r : ℝ) / (d : ℝ) + ((a * (qk : ℤ) : ℤ) : ℝ) := by
          push_cast; field_simp [hdR]
        rw [hrew, ee_add_int]
      rw [Finset.sum_congr rfl h1]
      symm
      refine Finset.sum_fiberwise_of_maps_to (g := fun k => k % d) ?_ _
      intro k hk
      rw [Finset.mem_filter] at hk ⊢
      rw [Finset.mem_range]
      refine ⟨Nat.mod_lt k (by omega), Nat.coprime_iff_gcd_eq_one.mpr ?_⟩
      rw [← Nat.gcd_rec, Nat.gcd_comm]; exact hk.2.gcd_eq_one
    rw [hpart]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  -- Subtract (μ(d)/φ(d)) * B using ramanujan_coprime_eq_moebius
  have hmain_eq : (((ArithmeticFunction.moebius d : ℤ) : ℂ) / (Nat.totient d : ℂ)) * (B : ℂ) =
      ∑ r ∈ (Finset.range d).filter (fun r => Nat.Coprime r d),
        ee ((a : ℝ) * (r : ℝ) / (d : ℝ)) * (((B : ℝ) / (Nat.totient d : ℝ) : ℝ) : ℂ) := by
    rw [← Finset.sum_mul, ramanujan_coprime_eq_moebius hd1 hcop]
    push_cast; ring
  rw [hsplit, hmain_eq, add_sub_assoc, ← Finset.sum_sub_distrib]
  have hnc_bd : ‖∑ n ∈ (Finset.Icc 1 B).filter (fun n => ¬ Nat.Coprime n d),
        (ArithmeticFunction.vonMangoldt n : ℂ) * ee ((a : ℝ) * (n : ℝ) / (d : ℝ))‖ ≤
      6 * Real.log (d + 2 : ℝ) * (Real.log (B + 2 : ℝ)) ^ 2 := by
    have hrew : ∑ n ∈ (Finset.Icc 1 B).filter (fun n => ¬ Nat.Coprime n d),
          (ArithmeticFunction.vonMangoldt n : ℂ) * ee ((a : ℝ) * (n : ℝ) / (d : ℝ)) =
        ∑ n ∈ (Finset.Icc 1 B).filter (fun n => ¬ Nat.Coprime n d),
          ee ((a : ℝ) * (n : ℝ) / (d : ℝ)) * (ArithmeticFunction.vonMangoldt n : ℂ) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hrew]
    exact norm_sum_vonMangoldt_noncoprime_le hd1 hB2 (Finset.Icc 1 B) Finset.Subset.rfl _ (fun _ => (norm_ee _).le)
  have hprog_bd : ‖∑ r ∈ (Finset.range d).filter (fun r => Nat.Coprime r d),
        (ee ((a : ℝ) * (r : ℝ) / (d : ℝ)) *
            ((∑ k ∈ (Finset.range (B + 1)).filter (fun k => k % d = r % d), ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) -
          ee ((a : ℝ) * (r : ℝ) / (d : ℝ)) * (((B : ℝ) / (Nat.totient d : ℝ) : ℝ) : ℂ))‖ ≤
      C_G * (d : ℝ) * Real.sqrt (B : ℝ) * (Real.log (2 * (d : ℝ) * (B : ℝ) + 2)) ^ 2 := by
    calc _ ≤ ∑ r ∈ (Finset.range d).filter (fun r => Nat.Coprime r d),
          ‖ee ((a : ℝ) * (r : ℝ) / (d : ℝ)) *
            ((((∑ k ∈ (Finset.range (B + 1)).filter (fun k => k % d = r % d), ArithmeticFunction.vonMangoldt k : ℝ) -
              (B : ℝ) / (Nat.totient d : ℝ) : ℝ) : ℂ))‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun r _ => ?_))
          congr 1; push_cast; ring
      _ ≤ ∑ _r ∈ (Finset.range d).filter (fun r => Nat.Coprime r d),
          (C_G * Real.sqrt (B : ℝ) * (Real.log (2 * (d : ℝ) * (B : ℝ) + 2)) ^ 2) := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [norm_mul, norm_ee, one_mul, Complex.norm_real, Real.norm_eq_abs]
          have hP := hProg d r B (by omega) (Finset.mem_filter.mp hr).2 hB2
          have hlog_le : Real.log (2 * (d : ℝ) * (B : ℝ)) ≤ Real.log (2 * (d : ℝ) * (B : ℝ) + 2) :=
            Real.log_le_log (by positivity) (by linarith)
          have hlog_nn : 0 ≤ Real.log (2 * (d : ℝ) * (B : ℝ)) := Real.log_nonneg (by
            have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
            have : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
            nlinarith)
          exact hP.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_le 2) (by positivity))
      _ ≤ (d : ℝ) * (C_G * Real.sqrt (B : ℝ) * (Real.log (2 * (d : ℝ) * (B : ℝ) + 2)) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (((Finset.range d).filter (fun r => Nat.Coprime r d)).card : ℝ) ≤ (d : ℝ) := by
            have : ((Finset.range d).filter (fun r => Nat.Coprime r d)).card ≤ d :=
              (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Finset.card_range])
            exact_mod_cast this
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = C_G * (d : ℝ) * Real.sqrt (B : ℝ) * (Real.log (2 * (d : ℝ) * (B : ℝ) + 2)) ^ 2 := by ring
  have hnc_dom : 6 * Real.log (d + 2 : ℝ) * (Real.log (B + 2 : ℝ)) ^ 2 ≤
      20 * (d : ℝ) * Real.sqrt (B : ℝ) * (Real.log (2 * (d : ℝ) * (B : ℝ) + 2)) ^ 2 := by
    have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hBR : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
    have hlogd : Real.log ((d : ℝ) + 2) ≤ (d : ℝ) + 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (d : ℝ) + 2 by linarith)
      linarith
    have hlogd_le_2d : Real.log ((d : ℝ) + 2) ≤ 2 * (d : ℝ) := by linarith
    have hlogB : Real.log ((B : ℝ) + 2) ≤ Real.log (2 * (d : ℝ) * (B : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have hlogB_nn : 0 ≤ Real.log ((B : ℝ) + 2) := Real.log_nonneg (by linarith)
    have hsqrt : (1 : ℝ) ≤ Real.sqrt (B : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have h1 : 6 * Real.log ((d : ℝ) + 2) ≤ 12 * (d : ℝ) * Real.sqrt (B : ℝ) := by nlinarith
    have h2 : (Real.log ((B : ℝ) + 2)) ^ 2 ≤ (Real.log (2 * (d : ℝ) * (B : ℝ) + 2)) ^ 2 :=
      pow_le_pow_left₀ hlogB_nn hlogB 2
    have hnn1 : 0 ≤ 6 * Real.log ((d : ℝ) + 2) := mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
    have h3 : 6 * Real.log ((d : ℝ) + 2) * (Real.log ((B : ℝ) + 2)) ^ 2 ≤
        12 * (d : ℝ) * Real.sqrt (B : ℝ) * (Real.log (2 * (d : ℝ) * (B : ℝ) + 2)) ^ 2 :=
      mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
    have hnn2 : 0 ≤ (d : ℝ) * Real.sqrt (B : ℝ) * (Real.log (2 * (d : ℝ) * (B : ℝ) + 2)) ^ 2 := by positivity
    linarith
  calc ‖_‖ ≤ _ := norm_add_le _ _
    _ ≤ 6 * Real.log (d + 2 : ℝ) * (Real.log (B + 2 : ℝ)) ^ 2 +
        C_G * (d : ℝ) * Real.sqrt (B : ℝ) * (Real.log (2 * (d : ℝ) * (B : ℝ) + 2)) ^ 2 := by
      exact add_le_add hnc_bd hprog_bd
    _ ≤ (C_G + 20) * (d : ℝ) * Real.sqrt (B : ℝ) * (Real.log (2 * (d : ℝ) * (B : ℝ) + 2)) ^ 2 := by
      linarith

/-- Generic discrete summation by parts for a difference `∑_{n ∈ Icc A B} w(n) (f n - c)`. -/
lemma norm_weighted_sum_le_of_partial_bound {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B)
    (w : ℕ → ℂ) (g : ℕ → ℂ) {E : ℝ} (_hE0 : 0 ≤ E)
    (hpart : ∀ t : ℕ, t ≤ B → ‖∑ n ∈ Finset.Icc 1 t, g n‖ ≤ E) :
    ‖∑ n ∈ Finset.Icc A B, w n * g n‖ ≤
      E * (‖w B‖ + ‖w A‖ + ∑ n ∈ Finset.Icc A (B - 1), ‖w n - w (n + 1)‖) := by
  let P : ℕ → ℂ := fun t => ∑ n ∈ Finset.Icc 1 t, g n
  have hPstep : ∀ n : ℕ, 1 ≤ n → g n = P n - P (n - 1) := by
    intro n hn; dsimp [P]
    have hI : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega)]; ring
  have hparts : ∑ n ∈ Finset.Icc A B, w n * g n =
      w B * P B - w A * P (A - 1) + ∑ n ∈ Finset.Icc A (B - 1), (w n - w (n + 1)) * P n := by
    clear hpart
    induction B, hAB using Nat.le_induction with
    | base =>
      have hIcc : Finset.Icc A (A - 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [Finset.Icc_self, Finset.sum_singleton, hIcc, Finset.sum_empty, add_zero, hPstep A hA]; ring
    | succ m hm ih =>
      have hI1 : Finset.Icc A (m + 1) = insert (m + 1) (Finset.Icc A m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI1, Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega), ih]
      have hsub : m + 1 - 1 = m := by omega
      have hI2 : Finset.Icc A m = insert m (Finset.Icc A (m - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub, hI2, Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega),
          hPstep (m + 1) (by omega), hsub]
      ring
  rw [hparts]
  have h1 : ‖w B * P B‖ ≤ ‖w B‖ * E := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hpart B le_rfl) (norm_nonneg _)
  have h2 : ‖w A * P (A - 1)‖ ≤ ‖w A‖ * E := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hpart (A - 1) (by omega)) (norm_nonneg _)
  have h3 : ‖∑ n ∈ Finset.Icc A (B - 1), (w n - w (n + 1)) * P n‖ ≤
      (∑ n ∈ Finset.Icc A (B - 1), ‖w n - w (n + 1)‖) * E := by
    calc _ ≤ ∑ n ∈ Finset.Icc A (B - 1), ‖(w n - w (n + 1)) * P n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc A (B - 1), ‖w n - w (n + 1)‖ * E := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hpart n (by have := (Finset.mem_Icc.mp hn).2; omega)) (norm_nonneg _)
      _ = _ := (Finset.sum_mul _ _ _).symm
  have htri : ‖w B * P B - w A * P (A - 1) + ∑ n ∈ Finset.Icc A (B - 1), (w n - w (n + 1)) * P n‖ ≤
      ‖w B * P B‖ + ‖w A * P (A - 1)‖ + ‖∑ n ∈ Finset.Icc A (B - 1), (w n - w (n + 1)) * P n‖ := by
    linarith [norm_add_le (w B * P B - w A * P (A - 1)) (∑ n ∈ Finset.Icc A (B - 1), (w n - w (n + 1)) * P n),
      norm_sub_le (w B * P B) (w A * P (A - 1))]
  linarith

/-- Pointwise GRH bound for `S_tent M (a/d + η) - (μ(d)/φ(d)) * V_tent M η` on `|η| ≤ Q₁ / X`. -/
lemma grh_S_tent_pointwise (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ C_2 : ℝ, 0 < C_2 ∧ ∀ (X M d : ℕ) (a : ℤ) (Q₁ η : ℝ),
      1 ≤ X → 500 ≤ M → M ≤ 2 * X → 1 ≤ d → Nat.Coprime a.natAbs d →
      1 ≤ Q₁ → |η| ≤ Q₁ / (X : ℝ) →
      ‖S_tent M ((a : ℝ) / (d : ℝ) + η) -
        (((ArithmeticFunction.moebius d : ℤ) : ℂ) / (Nat.totient d : ℂ)) * V_tent M η‖ ≤
      C_2 * (d : ℝ) * Q₁ * Real.sqrt (M : ℝ) * (Real.log (8 * (d : ℝ) * (X : ℝ) + 2)) ^ 2 := by
  obtain ⟨C_1, hC1, hApprox⟩ := grh_exp_sum_vonMangoldt_approx hGRH
  refine ⟨800 * (C_1 + 10), by positivity, ?_⟩
  intro X M d a Q₁ η hX hM hMX hd1 hcop hQ1 hη
  unfold S_tent V_tent
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  let w : ℕ → ℂ := fun n => (tent M n : ℂ) * ee (η * (n : ℝ))
  let g : ℕ → ℂ := fun n =>
    (ArithmeticFunction.vonMangoldt n : ℂ) * ee ((a : ℝ) * (n : ℝ) / (d : ℝ)) -
    (((ArithmeticFunction.moebius d : ℤ) : ℂ) / (Nat.totient d : ℂ))
  have hrew : ∑ n ∈ Finset.Icc 1 (4 * M),
        (((tent M n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (((a : ℝ) / (d : ℝ) + η) * (n : ℝ)) -
          (((ArithmeticFunction.moebius d : ℤ) : ℂ) / (Nat.totient d : ℂ)) * ((tent M n : ℂ) * ee (η * (n : ℝ)))) =
      ∑ n ∈ Finset.Icc 1 (4 * M), w n * g n := by
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp [w, g]
    rw [show ((a : ℝ) / (d : ℝ) + η) * (n : ℝ) = (a : ℝ) * (n : ℝ) / (d : ℝ) + η * (n : ℝ) by ring, ee_add]
    push_cast; ring
  rw [hrew]
  let E : ℝ := 4 * (C_1 + 10) * (d : ℝ) * Real.sqrt (4 * (M : ℝ)) * (Real.log (8 * (d : ℝ) * (X : ℝ) + 2)) ^ 2
  have hE0 : 0 ≤ E := by dsimp [E]; positivity
  have hpart : ∀ t : ℕ, t ≤ 4 * M → ‖∑ n ∈ Finset.Icc 1 t, g n‖ ≤ E := by
    intro t ht
    by_cases ht2 : 2 ≤ t
    · have hsum_c : ∑ n ∈ Finset.Icc 1 t, g n =
          (∑ n ∈ Finset.Icc 1 t, (ArithmeticFunction.vonMangoldt n : ℂ) * ee ((a : ℝ) * (n : ℝ) / (d : ℝ))) -
          (((ArithmeticFunction.moebius d : ℤ) : ℂ) / (Nat.totient d : ℂ)) * (t : ℂ) := by
        dsimp [g]; rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
        have : t + 1 - 1 = t := by omega
        rw [this, nsmul_eq_mul, mul_comm]
      rw [hsum_c]
      have h1 := hApprox d t a hd1 hcop ht2
      have hsqrt : Real.sqrt (t : ℝ) ≤ Real.sqrt (4 * (M : ℝ)) :=
        Real.sqrt_le_sqrt (by exact_mod_cast ht)
      have hlog : Real.log (2 * (d : ℝ) * (t : ℝ) + 2) ≤ 2 * Real.log (8 * (d : ℝ) * (X : ℝ) + 2) := by
        have htR : (t : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast ht
        have hMXR : (M : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hMX
        have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        have hXR : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
        have hdt : 2 * (d : ℝ) * (t : ℝ) + 2 ≤ (8 * (d : ℝ) * (X : ℝ) + 2) ^ 2 := by
          have ht8X : (t : ℝ) ≤ 8 * (X : ℝ) := by linarith
          have h1' : 2 * (d : ℝ) * (t : ℝ) ≤ 16 * (d : ℝ) * (X : ℝ) := by nlinarith
          have hdX : (1 : ℝ) ≤ (d : ℝ) * (X : ℝ) := by nlinarith
          nlinarith
        have hle := Real.log_le_log (by positivity) hdt
        rw [Real.log_pow] at hle; push_cast at hle; exact hle
      have hlog_nn : 0 ≤ Real.log (2 * (d : ℝ) * (t : ℝ) + 2) :=
        Real.log_nonneg (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg (α := ℝ) t)])
      have h2 : C_1 * (d : ℝ) * Real.sqrt (t : ℝ) * (Real.log (2 * (d : ℝ) * (t : ℝ) + 2)) ^ 2 ≤ E := by
        dsimp [E]
        have hsq : (Real.log (2 * (d : ℝ) * (t : ℝ) + 2)) ^ 2 ≤ 4 * (Real.log (8 * (d : ℝ) * (X : ℝ) + 2)) ^ 2 := by
          have := pow_le_pow_left₀ hlog_nn hlog 2; linarith
        have hA : C_1 * (d : ℝ) * Real.sqrt (t : ℝ) ≤ (C_1 + 10) * (d : ℝ) * Real.sqrt (4 * (M : ℝ)) :=
          mul_le_mul (by nlinarith [Nat.cast_nonneg (α := ℝ) d]) hsqrt (Real.sqrt_nonneg _) (by positivity)
        have hm := mul_le_mul hA hsq (sq_nonneg _) (by positivity)
        linarith
      exact h1.trans h2
    · -- t ≤ 1: trivial bound ≤ 2 ≤ E
      have htriv : ‖∑ n ∈ Finset.Icc 1 t, g n‖ ≤ 2 := by
        rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
        · simp
        · rw [Finset.Icc_self, Finset.sum_singleton]
          dsimp [g]; simp only [ArithmeticFunction.vonMangoldt_apply_one, Complex.ofReal_zero, zero_mul, zero_sub, norm_neg]
          rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
          have hμ1 : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
            by_cases hs : Squarefree d
            · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]; simp
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
          have hphi1 : (1 : ℝ) ≤ (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
          exact (div_le_one_of_le₀ (hμ1.trans hphi1) (by positivity)).trans (by norm_num)
      have hE2 : 2 ≤ E := by
        dsimp [E]
        have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        have hsq : (1 : ℝ) ≤ Real.sqrt (4 * (M : ℝ)) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]
          have : (500 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
          linarith
        have hlog1 : (1 : ℝ) ≤ Real.log (8 * (d : ℝ) * (X : ℝ) + 2) := by
          have hXR : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
          have he : Real.exp 1 ≤ 8 * (d : ℝ) * (X : ℝ) + 2 := by linarith [Real.exp_one_lt_d9, mul_le_mul hdR hXR zero_le_one (by linarith)]
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
        have hlog2 : (1 : ℝ) ≤ (Real.log (8 * (d : ℝ) * (X : ℝ) + 2)) ^ 2 := by nlinarith
        have hA : (2 : ℝ) ≤ 4 * (C_1 + 10) * (d : ℝ) := by nlinarith
        have hB : (1 : ℝ) ≤ Real.sqrt (4 * (M : ℝ)) * (Real.log (8 * (d : ℝ) * (X : ℝ) + 2)) ^ 2 := by nlinarith
        nlinarith
      exact htriv.trans hE2
  have hbd := norm_weighted_sum_le_of_partial_bound (A := 1) (B := 4 * M) le_rfl (by omega) w g hE0 hpart
  -- Bound ‖w (4*M)‖ + ‖w 1‖ + ∑ ‖w n - w (n+1)‖ ≤ 100 * Q₁
  have hw_tot : ‖w (4 * M)‖ + ‖w 1‖ + ∑ n ∈ Finset.Icc 1 (4 * M - 1), ‖w n - w (n + 1)‖ ≤ 100 * Q₁ := by
    have hw_le1 : ∀ n : ℕ, ‖w n‖ ≤ 1 := fun n => by
      dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tent_nonneg _ _), norm_ee, mul_one]
      exact tent_le_one _ _
    have hdiff : ∀ n ∈ Finset.Icc 1 (4 * M - 1), ‖w n - w (n + 1)‖ ≤ 1 / (M : ℝ) + 2 * Real.pi * |η| := by
      intro n _
      dsimp [w]
      have hrew2 : (tent M n : ℂ) * ee (η * (n : ℝ)) - (tent M (n + 1) : ℂ) * ee (η * ((n + 1 : ℕ) : ℝ)) =
          ((tent M n - tent M (n + 1) : ℝ) : ℂ) * ee (η * (n : ℝ)) +
          (tent M (n + 1) : ℂ) * (ee (η * (n : ℝ)) - ee (η * ((n + 1 : ℕ) : ℝ))) := by
        push_cast; ring
      rw [hrew2]
      have h1 : ‖((tent M n - tent M (n + 1) : ℝ) : ℂ) * ee (η * (n : ℝ))‖ ≤ 1 / (M : ℝ) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_ee, mul_one, abs_sub_comm]
        exact tent_lipschitz (by omega) n
      have h2 : ‖(tent M (n + 1) : ℂ) * (ee (η * (n : ℝ)) - ee (η * ((n + 1 : ℕ) : ℝ)))‖ ≤ 2 * Real.pi * |η| := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tent_nonneg _ _)]
        have hee := norm_ee_sub_le (η * (n : ℝ)) (η * ((n + 1 : ℕ) : ℝ))
        have habs : |η * (n : ℝ) - η * ((n + 1 : ℕ) : ℝ)| = |η| := by
          push_cast; rw [show η * (n : ℝ) - η * ((n : ℝ) + 1) = -η by ring, abs_neg]
        rw [habs] at hee
        exact (mul_le_of_le_one_left (norm_nonneg _) (tent_le_one _ _)).trans hee
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have hsum_diff : ∑ n ∈ Finset.Icc 1 (4 * M - 1), ‖w n - w (n + 1)‖ ≤ 4 + 16 * Real.pi * Q₁ := by
      calc _ ≤ ∑ _n ∈ Finset.Icc 1 (4 * M - 1), (1 / (M : ℝ) + 2 * Real.pi * |η|) := Finset.sum_le_sum hdiff
        _ = ((Finset.Icc 1 (4 * M - 1)).card : ℝ) * (1 / (M : ℝ) + 2 * Real.pi * |η|) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4 * (M : ℝ)) * (1 / (M : ℝ) + 2 * Real.pi * (Q₁ / (X : ℝ))) := by
            have hcard : ((Finset.Icc 1 (4 * M - 1)).card : ℝ) ≤ 4 * (M : ℝ) := by
              rw [Nat.card_Icc]; exact_mod_cast (show 4 * M - 1 + 1 - 1 ≤ 4 * M by omega)
            exact mul_le_mul hcard (add_le_add le_rfl (mul_le_mul_of_nonneg_left hη (by positivity)))
              (by positivity) (by positivity)
        _ = 4 + 8 * Real.pi * ((M : ℝ) / (X : ℝ)) * Q₁ := by
            have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
            field_simp [hMne]; ring
        _ ≤ 4 + 16 * Real.pi * Q₁ := by
            have hMXR : (M : ℝ) / (X : ℝ) ≤ 2 := by
              rw [div_le_iff₀ (by exact_mod_cast hX : (0 : ℝ) < (X : ℝ))]
              exact_mod_cast hMX
            have h1 : 8 * Real.pi * ((M : ℝ) / (X : ℝ)) ≤ 16 * Real.pi := by nlinarith [Real.pi_pos]
            have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ Q₁)
            linarith
    have hpi : Real.pi < 4 := lt_trans Real.pi_lt_d2 (by norm_num)
    nlinarith [hw_le1 (4 * M), hw_le1 1]
  have hsqrt4 : Real.sqrt (4 * (M : ℝ)) = 2 * Real.sqrt (M : ℝ) := by
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  calc ‖∑ n ∈ Finset.Icc 1 (4 * M), w n * g n‖
      ≤ E * (100 * Q₁) := hbd.trans (mul_le_mul_of_nonneg_left hw_tot hE0)
    _ = 800 * (C_1 + 10) * (d : ℝ) * Q₁ * Real.sqrt (M : ℝ) * (Real.log (8 * (d : ℝ) * (X : ℝ) + 2)) ^ 2 := by
        dsimp [E]; rw [hsqrt4]; ring

/-- Prime-power correction bound: the number of non-prime `n ≤ B` with `Λ(n) ≠ 0` is at most
`3 * √B * log(B + 2)`. -/
lemma sum_vonMangoldt_div_log_prime_powers_le (B : ℕ) (hB : 2 ≤ B) :
    ∑ n ∈ (Finset.Icc 2 B).filter (fun n => ¬ Nat.Prime n),
      ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) ≤
    3 * Real.sqrt (B : ℝ) * Real.log (B + 2 : ℝ) := by
  let K : ℕ := Nat.log 2 B + 1
  have hsub : (Finset.Icc 2 B).filter (fun n => ¬ Nat.Prime n ∧ ArithmeticFunction.vonMangoldt n ≠ 0) ⊆
      (Finset.Icc 2 (Nat.sqrt B)).biUnion (fun p => (Finset.Icc 2 K).image (fun k => p ^ k)) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨p, k, hp_nat, hk_pos, hpk⟩ := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hn.2.2
    have hp : Nat.Prime p := Nat.prime_iff.mpr hp_nat
    have hk2 : 2 ≤ k := by
      by_contra hlt; push Not at hlt
      have hk1 : k = 1 := by omega
      rw [hk1, pow_one] at hpk
      exact hn.2.1 (hpk ▸ hp)
    have hp_sq : p ≤ Nat.sqrt B := by
      rw [Nat.le_sqrt]
      calc p * p = p ^ 2 := (sq p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
        _ = n := hpk
        _ ≤ B := hn.1.2
    have hkK : k ≤ K := by
      have h2k : 2 ^ k ≤ B := by
        calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
          _ = n := hpk
          _ ≤ B := hn.1.2
      have := Nat.le_log_of_pow_le (by norm_num) h2k
      dsimp [K]; omega
    rw [Finset.mem_biUnion]
    exact ⟨p, Finset.mem_Icc.mpr ⟨hp.two_le, hp_sq⟩,
      Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk2, hkK⟩, hpk⟩⟩
  have h1 : ∑ n ∈ (Finset.Icc 2 B).filter (fun n => ¬ Nat.Prime n),
        ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) ≤
      (((Finset.Icc 2 B).filter (fun n => ¬ Nat.Prime n ∧ ArithmeticFunction.vonMangoldt n ≠ 0)).card : ℝ) := by
    have hfilt : ∑ n ∈ (Finset.Icc 2 B).filter (fun n => ¬ Nat.Prime n),
          ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) =
        ∑ n ∈ (Finset.Icc 2 B).filter (fun n => ¬ Nat.Prime n ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
          ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) := by
      symm
      refine Finset.sum_subset (by intro n hn; simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩)
        fun n hn hnot => ?_
      simp only [Finset.mem_filter] at hn hnot
      have h0 : ArithmeticFunction.vonMangoldt n = 0 := by
        by_contra hne; exact hnot ⟨hn.1, hn.2, hne⟩
      rw [h0, zero_div]
    rw [hfilt]
    calc _ ≤ ∑ _n ∈ (Finset.Icc 2 B).filter (fun n => ¬ Nat.Prime n ∧ ArithmeticFunction.vonMangoldt n ≠ 0), (1 : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn2 : 2 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
          have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
          rw [div_le_one hlog_pos]
          exact ArithmeticFunction.vonMangoldt_le_log
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : ((Finset.Icc 2 B).filter (fun n => ¬ Nat.Prime n ∧ ArithmeticFunction.vonMangoldt n ≠ 0)).card ≤
      Nat.sqrt B * K := by
    calc _ ≤ ((Finset.Icc 2 (Nat.sqrt B)).biUnion (fun p => (Finset.Icc 2 K).image (fun k => p ^ k))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ p ∈ Finset.Icc 2 (Nat.sqrt B), ((Finset.Icc 2 K).image (fun k => p ^ k)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ Finset.Icc 2 (Nat.sqrt B), K := by
          refine Finset.sum_le_sum fun p _ => Finset.card_image_le.trans ?_
          rw [Nat.card_Icc]; omega
      _ = (Finset.Icc 2 (Nat.sqrt B)).card * K := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Nat.sqrt B * K := Nat.mul_le_mul_right K (by rw [Nat.card_Icc]; omega)
  have hsqrt_le : (Nat.sqrt B : ℝ) ≤ Real.sqrt (B : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast Nat.sqrt_le B
  have hK_le : (K : ℝ) ≤ 3 * Real.log (B + 2 : ℝ) := by
    have hlog2_ge : (1 / 2 : ℝ) < Real.log 2 := by
      have h1' : Real.exp (1 / 2 : ℝ) < 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) h1'
    have h2pow : (2 : ℝ) ^ (Nat.log 2 B) ≤ (B : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : B ≠ 0)
    have hlog := Real.log_le_log (by positivity) (show (2 : ℝ) ^ (Nat.log 2 B) ≤ (B + 2 : ℝ) by linarith)
    rw [Real.log_pow] at hlog
    have hlogB1 : (1 : ℝ) ≤ Real.log (B + 2 : ℝ) := by
      have hB4 : (4 : ℝ) ≤ (B + 2 : ℝ) := by exact_mod_cast (show 4 ≤ B + 2 by omega)
      have he : Real.exp 1 ≤ (B + 2 : ℝ) := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
    dsimp [K]; push_cast; nlinarith
  calc ∑ n ∈ (Finset.Icc 2 B).filter (fun n => ¬ Nat.Prime n),
        ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)
      ≤ ((Nat.sqrt B * K : ℕ) : ℝ) := h1.trans (Nat.cast_le.mpr hcard)
    _ = (Nat.sqrt B : ℝ) * (K : ℝ) := by push_cast; ring
    _ ≤ Real.sqrt (B : ℝ) * (3 * Real.log (B + 2 : ℝ)) :=
        mul_le_mul hsqrt_le hK_le (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    _ = 3 * Real.sqrt (B : ℝ) * Real.log (B + 2 : ℝ) := by ring

set_option maxHeartbeats 800000 in
/-- Pointwise GRH bound for `S_Q X Y_sm e (a e / d + e η)` against
`(μ(d / gcd d e) / φ(d / gcd d e)) * V_Q X Y_sm e (e η)`. -/
lemma grh_S_Q_pointwise (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ C_3 : ℝ, 0 < C_3 ∧ ∀ (X d e : ℕ) (a : ℤ) (Y_sm Q₁ η : ℝ),
      1 ≤ X → 1 ≤ d → Nat.Coprime a.natAbs d → 1 ≤ e → e ≤ 2 * X →
      2 ≤ Y_sm → 1 ≤ Q₁ → |η| ≤ Q₁ / (X : ℝ) →
      ‖S_Q X Y_sm e ((a : ℝ) * (e : ℝ) / (d : ℝ) + (e : ℝ) * η) -
        (((ArithmeticFunction.moebius (d / Nat.gcd d e) : ℤ) : ℂ) /
          (Nat.totient (d / Nat.gcd d e) : ℂ)) * V_Q X Y_sm e ((e : ℝ) * η)‖ ≤
      C_3 * (d : ℝ) * Q₁ * Real.sqrt (2 * (X : ℝ) / (e : ℝ)) * (Real.log (4 * (d : ℝ) * (X : ℝ) + 2)) ^ 2 := by
  obtain ⟨C_1, hC1, hApprox⟩ := grh_exp_sum_vonMangoldt_approx hGRH
  refine ⟨100 * (C_1 + 20), by positivity, ?_⟩
  intro X d e a Y_sm Q₁ η hX hd1 hcop he1 he2X hY hQ1 hη
  let B : ℕ := 2 * X / e
  have hBR : (B : ℝ) ≤ 2 * (X : ℝ) / (e : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast he1 : (0 : ℝ) < (e : ℝ))]
    exact_mod_cast Nat.div_mul_le_self (2 * X) e
  let A : ℕ := max (maxPrimeFactor e) ⌊Y_sm⌋₊ + 1
  have hA_gt2 : 3 ≤ A := by
    have : 2 ≤ ⌊Y_sm⌋₊ := Nat.le_floor hY
    dsimp [A]; omega
  -- If B < A then both Q_set and Q_int are empty!
  by_cases hBA : B < A
  · have hQe : Q_set X Y_sm e = ∅ := by
      ext q; simp only [Q_set, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, hqB⟩, _, hgt1, hgt2⟩
      have h1 : maxPrimeFactor e < q := by exact_mod_cast hgt1
      have h2 : ⌊Y_sm⌋₊ < q := Nat.floor_lt (by linarith) |>.mpr hgt2
      dsimp [A, B] at hBA; omega
    have hQi : Q_int X Y_sm e = ∅ := by
      ext n; simp only [Q_int, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, hnB⟩, hgt1, hgt2⟩
      have h1 : maxPrimeFactor e < n := by exact_mod_cast hgt1
      have h2 : ⌊Y_sm⌋₊ < n := Nat.floor_lt (by linarith) |>.mpr hgt2
      dsimp [A, B] at hBA; omega
    unfold S_Q V_Q; rw [hQe, hQi]; simp only [Finset.sum_empty, mul_zero, sub_zero, norm_zero]
    positivity
  · push Not at hBA
    have hB2 : 2 ≤ B := by omega
    have hQi_eq : Q_int X Y_sm e = Finset.Icc A B := by
      ext n; simp only [Q_int, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨_, hnB⟩, hgt1, hgt2⟩
        have h1 : maxPrimeFactor e < n := by exact_mod_cast hgt1
        have h2 : ⌊Y_sm⌋₊ < n := (Nat.floor_lt (by linarith)).mpr hgt2
        dsimp [A, B]; omega
      · rintro ⟨hnA, hnB⟩
        have h1 : maxPrimeFactor e < n := by dsimp [A] at hnA; omega
        have h2 : ⌊Y_sm⌋₊ + 1 ≤ n := by dsimp [A] at hnA; omega
        have hYlt : Y_sm < (n : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one Y_sm) (by exact_mod_cast h2)
        exact ⟨⟨by omega, hnB⟩, by exact_mod_cast h1, hYlt⟩
    have hQe_eq : Q_set X Y_sm e = (Finset.Icc A B).filter Nat.Prime := by
      ext q; simp only [Q_set, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨_, hqB⟩, hqp, hgt1, hgt2⟩
        have h1 : maxPrimeFactor e < q := by exact_mod_cast hgt1
        have h2 : ⌊Y_sm⌋₊ < q := (Nat.floor_lt (by linarith)).mpr hgt2
        exact ⟨⟨by dsimp [A]; omega, hqB⟩, hqp⟩
      · rintro ⟨⟨hqA, hqB⟩, hqp⟩
        have h1 : maxPrimeFactor e < q := by dsimp [A] at hqA; omega
        have h2 : ⌊Y_sm⌋₊ + 1 ≤ q := by dsimp [A] at hqA; omega
        have hYlt : Y_sm < (q : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one Y_sm) (by exact_mod_cast h2)
        exact ⟨⟨by omega, hqB⟩, hqp, by exact_mod_cast h1, hYlt⟩
    -- Reduce a * e / d to lowest terms a_e / d_e
    let g_de : ℕ := Nat.gcd d e
    have hg_pos : 0 < g_de := Nat.gcd_pos_of_pos_left _ (by omega)
    let d_e : ℕ := d / g_de
    let e' : ℕ := e / g_de
    have hde1 : 1 ≤ d_e := Nat.div_pos (Nat.gcd_le_left _ (by omega)) hg_pos
    have hde_le : d_e ≤ d := Nat.div_le_self d g_de
    let a_e : ℤ := a * (e' : ℤ)
    have hcop_ae : Nat.Coprime a_e.natAbs d_e := by
      have hcop1 : Nat.Coprime a.natAbs d_e := hcop.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d e))
      have hcop2 : Nat.Coprime e' d_e := by
        have := Nat.coprime_div_gcd_div_gcd (m := d) (n := e) hg_pos
        exact this.symm
      dsimp [a_e]; rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact hcop1.mul_left hcop2
    have hfrac_eq : (a : ℝ) * (e : ℝ) / (d : ℝ) = (a_e : ℝ) / (d_e : ℝ) := by
      have hd_eq : (d : ℝ) = (d_e : ℝ) * (g_de : ℝ) := by
        exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_left d e)).symm
      have he_eq : (e : ℝ) = (e' : ℝ) * (g_de : ℝ) := by
        exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_right d e)).symm
      have hgR : (g_de : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
      have hdeR : (d_e : ℝ) ≠ 0 := by exact_mod_cast (show d_e ≠ 0 by omega)
      dsimp [a_e]; rw [hd_eq, he_eq]; push_cast; field_simp [hgR, hdeR]
    -- Compare S_Q to von Mangoldt weighted sum ∑_{n ∈ Icc A B} (Λ(n)/log n) ee(...)
    let S_vm : ℂ := ∑ n ∈ Finset.Icc A B,
      ((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ) *
        ee (((a_e : ℝ) / (d_e : ℝ) + (e : ℝ) * η) * (n : ℝ))
    have hdiff_pp : ‖S_Q X Y_sm e ((a : ℝ) * (e : ℝ) / (d : ℝ) + (e : ℝ) * η) - S_vm‖ ≤
        3 * Real.sqrt (B : ℝ) * Real.log (B + 2 : ℝ) := by
      unfold S_Q; rw [hQe_eq, hfrac_eq]
      have h1 : ∑ q ∈ (Finset.Icc A B).filter Nat.Prime, ee (((a_e : ℝ) / (d_e : ℝ) + (e : ℝ) * η) * (q : ℝ)) - S_vm =
          -∑ n ∈ (Finset.Icc A B).filter (fun n => ¬ Nat.Prime n),
            ((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) : ℝ) : ℂ) *
              ee (((a_e : ℝ) / (d_e : ℝ) + (e : ℝ) * η) * (n : ℝ)) := by
        dsimp [S_vm]
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc A B) Nat.Prime]
        have hp_same : ∑ q ∈ (Finset.Icc A B).filter Nat.Prime,
              ((ArithmeticFunction.vonMangoldt q / Real.log (q : ℝ) : ℝ) : ℂ) *
                ee (((a_e : ℝ) / (d_e : ℝ) + (e : ℝ) * η) * (q : ℝ)) =
            ∑ q ∈ (Finset.Icc A B).filter Nat.Prime,
              ee (((a_e : ℝ) / (d_e : ℝ) + (e : ℝ) * η) * (q : ℝ)) := by
          refine Finset.sum_congr rfl fun q hq => ?_
          have hqp : q.Prime := (Finset.mem_filter.mp hq).2
          have hlog_ne : Real.log (q : ℝ) ≠ 0 :=
            ne_of_gt (Real.log_pos (by exact_mod_cast hqp.one_lt))
          rw [ArithmeticFunction.vonMangoldt_apply_prime hqp, div_self hlog_ne, Complex.ofReal_one, one_mul]
        rw [hp_same]; ring
      rw [h1, norm_neg]
      calc _ ≤ ∑ n ∈ (Finset.Icc A B).filter (fun n => ¬ Nat.Prime n),
            ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
            rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
            exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
              (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega)))
        _ ≤ ∑ n ∈ (Finset.Icc 2 B).filter (fun n => ¬ Nat.Prime n),
            ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n hn _ => ?_)
            · intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; exact ⟨⟨by omega, by omega⟩, hn.2⟩
            · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
                (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega)))
        _ ≤ 3 * Real.sqrt (B : ℝ) * Real.log (B + 2 : ℝ) := sum_vonMangoldt_div_log_prime_powers_le B hB2
    -- Apply summation by parts to S_vm - (μ(d_e)/φ(d_e)) * V_Q
    let w : ℕ → ℂ := fun n => ((1 / Real.log (n : ℝ) : ℝ) : ℂ) * ee ((e : ℝ) * η * (n : ℝ))
    let g : ℕ → ℂ := fun n =>
      (ArithmeticFunction.vonMangoldt n : ℂ) * ee ((a_e : ℝ) * (n : ℝ) / (d_e : ℝ)) -
      (((ArithmeticFunction.moebius d_e : ℤ) : ℂ) / (Nat.totient d_e : ℂ))
    have hvm_sub : S_vm - (((ArithmeticFunction.moebius d_e : ℤ) : ℂ) / (Nat.totient d_e : ℂ)) *
          V_Q X Y_sm e ((e : ℝ) * η) =
        ∑ n ∈ Finset.Icc A B, w n * g n := by
      unfold V_Q; rw [hQi_eq, Finset.mul_sum]; dsimp [S_vm, w, g]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [show ((a_e : ℝ) / (d_e : ℝ) + (e : ℝ) * η) * (n : ℝ) =
            (a_e : ℝ) * (n : ℝ) / (d_e : ℝ) + (e : ℝ) * η * (n : ℝ) by ring, ee_add]
      push_cast; ring
    let E : ℝ := (C_1 + 10) * (d : ℝ) * Real.sqrt (B : ℝ) * (Real.log (4 * (d : ℝ) * (X : ℝ) + 2)) ^ 2
    have hE0 : 0 ≤ E := by dsimp [E]; positivity
    have hpart : ∀ t : ℕ, t ≤ B → ‖∑ n ∈ Finset.Icc 1 t, g n‖ ≤ E := by
      intro t ht
      by_cases ht2 : 2 ≤ t
      · have hsum_c : ∑ n ∈ Finset.Icc 1 t, g n =
            (∑ n ∈ Finset.Icc 1 t, (ArithmeticFunction.vonMangoldt n : ℂ) * ee ((a_e : ℝ) * (n : ℝ) / (d_e : ℝ))) -
            (((ArithmeticFunction.moebius d_e : ℤ) : ℂ) / (Nat.totient d_e : ℂ)) * (t : ℂ) := by
          dsimp [g]; rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
          have : t + 1 - 1 = t := by omega
          rw [this, nsmul_eq_mul, mul_comm]
        rw [hsum_c]
        have h1 := hApprox d_e t a_e hde1 hcop_ae ht2
        have hdeR : (d_e : ℝ) ≤ (d : ℝ) := by exact_mod_cast hde_le
        have hsqrt : Real.sqrt (t : ℝ) ≤ Real.sqrt (B : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast ht)
        have ht2X : (t : ℝ) ≤ 2 * (X : ℝ) := by
          have : t ≤ 2 * X := le_trans ht (Nat.div_le_self (2 * X) e)
          exact_mod_cast this
        have hlog : Real.log (2 * (d_e : ℝ) * (t : ℝ) + 2) ≤ Real.log (4 * (d : ℝ) * (X : ℝ) + 2) :=
          Real.log_le_log (by positivity) (by nlinarith)
        have hlog_nn : 0 ≤ Real.log (2 * (d_e : ℝ) * (t : ℝ) + 2) :=
          Real.log_nonneg (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d_e) (Nat.cast_nonneg (α := ℝ) t)])
        refine h1.trans ?_
        dsimp [E]
        have hA' : C_1 * (d_e : ℝ) * Real.sqrt (t : ℝ) ≤ (C_1 + 10) * (d : ℝ) * Real.sqrt (B : ℝ) := by
          have : C_1 * (d_e : ℝ) ≤ (C_1 + 10) * (d : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) d_e]
          exact mul_le_mul this hsqrt (Real.sqrt_nonneg _) (by positivity)
        exact mul_le_mul hA' (pow_le_pow_left₀ hlog_nn hlog 2) (sq_nonneg _) (by positivity)
      · have htriv : ‖∑ n ∈ Finset.Icc 1 t, g n‖ ≤ 2 := by
          rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
          · simp
          · rw [Finset.Icc_self, Finset.sum_singleton]
            dsimp [g]; simp only [ArithmeticFunction.vonMangoldt_apply_one, Complex.ofReal_zero, zero_mul, zero_sub, norm_neg]
            rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
            have hμ1 : |(ArithmeticFunction.moebius d_e : ℝ)| ≤ 1 := by
              by_cases hs : Squarefree d_e
              · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]; simp
              · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
            have hphi1 : (1 : ℝ) ≤ (Nat.totient d_e : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
            exact (div_le_one_of_le₀ (hμ1.trans hphi1) (by positivity)).trans (by norm_num)
        have hE2 : 2 ≤ E := by
          dsimp [E]
          have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
          have hsq : (1 : ℝ) ≤ Real.sqrt (B : ℝ) := by
            rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast (show 1 ≤ B by omega)
          have hlog1 : (1 : ℝ) ≤ Real.log (4 * (d : ℝ) * (X : ℝ) + 2) := by
            have hXR : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
            have he : Real.exp 1 ≤ 4 * (d : ℝ) * (X : ℝ) + 2 := by
              linarith [Real.exp_one_lt_d9, mul_le_mul hdR hXR zero_le_one (by linarith)]
            simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
          have hlog2 : (1 : ℝ) ≤ (Real.log (4 * (d : ℝ) * (X : ℝ) + 2)) ^ 2 := by nlinarith
          have hA : (2 : ℝ) ≤ (C_1 + 10) * (d : ℝ) := by nlinarith
          have hB : (1 : ℝ) ≤ Real.sqrt (B : ℝ) * (Real.log (4 * (d : ℝ) * (X : ℝ) + 2)) ^ 2 := by nlinarith
          nlinarith
        exact htriv.trans hE2
    have hbd := norm_weighted_sum_le_of_partial_bound (A := A) (B := B) (by omega) hBA w g hE0 hpart
    -- Bound weight total variation: ‖w B‖ + ‖w A‖ + ∑_{n ∈ Icc A (B-1)} ‖w n - w (n+1)‖ ≤ 50 * Q₁
    have hw_tot : ‖w B‖ + ‖w A‖ + ∑ n ∈ Finset.Icc A (B - 1), ‖w n - w (n + 1)‖ ≤ 50 * Q₁ := by
      have hlog_ge1 : ∀ n : ℕ, 3 ≤ n → (1 : ℝ) ≤ Real.log (n : ℝ) := by
        intro n hn
        have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have he : Real.exp 1 ≤ (n : ℝ) := by linarith [Real.exp_one_lt_d9]
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
      have hw_le1 : ∀ n : ℕ, 3 ≤ n → ‖w n‖ ≤ 1 := by
        intro n hn; dsimp [w]
        rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact div_le_one_of_le₀ (hlog_ge1 n hn) (by linarith [hlog_ge1 n hn])
      have hdiff : ∀ n ∈ Finset.Icc A (B - 1),
          ‖w n - w (n + 1)‖ ≤ (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) + 2 * Real.pi * ((e : ℝ) * |η|) := by
        intro n hn
        have hn3 : 3 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
        dsimp [w]
        have hrew2 : ((1 / Real.log (n : ℝ) : ℝ) : ℂ) * ee ((e : ℝ) * η * (n : ℝ)) -
            ((1 / Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ee ((e : ℝ) * η * ((n + 1 : ℕ) : ℝ)) =
            (((1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) * ee ((e : ℝ) * η * (n : ℝ)) +
            ((1 / Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
              (ee ((e : ℝ) * η * (n : ℝ)) - ee ((e : ℝ) * η * ((n + 1 : ℕ) : ℝ))) := by
          push_cast; ring
        rw [hrew2]
        have hlog_mono : 1 / Real.log ((n + 1 : ℕ) : ℝ) ≤ 1 / Real.log (n : ℝ) :=
          one_div_le_one_div_of_le (by linarith [hlog_ge1 n hn3])
            (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n))
        have h1 : ‖(((1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
              ee ((e : ℝ) * η * (n : ℝ))‖ = 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
          rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        have h2 : ‖((1 / Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
              (ee ((e : ℝ) * η * (n : ℝ)) - ee ((e : ℝ) * η * ((n + 1 : ℕ) : ℝ)))‖ ≤
            2 * Real.pi * ((e : ℝ) * |η|) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hinv1 : 1 / Real.log ((n + 1 : ℕ) : ℝ) ≤ 1 :=
            div_le_one_of_le₀ (hlog_ge1 (n + 1) (by omega)) (by linarith [hlog_ge1 (n + 1) (by omega)])
          have hee := norm_ee_sub_le ((e : ℝ) * η * (n : ℝ)) ((e : ℝ) * η * ((n + 1 : ℕ) : ℝ))
          have habs : |(e : ℝ) * η * (n : ℝ) - (e : ℝ) * η * ((n + 1 : ℕ) : ℝ)| = (e : ℝ) * |η| := by
            push_cast
            rw [show (e : ℝ) * η * (n : ℝ) - (e : ℝ) * η * ((n : ℝ) + 1) = -((e : ℝ) * η) by ring,
                abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg e)]
          rw [habs] at hee
          exact (mul_le_of_le_one_left (norm_nonneg _) hinv1).trans hee
        exact (norm_add_le _ _).trans (by linarith)
      have htele : ∑ n ∈ Finset.Icc A (B - 1), (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤ 1 := by
        have haux : ∀ m : ℕ, A ≤ m →
            ∑ n ∈ Finset.Icc A (m - 1), (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
              1 / Real.log (A : ℝ) - 1 / Real.log (m : ℝ) := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
          | succ k hk ih =>
            have hsub : k + 1 - 1 = k := by omega
            have hI : Finset.Icc A k = insert k (Finset.Icc A (k - 1)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsub, hI, Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega), ih]; ring
        rw [haux B hBA]
        have hinvA : 1 / Real.log (A : ℝ) ≤ 1 :=
          div_le_one_of_le₀ (hlog_ge1 A hA_gt2) (by linarith [hlog_ge1 A hA_gt2])
        have hinvB : 0 ≤ 1 / Real.log (B : ℝ) := by positivity
        linarith
      have hsum_diff : ∑ n ∈ Finset.Icc A (B - 1), ‖w n - w (n + 1)‖ ≤ 1 + 4 * Real.pi * Q₁ := by
        calc _ ≤ ∑ n ∈ Finset.Icc A (B - 1),
              ((1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) + 2 * Real.pi * ((e : ℝ) * |η|)) :=
              Finset.sum_le_sum hdiff
          _ = (∑ n ∈ Finset.Icc A (B - 1), (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) +
              ((Finset.Icc A (B - 1)).card : ℝ) * (2 * Real.pi * ((e : ℝ) * |η|)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          _ ≤ 1 + (B : ℝ) * (2 * Real.pi * ((e : ℝ) * (Q₁ / (X : ℝ)))) := by
              have hcard : ((Finset.Icc A (B - 1)).card : ℝ) ≤ (B : ℝ) := by
                rw [Nat.card_Icc]; exact_mod_cast (show B - 1 + 1 - A ≤ B by omega)
              have h2 : ((Finset.Icc A (B - 1)).card : ℝ) * (2 * Real.pi * ((e : ℝ) * |η|)) ≤
                  (B : ℝ) * (2 * Real.pi * ((e : ℝ) * (Q₁ / (X : ℝ)))) :=
                mul_le_mul hcard (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg e)) (by positivity))
                  (by positivity) (Nat.cast_nonneg B)
              linarith
          _ ≤ 1 + 4 * Real.pi * Q₁ := by
              have hBe : (B : ℝ) * (e : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast Nat.div_mul_le_self (2 * X) e
              have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
              have hrew3 : (B : ℝ) * (2 * Real.pi * ((e : ℝ) * (Q₁ / (X : ℝ)))) =
                  2 * Real.pi * (((B : ℝ) * (e : ℝ)) / (X : ℝ)) * Q₁ := by field_simp [hXpos.ne']
              rw [hrew3]
              have hdiv2 : ((B : ℝ) * (e : ℝ)) / (X : ℝ) ≤ 2 := (div_le_iff₀ hXpos).mpr hBe
              have h1 : 2 * Real.pi * (((B : ℝ) * (e : ℝ)) / (X : ℝ)) ≤ 4 * Real.pi := by nlinarith [Real.pi_pos]
              have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ Q₁)
              linarith
      have hpi : Real.pi < 4 := lt_trans Real.pi_lt_d2 (by norm_num)
      nlinarith [hw_le1 B (by omega), hw_le1 A hA_gt2]
    -- Combine prime-power error + GRH summation by parts error
    have hsqrtB : Real.sqrt (B : ℝ) ≤ Real.sqrt (2 * (X : ℝ) / (e : ℝ)) := Real.sqrt_le_sqrt hBR
    have hlogB : Real.log ((B : ℝ) + 2) ≤ Real.log (4 * (d : ℝ) * (X : ℝ) + 2) := by
      refine Real.log_le_log (by positivity) ?_
      have hB2X : (B : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast Nat.div_le_self (2 * X) e
      have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have h24 : 2 * (X : ℝ) ≤ 4 * (d : ℝ) * (X : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) X]
      linarith
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (4 * (d : ℝ) * (X : ℝ) + 2) := by
      have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hXR : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      have he : Real.exp 1 ≤ 4 * (d : ℝ) * (X : ℝ) + 2 := by linarith [Real.exp_one_lt_d9, mul_le_mul hdR hXR zero_le_one (by linarith)]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
    have hpp_dom : 3 * Real.sqrt (B : ℝ) * Real.log ((B : ℝ) + 2) ≤
        3 * (d : ℝ) * Q₁ * Real.sqrt (2 * (X : ℝ) / (e : ℝ)) * (Real.log (4 * (d : ℝ) * (X : ℝ) + 2)) ^ 2 := by
      have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hlogB_nn : 0 ≤ Real.log ((B : ℝ) + 2) := Real.log_nonneg (by linarith)
      have hlog12 : Real.log ((B : ℝ) + 2) ≤ (Real.log (4 * (d : ℝ) * (X : ℝ) + 2)) ^ 2 := by
        nlinarith [hlogB]
      have h1 : 3 * Real.sqrt (B : ℝ) ≤ 3 * (d : ℝ) * Q₁ * Real.sqrt (2 * (X : ℝ) / (e : ℝ)) := by
        have h1' : (1 : ℝ) ≤ (d : ℝ) * Q₁ := by nlinarith
        nlinarith [Real.sqrt_nonneg (B : ℝ), hsqrtB]
      exact mul_le_mul h1 hlog12 hlogB_nn (by positivity)
    have hE_dom : E * (50 * Q₁) ≤
        50 * (C_1 + 10) * (d : ℝ) * Q₁ * Real.sqrt (2 * (X : ℝ) / (e : ℝ)) * (Real.log (4 * (d : ℝ) * (X : ℝ) + 2)) ^ 2 := by
      dsimp [E]
      have h1 : (C_1 + 10) * (d : ℝ) * Real.sqrt (B : ℝ) * (Real.log (4 * (d : ℝ) * (X : ℝ) + 2)) ^ 2 * (50 * Q₁) =
          (50 * (C_1 + 10) * (d : ℝ) * Q₁ * (Real.log (4 * (d : ℝ) * (X : ℝ) + 2)) ^ 2) * Real.sqrt (B : ℝ) := by ring
      have h2 : 50 * (C_1 + 10) * (d : ℝ) * Q₁ * Real.sqrt (2 * (X : ℝ) / (e : ℝ)) * (Real.log (4 * (d : ℝ) * (X : ℝ) + 2)) ^ 2 =
          (50 * (C_1 + 10) * (d : ℝ) * Q₁ * (Real.log (4 * (d : ℝ) * (X : ℝ) + 2)) ^ 2) * Real.sqrt (2 * (X : ℝ) / (e : ℝ)) := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left hsqrtB (by positivity)
    have htri : ‖S_Q X Y_sm e ((a : ℝ) * (e : ℝ) / (d : ℝ) + (e : ℝ) * η) -
          (((ArithmeticFunction.moebius d_e : ℤ) : ℂ) / (Nat.totient d_e : ℂ)) * V_Q X Y_sm e ((e : ℝ) * η)‖ ≤
        ‖S_Q X Y_sm e ((a : ℝ) * (e : ℝ) / (d : ℝ) + (e : ℝ) * η) - S_vm‖ +
        ‖S_vm - (((ArithmeticFunction.moebius d_e : ℤ) : ℂ) / (Nat.totient d_e : ℂ)) * V_Q X Y_sm e ((e : ℝ) * η)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hvm_bd : ‖S_vm - (((ArithmeticFunction.moebius d_e : ℤ) : ℂ) / (Nat.totient d_e : ℂ)) *
          V_Q X Y_sm e ((e : ℝ) * η)‖ ≤ E * (50 * Q₁) := by
      rw [hvm_sub]; exact hbd.trans (mul_le_mul_of_nonneg_left hw_tot hE0)
    have hnn_rhs : 0 ≤ (d : ℝ) * Q₁ * Real.sqrt (2 * (X : ℝ) / (e : ℝ)) * (Real.log (4 * (d : ℝ) * (X : ℝ) + 2)) ^ 2 := by
      positivity
    dsimp only [d_e, g_de] at htri
    have hcoeff : (50 * (C_1 + 10) + 3) * ((d : ℝ) * Q₁ * Real.sqrt (2 * (X : ℝ) / (e : ℝ)) * (Real.log (4 * (d : ℝ) * (X : ℝ) + 2)) ^ 2) ≤
        100 * (C_1 + 20) * ((d : ℝ) * Q₁ * Real.sqrt (2 * (X : ℝ) / (e : ℝ)) * (Real.log (4 * (d : ℝ) * (X : ℝ) + 2)) ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hnn_rhs
    linarith

/-- Pointwise GRH comparison between prime count and `∑ 1 / log n` on `[A, B]`. -/
lemma grh_prime_count_vs_inv_log (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ C_4 : ℝ, 0 < C_4 ∧ ∀ (A B : ℕ), 3 ≤ A → A ≤ B →
      |(((Finset.Icc A B).filter Nat.Prime).card : ℝ) -
        ∑ n ∈ Finset.Icc A B, 1 / Real.log (n : ℝ)| ≤
      C_4 * Real.sqrt (B : ℝ) * (Real.log (2 * (B : ℝ) + 2)) ^ 2 := by
  obtain ⟨C_1, hC1, hApprox⟩ := grh_exp_sum_vonMangoldt_approx hGRH
  refine ⟨4 * (C_1 + 10), by positivity, ?_⟩
  intro A B hA hAB
  have hB2 : 2 ≤ B := by omega
  have hlog_ge1 : ∀ n : ℕ, 3 ≤ n → (1 : ℝ) ≤ Real.log (n : ℝ) := by
    intro n hn
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have he : Real.exp 1 ≤ (n : ℝ) := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  -- Step 1: prime count vs ∑_{n ∈ Icc A B} Λ n / log n
  have hpp : |(((Finset.Icc A B).filter Nat.Prime).card : ℝ) -
        ∑ n ∈ Finset.Icc A B, ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)| ≤
      3 * Real.sqrt (B : ℝ) * Real.log (B + 2 : ℝ) := by
    have hsplit : ∑ n ∈ Finset.Icc A B, ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) =
        (((Finset.Icc A B).filter Nat.Prime).card : ℝ) +
        ∑ n ∈ (Finset.Icc A B).filter (fun n => ¬ Nat.Prime n),
          ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc A B) Nat.Prime]
      congr 1
      have h1 : ∀ q ∈ (Finset.Icc A B).filter Nat.Prime,
          ArithmeticFunction.vonMangoldt q / Real.log (q : ℝ) = 1 := by
        intro q hq
        have hqp : q.Prime := (Finset.mem_filter.mp hq).2
        have hlog_ne : Real.log (q : ℝ) ≠ 0 :=
          ne_of_gt (Real.log_pos (by exact_mod_cast hqp.one_lt))
        rw [ArithmeticFunction.vonMangoldt_apply_prime hqp, div_self hlog_ne]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsplit, show (((Finset.Icc A B).filter Nat.Prime).card : ℝ) -
          ((((Finset.Icc A B).filter Nat.Prime).card : ℝ) +
            ∑ n ∈ (Finset.Icc A B).filter (fun n => ¬ Nat.Prime n),
              ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) =
        -(∑ n ∈ (Finset.Icc A B).filter (fun n => ¬ Nat.Prime n),
            ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) by ring, abs_neg]
    have hnn : 0 ≤ ∑ n ∈ (Finset.Icc A B).filter (fun n => ¬ Nat.Prime n),
        ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) :=
      Finset.sum_nonneg fun n hn => div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega)))
    rw [abs_of_nonneg hnn]
    calc _ ≤ ∑ n ∈ (Finset.Icc 2 B).filter (fun n => ¬ Nat.Prime n),
          ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n hn _ => ?_)
          · intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; exact ⟨⟨by omega, by omega⟩, hn.2⟩
          · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
              (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega)))
      _ ≤ 3 * Real.sqrt (B : ℝ) * Real.log (B + 2 : ℝ) := sum_vonMangoldt_div_log_prime_powers_le B hB2
  -- Step 2: ∑_{n ∈ Icc A B} (Λ n - 1) / log n via summation by parts + hApprox at d = 1, a = 0
  let w : ℕ → ℂ := fun n => ((1 / Real.log (n : ℝ) : ℝ) : ℂ)
  let g : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) - 1
  let E : ℝ := (C_1 + 10) * Real.sqrt (B : ℝ) * (Real.log (2 * (B : ℝ) + 2)) ^ 2
  have hE0 : 0 ≤ E := by dsimp [E]; positivity
  have hpart : ∀ t : ℕ, t ≤ B → ‖∑ n ∈ Finset.Icc 1 t, g n‖ ≤ E := by
    intro t ht
    by_cases ht2 : 2 ≤ t
    · have h1 := hApprox 1 t 0 le_rfl (by simp) ht2
      have hrew : ∑ n ∈ Finset.Icc 1 t, g n =
          (∑ n ∈ Finset.Icc 1 t, (ArithmeticFunction.vonMangoldt n : ℂ) * ee ((0 : ℝ) * (n : ℝ) / (1 : ℝ))) -
          (((ArithmeticFunction.moebius 1 : ℤ) : ℂ) / (Nat.totient 1 : ℂ)) * (t : ℂ) := by
        dsimp [g]; rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
        have : t + 1 - 1 = t := by omega
        simp [this, ee_zero]
      rw [hrew]
      have hsqrt : Real.sqrt (t : ℝ) ≤ Real.sqrt (B : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast ht)
      have hlog : Real.log (2 * (1 : ℝ) * (t : ℝ) + 2) ≤ Real.log (2 * (B : ℝ) + 2) := by
        refine Real.log_le_log (by positivity) ?_
        have : (t : ℝ) ≤ (B : ℝ) := by exact_mod_cast ht
        linarith
      have hlog_nn : 0 ≤ Real.log (2 * (1 : ℝ) * (t : ℝ) + 2) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) t])
      have hsq := pow_le_pow_left₀ hlog_nn hlog 2
      have hA' : C_1 * (1 : ℝ) * Real.sqrt (t : ℝ) ≤ (C_1 + 10) * Real.sqrt (B : ℝ) := by
        nlinarith [Real.sqrt_nonneg (t : ℝ), Real.sqrt_nonneg (B : ℝ)]
      have h2 := mul_le_mul hA' hsq (sq_nonneg _) (by positivity)
      simpa [Nat.cast_one] using h1.trans h2
    · have htriv : ‖∑ n ∈ Finset.Icc 1 t, g n‖ ≤ 2 := by
        rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
        · simp
        · rw [Finset.Icc_self, Finset.sum_singleton]; dsimp [g]; simp
      have hE2 : 2 ≤ E := by
        dsimp [E]
        have hsq : (1 : ℝ) ≤ Real.sqrt (B : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast (show 1 ≤ B by omega)
        have hlog1 : (1 : ℝ) ≤ Real.log (2 * (B : ℝ) + 2) := by
          have : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
          have he : Real.exp 1 ≤ 2 * (B : ℝ) + 2 := by linarith [Real.exp_one_lt_d9]
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
        have hlog2 : (1 : ℝ) ≤ (Real.log (2 * (B : ℝ) + 2)) ^ 2 := by nlinarith
        have hA : (2 : ℝ) ≤ C_1 + 10 := by linarith
        have hB : (1 : ℝ) ≤ Real.sqrt (B : ℝ) * (Real.log (2 * (B : ℝ) + 2)) ^ 2 := by nlinarith
        nlinarith
      exact htriv.trans hE2
  have hbd := norm_weighted_sum_le_of_partial_bound (A := A) (B := B) (by omega) hAB w g hE0 hpart
  have hw_tot : ‖w B‖ + ‖w A‖ + ∑ n ∈ Finset.Icc A (B - 1), ‖w n - w (n + 1)‖ ≤ 3 := by
    have hw_le1 : ∀ n : ℕ, 3 ≤ n → ‖w n‖ ≤ 1 := fun n hn => by
      dsimp [w]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (hlog_ge1 n hn) (by linarith [hlog_ge1 n hn])
    have htele : ∑ n ∈ Finset.Icc A (B - 1), ‖w n - w (n + 1)‖ ≤ 1 := by
      have heq : ∑ n ∈ Finset.Icc A (B - 1), ‖w n - w (n + 1)‖ =
          ∑ n ∈ Finset.Icc A (B - 1), (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn3 : 3 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
        dsimp [w]; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
        have hmono : 1 / Real.log ((n + 1 : ℕ) : ℝ) ≤ 1 / Real.log (n : ℝ) :=
          one_div_le_one_div_of_le (by linarith [hlog_ge1 n hn3])
            (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n))
        linarith
      rw [heq]
      have haux : ∀ m : ℕ, A ≤ m →
          ∑ n ∈ Finset.Icc A (m - 1), (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
            1 / Real.log (A : ℝ) - 1 / Real.log (m : ℝ) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
        | succ k hk ih =>
          have hsub : k + 1 - 1 = k := by omega
          have hI : Finset.Icc A k = insert k (Finset.Icc A (k - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsub, hI, Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega), ih]; ring
      rw [haux B hAB]
      have hinvA : 1 / Real.log (A : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (hlog_ge1 A hA) (by linarith [hlog_ge1 A hA])
      have hinvB : 0 ≤ 1 / Real.log (B : ℝ) := by positivity
      linarith
    linarith [hw_le1 B (by omega), hw_le1 A hA]
  have hvm_bd : |∑ n ∈ Finset.Icc A B, ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) -
        ∑ n ∈ Finset.Icc A B, 1 / Real.log (n : ℝ)| ≤ 3 * E := by
    have hC : ((∑ n ∈ Finset.Icc A B, ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) -
          ∑ n ∈ Finset.Icc A B, 1 / Real.log (n : ℝ) : ℝ) : ℂ) = ∑ n ∈ Finset.Icc A B, w n * g n := by
      rw [← Finset.sum_sub_distrib, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp [w, g]; push_cast; ring
    have hnorm : |∑ n ∈ Finset.Icc A B, ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) -
          ∑ n ∈ Finset.Icc A B, 1 / Real.log (n : ℝ)| = ‖∑ n ∈ Finset.Icc A B, w n * g n‖ := by
      rw [← hC, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    exact (hbd.trans (mul_le_mul_of_nonneg_left hw_tot hE0)).trans (by linarith)
  have hlogB_le : Real.log ((B : ℝ) + 2) ≤ (Real.log (2 * (B : ℝ) + 2)) ^ 2 := by
    have h1 : Real.log ((B : ℝ) + 2) ≤ Real.log (2 * (B : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) B])
    have hge1 : (1 : ℝ) ≤ Real.log (2 * (B : ℝ) + 2) := by
      have : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
      have he : Real.exp 1 ≤ 2 * (B : ℝ) + 2 := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
    nlinarith
  have hpp2 : 3 * Real.sqrt (B : ℝ) * Real.log ((B : ℝ) + 2) ≤
      3 * Real.sqrt (B : ℝ) * (Real.log (2 * (B : ℝ) + 2)) ^ 2 :=
    mul_le_mul_of_nonneg_left hlogB_le (by positivity)
  have htri : |(((Finset.Icc A B).filter Nat.Prime).card : ℝ) - ∑ n ∈ Finset.Icc A B, 1 / Real.log (n : ℝ)| ≤
      |(((Finset.Icc A B).filter Nat.Prime).card : ℝ) -
        ∑ n ∈ Finset.Icc A B, ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)| +
      |∑ n ∈ Finset.Icc A B, ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) -
        ∑ n ∈ Finset.Icc A B, 1 / Real.log (n : ℝ)| := abs_sub_le _ _ _
  have hnn : 0 ≤ Real.sqrt (B : ℝ) * (Real.log (2 * (B : ℝ) + 2)) ^ 2 := by positivity
  dsimp [E] at hvm_bd
  nlinarith

end
end KcOmegaVeryShortAsymptotic.MajorArcs

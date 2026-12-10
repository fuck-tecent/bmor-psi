import Mathlib
import Conjectures.Goldbach.KcTargetThm16Interval.TypeI.RealZeta
import Conjectures.Goldbach.KcTargetThm16Interval.Inputs.RoughMoebius

/-!
Lemma 8.4 of Karalis-Cleveland (Section 8.3):
Real-variable proof via rough Moebius cancellation (`KcThm16RM.cm_qdp` + `cm_rankin`),
discrete Abel summation uniform in `sigma in (0, 1]`, and the `sigma -> 0+` limit of
`G(sigma) = E_H(sigma) / zetaR(sigma)` and
`GLog(sigma) = ELog_H(sigma) / zetaR(sigma) - E_H(sigma) * zetaLogR(sigma) / zetaR(sigma)^2`.
Zero complex contour shifting required.
-/

namespace KcThm16.TypeI

open Finset Filter Topology ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius

noncomputable section

/-- Rough coprime indicator: all prime factors of `d` exceed `Z` and `d` is coprime to `H`. -/
def isRoughCop (H Z d : ℕ) : Prop :=
  1 ≤ d ∧ (∀ p ∈ d.primeFactors, Z < p) ∧ Nat.Coprime d H

instance decidableIsRoughCop (H Z d : ℕ) : Decidable (isRoughCop H Z d) := by
  unfold isRoughCop; infer_instance

/-- The function `f_H(d) = mu(d) / phi(d)` supported on `Z`-rough positive integers coprime to `H`. -/
def fH (H Z d : ℕ) : ℝ :=
  if isRoughCop H Z d then ((μ d : ℤ) : ℝ) / (Nat.totient d : ℝ) else 0

/-- The signed rough Moebius indicator `mu_{H,Z}(m)`. -/
def muHZ (H Z m : ℕ) : ℝ :=
  if isRoughCop H Z m then ((μ m : ℤ) : ℝ) else 0

/-- Multiplicative convolution kernel `alpha_H(e)` satisfying `(alpha_H * muHZ)(d) = d * fH(d)`. -/
def alphaH (H Z e : ℕ) : ℝ :=
  if isRoughCop H Z e then ∏ p ∈ e.primeFactors, (-(1 : ℝ) / ((p : ℝ) - 1)) else 0

/-- Dirichlet convolution `c_H(n) = sum_{d | n} d * f_H(d)`. -/
def cH (H Z n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (d : ℝ) * fH H Z d

lemma isRoughCop_one (H Z : ℕ) : isRoughCop H Z 1 :=
  ⟨le_rfl, fun _ h => by simp at h, Nat.coprime_one_left H⟩

lemma isRoughCop_mul_iff {H Z a b : ℕ} :
    isRoughCop H Z (a * b) ↔ isRoughCop H Z a ∧ isRoughCop H Z b := by
  constructor
  · rintro ⟨hab1, hrough, hcop⟩
    have ha0 : a ≠ 0 := by intro h; simp [h] at hab1
    have hb0 : b ≠ 0 := by intro h; simp [h] at hab1
    have hpf := Nat.primeFactors_mul ha0 hb0
    rw [hpf] at hrough
    exact ⟨⟨Nat.pos_of_ne_zero ha0, fun p hp => hrough p (Finset.mem_union_left _ hp),
        (Nat.coprime_mul_iff_left.mp hcop).1⟩,
      ⟨Nat.pos_of_ne_zero hb0, fun p hp => hrough p (Finset.mem_union_right _ hp),
        (Nat.coprime_mul_iff_left.mp hcop).2⟩⟩
  · rintro ⟨⟨ha1, hra, hca⟩, ⟨hb1, hrb, hcb⟩⟩
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    refine ⟨Nat.mul_pos ha1 hb1, fun p hp => ?_, Nat.coprime_mul_iff_left.mpr ⟨hca, hcb⟩⟩
    rw [Nat.primeFactors_mul ha0 hb0, Finset.mem_union] at hp
    rcases hp with h | h
    · exact hra p h
    · exact hrb p h

lemma isRoughCop_prime_pow_iff {H Z p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    isRoughCop H Z (p ^ k) ↔ Z < p ∧ ¬ p ∣ H := by
  have hpf : (p ^ k).primeFactors = {p} := by
    rw [Nat.primeFactors_pow p (by omega), hp.primeFactors]
  constructor
  · rintro ⟨_, hr, hc⟩
    refine ⟨hr p (by rw [hpf]; exact Finset.mem_singleton_self p), fun hd => ?_⟩
    have h1 : p ∣ p ^ k := dvd_pow_self p (by omega)
    have h2 : p ∣ Nat.gcd (p ^ k) H := Nat.dvd_gcd h1 hd
    rw [hc.gcd_eq_one] at h2
    exact hp.not_dvd_one h2
  · rintro ⟨hZp, hnd⟩
    refine ⟨Nat.one_le_pow k p hp.pos, ?_, ?_⟩
    · intro q hq
      rw [hpf, Finset.mem_singleton] at hq
      subst hq; exact hZp
    · exact (hp.coprime_iff_not_dvd.mpr hnd).pow_left k

lemma fH_one (H Z : ℕ) : fH H Z 1 = 1 := by
  simp [fH, isRoughCop_one]

lemma fH_zero (H Z : ℕ) : fH H Z 0 = 0 := by
  simp [fH, isRoughCop]

lemma fH_mul_of_coprime {H Z a b : ℕ} (hcop : Nat.Coprime a b) :
    fH H Z (a * b) = fH H Z a * fH H Z b := by
  unfold fH
  by_cases hab : isRoughCop H Z (a * b)
  · have ⟨ha, hb⟩ := isRoughCop_mul_iff.mp hab
    rw [if_pos hab, if_pos ha, if_pos hb]
    have hmu : (μ (a * b) : ℤ) = (μ a : ℤ) * (μ b : ℤ) :=
      ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
        ArithmeticFunction.isMultiplicative_moebius hcop
    have hphi : Nat.totient (a * b) = Nat.totient a * Nat.totient b := Nat.totient_mul hcop
    rw [hmu, hphi]
    push_cast
    ring
  · rw [if_neg hab]
    by_cases ha : isRoughCop H Z a
    · have hb : ¬ isRoughCop H Z b := fun hb => hab (isRoughCop_mul_iff.mpr ⟨ha, hb⟩)
      rw [if_neg hb, mul_zero]
    · rw [if_neg ha, zero_mul]

lemma muHZ_one (H Z : ℕ) : muHZ H Z 1 = 1 := by
  simp [muHZ, isRoughCop_one]

lemma muHZ_mul_of_coprime {H Z a b : ℕ} (hcop : Nat.Coprime a b) :
    muHZ H Z (a * b) = muHZ H Z a * muHZ H Z b := by
  unfold muHZ
  by_cases hab : isRoughCop H Z (a * b)
  · have ⟨ha, hb⟩ := isRoughCop_mul_iff.mp hab
    rw [if_pos hab, if_pos ha, if_pos hb]
    have hmu : (μ (a * b) : ℤ) = (μ a : ℤ) * (μ b : ℤ) :=
      ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
        ArithmeticFunction.isMultiplicative_moebius hcop
    rw [hmu]; push_cast; ring
  · rw [if_neg hab]
    by_cases ha : isRoughCop H Z a
    · have hb : ¬ isRoughCop H Z b := fun hb => hab (isRoughCop_mul_iff.mpr ⟨ha, hb⟩)
      rw [if_neg hb, mul_zero]
    · rw [if_neg ha, zero_mul]

lemma alphaH_one (H Z : ℕ) : alphaH H Z 1 = 1 := by
  simp [alphaH, isRoughCop_one]

lemma alphaH_mul_of_coprime {H Z a b : ℕ} (hcop : Nat.Coprime a b) :
    alphaH H Z (a * b) = alphaH H Z a * alphaH H Z b := by
  unfold alphaH
  by_cases hab : isRoughCop H Z (a * b)
  · have ⟨ha, hb⟩ := isRoughCop_mul_iff.mp hab
    rw [if_pos hab, if_pos ha, if_pos hb]
    have ha0 : a ≠ 0 := by have := ha.1; omega
    have hb0 : b ≠ 0 := by have := hb.1; omega
    rw [Nat.primeFactors_mul ha0 hb0, Finset.prod_union hcop.disjoint_primeFactors]
  · rw [if_neg hab]
    by_cases ha : isRoughCop H Z a
    · have hb : ¬ isRoughCop H Z b := fun hb => hab (isRoughCop_mul_iff.mpr ⟨ha, hb⟩)
      rw [if_neg hb, mul_zero]
    · rw [if_neg ha, zero_mul]

/-- Exact convolution identity: `d * fH H Z d = sum_{e | d} alphaH H Z e * muHZ H Z (d / e)`. -/
theorem mul_fH_eq_conv_alpha_mu {H Z : ℕ} (hZ : 2 ≤ Z) :
    ∀ d : ℕ, 1 ≤ d →
      (d : ℝ) * fH H Z d = ∑ e ∈ d.divisors, alphaH H Z e * muHZ H Z (d / e) := by
  intro d hd
  have hRHS_mul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b →
      (∑ e ∈ (a * b).divisors, alphaH H Z e * muHZ H Z ((a * b) / e)) =
        (∑ e₁ ∈ a.divisors, alphaH H Z e₁ * muHZ H Z (a / e₁)) *
        (∑ e₂ ∈ b.divisors, alphaH H Z e₂ * muHZ H Z (b / e₂)) := by
    intro a b ha hb hcop
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Nat.mem_divisors] at hp ⊢
      exact ⟨mul_dvd_mul hp.1.1 hp.2.1, Nat.ne_of_gt (Nat.mul_pos ha hb)⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_product] at hp₁ hp₂
      have hd1 : p₁.1 ∣ a := (Nat.mem_divisors.mp hp₁.1).1
      have hd2 : p₁.2 ∣ b := (Nat.mem_divisors.mp hp₁.2).1
      have he1 : p₂.1 ∣ a := (Nat.mem_divisors.mp hp₂.1).1
      have he2 : p₂.2 ∣ b := (Nat.mem_divisors.mp hp₂.2).1
      have h1 : p₁.1 ∣ p₂.1 := by
        have h : p₁.1 ∣ p₂.1 * p₂.2 := by rw [← heq]; exact dvd_mul_right _ _
        exact (hcop.coprime_dvd_left hd1 |>.coprime_dvd_right he2).dvd_of_dvd_mul_right h
      have h2 : p₂.1 ∣ p₁.1 := by
        have h : p₂.1 ∣ p₁.1 * p₁.2 := by rw [heq]; exact dvd_mul_right _ _
        exact (hcop.coprime_dvd_left he1 |>.coprime_dvd_right hd2).dvd_of_dvd_mul_right h
      have hfst : p₁.1 = p₂.1 := Nat.dvd_antisymm h1 h2
      have hp1pos : 0 < p₁.1 := Nat.pos_of_dvd_of_pos hd1 ha
      have heq' : p₁.1 * p₁.2 = p₁.1 * p₂.2 := by
        calc p₁.1 * p₁.2 = p₂.1 * p₂.2 := heq
          _ = p₁.1 * p₂.2 := by rw [hfst]
      have hsnd : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left hp1pos heq'
      exact Prod.ext hfst hsnd
    · intro e he
      have hed := (Nat.mem_divisors.mp he).1
      refine ⟨(Nat.gcd e a, Nat.gcd e b), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right e a, by omega⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right e b, by omega⟩
      · have hg1 : Nat.gcd e a ∣ e := Nat.gcd_dvd_left e a
        have hg2 : Nat.gcd e b ∣ e := Nat.gcd_dvd_left e b
        have hgc : Nat.Coprime (Nat.gcd e a) (Nat.gcd e b) :=
          (hcop.coprime_dvd_left (Nat.gcd_dvd_right e a)).coprime_dvd_right (Nat.gcd_dvd_right e b)
        have hdvd1 : Nat.gcd e a * Nat.gcd e b ∣ e := hgc.mul_dvd_of_dvd_of_dvd hg1 hg2
        have hdvd2 : e ∣ Nat.gcd e a * Nat.gcd e b := by
          have hgpos : 0 < Nat.gcd e a := Nat.gcd_pos_of_pos_right e ha
          have hcop' : Nat.Coprime (e / Nat.gcd e a) (a / Nat.gcd e a) :=
            Nat.coprime_div_gcd_div_gcd hgpos
          have hd : e / Nat.gcd e a ∣ (a / Nat.gcd e a) * b := by
            have hmul : Nat.gcd e a * (e / Nat.gcd e a) ∣ Nat.gcd e a * ((a / Nat.gcd e a) * b) := by
              rw [Nat.mul_div_cancel' hg1, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right e a)]
              exact hed
            exact (Nat.mul_dvd_mul_iff_left hgpos).mp hmul
          have hdb : e / Nat.gcd e a ∣ b := hcop'.dvd_of_dvd_mul_left hd
          have hdg : e / Nat.gcd e a ∣ Nat.gcd e b := Nat.dvd_gcd (Nat.div_dvd_of_dvd hg1) hdb
          have hmul2 := Nat.mul_dvd_mul_left (Nat.gcd e a) hdg
          rwa [Nat.mul_div_cancel' hg1] at hmul2
        exact Nat.dvd_antisymm hdvd1 hdvd2
    · intro p hp
      rw [Finset.mem_product] at hp
      have hd1 : p.1 ∣ a := (Nat.mem_divisors.mp hp.1).1
      have hd2 : p.2 ∣ b := (Nat.mem_divisors.mp hp.2).1
      have hc1 : Nat.Coprime p.1 p.2 := (hcop.coprime_dvd_left hd1).coprime_dvd_right hd2
      have hq1 : a / p.1 ∣ a := Nat.div_dvd_of_dvd hd1
      have hq2 : b / p.2 ∣ b := Nat.div_dvd_of_dvd hd2
      have hc2 : Nat.Coprime (a / p.1) (b / p.2) := (hcop.coprime_dvd_left hq1).coprime_dvd_right hq2
      have hdiv : (a * b) / (p.1 * p.2) = (a / p.1) * (b / p.2) := by
        have hp10 : 0 < p.1 := Nat.pos_of_dvd_of_pos hd1 ha
        have hp20 : 0 < p.2 := Nat.pos_of_dvd_of_pos hd2 hb
        exact Nat.mul_div_mul_comm hd1 hd2
      rw [alphaH_mul_of_coprime hc1, hdiv, muHZ_mul_of_coprime hc2]
      ring
  -- Reduce to prime powers by strong induction
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp [fH_one, alphaH_one, muHZ_one]
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      set k := n.factorization p
      have hk : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp (by omega) (Nat.minFac_dvd n)
      set m := n / p ^ k
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      have hnm : n = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
      have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hpk_dvd) (pow_pos hp.pos k)
      have hndvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp (by omega)
      have hcop : Nat.Coprime (p ^ k) m := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
      have hpk_ge1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      -- Evaluate on prime power p^k
      have hpp : (p ^ k : ℝ) * fH H Z (p ^ k) =
          ∑ e ∈ (p ^ k).divisors, alphaH H Z e * muHZ H Z (p ^ k / e) := by
        rw [Nat.divisors_prime_pow hp, Finset.sum_map]
        simp only [Function.Embedding.coeFn_mk]
        have hsum_pp : (∑ i ∈ Finset.range (k + 1),
            alphaH H Z (p ^ i) * muHZ H Z (p ^ k / p ^ i)) =
            alphaH H Z (p ^ k) * muHZ H Z 1 +
            alphaH H Z (p ^ (k - 1)) * muHZ H Z p := by
          have hk1 : k + 1 = (k - 1) + 2 := by omega
          rw [hk1, Finset.sum_range_succ, Finset.sum_range_succ]
          have hzero : ∑ i ∈ Finset.range (k - 1),
              alphaH H Z (p ^ i) * muHZ H Z (p ^ k / p ^ i) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hi_lt : i < k - 1 := Finset.mem_range.mp hi
            have hdiv : p ^ k / p ^ i = p ^ (k - i) := Nat.pow_div (by omega) hp.pos
            rw [hdiv]
            have hnsq : ¬ Squarefree (p ^ (k - i)) := by
              intro hsq
              have h2 : p * p ∣ p ^ (k - i) := by
                have : p ^ 2 ∣ p ^ (k - i) := Nat.pow_dvd_pow p (by omega)
                simpa [sq] using this
              exact hp.not_isUnit (hsq p h2)
            have hmu0 : μ (p ^ (k - i)) = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq
            simp [muHZ, hmu0]
          rw [hzero, zero_add]
          have hsub1 : p ^ k / p ^ (k - 1) = p := by
            rw [Nat.pow_div (by omega) hp.pos, show k - (k - 1) = 1 by omega, pow_one]
          have hsub0 : p ^ k / p ^ (k - 1 + 1) = 1 := by
            rw [show k - 1 + 1 = k by omega, Nat.div_self (pow_pos hp.pos k)]
          rw [hsub1, hsub0, show k - 1 + 1 = k by omega]
          ring
        rw [hsum_pp, muHZ_one, mul_one]
        by_cases hrc : Z < p ∧ ¬ p ∣ H
        · have hp_gt2 : 2 < p := by omega
          have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
            have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt2
            linarith
          have hrc_pk : isRoughCop H Z (p ^ k) := (isRoughCop_prime_pow_iff hp hk).mpr hrc
          have hrc_p : isRoughCop H Z p := by
            simpa using (isRoughCop_prime_pow_iff hp le_rfl).mpr hrc
          have hpf_pk : (p ^ k).primeFactors = {p} := by
            rw [Nat.primeFactors_pow p (by omega), hp.primeFactors]
          have halpha_pk : alphaH H Z (p ^ k) = -(1 : ℝ) / ((p : ℝ) - 1) := by
            simp [alphaH, hrc_pk, hpf_pk]
          have hmu_p : muHZ H Z p = -1 := by
            simp [muHZ, hrc_p, ArithmeticFunction.moebius_apply_prime hp]
          rcases eq_or_lt_of_le hk with hk1 | hk2
          · rw [← hk1]
            simp only [pow_one, Nat.sub_self, pow_zero, alphaH_one, hmu_p]
            have halpha_p : alphaH H Z p = -(1 : ℝ) / ((p : ℝ) - 1) := by
              simpa [← hk1] using halpha_pk
            rw [halpha_p]
            have hphi : Nat.totient p = p - 1 := Nat.totient_prime hp
            have hf_p : fH H Z p = -1 / ((p : ℝ) - 1) := by
              simp [fH, hrc_p, ArithmeticFunction.moebius_apply_prime hp, hphi,
                Nat.cast_sub hp.one_le]
            rw [hf_p]
            field_simp [hp1_ne]
            ring
          · have hk1_pos : 1 ≤ k - 1 := by omega
            have hrc_pk1 : isRoughCop H Z (p ^ (k - 1)) :=
              (isRoughCop_prime_pow_iff hp hk1_pos).mpr hrc
            have hpf_pk1 : (p ^ (k - 1)).primeFactors = {p} := by
              rw [Nat.primeFactors_pow p (by omega), hp.primeFactors]
            have halpha_pk1 : alphaH H Z (p ^ (k - 1)) = -(1 : ℝ) / ((p : ℝ) - 1) := by
              simp [alphaH, hrc_pk1, hpf_pk1]
            have hnsq : ¬ Squarefree (p ^ k) := by
              intro hsq
              have h2 : p * p ∣ p ^ k := by
                have : p ^ 2 ∣ p ^ k := Nat.pow_dvd_pow p hk2
                simpa [sq] using this
              exact hp.not_isUnit (hsq p h2)
            have hf_pk : fH H Z (p ^ k) = 0 := by
              simp [fH, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
            rw [hf_pk, mul_zero, halpha_pk, halpha_pk1, hmu_p]
            ring
        · have hnot_pk : ¬ isRoughCop H Z (p ^ k) :=
            fun h => hrc ((isRoughCop_prime_pow_iff hp hk).mp h)
          have hnot_p : ¬ isRoughCop H Z p :=
            fun h => hrc ((isRoughCop_prime_pow_iff hp le_rfl).mp (by simpa using h))
          simp [fH, alphaH, muHZ, hnot_pk, hnot_p]
      by_cases hm_eq1 : m = 1
      · rw [hnm, hm_eq1, mul_one]
        simpa [Nat.cast_pow] using hpp
      · have hm_lt : m < n := by
          have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
          calc m = 1 * m := (one_mul m).symm
            _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk_gt1 hm1
            _ = n := hnm.symm
        have ihm := ih m hm_lt hm1
        rw [hnm, Nat.cast_mul, fH_mul_of_coprime hcop, hRHS_mul (p ^ k) m hpk_ge1 hm1 hcop]
        calc ((p ^ k : ℕ) : ℝ) * (m : ℝ) * (fH H Z (p ^ k) * fH H Z m)
            = (((p ^ k : ℕ) : ℝ) * fH H Z (p ^ k)) * ((m : ℝ) * fH H Z m) := by ring
          _ = _ := by rw [Nat.cast_pow, hpp, ihm]

/-- Explicit formula for `cH H Z n = sum_{d | n} d * fH H Z d`:
    multiplicative, equals `1` on primes `<= Z` or dividing `H`, and `-1/(p-1)` on `p^k` (`k >= 1`)
    for primes `p > Z` not dividing `H`. -/
theorem cH_eq_prod {H Z : ℕ} (hZ : 2 ≤ Z) :
    ∀ n : ℕ, 1 ≤ n →
      cH H Z n = ∏ p ∈ n.primeFactors.filter (fun p => Z < p ∧ ¬ p ∣ H),
        (-(1 : ℝ) / ((p : ℝ) - 1)) := by
  intro n hn
  have hmul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b →
      cH H Z (a * b) = cH H Z a * cH H Z b := by
    intro a b ha hb hcop
    unfold cH
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Nat.mem_divisors] at hp ⊢
      exact ⟨mul_dvd_mul hp.1.1 hp.2.1, Nat.ne_of_gt (Nat.mul_pos ha hb)⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_product] at hp₁ hp₂
      have hd1 : p₁.1 ∣ a := (Nat.mem_divisors.mp hp₁.1).1
      have hd2 : p₁.2 ∣ b := (Nat.mem_divisors.mp hp₁.2).1
      have he1 : p₂.1 ∣ a := (Nat.mem_divisors.mp hp₂.1).1
      have he2 : p₂.2 ∣ b := (Nat.mem_divisors.mp hp₂.2).1
      have h1 : p₁.1 ∣ p₂.1 :=
        (hcop.coprime_dvd_left hd1 |>.coprime_dvd_right he2).dvd_of_dvd_mul_right
          (by rw [← heq]; exact dvd_mul_right _ _)
      have h2 : p₂.1 ∣ p₁.1 :=
        (hcop.coprime_dvd_left he1 |>.coprime_dvd_right hd2).dvd_of_dvd_mul_right
          (by rw [heq]; exact dvd_mul_right _ _)
      have hfst : p₁.1 = p₂.1 := Nat.dvd_antisymm h1 h2
      have hp1pos : 0 < p₁.1 := Nat.pos_of_dvd_of_pos hd1 ha
      have heq' : p₁.1 * p₁.2 = p₁.1 * p₂.2 := by
        calc p₁.1 * p₁.2 = p₂.1 * p₂.2 := heq
          _ = p₁.1 * p₂.2 := by rw [hfst]
      exact Prod.ext hfst (Nat.eq_of_mul_eq_mul_left hp1pos heq')
    · intro d hd
      have hdd := (Nat.mem_divisors.mp hd).1
      refine ⟨(Nat.gcd d a, Nat.gcd d b), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, by omega⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, by omega⟩
      · have hg1 : Nat.gcd d a ∣ d := Nat.gcd_dvd_left d a
        have hg2 : Nat.gcd d b ∣ d := Nat.gcd_dvd_left d b
        have hgc : Nat.Coprime (Nat.gcd d a) (Nat.gcd d b) :=
          (hcop.coprime_dvd_left (Nat.gcd_dvd_right d a)).coprime_dvd_right (Nat.gcd_dvd_right d b)
        have hdvd1 : Nat.gcd d a * Nat.gcd d b ∣ d := hgc.mul_dvd_of_dvd_of_dvd hg1 hg2
        have hdvd2 : d ∣ Nat.gcd d a * Nat.gcd d b := by
          have hgpos : 0 < Nat.gcd d a := Nat.gcd_pos_of_pos_right d ha
          have hcop' : Nat.Coprime (d / Nat.gcd d a) (a / Nat.gcd d a) :=
            Nat.coprime_div_gcd_div_gcd hgpos
          have hd' : d / Nat.gcd d a ∣ (a / Nat.gcd d a) * b := by
            have hmul : Nat.gcd d a * (d / Nat.gcd d a) ∣ Nat.gcd d a * ((a / Nat.gcd d a) * b) := by
              rw [Nat.mul_div_cancel' hg1, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right d a)]
              exact hdd
            exact (Nat.mul_dvd_mul_iff_left hgpos).mp hmul
          have hdb : d / Nat.gcd d a ∣ b := hcop'.dvd_of_dvd_mul_left hd'
          have hdg : d / Nat.gcd d a ∣ Nat.gcd d b := Nat.dvd_gcd (Nat.div_dvd_of_dvd hg1) hdb
          have hmul2 := Nat.mul_dvd_mul_left (Nat.gcd d a) hdg
          rwa [Nat.mul_div_cancel' hg1] at hmul2
        exact Nat.dvd_antisymm hdvd1 hdvd2
    · intro p hp
      rw [Finset.mem_product] at hp
      have hc : Nat.Coprime p.1 p.2 :=
        (hcop.coprime_dvd_left (Nat.mem_divisors.mp hp.1).1).coprime_dvd_right
          (Nat.mem_divisors.mp hp.2).1
      rw [Nat.cast_mul, fH_mul_of_coprime hc]
      ring
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp [cH, fH_one]
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      set k := n.factorization p
      have hk : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp (by omega) (Nat.minFac_dvd n)
      set m := n / p ^ k
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      have hnm : n = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
      have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hpk_dvd) (pow_pos hp.pos k)
      have hndvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp (by omega)
      have hcop : Nat.Coprime (p ^ k) m := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
      have hpk_ge1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      have hpp : cH H Z (p ^ k) =
          ∏ q ∈ (p ^ k).primeFactors.filter (fun q => Z < q ∧ ¬ q ∣ H),
            (-(1 : ℝ) / ((q : ℝ) - 1)) := by
        unfold cH
        rw [Nat.divisors_prime_pow hp, Finset.sum_map]
        simp only [Function.Embedding.coeFn_mk]
        have hsum_pp : (∑ i ∈ Finset.range (k + 1), ((p ^ i : ℕ) : ℝ) * fH H Z (p ^ i)) =
            1 + (p : ℝ) * fH H Z p := by
          have hk2 : k + 1 = 2 + (k - 1) := by omega
          have hsub : Finset.range (k + 1) = {0, 1} ∪ Finset.Ico 2 (k + 1) := by
            ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton, Finset.mem_Ico]; omega
          have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Ico 2 (k + 1)) := by
            rw [Finset.disjoint_left]; intro i hi hj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            have := (Finset.mem_Ico.mp hj).1; omega
          rw [hsub, Finset.sum_union hdisj]
          have h01 : ∑ i ∈ ({0, 1} : Finset ℕ), ((p ^ i : ℕ) : ℝ) * fH H Z (p ^ i) =
              1 + (p : ℝ) * fH H Z p := by
            rw [Finset.sum_insert (by simp), Finset.sum_singleton]
            simp [fH_one]
          have htail : ∑ i ∈ Finset.Ico 2 (k + 1), ((p ^ i : ℕ) : ℝ) * fH H Z (p ^ i) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hi2 : 2 ≤ i := (Finset.mem_Ico.mp hi).1
            have hnsq : ¬ Squarefree (p ^ i) := by
              intro hsq
              have h2 : p * p ∣ p ^ i := by
                have : p ^ 2 ∣ p ^ i := Nat.pow_dvd_pow p hi2
                simpa [sq] using this
              exact hp.not_isUnit (hsq p h2)
            simp [fH, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
          rw [h01, htail, add_zero]
        rw [hsum_pp, Nat.primeFactors_pow p (by omega), hp.primeFactors]
        by_cases hrc : Z < p ∧ ¬ p ∣ H
        · have hrc_p : isRoughCop H Z p := by
            simpa using (isRoughCop_prime_pow_iff hp le_rfl).mpr hrc
          have hp_gt2 : 2 < p := by omega
          have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
            have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt2
            linarith
          have hf_p : fH H Z p = -1 / ((p : ℝ) - 1) := by
            simp [fH, hrc_p, ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp,
              Nat.cast_sub hp.one_le]
          rw [hf_p, Finset.filter_singleton, if_pos hrc, Finset.prod_singleton]
          field_simp [hp1_ne]
          ring
        · have hnot_p : ¬ isRoughCop H Z p :=
            fun h => hrc ((isRoughCop_prime_pow_iff hp le_rfl).mp (by simpa using h))
          rw [Finset.filter_singleton, if_neg hrc, Finset.prod_empty]
          simp [fH, hnot_p]
      by_cases hm_eq1 : m = 1
      · rw [hnm, hm_eq1, mul_one]; exact hpp
      · have hm_lt : m < n := by
          have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
          calc m = 1 * m := (one_mul m).symm
            _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk_gt1 hm1
            _ = n := hnm.symm
        rw [hnm, hmul (p ^ k) m hpk_ge1 hm1 hcop, hpp, ih m hm_lt hm1,
          Nat.primeFactors_mul (by omega) (by omega), Finset.filter_union,
          Finset.prod_union (Finset.disjoint_filter_filter hcop.disjoint_primeFactors)]

/-! ### Finite Euler product bounds for `|alphaH|` and `|fH|` -/

/-- For any `s > 0` and finite prime set `P` with all primes `>= 3`,
    `sum_{e in [1,M], pf(e) subset P} |alphaH(e)| e^(-s) <= prod_{p in P} (1 + (p-1)^(-1) * p^(-s) / (1 - p^(-s)))`. -/
lemma sum_abs_alphaH_rpow_le (H Z M : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p)
    {s : ℝ} (hs : 0 < s) :
    (∑ e ∈ (Finset.Icc 1 M).filter (fun e => e.primeFactors ⊆ P),
        |alphaH H Z e| * (e : ℝ) ^ (-s)) ≤
      ∏ p ∈ P, (1 + (1 / ((p : ℝ) - 1)) * ((p : ℝ) ^ (-s) / (1 - (p : ℝ) ^ (-s)))) := by
  induction P using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : (Finset.Icc 1 M).filter (fun e => e.primeFactors ⊆ ∅) ⊆ {1} := by
      intro e he
      rw [Finset.mem_filter, Finset.mem_Icc] at he
      rw [Finset.mem_singleton]
      have hempty : e.primeFactors = ∅ := Finset.subset_empty.mp he.2
      by_contra he1
      obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd he1
      have hmem : p ∈ e.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty p hmem
    calc (∑ e ∈ (Finset.Icc 1 M).filter (fun e => e.primeFactors ⊆ ∅),
            |alphaH H Z e| * (e : ℝ) ^ (-s))
        ≤ ∑ e ∈ ({1} : Finset ℕ), |alphaH H Z e| * (e : ℝ) ^ (-s) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp [alphaH_one]
  | insert p S hpS ih =>
    have ⟨hp, hp3⟩ := hP p (Finset.mem_insert_self p S)
    have hS : ∀ q ∈ S, q.Prime ∧ 3 ≤ q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hih := ih hS
    rw [Finset.prod_insert hpS]
    let A := (Finset.Icc 1 M).filter (fun e => e.primeFactors ⊆ insert p S)
    let B := (Finset.Icc 1 M).filter (fun e => e.primeFactors ⊆ S)
    let g : ℕ → ℕ × ℕ := fun e => (e.factorization p, e / p ^ (e.factorization p))
    have hmaps : ∀ e ∈ A, g e ∈ Finset.range (M + 1) ×ˢ B := by
      intro e he
      rw [Finset.mem_filter, Finset.mem_Icc] at he
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
      have hdvd : p ^ (e.factorization p) ∣ e := Nat.ordProj_dvd e p
      have hle : p ^ (e.factorization p) ≤ e := Nat.le_of_dvd (by omega) hdvd
      have hlt : e.factorization p < 2 ^ (e.factorization p) := Nat.lt_two_pow_self
      have h2p : 2 ^ (e.factorization p) ≤ p ^ (e.factorization p) := Nat.pow_le_pow_left hp.two_le _
      have hb1 : 1 ≤ e / p ^ (e.factorization p) := Nat.div_pos hle (pow_pos hp.pos _)
      have hbM : e / p ^ (e.factorization p) ≤ M := (Nat.div_le_self e _).trans he.1.2
      have hnp : ¬ p ∣ (e / p ^ (e.factorization p)) := Nat.not_dvd_ordCompl hp (by omega)
      have hpfB : (e / p ^ (e.factorization p)).primeFactors ⊆ S := by
        intro q hq
        have hqd : q ∣ e := (Nat.dvd_of_mem_primeFactors hq).trans (Nat.div_dvd_of_dvd hdvd)
        have hqm : q ∈ e.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hqd, by omega⟩
        rcases Finset.mem_insert.mp (he.2 hqm) with rfl | hqS
        · exact absurd (Nat.dvd_of_mem_primeFactors hq) hnp
        · exact hqS
      exact ⟨by dsimp [g]; omega, ⟨hb1, hbM⟩, hpfB⟩
    have hinj : Set.InjOn g A := by
      intro a _ b _ hab
      have h1 : a.factorization p = b.factorization p := congrArg Prod.fst hab
      have h2 : a / p ^ (a.factorization p) = b / p ^ (b.factorization p) := congrArg Prod.snd hab
      rw [← Nat.mul_div_cancel' (Nat.ordProj_dvd a p),
        ← Nat.mul_div_cancel' (Nat.ordProj_dvd b p), h2, h1]
    let w : ℕ → ℝ := fun k => if k = 0 then 1 else (1 / ((p : ℝ) - 1)) * ((p : ℝ) ^ (-s)) ^ k
    have hterm : ∀ e ∈ A, |alphaH H Z e| * (e : ℝ) ^ (-s) ≤
        w (g e).1 * (|alphaH H Z (g e).2| * ((g e).2 : ℝ) ^ (-s)) := by
      intro e he
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
      have hdvd : p ^ (g e).1 ∣ e := Nat.ordProj_dvd e p
      have he_eq : e = p ^ (g e).1 * (g e).2 := (Nat.mul_div_cancel' hdvd).symm
      have hnp : ¬ p ∣ (g e).2 := Nat.not_dvd_ordCompl hp (by omega)
      have hcop : Nat.Coprime (p ^ (g e).1) (g e).2 :=
        (hp.coprime_iff_not_dvd.mpr hnp).pow_left (g e).1
      have hrpow : (e : ℝ) ^ (-s) = ((p : ℝ) ^ (-s)) ^ (g e).1 * ((g e).2 : ℝ) ^ (-s) := by
        conv_lhs => rw [he_eq]
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), Nat.cast_pow,
          ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm ((g e).1 : ℝ),
          Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast]
      rw [he_eq, alphaH_mul_of_coprime hcop, abs_mul, ← he_eq, hrpow]
      have hw_ge : |alphaH H Z (p ^ (g e).1)| * ((p : ℝ) ^ (-s)) ^ (g e).1 ≤ w (g e).1 := by
        dsimp only [w]
        by_cases hk0 : (g e).1 = 0
        · rw [hk0, if_pos rfl, pow_zero, pow_zero, alphaH_one, abs_one, mul_one]
        · rw [if_neg hk0]
          have hpf : (p ^ (g e).1).primeFactors = {p} := by
            rw [Nat.primeFactors_pow p hk0, hp.primeFactors]
          have hp3r : (3 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp3
          have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          have habs : |alphaH H Z (p ^ (g e).1)| ≤ 1 / ((p : ℝ) - 1) := by
            unfold alphaH
            split_ifs
            · rw [hpf, Finset.prod_singleton, abs_div, abs_neg, abs_one, abs_of_pos hp1_pos]
            · rw [abs_zero]
              positivity
          exact mul_le_mul_of_nonneg_right habs (by positivity)
      calc |alphaH H Z (p ^ (g e).1)| * |alphaH H Z (g e).2| *
              (((p : ℝ) ^ (-s)) ^ (g e).1 * ((g e).2 : ℝ) ^ (-s))
          = (|alphaH H Z (p ^ (g e).1)| * ((p : ℝ) ^ (-s)) ^ (g e).1) *
              (|alphaH H Z (g e).2| * ((g e).2 : ℝ) ^ (-s)) := by ring
        _ ≤ w (g e).1 * (|alphaH H Z (g e).2| * ((g e).2 : ℝ) ^ (-s)) :=
            mul_le_mul_of_nonneg_right hw_ge (by positivity)
    have hgeom : ∑ k ∈ Finset.range (M + 1), w k ≤
        1 + (1 / ((p : ℝ) - 1)) * ((p : ℝ) ^ (-s) / (1 - (p : ℝ) ^ (-s))) := by
      rw [Finset.sum_range_succ']
      have hw0 : w 0 = 1 := if_pos rfl
      rw [hw0, add_comm]
      have hr_lt : (p : ℝ) ^ (-s) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_lt_zero.mpr hs)
      have hr_nn : 0 ≤ (p : ℝ) ^ (-s) := by positivity
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
        have hp3r : (3 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp3
        linarith
      have hrest : ∑ k ∈ Finset.range M, w (k + 1) ≤
          (1 / ((p : ℝ) - 1)) * ((p : ℝ) ^ (-s) / (1 - (p : ℝ) ^ (-s))) := by
        have hrew : ∑ k ∈ Finset.range M, w (k + 1) =
            (1 / ((p : ℝ) - 1)) * (p : ℝ) ^ (-s) * ∑ k ∈ Finset.range M, ((p : ℝ) ^ (-s)) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [w, Nat.succ_ne_zero, ite_false, pow_succ]
          ring
        rw [hrew, geom_sum_eq hr_lt.ne]
        have hgs : (((p : ℝ) ^ (-s)) ^ M - 1) / ((p : ℝ) ^ (-s) - 1) ≤ 1 / (1 - (p : ℝ) ^ (-s)) := by
          rw [show (((p : ℝ) ^ (-s)) ^ M - 1) / ((p : ℝ) ^ (-s) - 1) =
              (1 - ((p : ℝ) ^ (-s)) ^ M) / (1 - (p : ℝ) ^ (-s)) by
                field_simp [sub_ne_zero.mpr hr_lt.ne, sub_ne_zero.mpr hr_lt.ne']; ring]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nn M]) (by linarith)
        calc (1 / ((p : ℝ) - 1)) * (p : ℝ) ^ (-s) *
              ((((p : ℝ) ^ (-s)) ^ M - 1) / ((p : ℝ) ^ (-s) - 1))
            ≤ (1 / ((p : ℝ) - 1)) * (p : ℝ) ^ (-s) * (1 / (1 - (p : ℝ) ^ (-s))) :=
              mul_le_mul_of_nonneg_left hgs (by positivity)
          _ = (1 / ((p : ℝ) - 1)) * ((p : ℝ) ^ (-s) / (1 - (p : ℝ) ^ (-s))) := by ring
      linarith
    have hfac_nn : 0 ≤ 1 + (1 / ((p : ℝ) - 1)) * ((p : ℝ) ^ (-s) / (1 - (p : ℝ) ^ (-s))) := by
      have hr_lt : (p : ℝ) ^ (-s) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_lt_zero.mpr hs)
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
        have hp3r : (3 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp3
        linarith
      have : 0 < 1 - (p : ℝ) ^ (-s) := by linarith
      positivity
    let F : ℕ × ℕ → ℝ := fun x => w x.1 * (|alphaH H Z x.2| * (x.2 : ℝ) ^ (-s))
    calc (∑ e ∈ A, |alphaH H Z e| * (e : ℝ) ^ (-s))
        ≤ ∑ e ∈ A, F (g e) := Finset.sum_le_sum hterm
      _ = ∑ x ∈ A.image g, F x := (Finset.sum_image (fun a ha b hb h => hinj ha hb h)).symm
      _ ≤ ∑ x ∈ Finset.range (M + 1) ×ˢ B, F x :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun x hx => by obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx; exact hmaps e he)
            (fun x _ _ => by
              dsimp only [F, w]
              split_ifs
              · positivity
              · have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
                have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
                positivity)
      _ = (∑ k ∈ Finset.range (M + 1), w k) *
            (∑ b ∈ B, |alphaH H Z b| * (b : ℝ) ^ (-s)) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          simpa only [F] using (Finset.mul_sum B _ (w k)).symm
      _ ≤ (1 + (1 / ((p : ℝ) - 1)) * ((p : ℝ) ^ (-s) / (1 - (p : ℝ) ^ (-s)))) *
            ∏ q ∈ S, (1 + (1 / ((q : ℝ) - 1)) * ((q : ℝ) ^ (-s) / (1 - (q : ℝ) ^ (-s)))) :=
          mul_le_mul hgeom hih (Finset.sum_nonneg fun _ _ => by positivity) hfac_nn

/-- Absolute constant bound for `sum_{e <= M} |alphaH(e)| * e^(-s)` when `s >= 1/2` and `Z >= 2`. -/
theorem sum_abs_alphaH_rpow_const {H Z M : ℕ} (hZ : 2 ≤ Z) {s : ℝ} (hs : 1 / 2 ≤ s) :
    (∑ e ∈ Finset.Icc 1 M, |alphaH H Z e| * (e : ℝ) ^ (-s)) ≤ Real.exp 20 := by
  let P := (Finset.Icc 3 M).filter Nat.Prime
  have hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p := fun p hp =>
    ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1⟩
  have hsub : ∑ e ∈ Finset.Icc 1 M, |alphaH H Z e| * (e : ℝ) ^ (-s) ≤
      ∑ e ∈ (Finset.Icc 1 M).filter (fun e => e.primeFactors ⊆ P),
        |alphaH H Z e| * (e : ℝ) ^ (-s) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun e he => ?_
    by_cases hpf : e.primeFactors ⊆ P
    · rw [if_pos hpf]
    · rw [if_neg hpf]
      have hnot : ¬ isRoughCop H Z e := by
        intro hrc
        apply hpf
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hgt := hrc.2.1 p hp
        have hle := Nat.le_of_dvd (by have := hrc.1; omega) (Nat.dvd_of_mem_primeFactors hp)
        have heM := (Finset.mem_Icc.mp he).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle.trans heM⟩, hpr⟩
      simp [alphaH, hnot]
  have hprod := sum_abs_alphaH_rpow_le H Z M P hP (s := s) (by linarith)
  have hfac : ∀ p ∈ P,
      1 + (1 / ((p : ℝ) - 1)) * ((p : ℝ) ^ (-s) / (1 - (p : ℝ) ^ (-s))) ≤
        Real.exp (6 * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
    intro p hp
    have ⟨hpr, hp3⟩ := hP p hp
    have hp3r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hp1_ge : (2 : ℝ) / 3 * (p : ℝ) ≤ (p : ℝ) - 1 := by linarith
    have hps_le : (p : ℝ) ^ (-s) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hp12_le : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
      have hsq : ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ (2 / 3 : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
          show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
        rw [inv_le_iff_one_le_mul₀' hp_pos]
        nlinarith
      exact (sq_le_sq₀ (by positivity) (by norm_num)).mp hsq
    have hden : 1 / 3 ≤ 1 - (p : ℝ) ^ (-s) := by linarith
    have hterm_le : (1 / ((p : ℝ) - 1)) * ((p : ℝ) ^ (-s) / (1 - (p : ℝ) ^ (-s))) ≤
        6 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have h1 : 1 / ((p : ℝ) - 1) ≤ (3 / 2) * (p : ℝ) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, one_div, inv_le_iff_one_le_mul₀' (by linarith)]
        have : (p : ℝ) * (p : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hp_pos.ne'
        nlinarith
      have h2 : (p : ℝ) ^ (-s) / (1 - (p : ℝ) ^ (-s)) ≤ 3 * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [Real.rpow_nonneg hp_pos.le (-(1 / 2 : ℝ))]
      have hmul : (p : ℝ) ^ (-1 : ℝ) * (p : ℝ) ^ (-(1 / 2 : ℝ)) = (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_add hp_pos]; norm_num
      calc (1 / ((p : ℝ) - 1)) * ((p : ℝ) ^ (-s) / (1 - (p : ℝ) ^ (-s)))
          ≤ ((3 / 2) * (p : ℝ) ^ (-1 : ℝ)) * (3 * (p : ℝ) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul h1 h2 (div_nonneg (by positivity) (by linarith)) (by positivity)
        _ = (9 / 2) * ((p : ℝ) ^ (-1 : ℝ) * (p : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
        _ = (9 / 2) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [hmul]
        _ ≤ 6 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
            nlinarith [Real.rpow_nonneg hp_pos.le (-(3 / 2 : ℝ))]
    calc 1 + (1 / ((p : ℝ) - 1)) * ((p : ℝ) ^ (-s) / (1 - (p : ℝ) ^ (-s)))
        ≤ 1 + 6 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by linarith
      _ ≤ Real.exp (6 * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by
          linarith [Real.add_one_le_exp (6 * (p : ℝ) ^ (-(3 / 2 : ℝ)))]
  have hsum_32 : ∑ p ∈ P, (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
    have hPsub : P ⊆ Finset.Icc 1 (max M 1) := by
      intro p hp
      have hm := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Icc.mpr ⟨by omega, le_trans hm.2 (le_max_left _ _)⟩
    have h1 : ∑ p ∈ P, (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        ∑ n ∈ Finset.Icc 1 (max M 1), (n : ℝ) ^ (-(1 + (1 / 2 : ℝ))) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hPsub (fun _ _ _ => by positivity)).trans_eq ?_
      refine Finset.sum_congr rfl fun n _ => by norm_num
    have h2 : ∑ n ∈ Finset.Icc 1 (max M 1), (n : ℝ) ^ (-(1 + (1 / 2 : ℝ))) ≤ zetaR (1 / 2) := by
      have hs0 : (0 : ℝ) < 1 / 2 := by norm_num
      have hsumm := summable_zetaR hs0
      have hle := hsumm.sum_le_tsum (Finset.Icc 1 (max M 1)) (fun n _ => by split_ifs <;> positivity)
      refine le_trans ?_ hle
      refine Finset.sum_le_sum fun n hn => ?_
      rw [if_pos (Finset.mem_Icc.mp hn).1]
    have h3 : zetaR (1 / 2) ≤ 3 := by
      have := (zetaR_bounds (show (0 : ℝ) < 1 / 2 by norm_num)).2
      linarith
    exact (h1.trans h2).trans h3
  calc (∑ e ∈ Finset.Icc 1 M, |alphaH H Z e| * (e : ℝ) ^ (-s))
      ≤ ∏ p ∈ P, (1 + (1 / ((p : ℝ) - 1)) * ((p : ℝ) ^ (-s) / (1 - (p : ℝ) ^ (-s)))) :=
        hsub.trans hprod
    _ ≤ ∏ p ∈ P, Real.exp (6 * (p : ℝ) ^ (-(3 / 2 : ℝ))) :=
        Finset.prod_le_prod₀ (fun p hp => by
          have ⟨hpr, hp3⟩ := hP p hp
          have hr_lt : (p : ℝ) ^ (-s) < 1 :=
            Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpr.one_lt) (by linarith)
          have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
          have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          have : 0 < 1 - (p : ℝ) ^ (-s) := by linarith
          positivity) hfac
    _ = Real.exp (∑ p ∈ P, 6 * (p : ℝ) ^ (-(3 / 2 : ℝ))) := (Real.exp_sum P _).symm
    _ ≤ Real.exp 20 := by
        apply Real.exp_le_exp.mpr
        rw [← Finset.mul_sum]
        linarith

/-! ### Step A: Uniform truncated-sum bound for `M_f(u) = sum_{d <= u} d * f_H(d)` -/

/-- Truncated sum `M_f(u) = sum_{d in [1, u]} d * fH H Z d`. -/
def Mf (H Z u : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 u, (d : ℝ) * fH H Z d

/-- Step A: From `q7f (1/2)`, `|Mf H Z u|` has power saving plus Rankin saving uniformly in
    all `u >= y` (even arbitrarily large `u`), whenever `H <= N^2`, `y >= N^(1/20)`, `Z >= 8`. -/
theorem Mf_bound_of_q7f (hQ7f : GoldbachQuasiRh.q7f (1 / 2 : ℝ)) :
    ∃ C₁ K₁ : ℝ, 0 < C₁ ∧ 0 < K₁ ∧
      ∀ (N H Z u : ℕ), 2 ≤ N → 1 ≤ H → H ≤ N ^ 2 → 8 ≤ Z →
        (N : ℝ) ^ ((1 : ℝ) / 20) ≤ (u : ℝ) → (100 : ℝ) ≤ (u : ℝ) →
        |Mf H Z u| ≤ C₁ * (u : ℝ) ^ ((85 : ℝ) / 100) +
          K₁ * (u : ℝ) * (Real.log (Z : ℝ)) ^ 6 *
            ((u : ℝ) ^ ((1 : ℝ) / 32)) ^ (-(1 / Real.log (Z : ℝ))) := by
  obtain ⟨C₀, hC₀1, hqdp⟩ :=
    KcThm16RM.cm_qdp (Θ := 1 / 2) (eps := 1 / 10000) (by norm_num) (by norm_num) hQ7f (by norm_num)
  obtain ⟨K₀, hK₀, hrankin⟩ := KcThm16RM.cm_rankin
  have hC₀pos : 0 < C₀ := by linarith
  refine ⟨Real.exp 20 + Real.exp 20 * C₀ * 2 ^ ((1 : ℝ) / 10000),
      2 * Real.exp 20 * K₀, by positivity, by positivity, ?_⟩
  intro N H Z u hN hH1 hHN2 hZ8 huN hu100
  haveI : NeZero (1 : ℕ) := ⟨one_ne_zero⟩
  haveI : NeZero H := ⟨by omega⟩
  have hu_pos : (0 : ℝ) < (u : ℝ) := by linarith
  have hu1 : 1 ≤ u := by
    have : (1 : ℝ) ≤ (u : ℝ) := by linarith
    exact_mod_cast this
  -- Rewrite Mf via exact convolution identity
  have hconv : Mf H Z u =
      ∑ e ∈ Finset.Icc 1 u, alphaH H Z e * ∑ m ∈ Finset.Icc 1 (u / e), muHZ H Z m := by
    unfold Mf
    have h1 : ∑ d ∈ Finset.Icc 1 u, (d : ℝ) * fH H Z d =
        ∑ d ∈ Finset.Icc 1 u, ∑ e ∈ d.divisors, alphaH H Z e * muHZ H Z (d / e) :=
      Finset.sum_congr rfl fun d hd => mul_fH_eq_conv_alpha_mu (by omega) d (Finset.mem_Icc.mp hd).1
    rw [h1, Finset.sum_sigma']
    have h2 : ∑ x ∈ (Finset.Icc 1 u).sigma (fun e => Finset.Icc 1 (u / e)),
        alphaH H Z x.1 * muHZ H Z x.2 =
        ∑ e ∈ Finset.Icc 1 u, alphaH H Z e * ∑ m ∈ Finset.Icc 1 (u / e), muHZ H Z m := by
      symm
      trans ∑ e ∈ Finset.Icc 1 u, ∑ m ∈ Finset.Icc 1 (u / e), alphaH H Z e * muHZ H Z m
      · exact Finset.sum_congr rfl fun e _ => Finset.mul_sum _ _ _
      · exact Finset.sum_sigma' _ _ _
    rw [← h2]
    refine Finset.sum_bij (fun p _ => (⟨p.2, p.1 / p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro ⟨d, e⟩ hp
      rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc]
      dsimp only at hp ⊢
      have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos hp.2.1 (by omega)
      have hed : e ≤ d := Nat.le_of_dvd (by omega) hp.2.1
      exact ⟨⟨he1, hed.trans hp.1.2⟩, ⟨Nat.div_pos hed he1, Nat.div_le_div_right hp.1.2⟩⟩
    · intro ⟨d1, e1⟩ hp1 ⟨d2, e2⟩ hp2 heq
      rw [Finset.mem_sigma, Nat.mem_divisors] at hp1 hp2
      dsimp only at hp1 hp2 heq
      have hfst : e1 = e2 := congrArg Sigma.fst heq
      have hsnd : d1 / e1 = d2 / e2 := by simpa using congrArg Sigma.snd heq
      have hd : d1 = d2 := by
        rw [← Nat.mul_div_cancel' hp1.2.1, ← Nat.mul_div_cancel' hp2.2.1, hsnd, hfst]
      exact Sigma.ext hd (heq_of_eq hfst)
    · intro ⟨e, m⟩ hq
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hq
      dsimp only at hq
      have hem : e * m ≤ u := by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hq.1.1).mp hq.2.2
      refine ⟨⟨e * m, e⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨⟨Nat.mul_pos hq.1.1 hq.2.1, hem⟩, ⟨dvd_mul_right e m,
          Nat.ne_of_gt (Nat.mul_pos hq.1.1 hq.2.1)⟩⟩
      · exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left m hq.1.1))
    · intro ⟨d, e⟩ _; rfl
  -- Split e <= E0 := floor(sqrt u) vs e > E0
  set E0 := ⌊Real.sqrt (u : ℝ)⌋₊
  have hE0_le_u : E0 ≤ u := by
    have hsq : Real.sqrt (u : ℝ) ≤ (u : ℝ) := by
      have h1 : (1 : ℝ) ≤ (u : ℝ) := by linarith
      calc Real.sqrt (u : ℝ) ≤ Real.sqrt ((u : ℝ) * (u : ℝ)) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = (u : ℝ) := Real.sqrt_mul_self (by linarith)
    exact Nat.floor_le_of_le (by exact_mod_cast hsq)
  have hsplit : Finset.Icc 1 u = Finset.Icc 1 E0 ∪ Finset.Ioc E0 u := by
    ext e; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 E0) (Finset.Ioc E0 u) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
  rw [hconv, hsplit, Finset.sum_union hdisj]
  refine (abs_add_le _ _).trans ?_
  -- Bound the tail e > E0
  have htail : |∑ e ∈ Finset.Ioc E0 u, alphaH H Z e * ∑ m ∈ Finset.Icc 1 (u / e), muHZ H Z m| ≤
      Real.exp 20 * (u : ℝ) ^ ((85 : ℝ) / 100) := by
    have hstep : ∀ e ∈ Finset.Ioc E0 u,
        |alphaH H Z e * ∑ m ∈ Finset.Icc 1 (u / e), muHZ H Z m| ≤
          (u : ℝ) ^ ((3 : ℝ) / 4) * (|alphaH H Z e| * (e : ℝ) ^ (-(1 / 2 : ℝ))) := by
      intro e he
      have he_gt : E0 < e := (Finset.mem_Ioc.mp he).1
      have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
      have he_sqrt : Real.sqrt (u : ℝ) < (e : ℝ) := (Nat.floor_lt (Real.sqrt_nonneg _)).mp he_gt
      have hmu_le : |∑ m ∈ Finset.Icc 1 (u / e), muHZ H Z m| ≤ (u : ℝ) / (e : ℝ) := by
        calc |∑ m ∈ Finset.Icc 1 (u / e), muHZ H Z m|
            ≤ ∑ m ∈ Finset.Icc 1 (u / e), |muHZ H Z m| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _m ∈ Finset.Icc 1 (u / e), (1 : ℝ) := by
              refine Finset.sum_le_sum fun m _ => ?_
              unfold muHZ
              split_ifs
              · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
              · norm_num
          _ = ((u / e : ℕ) : ℝ) := by simp [Nat.card_Icc]
          _ ≤ (u : ℝ) / (e : ℝ) := by
              rw [le_div_iff₀ he_pos]
              exact_mod_cast Nat.div_mul_le_self u e
      have hinv_e : (e : ℝ)⁻¹ ≤ (u : ℝ) ^ (-(1 / 4 : ℝ)) * (e : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have h1 : (u : ℝ) ^ ((1 / 2 : ℝ)) ≤ (e : ℝ) := by
          rw [← Real.sqrt_eq_rpow]; exact he_sqrt.le
        have h2 : (e : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (u : ℝ) ^ (-(1 / 4 : ℝ)) := by
          calc (e : ℝ) ^ (-(1 / 2 : ℝ))
              ≤ ((u : ℝ) ^ ((1 / 2 : ℝ))) ^ (-(1 / 2 : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hu_pos _) h1 (by norm_num)
            _ = (u : ℝ) ^ (-(1 / 4 : ℝ)) := by
                rw [← Real.rpow_mul hu_pos.le]; norm_num
        have h3 : (e : ℝ)⁻¹ = (e : ℝ) ^ (-(1 / 2 : ℝ)) * (e : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add he_pos, show (-(1 / 2 : ℝ)) + (-(1 / 2 : ℝ)) = -1 by norm_num,
            Real.rpow_neg_one]
        rw [h3]
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
      rw [abs_mul]
      calc |alphaH H Z e| * |∑ m ∈ Finset.Icc 1 (u / e), muHZ H Z m|
          ≤ |alphaH H Z e| * ((u : ℝ) / (e : ℝ)) := mul_le_mul_of_nonneg_left hmu_le (abs_nonneg _)
        _ = |alphaH H Z e| * ((u : ℝ) * (e : ℝ)⁻¹) := by rw [div_eq_mul_inv]
        _ ≤ |alphaH H Z e| * ((u : ℝ) * ((u : ℝ) ^ (-(1 / 4 : ℝ)) * (e : ℝ) ^ (-(1 / 2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_e hu_pos.le) (abs_nonneg _)
        _ = ((u : ℝ) * (u : ℝ) ^ (-(1 / 4 : ℝ))) * (|alphaH H Z e| * (e : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
        _ = (u : ℝ) ^ ((3 : ℝ) / 4) * (|alphaH H Z e| * (e : ℝ) ^ (-(1 / 2 : ℝ))) := by
            congr 1
            conv_lhs => arg 1; rw [← Real.rpow_one (u : ℝ)]
            rw [← Real.rpow_add hu_pos]; norm_num
    have hsub_u : Finset.Ioc E0 u ⊆ Finset.Icc 1 u := by
      intro e he; rw [Finset.mem_Ioc] at he; rw [Finset.mem_Icc]; omega
    calc |∑ e ∈ Finset.Ioc E0 u, alphaH H Z e * ∑ m ∈ Finset.Icc 1 (u / e), muHZ H Z m|
        ≤ ∑ e ∈ Finset.Ioc E0 u, |alphaH H Z e * ∑ m ∈ Finset.Icc 1 (u / e), muHZ H Z m| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e ∈ Finset.Ioc E0 u, (u : ℝ) ^ ((3 : ℝ) / 4) *
            (|alphaH H Z e| * (e : ℝ) ^ (-(1 / 2 : ℝ))) := Finset.sum_le_sum hstep
      _ = (u : ℝ) ^ ((3 : ℝ) / 4) *
            ∑ e ∈ Finset.Ioc E0 u, |alphaH H Z e| * (e : ℝ) ^ (-(1 / 2 : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (u : ℝ) ^ ((3 : ℝ) / 4) *
            ∑ e ∈ Finset.Icc 1 u, |alphaH H Z e| * (e : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_u (fun _ _ _ => by positivity))
            (by positivity)
      _ ≤ (u : ℝ) ^ ((3 : ℝ) / 4) * Real.exp 20 :=
          mul_le_mul_of_nonneg_left (sum_abs_alphaH_rpow_const (by omega) le_rfl) (by positivity)
      _ = Real.exp 20 * (u : ℝ) ^ ((3 : ℝ) / 4) := by ring
      _ ≤ Real.exp 20 * (u : ℝ) ^ ((85 : ℝ) / 100) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
            (Real.exp_pos 20).le
  -- Bound the main part e <= E0 using cm_qdp + cm_rankin
  have hlogZ_pos : 0 < Real.log (Z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Z))
  have hmain : |∑ e ∈ Finset.Icc 1 E0, alphaH H Z e * ∑ m ∈ Finset.Icc 1 (u / e), muHZ H Z m| ≤
      Real.exp 20 * C₀ * 2 ^ ((1 : ℝ) / 10000) * (u : ℝ) ^ ((85 : ℝ) / 100) +
        2 * Real.exp 20 * K₀ * (u : ℝ) * (Real.log (Z : ℝ)) ^ 6 *
          ((u : ℝ) ^ ((1 : ℝ) / 32)) ^ (-(1 / Real.log (Z : ℝ))) := by
    have hinner : ∀ e ∈ Finset.Icc 1 E0,
        |∑ m ∈ Finset.Icc 1 (u / e), muHZ H Z m| ≤
          C₀ * 2 ^ ((1 : ℝ) / 10000) * (u : ℝ) ^ ((85 : ℝ) / 100) * (e : ℝ) ^ (-(1 / 2 : ℝ)) +
            2 * K₀ * (u : ℝ) * (Real.log (Z : ℝ)) ^ 6 *
              ((u : ℝ) ^ ((1 : ℝ) / 32)) ^ (-(1 / Real.log (Z : ℝ))) * (e : ℝ) ^ (-1 : ℝ) := by
      intro e he
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
      have heE : e ≤ E0 := (Finset.mem_Icc.mp he).2
      have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he1
      have he_le_sq : (e : ℝ) ≤ Real.sqrt (u : ℝ) :=
        le_trans (by exact_mod_cast heE) (Nat.floor_le (Real.sqrt_nonneg _))
      set X := u / e
      have hX_ge_real : Real.sqrt (u : ℝ) / 2 ≤ (X : ℝ) := by
        have h1 : (u : ℝ) / (e : ℝ) < (X : ℝ) + 1 := by
          have := Nat.lt_mul_div_succ u he1
          have h2 : (u : ℝ) < (e : ℝ) * ((X : ℝ) + 1) := by exact_mod_cast this
          rwa [div_lt_iff₀ he_pos, mul_comm]
        have h2 : Real.sqrt (u : ℝ) ≤ (u : ℝ) / (e : ℝ) := by
          rw [le_div_iff₀ he_pos]
          calc Real.sqrt (u : ℝ) * (e : ℝ) ≤ Real.sqrt (u : ℝ) * Real.sqrt (u : ℝ) :=
                mul_le_mul_of_nonneg_left he_le_sq (Real.sqrt_nonneg _)
            _ = (u : ℝ) := Real.mul_self_sqrt hu_pos.le
        have hsq10 : (10 : ℝ) ≤ Real.sqrt (u : ℝ) := by
          rw [Real.le_sqrt (by norm_num) hu_pos.le]; linarith
        linarith
      have hX_ge5 : (5 : ℝ) ≤ (X : ℝ) := by
        have hsq10 : (10 : ℝ) ≤ Real.sqrt (u : ℝ) := by
          rw [Real.le_sqrt (by norm_num) hu_pos.le]; linarith
        linarith
      have hX1 : 1 ≤ X := by
        have : (1 : ℝ) ≤ (X : ℝ) := by linarith
        exact_mod_cast this
      have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
      have hX_le : (X : ℝ) ≤ (u : ℝ) / (e : ℝ) := by
        rw [le_div_iff₀ he_pos]; exact_mod_cast Nat.div_mul_le_self u e
      set T := ⌊(X : ℝ) ^ ((1 : ℝ) / 16)⌋₊
      have hX16_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 16) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      have hT1 : 1 ≤ T := Nat.le_floor hX16_ge1
      have hT_le_X16 : (T : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 16) := Nat.floor_le (by positivity)
      have hTX : T ≤ X := by
        have : (T : ℝ) ≤ (X : ℝ) := hT_le_X16.trans (by
          calc (X : ℝ) ^ ((1 : ℝ) / 16) ≤ (X : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = (X : ℝ) := Real.rpow_one _)
        exact_mod_cast this
      have hR := hrankin Z T X hZ8 hT1
      have hq := hqdp 1 H X Z T hX1 hT1 hTX (1 : DirichletCharacter ℂ 1) 0
        (K₀ * (Real.log (Z : ℝ)) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Z : ℝ)))) hR
      have hnorm_eq : |∑ m ∈ Finset.Icc 1 X, muHZ H Z m| =
          ‖∑ n ∈ Finset.Icc 1 X, (1 : DirichletCharacter ℂ 1) (n : ZMod 1) *
              (if n.Coprime H then (1 : ℂ) else 0) * ((μ n : ℤ) : ℂ) *
              GoldbachQuasiRh.q25 Z n * (n : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I)‖ := by
        rw [← Real.norm_eq_abs, ← Complex.norm_real]
        congr 1
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hchi1 : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
          have hu1z : IsUnit (n : ZMod 1) := by
            rw [Subsingleton.elim (n : ZMod 1) (1 : ZMod 1)]; exact isUnit_one
          exact MulChar.one_apply hu1z
        have hcpow : (n : ℂ) ^ (((0 : ℝ) : ℂ) * Complex.I) = 1 := by simp
        rw [hchi1, hcpow, one_mul, mul_one]
        unfold muHZ isRoughCop GoldbachQuasiRh.q25
        by_cases hc : n.Coprime H
        · by_cases hr : ∀ p ∈ n.primeFactors, Z < p
          · rw [ite_eq_left ⟨hn1, hr, hc⟩, ite_eq_left hr, ite_eq_left hc]
            simp
          · rw [ite_eq_right (fun h => hr h.2.1), ite_eq_right hr]
            simp
        · rw [ite_eq_right (fun h => hc h.2.2), ite_eq_right hc]
          simp
      rw [hnorm_eq]
      have hq0 : GoldbachQuasiRh.q0a (1 / 2 : ℝ) = 3 / 4 := by
        unfold GoldbachQuasiRh.q0a; norm_num
      rw [hq0] at hq
      have hH_le_u40 : (H : ℝ) ≤ (u : ℝ) ^ (40 : ℝ) := by
        have hN_le : (N : ℝ) ≤ (u : ℝ) ^ (20 : ℝ) := by
          calc (N : ℝ) = ((N : ℝ) ^ ((1 : ℝ) / 20)) ^ (20 : ℝ) := by
                rw [← Real.rpow_mul (Nat.cast_nonneg N)]; norm_num
            _ ≤ (u : ℝ) ^ (20 : ℝ) := Real.rpow_le_rpow (by positivity) huN (by norm_num)
        calc (H : ℝ) ≤ ((N ^ 2 : ℕ) : ℝ) := by exact_mod_cast hHN2
          _ = (N : ℝ) ^ (2 : ℕ) := by push_cast; rfl
          _ ≤ ((u : ℝ) ^ (20 : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le 2
          _ = (u : ℝ) ^ (40 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]; norm_num
      have hterm1 : C₀ * (((1 : ℕ) : ℝ) * (H : ℝ) * (2 + |(0 : ℝ)|)) ^ ((1 : ℝ) / 10000) *
            (T : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 10000) ≤
            C₀ * 2 ^ ((1 : ℝ) / 10000) * (u : ℝ) ^ ((85 : ℝ) / 100) *
              (e : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have hHpow : (H : ℝ) ^ ((1 : ℝ) / 10000) ≤ (u : ℝ) ^ ((4 : ℝ) / 1000) := by
          calc (H : ℝ) ^ ((1 : ℝ) / 10000)
              ≤ ((u : ℝ) ^ (40 : ℝ)) ^ ((1 : ℝ) / 10000) :=
                Real.rpow_le_rpow (Nat.cast_nonneg H) hH_le_u40 (by norm_num)
            _ = (u : ℝ) ^ ((4 : ℝ) / 1000) := by
                rw [← Real.rpow_mul hu_pos.le]; norm_num
        have hX_le_div : (X : ℝ) ^ ((13 : ℝ) / 16 + (1 : ℝ) / 10000) ≤
            ((u : ℝ) / (e : ℝ)) ^ ((13 : ℝ) / 16 + (1 : ℝ) / 10000) :=
          Real.rpow_le_rpow hX_pos.le hX_le (by norm_num)
        have hdiv_ge1 : (1 : ℝ) ≤ (u : ℝ) / (e : ℝ) := by
          rw [one_le_div he_pos]
          exact_mod_cast (heE.trans hE0_le_u)
        have hX_pow_up : ((u : ℝ) / (e : ℝ)) ^ ((13 : ℝ) / 16 + (1 : ℝ) / 10000) ≤
            ((u : ℝ) / (e : ℝ)) ^ ((846 : ℝ) / 1000) :=
          Real.rpow_le_rpow_of_exponent_le hdiv_ge1 (by norm_num)
        have he_ge1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
        have he_mono : (e : ℝ) ^ (-(846 : ℝ) / 1000) ≤ (e : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le he_ge1 (by norm_num)
        have hTX_comb : (T : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 10000) ≤
            (u : ℝ) ^ ((846 : ℝ) / 1000) * (e : ℝ) ^ (-(1 / 2 : ℝ)) := by
          calc (T : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 10000)
              ≤ (X : ℝ) ^ ((1 : ℝ) / 16) * (X : ℝ) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 10000) :=
                mul_le_mul_of_nonneg_right hT_le_X16 (by positivity)
            _ = (X : ℝ) ^ ((13 : ℝ) / 16 + (1 : ℝ) / 10000) := by
                rw [← Real.rpow_add hX_pos]; norm_num
            _ ≤ ((u : ℝ) / (e : ℝ)) ^ ((846 : ℝ) / 1000) := hX_le_div.trans hX_pow_up
            _ = (u : ℝ) ^ ((846 : ℝ) / 1000) * (e : ℝ) ^ (-(846 : ℝ) / 1000) := by
                rw [Real.div_rpow hu_pos.le he_pos.le, div_eq_mul_inv, ← Real.rpow_neg he_pos.le, neg_div]
            _ ≤ (u : ℝ) ^ ((846 : ℝ) / 1000) * (e : ℝ) ^ (-(1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left he_mono (by positivity)
        have hbase : (((1 : ℕ) : ℝ) * (H : ℝ) * (2 + |(0 : ℝ)|)) ^ ((1 : ℝ) / 10000) =
            2 ^ ((1 : ℝ) / 10000) * (H : ℝ) ^ ((1 : ℝ) / 10000) := by
          simp only [Nat.cast_one, one_mul, abs_zero, add_zero]
          rw [mul_comm, Real.mul_rpow (by norm_num) (Nat.cast_nonneg H)]
        calc C₀ * (((1 : ℕ) : ℝ) * (H : ℝ) * (2 + |(0 : ℝ)|)) ^ ((1 : ℝ) / 10000) *
              (T : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 10000)
            = C₀ * (2 ^ ((1 : ℝ) / 10000) * (H : ℝ) ^ ((1 : ℝ) / 10000)) *
                ((T : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 10000)) := by rw [hbase]; ring
          _ ≤ C₀ * (2 ^ ((1 : ℝ) / 10000) * (u : ℝ) ^ ((4 : ℝ) / 1000)) *
                ((u : ℝ) ^ ((846 : ℝ) / 1000) * (e : ℝ) ^ (-(1 / 2 : ℝ))) := by gcongr
          _ = C₀ * 2 ^ ((1 : ℝ) / 10000) *
                ((u : ℝ) ^ ((4 : ℝ) / 1000) * (u : ℝ) ^ ((846 : ℝ) / 1000)) *
                (e : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
          _ = C₀ * 2 ^ ((1 : ℝ) / 10000) * (u : ℝ) ^ ((85 : ℝ) / 100) *
                (e : ℝ) ^ (-(1 / 2 : ℝ)) := by
              rw [← Real.rpow_add hu_pos]; norm_num
      have hterm2 : (X : ℝ) * (K₀ * (Real.log (Z : ℝ)) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Z : ℝ)))) ≤
          2 * K₀ * (u : ℝ) * (Real.log (Z : ℝ)) ^ 6 *
            ((u : ℝ) ^ ((1 : ℝ) / 32)) ^ (-(1 / Real.log (Z : ℝ))) * (e : ℝ) ^ (-1 : ℝ) := by
        have hT_ge : (u : ℝ) ^ ((1 : ℝ) / 32) / 4 ≤ (T : ℝ) := by
          have hT2 : (X : ℝ) ^ ((1 : ℝ) / 16) / 2 ≤ (T : ℝ) := by
            have hlt : (X : ℝ) ^ ((1 : ℝ) / 16) < (T : ℝ) + 1 := Nat.lt_floor_add_one _
            have hT1r : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
            linarith
          have hX16 : (u : ℝ) ^ ((1 : ℝ) / 32) / 2 ≤ (X : ℝ) ^ ((1 : ℝ) / 16) := by
            have h1 : (u : ℝ) ^ ((1 : ℝ) / 2) / 2 ≤ (X : ℝ) := by
              rwa [← Real.sqrt_eq_rpow]
            calc (u : ℝ) ^ ((1 : ℝ) / 32) / 2
                ≤ ((u : ℝ) ^ ((1 : ℝ) / 2) / 2) ^ ((1 : ℝ) / 16) := by
                  rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hu_pos.le,
                    show (1 : ℝ) / 2 * ((1 : ℝ) / 16) = 1 / 32 by norm_num]
                  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
                  calc (2 : ℝ) ^ ((1 : ℝ) / 16) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                    _ = 2 := Real.rpow_one 2
              _ ≤ (X : ℝ) ^ ((1 : ℝ) / 16) :=
                  Real.rpow_le_rpow (by positivity) h1 (by norm_num)
          linarith
        have hlogZ_gt2 : 2 < Real.log (Z : ℝ) := by
          have he2 : Real.exp 2 < 8 := by
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
            nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
          have h2 : 2 < Real.log 8 := by
            rw [← Real.log_exp 2]; exact Real.log_lt_log (Real.exp_pos 2) he2
          exact h2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hZ8))
        have h4pow : (4 : ℝ) ^ (1 / Real.log (Z : ℝ)) ≤ 2 := by
          calc (4 : ℝ) ^ (1 / Real.log (Z : ℝ))
              ≤ (4 : ℝ) ^ ((1 : ℝ) / 2) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num)
                  (by rw [div_le_div_iff₀ hlogZ_pos (by norm_num)]; linarith)
            _ = 2 := by
                rw [← Real.sqrt_eq_rpow]
                have : (4 : ℝ) = 2 * 2 := by norm_num
                rw [this, Real.sqrt_mul_self (by norm_num)]
        have hTpow : (T : ℝ) ^ (-(1 / Real.log (Z : ℝ))) ≤
            2 * ((u : ℝ) ^ ((1 : ℝ) / 32)) ^ (-(1 / Real.log (Z : ℝ))) := by
          calc (T : ℝ) ^ (-(1 / Real.log (Z : ℝ)))
              ≤ ((u : ℝ) ^ ((1 : ℝ) / 32) / 4) ^ (-(1 / Real.log (Z : ℝ))) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hT_ge (neg_nonpos.mpr (by positivity))
            _ = (4 : ℝ) ^ (1 / Real.log (Z : ℝ)) *
                  ((u : ℝ) ^ ((1 : ℝ) / 32)) ^ (-(1 / Real.log (Z : ℝ))) := by
                rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv,
                  ← Real.rpow_neg (by norm_num), neg_neg, mul_comm]
            _ ≤ 2 * ((u : ℝ) ^ ((1 : ℝ) / 32)) ^ (-(1 / Real.log (Z : ℝ))) :=
                mul_le_mul_of_nonneg_right h4pow (by positivity)
        calc (X : ℝ) * (K₀ * (Real.log (Z : ℝ)) ^ 6 * (T : ℝ) ^ (-(1 / Real.log (Z : ℝ))))
            ≤ ((u : ℝ) / (e : ℝ)) * (K₀ * (Real.log (Z : ℝ)) ^ 6 *
                (2 * ((u : ℝ) ^ ((1 : ℝ) / 32)) ^ (-(1 / Real.log (Z : ℝ))))) :=
              mul_le_mul hX_le
                (mul_le_mul_of_nonneg_left hTpow (by positivity)) (by positivity) (by positivity)
          _ = 2 * K₀ * (u : ℝ) * (Real.log (Z : ℝ)) ^ 6 *
                ((u : ℝ) ^ ((1 : ℝ) / 32)) ^ (-(1 / Real.log (Z : ℝ))) * (e : ℝ) ^ (-1 : ℝ) := by
              rw [div_eq_mul_inv, Real.rpow_neg_one]; ring
      exact hq.trans (add_le_add hterm1 hterm2)
    have hsum1 := sum_abs_alphaH_rpow_const (H := H) (Z := Z) (M := E0) (by omega)
      (show (1 / 2 : ℝ) ≤ 1 / 2 by norm_num)
    have hsum2 := sum_abs_alphaH_rpow_const (H := H) (Z := Z) (M := E0) (by omega)
      (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    calc |∑ e ∈ Finset.Icc 1 E0, alphaH H Z e * ∑ m ∈ Finset.Icc 1 (u / e), muHZ H Z m|
        ≤ ∑ e ∈ Finset.Icc 1 E0, |alphaH H Z e| * |∑ m ∈ Finset.Icc 1 (u / e), muHZ H Z m| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          exact Finset.sum_congr rfl fun e _ => abs_mul _ _
      _ ≤ ∑ e ∈ Finset.Icc 1 E0, |alphaH H Z e| *
            (C₀ * 2 ^ ((1 : ℝ) / 10000) * (u : ℝ) ^ ((85 : ℝ) / 100) * (e : ℝ) ^ (-(1 / 2 : ℝ)) +
              2 * K₀ * (u : ℝ) * (Real.log (Z : ℝ)) ^ 6 *
                ((u : ℝ) ^ ((1 : ℝ) / 32)) ^ (-(1 / Real.log (Z : ℝ))) * (e : ℝ) ^ (-1 : ℝ)) :=
          Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hinner e he) (abs_nonneg _)
      _ = (C₀ * 2 ^ ((1 : ℝ) / 10000) * (u : ℝ) ^ ((85 : ℝ) / 100)) *
            (∑ e ∈ Finset.Icc 1 E0, |alphaH H Z e| * (e : ℝ) ^ (-(1 / 2 : ℝ))) +
          (2 * K₀ * (u : ℝ) * (Real.log (Z : ℝ)) ^ 6 *
            ((u : ℝ) ^ ((1 : ℝ) / 32)) ^ (-(1 / Real.log (Z : ℝ)))) *
            (∑ e ∈ Finset.Icc 1 E0, |alphaH H Z e| * (e : ℝ) ^ (-1 : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => by ring
      _ ≤ (C₀ * 2 ^ ((1 : ℝ) / 10000) * (u : ℝ) ^ ((85 : ℝ) / 100)) * Real.exp 20 +
          (2 * K₀ * (u : ℝ) * (Real.log (Z : ℝ)) ^ 6 *
            ((u : ℝ) ^ ((1 : ℝ) / 32)) ^ (-(1 / Real.log (Z : ℝ)))) * Real.exp 20 := by
          gcongr
      _ = Real.exp 20 * C₀ * 2 ^ ((1 : ℝ) / 10000) * (u : ℝ) ^ ((85 : ℝ) / 100) +
            2 * Real.exp 20 * K₀ * (u : ℝ) * (Real.log (Z : ℝ)) ^ 6 *
              ((u : ℝ) ^ ((1 : ℝ) / 32)) ^ (-(1 / Real.log (Z : ℝ))) := by ring
  linarith


end

end KcThm16.TypeI

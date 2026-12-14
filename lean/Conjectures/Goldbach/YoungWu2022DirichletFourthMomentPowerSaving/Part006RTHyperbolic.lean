import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.Eichler
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Within
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Polynomial.Basic

-- RTHyperbolic. Positive even weight, level-one adaptation.
-- Based on AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b
-- and RedTeamAHeckeProgressionMoments 678b40a3141e83178ebcb6e3d2623892d908981c
-- including material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the full even-weight trace with the two period directions kept together.
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Finset

private theorem hurwitz_of_neg' (N : ℤ) (hN : N < 0) : hurwitz N = 0 := by
  unfold hurwitz
  rw [ite_eq_right hN.ne]
  have : Finset.Icc (1 : ℤ) N = ∅ := by
    ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  simp [this]
private theorem symTrace_neg_pow (a q : ℤ) (n : ℕ) :
    symTrace n (-a) q = (-1) ^ n * symTrace n a q := by
  induction n using Nat.twoStepInduction with
  | zero => simp [symTrace]
  | one => simp [symTrace]
  | more n ih1 ih2 =>
    simp only [symTrace, ih1, ih2]; ring
private theorem symTrace_even_neg (w : ℕ) (he : Even w) (a q : ℤ) : symTrace w (-a) q = symTrace w a q := by
  rw [symTrace_neg_pow, he.neg_one_pow, one_mul]
private theorem symTrace_mul_sub (k : ℕ) (a d : ℤ) :
    symTrace k (a + d) (a * d) * (a - d) = a ^ (k + 1) - d ^ (k + 1) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [symTrace]
  | one => simp [symTrace]; ring
  | more n ih1 ih2 =>
    simp only [symTrace]
    have : ((a + d) * symTrace (n + 1) (a + d) (a * d) - a * d * symTrace n (a + d) (a * d)) *
        (a - d) = (a + d) * (symTrace (n + 1) (a + d) (a * d) * (a - d)) -
        a * d * (symTrace n (a + d) (a * d) * (a - d)) := by ring
    rw [this, ih1, ih2]; ring
private theorem term_val (w : ℕ) (n : ℕ) (a d : ℤ) (_hd : 0 < d) (hda : d < a) (h : a * d = n) :
    (symTrace w (a + d) n : ℚ) *
      (hurwitzExt (4 * n - (a + d) ^ 2) - hurwitz (4 * n - (a + d) ^ 2)) =
      -(1 / 2 : ℚ) * ((a : ℚ) ^ (w + 1) - (d : ℚ) ^ (w + 1)) := by
  have hD : 4 * (n : ℤ) - (a + d) ^ 2 = -((a - d) * (a - d)) := by rw [← h]; ring
  have hneg : 4 * (n : ℤ) - (a + d) ^ 2 < 0 := by rw [hD]; nlinarith
  rw [hurwitz_of_neg' _ hneg]
  have hext : hurwitzExt (4 * (n : ℤ) - (a + d) ^ 2) = -((a : ℚ) - d) / 2 := by
    unfold hurwitzExt
    rw [ite_eq_right (by omega), hD, neg_neg, ite_eq_left ⟨a - d, rfl⟩, Int.sqrt_eq]
    push_cast
    rw [abs_of_nonneg (by have : (d : ℚ) < a := by exact_mod_cast hda
                          linarith)]
  rw [hext, ← h]
  have := symTrace_mul_sub w a d
  have hq : (symTrace w (a + d) (a * d) : ℚ) * ((a : ℚ) - d) = (a : ℚ) ^ (w + 1) - (d : ℚ) ^ (w + 1) := by
    exact_mod_cast this
  linear_combination (-(1 / 2 : ℚ)) * hq
private theorem exists_pair (w : ℕ) (n : ℕ) (hn : 1 ≤ n) (t : ℤ)
    (h : (symTrace w t n : ℚ) *
      (hurwitzExt (4 * n - t ^ 2) - hurwitz (4 * n - t ^ 2)) ≠ 0) :
    ∃ a d : ℕ, 0 < d ∧ d < a ∧ a * d = n ∧ (t = a + d ∨ t = -((a : ℤ) + d)) := by
  by_cases h0 : 0 ≤ 4 * (n : ℤ) - t ^ 2
  · exfalso; apply h
    unfold hurwitzExt; rw [ite_eq_left h0]; simp
  rw [hurwitz_of_neg' _ (by omega)] at h
  unfold hurwitzExt at h
  rw [ite_eq_right h0] at h
  by_cases hsq : IsSquare (-(4 * (n : ℤ) - t ^ 2))
  swap
  · exfalso; apply h; rw [ite_eq_right hsq]; simp
  obtain ⟨u, hu⟩ := hsq
  have hs : |t| * |t| - |u| * |u| = 4 * n := by
    rw [abs_mul_abs_self, abs_mul_abs_self]; nlinarith
  have hw : 0 < |u| := by
    rcases (abs_nonneg u).lt_or_eq with h1 | h1
    · exact h1
    · exfalso; rw [← h1] at hs; nlinarith [abs_mul_abs_self t]
  have hst : 0 ≤ |t| := abs_nonneg t
  have hpar : Even (|t| + |u|) := by
    have h2 : Even (|t| * |t| - |u| * |u|) := ⟨2 * n, by rw [hs]; ring⟩
    simp only [Int.even_sub, Int.even_mul] at h2
    rw [Int.even_add]; tauto
  obtain ⟨a', ha'⟩ := hpar
  set d' : ℤ := |t| - a' with hd'
  have hsu : |u| = a' - d' := by omega
  have hprod : a' * d' = n := by nlinarith
  have ha0 : 0 < a' := by omega
  have hd0 : 0 < d' := by
    by_contra hc
    nlinarith
  have hda : d' < a' := by omega
  lift d' to ℕ using hd0.le with d
  lift a' to ℕ using ha0.le with a
  refine ⟨a, d, by exact_mod_cast hd0, by exact_mod_cast hda, by exact_mod_cast hprod, ?_⟩
  have : |t| = (a : ℤ) + d := by omega
  rcases abs_choice t with h1 | h1 <;> [left; right] <;> omega
private theorem F_neg (w : ℕ) (he : Even w) (n : ℕ) (t : ℤ) :
    (symTrace w (-t) n : ℚ) *
      (hurwitzExt (4 * n - (-t) ^ 2) - hurwitz (4 * n - (-t) ^ 2)) =
    (symTrace w t n : ℚ) * (hurwitzExt (4 * n - t ^ 2) - hurwitz (4 * n - t ^ 2)) := by
  rw [symTrace_even_neg w he, neg_sq]
private theorem mem_P (n d : ℕ) (hn : 1 ≤ n) (hd : d ∈ n.divisors.filter (fun d => d * d < n)) :
    0 < d ∧ d < n / d ∧ (n / d) * d = n := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hdn, -⟩, hlt⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
  have hmul : (n / d) * d = n := Nat.div_mul_cancel hdn
  refine ⟨hd0, ?_, hmul⟩
  by_contra hc
  push Not at hc
  nlinarith
private theorem rhs_eq (w : ℕ) (n : ℕ) (hn : 1 ≤ n) :
    ((ArithmeticFunction.sigma (w + 1) n : ℚ) - minDivSum (w + 1) n) =
      ∑ d ∈ n.divisors.filter (fun d => d * d < n), (((n / d : ℕ) : ℚ) ^ (w + 1) - (d : ℚ) ^ (w + 1)) := by
  have h1 : (ArithmeticFunction.sigma (w + 1) n : ℚ) - minDivSum (w + 1) n =
      ∑ d ∈ n.divisors, ((d : ℚ) ^ (w + 1) - (min d (n / d) : ℕ) ^ (w + 1)) := by
    rw [ArithmeticFunction.sigma_apply, minDivSum]; push_cast
    rw [Finset.sum_sub_distrib]
  rw [h1]
  have h2 : ∑ d ∈ n.divisors, ((d : ℚ) ^ (w + 1) - (min d (n / d) : ℕ) ^ (w + 1)) =
      ∑ d ∈ n.divisors.filter (fun d => n < d * d), ((d : ℚ) ^ (w + 1) - (min d (n / d) : ℕ) ^ (w + 1)) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd hnd
    simp only [Finset.mem_filter, not_and, not_lt] at hnd
    have hdle := hnd hd
    have hdn := (Nat.mem_divisors.1 hd).1
    have : d ≤ n / d := by
      rw [Nat.le_div_iff_mul_le (Nat.pos_of_dvd_of_pos hdn (by omega))]; exact hdle
    rw [min_eq_left this]; simp
  rw [h2]
  refine Finset.sum_nbij' (fun d => n / d) (fun d => n / d) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdn, -⟩, hlt⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hmul : (n / d) * d = n := Nat.div_mul_cancel hdn
    refine ⟨⟨Nat.div_dvd_of_dvd hdn, by omega⟩, ?_⟩
    nlinarith
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdn, -⟩, hlt⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hmul : (n / d) * d = n := Nat.div_mul_cancel hdn
    refine ⟨⟨Nat.div_dvd_of_dvd hdn, by omega⟩, ?_⟩
    by_contra hc
    push Not at hc
    nlinarith
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    exact Nat.div_div_self hd.1.1 (by omega)
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    exact Nat.div_div_self hd.1.1 (by omega)
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdn, -⟩, hlt⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hmul : (n / d) * d = n := Nat.div_mul_cancel hdn
    have hmin : min d (n / d) = n / d := by
      apply min_eq_right
      by_contra hc
      push Not at hc
      nlinarith
    rw [hmin, Nat.div_div_self hdn (by omega)]
theorem sum_symTrace_hurwitzExt_sub (w : ℕ) (he : Even w) (n : ℕ) (hn : 1 ≤ n) :
    ∑ t ∈ Icc (-(2 * n : ℤ)) (2 * n),
        (symTrace w t n : ℚ) * (hurwitzExt (4 * n - t ^ 2) - hurwitz (4 * n - t ^ 2)) =
      -((ArithmeticFunction.sigma (w + 1) n : ℚ) - minDivSum (w + 1) n) := by
  set F : ℤ → ℚ := fun t => (symTrace w t n : ℚ) *
    (hurwitzExt (4 * n - t ^ 2) - hurwitz (4 * n - t ^ 2)) with hF
  set P := n.divisors.filter (fun d => d * d < n) with hP
  set g : ℕ → ℤ := fun d => ((n / d : ℕ) : ℤ) + d with hg
  have hFg : ∀ d ∈ P, F (g d) = -(1 / 2 : ℚ) * (((n / d : ℕ) : ℚ) ^ (w + 1) - (d : ℚ) ^ (w + 1)) := by
    intro d hd
    obtain ⟨h0, h1, h2⟩ := mem_P n d hn hd
    have := term_val w n ((n / d : ℕ) : ℤ) d (by exact_mod_cast h0) (by exact_mod_cast h1)
      (by exact_mod_cast h2)
    refine this.trans ?_
    simp only [Int.cast_natCast]
  have hgpos : ∀ d ∈ P, 0 < g d := by
    intro d hd
    obtain ⟨h0, h1, h2⟩ := mem_P n d hn hd
    simp only [hg]; positivity
  have hginj : Set.InjOn g P := by
    intro d₁ h₁ d₂ h₂ he
    obtain ⟨a0, a1, a2⟩ := mem_P n d₁ hn h₁
    obtain ⟨b0, b1, b2⟩ := mem_P n d₂ hn h₂
    simp only [hg] at he
    have e1 : (((n / d₁ : ℕ) : ℤ)) * d₁ = ((n / d₂ : ℕ) : ℤ) * d₂ := by
      exact_mod_cast a2.trans b2.symm
    have l1 : d₁ < n / d₁ := a1
    have l2 : d₂ < n / d₂ := b1
    have : ((d₁ : ℤ) - d₂) * ((d₁ : ℤ) - ((n / d₂ : ℕ) : ℤ)) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · exact_mod_cast sub_eq_zero.1 h
    · exfalso
      have : (d₁ : ℤ) = ((n / d₂ : ℕ) : ℤ) := sub_eq_zero.1 h
      have : (n / d₁ : ℕ) = d₂ := by
        have : ((n / d₁ : ℕ) : ℤ) = d₂ := by omega
        exact_mod_cast this
      omega
  have hsub : ∑ t ∈ Icc (-(2 * n : ℤ)) (2 * n), F t =
      ∑ t ∈ P.image g ∪ P.image (fun d => -g d), F t := by
    symm
    apply Finset.sum_subset
    · intro t ht
      simp only [Finset.mem_union, Finset.mem_image] at ht
      rcases ht with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
      · obtain ⟨h0, h1, h2⟩ := mem_P n d hn hd
        have : (n / d) * d = n := h2
        simp only [Finset.mem_Icc, hg]
        have : (n / d : ℕ) ≤ n := Nat.div_le_self _ _
        have : (n / d : ℕ) * d = n := h2
        constructor <;> push_cast <;> nlinarith
      · obtain ⟨h0, h1, h2⟩ := mem_P n d hn hd
        simp only [Finset.mem_Icc, hg]
        have : (n / d : ℕ) ≤ n := Nat.div_le_self _ _
        have : (n / d : ℕ) * d = n := h2
        constructor <;> push_cast <;> nlinarith
    · intro t _ ht
      by_contra hne
      obtain ⟨a, d, h0, h1, h2, h3⟩ := exists_pair w n hn t hne
      apply ht
      have hdP : d ∈ P := by
        simp only [hP, Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨⟨a, by rw [← h2]; ring⟩, by omega⟩, by nlinarith⟩
      have hnd : n / d = a := by
        apply Nat.div_eq_of_eq_mul_left h0; exact h2.symm
      have hnd' : ((n / d : ℕ) : ℤ) = a := by exact_mod_cast hnd
      simp only [Finset.mem_union, Finset.mem_image]
      rcases h3 with h3 | h3
      · left; exact ⟨d, hdP, by simp only [hg]; rw [hnd']; omega⟩
      · right; exact ⟨d, hdP, by simp only [hg]; rw [hnd']; omega⟩
  have hdisj : Disjoint (P.image g) (P.image (fun d => -g d)) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨d, hd, rfl⟩ := h1
    obtain ⟨e, he, hee⟩ := h2
    have := hgpos d hd
    have := hgpos e he
    omega
  have hsum : ∑ t ∈ Icc (-(2 * n : ℤ)) (2 * n), F t =
      -∑ d ∈ P, (((n / d : ℕ) : ℚ) ^ (w + 1) - (d : ℚ) ^ (w + 1)) := by
    rw [hsub, Finset.sum_union hdisj, Finset.sum_image hginj,
      Finset.sum_image (fun x hx y hy h => hginj hx hy (neg_injective h))]
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have e : F (-g d) = F (g d) := F_neg w he n (g d)
    change F (g d) + F (-g d) = _
    rw [e, hFg d hd]; ring
  rw [hsum, rhs_eq w n hn]

theorem minDivSum_eq_sum_range (e p : ℕ) (hp : p.Prime) (n : ℕ) :
    minDivSum e (p ^ n) = ∑ j ∈ range (n + 1), p ^ (e * min j (n - j)) := by
  unfold minDivSum
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.pow_div hj' hp.pos]
  rcases le_total j (n - j) with h | h
  · rw [min_eq_left h, min_eq_left (Nat.pow_le_pow_right hp.pos h), ← pow_mul, mul_comm]
  · rw [min_eq_right h, min_eq_right (Nat.pow_le_pow_right hp.pos h), ← pow_mul, mul_comm]
theorem minDivSum_prime_pow (e p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n) :
    (minDivSum e (p ^ n) : ℤ) -
      (if 2 ≤ n then (p : ℤ) ^ e * minDivSum e (p ^ (n - 2)) else 0) = 2 := by
  rw [minDivSum_eq_sum_range e p hp]
  by_cases h2 : 2 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [ite_eq_left h2, minDivSum_eq_sum_range e p hp]
    simp only [Nat.add_sub_cancel]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have : ∀ j ∈ range (m + 1), p ^ (e * min (j + 1) (m + 2 - (j + 1))) =
        p ^ e * p ^ (e * min j (m - j)) := by
      intro j hj
      have : j < m + 1 := Finset.mem_range.1 hj
      rw [← pow_add]; congr 1
      rw [show min (j + 1) (m + 2 - (j + 1)) = min j (m - j) + 1 by omega]
      ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    simp
    ring
  · have : n = 1 := by omega
    subst this
    simp [Finset.sum_range_succ]

end RamanujanPeterssonGeneral
end

-- RTBol. Positive even weight, level-one adaptation.
-- Based on AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b
-- and RedTeamAHeckeProgressionMoments 678b40a3141e83178ebcb6e3d2623892d908981c
-- including material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the full even-weight trace with the two period directions kept together.
section
noncomputable section
namespace RamanujanPeterssonGeneral
open Polynomial Set
def UHP_an1 : Set ℂ := {z | 0 < z.im}
lemma isOpen_UHP_an1 : IsOpen UHP_an1 := isOpen_lt continuous_const Complex.continuous_im
lemma ne_zero_of_mem_UHP_an1 {z : ℂ} (hz : z ∈ UHP_an1) : z ≠ 0 := by
  intro h; have : (0 : ℝ) < z.im := hz; rw [h] at this; simp at this
lemma neg_inv_mem_UHP_an1 {z : ℂ} (hz : z ∈ UHP_an1) : -z⁻¹ ∈ UHP_an1 := by
  have hz' : (0 : ℝ) < z.im := hz
  show (0 : ℝ) < (-z⁻¹).im
  rw [Complex.neg_im, Complex.inv_im]
  simp only [neg_div, neg_neg]
  have hn : 0 < Complex.normSq z := Complex.normSq_pos.mpr (ne_zero_of_mem_UHP_an1 hz)
  positivity
def Phi_an1 (a : ℤ) (H : ℂ → ℂ) : ℂ → ℂ := fun z => z ^ a * H (-z⁻¹)
lemma analyticOnNhd_Phi_an1 (a : ℤ) {H : ℂ → ℂ} (hH : AnalyticOnNhd ℂ H UHP_an1) :
    AnalyticOnNhd ℂ (Phi_an1 a H) UHP_an1 := by
  intro z hz
  have hz0 := ne_zero_of_mem_UHP_an1 hz
  refine AnalyticAt.mul ?_ ?_
  · exact (analyticAt_id.zpow hz0 : AnalyticAt ℂ (fun z : ℂ => z ^ a) z)
  · refine (hH _ (neg_inv_mem_UHP_an1 hz)).comp (f := fun z : ℂ => -z⁻¹) ?_
    exact (analyticAt_id.inv hz0).neg
set_option maxHeartbeats 1000000 in
lemma hasDerivAt_Phi_an1 (a : ℤ) {H : ℂ → ℂ} (hH : AnalyticOnNhd ℂ H UHP_an1) {z : ℂ}
    (hz : z ∈ UHP_an1) :
    HasDerivAt (Phi_an1 a H) ((a : ℂ) * Phi_an1 (a - 1) H z + Phi_an1 (a - 2) (deriv H) z) z := by
  have hz0 := ne_zero_of_mem_UHP_an1 hz
  have h1 : HasDerivAt (fun z : ℂ => z ^ a) ((a : ℂ) * z ^ (a - 1)) z := hasDerivAt_zpow a z (Or.inl hz0)
  have h2 : HasDerivAt (fun z : ℂ => -z⁻¹) ((z ^ 2)⁻¹) z := by
    exact ((hasDerivAt_inv hz0).neg).congr_deriv (by simp)
  have h3 : HasDerivAt H (deriv H (-z⁻¹)) (-z⁻¹) :=
    ((hH _ (neg_inv_mem_UHP_an1 hz)).differentiableAt).hasDerivAt
  have h4 := h3.comp z h2
  refine (h1.mul h4).congr_deriv ?_
  simp only [Phi_an1, Function.comp]
  rw [zpow_sub₀ hz0, zpow_sub₀ hz0]
  field_simp
lemma deriv_Phi_an1 (a : ℤ) {H : ℂ → ℂ} (hH : AnalyticOnNhd ℂ H UHP_an1) :
    EqOn (deriv (Phi_an1 a H)) (fun z => (a : ℂ) * Phi_an1 (a - 1) H z + Phi_an1 (a - 2) (deriv H) z)
      UHP_an1 :=
  fun _ hz => (hasDerivAt_Phi_an1 a hH hz).deriv
lemma iterate_deriv_congr_an1 {F G : ℂ → ℂ} (h : EqOn F G UHP_an1) (m : ℕ) :
    EqOn (deriv^[m] F) (deriv^[m] G) UHP_an1 := by
  induction m generalizing F G with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (h.deriv isOpen_UHP_an1)
lemma analyticOnNhd_iterate_deriv_an1 {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F UHP_an1) (m : ℕ) :
    AnalyticOnNhd ℂ (deriv^[m] F) UHP_an1 := by
  induction m generalizing F with
  | zero => exact hF
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih (hF.deriv)
lemma iterate_deriv_add_an1 {F G : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F UHP_an1)
    (hG : AnalyticOnNhd ℂ G UHP_an1) (m : ℕ) :
    EqOn (deriv^[m] (fun z => F z + G z)) (fun z => deriv^[m] F z + deriv^[m] G z) UHP_an1 := by
  induction m generalizing F G with
  | zero => intro z _; rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : EqOn (deriv fun z => F z + G z) (fun z => deriv F z + deriv G z) UHP_an1 := by
      intro z hz
      exact deriv_add (hF z hz).differentiableAt (hG z hz).differentiableAt
    exact (iterate_deriv_congr_an1 h1 m).trans (ih hF.deriv hG.deriv)
lemma iterate_deriv_const_mul_an1 {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F UHP_an1) (c : ℂ) (m : ℕ) :
    EqOn (deriv^[m] (fun z => c * F z)) (fun z => c * deriv^[m] F z) UHP_an1 := by
  induction m generalizing F with
  | zero => intro z _; rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : EqOn (deriv fun z => c * F z) (fun z => c * deriv F z) UHP_an1 := by
      intro z hz
      exact deriv_const_mul c (hF z hz).differentiableAt
    exact (iterate_deriv_congr_an1 h1 m).trans (ih hF.deriv)
theorem bol_an1 (m : ℕ) : ∀ {a : ℤ} {H : ℂ → ℂ}, a + 1 = (m : ℤ) → AnalyticOnNhd ℂ H UHP_an1 →
    EqOn (deriv^[m] (Phi_an1 a H)) (Phi_an1 (-a - 2) (deriv^[m] H)) UHP_an1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a H ha hH
    rcases m with _ | m
    · have : a = -1 := by push_cast at ha; omega
      subst this
      intro z _
      simp
    · have ha' : a = (m : ℤ) := by push_cast at ha; omega
      subst ha'
      rw [Function.iterate_succ_apply]
      have hA := analyticOnNhd_Phi_an1 ((m : ℤ) - 1) hH
      have hB := analyticOnNhd_Phi_an1 ((m : ℤ) - 2) hH.deriv
      have h1 : EqOn (deriv (Phi_an1 (m : ℤ) H))
          (fun z => ((m : ℤ) : ℂ) * Phi_an1 ((m : ℤ) - 1) H z + Phi_an1 ((m : ℤ) - 2) (deriv H) z)
          UHP_an1 := deriv_Phi_an1 _ hH
      have hAc : AnalyticOnNhd ℂ (fun z => ((m : ℤ) : ℂ) * Phi_an1 ((m : ℤ) - 1) H z) UHP_an1 :=
        fun z hz => analyticAt_const.mul (hA z hz)
      refine (iterate_deriv_congr_an1 h1 m).trans ?_
      refine (iterate_deriv_add_an1 hAc hB m).trans ?_
      intro z hz
      have e1 := iterate_deriv_const_mul_an1 hA ((m : ℤ) : ℂ) m hz
      have e2 := ih m (Nat.lt_succ_self m) (a := (m : ℤ) - 1) (H := H) (by ring) hH hz
      simp only at e1 ⊢
      rw [e1, e2]
      rcases m with _ | m'
      · simp [Phi_an1]
      · have hB' := ih m' (by omega) (a := ((m' + 1 : ℕ) : ℤ) - 2) (H := deriv H)
          (by push_cast; ring) hH.deriv
        have hder := (hB'.deriv isOpen_UHP_an1) hz
        have hAn : AnalyticOnNhd ℂ (deriv^[m'] (deriv H)) UHP_an1 :=
          analyticOnNhd_iterate_deriv_an1 hH.deriv m'
        have hd2 := deriv_Phi_an1 (-(((m' + 1 : ℕ) : ℤ) - 2) - 2) hAn hz
        have hit : deriv^[m'] (deriv H) = deriv (deriv^[m'] H) :=
          (Function.iterate_succ_apply deriv m' H).symm.trans (Function.iterate_succ_apply' deriv m' H)
        have key : deriv^[m' + 1] (Phi_an1 (((m' + 1 : ℕ) : ℤ) - 2) (deriv H)) z =
            deriv (Phi_an1 (-(((m' + 1 : ℕ) : ℤ) - 2) - 2) (deriv^[m'] (deriv H))) z := by
          rw [Function.iterate_succ_apply']
          exact (hB'.deriv isOpen_UHP_an1) hz
        have hd3 := deriv_Phi_an1 (-(((m' + 1 : ℕ) : ℤ) - 2) - 2) hAn hz
        rw [key, hd3, hit]
        have e5 : deriv^[m' + 1 + 1] H = deriv (deriv (deriv^[m'] H)) := by
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        rw [e5]
        have x1 : -(((m' + 1 : ℕ) : ℤ) - 1) - 2 = -(((m' + 1 : ℕ) : ℤ) - 2) - 2 - 1 := by ring
        have x2 : -(((m' + 1 : ℕ) : ℤ)) - 2 = -(((m' + 1 : ℕ) : ℤ) - 2) - 2 - 2 := by ring
        rw [x1, x2]
        rw [Function.iterate_succ_apply' deriv m' H]
        push_cast
        ring
lemma exists_antideriv_an1 (w : ℕ) {q : ℂ[X]} (hq : q ∈ degreeLT ℂ (w + 1)) :
    ∃ Q ∈ degreeLT ℂ (w + 2), derivative Q = q := by
  have hnd : q.natDegree < w + 1 := by
    by_cases h0 : q = 0
    · simp [h0]
    · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (Polynomial.mem_degreeLT.mp hq)
  refine ⟨∑ i ∈ Finset.range (w + 1), C (q.coeff i / ((i : ℂ) + 1)) * X ^ (i + 1), ?_, ?_⟩
  · refine Submodule.sum_mem _ fun i hi => ?_
    rw [Polynomial.mem_degreeLT]
    refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
    have := Finset.mem_range.mp hi
    exact_mod_cast (by omega : i + 1 < w + 2)
  · rw [Polynomial.derivative_sum]
    conv_rhs => rw [q.as_sum_range' (w + 1) hnd]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.derivative_C_mul_X_pow]
    simp only [Nat.add_sub_cancel]
    congr 1
    have : ((i : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    push_cast
    field_simp
    exact Polynomial.C_mul_X_pow_eq_monomial
theorem exists_poly_of_iterate_deriv_eq_zero_an1 (w : ℕ) : ∀ {P : ℂ → ℂ},
    AnalyticOnNhd ℂ P UHP_an1 → EqOn (deriv^[w + 1] P) 0 UHP_an1 →
    ∃ p ∈ degreeLT ℂ (w + 1), EqOn P (fun z => p.eval z) UHP_an1 := by
  induction w with
  | zero =>
    intro P hP h
    have hP' : DifferentiableOn ℂ P UHP_an1 := hP.differentiableOn
    obtain ⟨z0, hz0⟩ : ∃ z0 : ℂ, z0 ∈ UHP_an1 := ⟨Complex.I, by simp [UHP_an1]⟩
    have hc : ∀ x ∈ UHP_an1, ∀ y ∈ UHP_an1, P x = P y := fun x hx y hy =>
      isOpen_UHP_an1.is_const_of_deriv_eq_zero (convex_halfSpace_im_gt 0).isPreconnected
        hP' (by simpa using h) hx hy
    refine ⟨C (P z0), ?_, fun z hz => ?_⟩
    · rw [Polynomial.mem_degreeLT]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast Nat.zero_lt_one)
    · simpa using hc z hz z0 hz0
  | succ w ih =>
    intro P hP h
    have h' : EqOn (deriv^[w + 1] (deriv P)) 0 UHP_an1 := by
      rw [← Function.iterate_succ_apply]; exact h
    obtain ⟨q, hq, hqe⟩ := ih hP.deriv h'
    obtain ⟨Q, hQ, hQd⟩ := exists_antideriv_an1 w hq
    have hdiff : DifferentiableOn ℂ (fun z => P z - Q.eval z) UHP_an1 :=
      hP.differentiableOn.sub (Polynomial.differentiable Q).differentiableOn
    have hz : EqOn (deriv fun z => P z - Q.eval z) 0 UHP_an1 := by
      intro z hz
      have h2 : deriv (fun z => P z - Q.eval z) z = deriv P z - (derivative Q).eval z :=
        ((hP z hz).differentiableAt.hasDerivAt.sub (Polynomial.hasDerivAt Q z)).deriv
      rw [h2, hQd, hqe hz]; simp
    obtain ⟨z0, hz0⟩ : ∃ z0 : ℂ, z0 ∈ UHP_an1 := ⟨Complex.I, by simp [UHP_an1]⟩
    have hc : ∀ x ∈ UHP_an1, ∀ y ∈ UHP_an1, (fun z => P z - Q.eval z) x = (fun z => P z - Q.eval z) y :=
      fun x hx y hy =>
      isOpen_UHP_an1.is_const_of_deriv_eq_zero (convex_halfSpace_im_gt 0).isPreconnected
        hdiff hz hx hy
    refine ⟨Q + C (P z0 - Q.eval z0), ?_, fun z hz' => ?_⟩
    · refine Submodule.add_mem _ hQ ?_
      rw [Polynomial.mem_degreeLT]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast Nat.zero_lt_succ _)
    · have := hc z hz' z0 hz0
      simp only [Polynomial.eval_add, Polynomial.eval_C]
      linear_combination this
end RamanujanPeterssonGeneral
end
end

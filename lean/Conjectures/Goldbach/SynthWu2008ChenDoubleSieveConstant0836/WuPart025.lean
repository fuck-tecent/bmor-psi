import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart018
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart019
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart020

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHighOmegaConvolution

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem highOmega_convolution_le (i k : ℕ) (S N : Finset ℕ) (X : ℕ)
    (hprod : ∀ m ∈ S, ∀ n ∈ N, 0 < m * n ∧ m * n ≤ X)
    (F : ℕ → ℝ) (hF : ∀ t, 0 ≤ F t) :
    (∑ m ∈ S, ∑ n ∈ N, (fouvryTau i m : ℝ) * fouvryTau k n * F (m * n)) ≤
      ∑ t ∈ Ioc 0 X, (fouvryTau (i + k) t : ℝ) * F t := by
  have hmap : ∀ p ∈ S ×ˢ N, p.1 * p.2 ∈ Ioc 0 X := by
    intro p hp
    obtain ⟨hm, hn⟩ := mem_product.mp hp
    exact mem_Ioc.mpr (hprod p.1 hm p.2 hn)
  have he : (∑ m ∈ S, ∑ n ∈ N,
      (fouvryTau i m : ℝ) * fouvryTau k n * F (m * n)) =
      ∑ p ∈ S ×ˢ N, (fouvryTau i p.1 : ℝ) * fouvryTau k p.2 * F (p.1 * p.2) := by
    rw [sum_product]
  rw [he, ← sum_fiberwise_of_maps_to hmap]
  apply sum_le_sum
  intro t ht
  have hsub : (S ×ˢ N).filter (fun p : ℕ × ℕ => p.1 * p.2 = t) ⊆
      t.divisorsAntidiagonal := by
    intro p hp
    exact Nat.mem_divisorsAntidiagonal.mpr
      ⟨(mem_filter.mp hp).2, (mem_Ioc.mp ht).1.ne'⟩
  calc
    _ = ∑ p ∈ (S ×ˢ N).filter (fun p : ℕ × ℕ => p.1 * p.2 = t),
        (fouvryTau i p.1 : ℝ) * fouvryTau k p.2 * F t :=
      sum_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2])
    _ ≤ ∑ p ∈ t.divisorsAntidiagonal,
        (fouvryTau i p.1 : ℝ) * fouvryTau k p.2 * F t :=
      sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => mul_nonneg (by positivity) (hF t))
    _ = _ := by
      rw [← sum_mul]
      congr 1
      simp only [fouvryTau, pow_add, ArithmeticFunction.mul_apply, Nat.cast_sum, Nat.cast_mul]

theorem highOmega_shift_fiber_card_le (S : Finset ℕ) (a : ℤ) (d : ℕ) :
    (S.filter (fun t : ℕ => ((t : ℤ) - a).natAbs = d)).card ≤ 2 := by
  have hsub : S.filter (fun t : ℕ => ((t : ℤ) - a).natAbs = d) ⊆
      {(a + (d : ℤ)).toNat, (a - (d : ℤ)).toNat} := by
    intro t ht
    have he : |(t : ℤ) - a| = (d : ℤ) := by
      rw [← Int.natCast_natAbs, (mem_filter.mp ht).2]
    rcases le_total 0 ((t : ℤ) - a) with h | h
    · rw [abs_of_nonneg h] at he
      have ht' : t = (a + (d : ℤ)).toNat := by omega
      simp [ht']
    · rw [abs_of_nonpos h] at he
      have ht' : t = (a - (d : ℤ)).toNat := by omega
      simp [ht']
  exact (card_le_card hsub).trans ((card_insert_le ..).trans (by simp))

theorem highOmega_shift_sum_le (S : Finset ℕ) (a : ℤ) (Y : ℕ)
    (hY : ∀ t ∈ S, ((t : ℤ) - a).natAbs ≤ Y)
    (F : ℕ → ℝ) (hF : ∀ d, 0 ≤ F d) (hF0 : F 0 = 0) :
    (∑ t ∈ S, F ((t : ℤ) - a).natAbs) ≤ 2 * ∑ d ∈ Ioc 0 Y, F d := by
  have hmap : ∀ t ∈ S, ((t : ℤ) - a).natAbs ∈ Icc 0 Y :=
    fun t ht => mem_Icc.mpr ⟨Nat.zero_le _, hY t ht⟩
  rw [← sum_fiberwise_of_maps_to' hmap]
  calc
    _ ≤ ∑ d ∈ Icc 0 Y, 2 * F d := by
      apply sum_le_sum
      intro d _
      simp only [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast highOmega_shift_fiber_card_le S a d) (hF d)
    _ = 2 * ∑ d ∈ Ioc 0 Y, F d := by
      rw [← mul_sum]
      congr 1
      symm
      apply sum_subset
      · intro d hd
        exact mem_Icc.mpr ⟨Nat.zero_le _, (mem_Ioc.mp hd).2⟩
      · intro d hd hn
        have hd0 : d = 0 := by
          simp only [mem_Icc, mem_Ioc] at hd hn
          omega
        simpa only [hd0] using hF0

theorem highOmega_shifted_tau_sum_le (r s : ℕ) {x : ℝ} (hx : 1 ≤ x)
    (a : ℤ) (ha : |(a : ℝ)| ≤ x) :
    (∑ t ∈ Ioc 0 ⌊x⌋₊,
      (fouvryTau r t : ℝ) * fouvryTau s ((t : ℤ) - a).natAbs) ≤
      5 * x * (1 + Real.log (2 * x)) ^ (r ^ 2 + s ^ 2) := by
  let H : ℝ := 1 + Real.log (2 * x)
  have hH : 1 ≤ H := by
    have := Real.log_nonneg (show 1 ≤ 2 * x by linarith)
    dsimp [H]
    linarith
  have hlog : 1 + Real.log x ≤ H := by
    have := Real.log_le_log (show 0 < x by linarith) (show x ≤ 2 * x by linarith)
    dsimp [H]
    linarith
  have hm (k : ℕ) : (∑ t ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k t : ℝ) ^ 2) ≤
      x * H ^ (k ^ 2) := by
    calc
      _ ≤ ∑ t ∈ Ioc 0 ⌊x⌋₊, (fouvryTau (k ^ 2) t : ℝ) :=
        sum_le_sum (fun t _ => by exact_mod_cast fouvryTau_sq_le k t)
      _ ≤ x * (1 + Real.log x) ^ (k ^ 2) :=
        highOmega_sum_tau_le _ hx _ (by rfl)
      _ ≤ _ := by
        gcongr
        have := Real.log_nonneg hx
        linarith
  have hs : (∑ t ∈ Ioc 0 ⌊x⌋₊, (fouvryTau s ((t : ℤ) - a).natAbs : ℝ) ^ 2) ≤
      4 * x * H ^ (s ^ 2) := by
    have hY : ∀ t ∈ Ioc 0 ⌊x⌋₊, ((t : ℤ) - a).natAbs ≤ ⌊2 * x⌋₊ := by
      intro t ht
      apply Nat.le_floor
      have ht' : (t : ℝ) ≤ x :=
        (by exact_mod_cast (mem_Ioc.mp ht).2 : (t : ℝ) ≤ ⌊x⌋₊).trans
          (Nat.floor_le (by linarith))
      calc
        _ = |(t : ℝ) - (a : ℝ)| := by simp
        _ ≤ |(t : ℝ)| + |(a : ℝ)| := abs_sub _ _
        _ ≤ 2 * x := by rw [abs_of_nonneg (Nat.cast_nonneg _)]; linarith
    calc
      _ ≤ 2 * ∑ d ∈ Ioc 0 ⌊2 * x⌋₊, (fouvryTau s d : ℝ) ^ 2 :=
        highOmega_shift_sum_le _ a _ hY _ (fun _ => sq_nonneg _) (by simp)
      _ ≤ 2 * ∑ d ∈ Ioc 0 ⌊2 * x⌋₊, (fouvryTau (s ^ 2) d : ℝ) := by
        gcongr with d _
        exact_mod_cast fouvryTau_sq_le s d
      _ ≤ 2 * ((2 * x) * H ^ (s ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (highOmega_sum_tau_le _ (by linarith : 1 ≤ 2 * x) _ (by rfl)) (by norm_num)
      _ = _ := by ring
  have hrpow : H ^ (r ^ 2) ≤ H ^ (r ^ 2 + s ^ 2) :=
    pow_le_pow_right₀ hH (by omega)
  have hspow : H ^ (s ^ 2) ≤ H ^ (r ^ 2 + s ^ 2) :=
    pow_le_pow_right₀ hH (by omega)
  calc
    _ ≤ ∑ t ∈ Ioc 0 ⌊x⌋₊,
        ((fouvryTau r t : ℝ) ^ 2 + (fouvryTau s ((t : ℤ) - a).natAbs : ℝ) ^ 2) := by
      apply sum_le_sum
      intro t _
      nlinarith [sq_nonneg ((fouvryTau r t : ℝ) -
        fouvryTau s ((t : ℤ) - a).natAbs)]
    _ ≤ x * H ^ (r ^ 2) + 4 * x * H ^ (s ^ 2) := by
      rw [sum_add_distrib]
      exact add_le_add (hm r) hs
    _ ≤ x * H ^ (r ^ 2 + s ^ 2) + 4 * x * H ^ (r ^ 2 + s ^ 2) := by gcongr
    _ = _ := by dsimp [H]; ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHighOmegaError

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def highOmegaLogExponent (i k j : ℕ) : ℕ :=
  (i + 2 * k) ^ 2 + (j + 1) ^ 2 + i + 2 * k + 2 * j

set_option maxHeartbeats 800000 in

theorem highOmega_signedError_bound (i k j : ℕ)
    {U V x : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V) (hx : 1 ≤ x)
    (hUV : U * V ≤ x) (hUx : U ≤ x) (hVx : V ≤ x)
    (S N Q : Finset ℕ) (hS : S ⊆ Ioc 0 ⌊U⌋₊)
    (hN : N ⊆ Ioc 0 ⌊V⌋₊) (hQ : Q ⊆ Ioc 0 ⌊x⌋₊)
    (α β c : ℕ → ℝ)
    (hα : ∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ))
    (hβ : ∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ))
    (hc : ∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ))
    (a : ℤ) (ha : |(a : ℝ)| ≤ x)
    (hclean : ∀ n ∈ N, β n ≠ 0 → ¬(n : ℤ) ∣ a) (ξ : ℝ) :
    |signedError S N Q α (betaHighOmega β ξ) c a| ≤
      6 * (2 : ℝ) ^ (-ξ) * x *
        (1 + Real.log (2 * x)) ^ highOmegaLogExponent i k j := by
  let H : ℝ := 1 + Real.log (2 * x)
  let C : ℝ := ∑ q ∈ Q, |c q| / (q.totient : ℝ)
  let P : ℕ → ℕ → ℝ := fun m n =>
    ∑ q ∈ Q, if Int.ModEq q ((m : ℤ) * n) a then |c q| else 0
  let D : ℕ := (i + 2 * k) ^ 2 + (j + 1) ^ 2
  let E : ℕ := i + 2 * k + 2 * j
  have hH : 1 ≤ H := by
    have := Real.log_nonneg (show 1 ≤ 2 * x by linarith)
    dsimp [H]
    linarith
  have hH0 : 0 ≤ H := by linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hP (m n : ℕ) : 0 ≤ P m n := by
    apply sum_nonneg
    intro q _
    split_ifs <;> positivity
  have hlog {y : ℝ} (hy : 1 ≤ y) (hyx : y ≤ x) : 1 + Real.log y ≤ H := by
    have := Real.log_le_log (show 0 < y by linarith) (show y ≤ 2 * x by linarith)
    dsimp [H]
    linarith
  have hprod : ∀ m ∈ S, ∀ n ∈ N, 0 < m * n ∧ m * n ≤ ⌊x⌋₊ := by
    intro m hm n hn
    obtain ⟨hm0, hmU⟩ := mem_Ioc.mp (hS hm)
    obtain ⟨hn0, hnV⟩ := mem_Ioc.mp (hN hn)
    refine ⟨Nat.mul_pos hm0 hn0, Nat.le_floor ?_⟩
    have hm' : (m : ℝ) ≤ U :=
      (by exact_mod_cast hmU : (m : ℝ) ≤ ⌊U⌋₊).trans (Nat.floor_le (by linarith))
    have hn' : (n : ℝ) ≤ V :=
      (by exact_mod_cast hnV : (n : ℝ) ≤ ⌊V⌋₊).trans (Nat.floor_le (by linarith))
    push_cast
    exact (mul_le_mul hm' hn' (Nat.cast_nonneg _) (by linarith)).trans hUV
  have hCbound : C ≤ H ^ (2 * j) := by
    calc
      _ ≤ ∑ q ∈ Q, (fouvryTau j q : ℝ) / q.totient :=
        sum_le_sum (fun q hq => div_le_div_of_nonneg_right (hc q hq) (Nat.cast_nonneg _))
      _ ≤ ∑ q ∈ Ioc 0 ⌊x⌋₊, (fouvryTau j q : ℝ) / q.totient :=
        sum_le_sum_of_subset_of_nonneg hQ (fun _ _ _ => by positivity)
      _ ≤ (1 + Real.log x) ^ (2 * j) := sum_fouvryTau_div_totient_le_real j hx
      _ ≤ _ := pow_le_pow_left₀ (by have := Real.log_nonneg hx; linarith) (hlog hx le_rfl) _
  have hmassS : (∑ m ∈ S, (fouvryTau i m : ℝ)) ≤ U * H ^ i :=
    (highOmega_sum_tau_le i hU S hS).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by have := Real.log_nonneg hU; linarith) (hlog hU hUx) _)
        (by linarith))
  have hmassN : (∑ n ∈ N, (fouvryTau (2 * k) n : ℝ)) ≤ V * H ^ (2 * k) :=
    (highOmega_sum_tau_le (2 * k) hV N hN).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by have := Real.log_nonneg hV; linarith) (hlog hV hVx) _)
        (by linarith))
  have hshift :
      (∑ n ∈ N, ∑ m ∈ S, (fouvryTau (2 * k) n : ℝ) * fouvryTau i m *
        fouvryTau (j + 1) ((m : ℤ) * n - a).natAbs) ≤ 5 * x * H ^ D := by
    calc
      _ = ∑ m ∈ S, ∑ n ∈ N, (fouvryTau i m : ℝ) * fouvryTau (2 * k) n *
          fouvryTau (j + 1) (((m * n : ℕ) : ℤ) - a).natAbs := by
        rw [sum_comm]
        apply sum_congr rfl
        intro m _
        apply sum_congr rfl
        intro n _
        push_cast
        ring
      _ ≤ ∑ t ∈ Ioc 0 ⌊x⌋₊, (fouvryTau (i + 2 * k) t : ℝ) *
          fouvryTau (j + 1) ((t : ℤ) - a).natAbs :=
        highOmega_convolution_le i (2 * k) S N ⌊x⌋₊ hprod
          (fun t => (fouvryTau (j + 1) ((t : ℤ) - a).natAbs : ℝ))
          (fun _ => Nat.cast_nonneg _)
      _ ≤ _ := highOmega_shifted_tau_sum_le (i + 2 * k) (j + 1) hx a ha
  have hmain : (∑ n ∈ N, (fouvryTau (2 * k) n : ℝ)) *
      (∑ m ∈ S, (fouvryTau i m : ℝ)) * C ≤ x * H ^ E := by
    calc
      _ ≤ (V * H ^ (2 * k)) * (U * H ^ i) * H ^ (2 * j) := by gcongr
      _ = (U * V) * H ^ E := by dsimp [E]; simp only [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hUV (pow_nonneg hH0 _)
  have hrow (n : ℕ) (hn : n ∈ N) (m : ℕ) (hm : m ∈ S) :
      |betaHighOmega β ξ n| * (|α m| * (P m n + C)) ≤
        (2 : ℝ) ^ (-ξ) * ((fouvryTau (2 * k) n : ℝ) * fouvryTau i m *
          ((fouvryTau (j + 1) ((m : ℤ) * n - a).natAbs : ℝ) + C)) := by
    by_cases hb : betaHighOmega β ξ n = 0
    · rw [hb, abs_zero, zero_mul]
      positivity
    have hb' : β n ≠ 0 := by
      intro he
      apply hb
      simp [betaHighOmega, he]
    have hpbound : P m n ≤ (fouvryTau (j + 1) ((m : ℤ) * n - a).natAbs : ℝ) :=
      sum_modEq_abs_le_fouvryTau j Q c hc m n a
        (mul_sub_ne_zero_of_not_dvd m n a (hclean n hn hb'))
    calc
      _ ≤ ((2 : ℝ) ^ (-ξ) * fouvryTau (2 * k) n) *
          ((fouvryTau i m : ℝ) *
            ((fouvryTau (j + 1) ((m : ℤ) * n - a).natAbs : ℝ) + C)) := by
        apply mul_le_mul (abs_betaHighOmega_le_rankin k hβ ξ hn)
        · exact mul_le_mul (hα m hm) (add_le_add hpbound le_rfl)
            (add_nonneg (hP m n) hC) (Nat.cast_nonneg _)
        · exact mul_nonneg (abs_nonneg _) (add_nonneg (hP m n) hC)
        · positivity
      _ = _ := by ring
  have hgain : 0 ≤ (2 : ℝ) ^ (-ξ) := Real.rpow_nonneg (by norm_num) _
  have hD : H ^ D ≤ H ^ highOmegaLogExponent i k j :=
    pow_le_pow_right₀ hH (by dsimp [D, highOmegaLogExponent]; omega)
  have hE : H ^ E ≤ H ^ highOmegaLogExponent i k j :=
    pow_le_pow_right₀ hH (by dsimp [E, highOmegaLogExponent]; omega)
  calc
    _ ≤ ∑ n ∈ N, |betaHighOmega β ξ n| * ∑ m ∈ S, |α m| * (P m n + C) :=
      signedError_abs_le_product_majorant S N Q α (betaHighOmega β ξ) c a
    _ ≤ ∑ n ∈ N, ∑ m ∈ S, (2 : ℝ) ^ (-ξ) *
        ((fouvryTau (2 * k) n : ℝ) * fouvryTau i m *
          ((fouvryTau (j + 1) ((m : ℤ) * n - a).natAbs : ℝ) + C)) := by
      apply sum_le_sum
      intro n hn
      rw [mul_sum]
      exact sum_le_sum (fun m hm => hrow n hn m hm)
    _ = (2 : ℝ) ^ (-ξ) *
        ((∑ n ∈ N, ∑ m ∈ S, (fouvryTau (2 * k) n : ℝ) * fouvryTau i m *
          fouvryTau (j + 1) ((m : ℤ) * n - a).natAbs) +
          (∑ n ∈ N, (fouvryTau (2 * k) n : ℝ)) *
            (∑ m ∈ S, (fouvryTau i m : ℝ)) * C) := by
      simp only [mul_add, sum_add_distrib, mul_sum, sum_mul, mul_assoc]
      congr 1
      exact sum_comm
    _ ≤ (2 : ℝ) ^ (-ξ) * (5 * x * H ^ D + x * H ^ E) :=
      mul_le_mul_of_nonneg_left (add_le_add hshift hmain) hgain
    _ ≤ (2 : ℝ) ^ (-ξ) *
        (5 * x * H ^ highOmegaLogExponent i k j + x * H ^ highOmegaLogExponent i k j) := by
      gcongr
    _ = _ := by dsimp [H]; ring

theorem betaClean_highOmega_signedError_bound (i k j : ℕ)
    {U V x : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V) (hx : 1 ≤ x)
    (hUV : U * V ≤ x) (hUx : U ≤ x) (hVx : V ≤ x)
    (S N Q : Finset ℕ) (hS : S ⊆ Ioc 0 ⌊U⌋₊)
    (hN : N ⊆ Ioc 0 ⌊V⌋₊) (hQ : Q ⊆ Ioc 0 ⌊x⌋₊)
    (α β c : ℕ → ℝ)
    (hα : ∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ))
    (hβ : ∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ))
    (hc : ∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ))
    (a : ℤ) (ha : |(a : ℝ)| ≤ x) (ξ : ℝ) :
    |signedError S N Q α (betaHighOmega (betaClean β a) ξ) c a| ≤
      6 * (2 : ℝ) ^ (-ξ) * x *
        (1 + Real.log (2 * x)) ^ highOmegaLogExponent i k j :=
  highOmega_signedError_bound i k j hU hV hx hUV hUx hVx S N Q hS hN hQ
    α (betaClean β a) c hα (betaClean_abs_le_fouvryTau hβ a) hc a ha
    (fun _ _ hn => betaClean_nonzero_not_dvd hn) ξ

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryModulusHighOmegaError

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def modulusHighOmegaLogExponent (i k j : ℕ) : ℕ :=
  (i + k) ^ 2 + (2 * j + 1) ^ 2 + i + k + 4 * j

theorem modulusHighOmega_abs_le_rankin (j : ℕ) (Q : Finset ℕ) (c : ℕ → ℝ)
    (hc : ∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) (ξ : ℝ)
    (hω : ∀ q ∈ Q, c q ≠ 0 → ξ < (q.primeFactors.card : ℝ))
    {q : ℕ} (hq : q ∈ Q) :
    |c q| ≤ (2 : ℝ) ^ (-ξ) * fouvryTau (2 * j) q := by
  have he : betaHighOmega c ξ q = c q := by
    by_cases h : c q = 0
    · simp [betaHighOmega, h]
    · exact ite_eq_left (hω q hq h)
  rw [← he]
  exact abs_betaHighOmega_le_rankin j hc ξ hq

theorem sum_modulusHighOmega_modEq_abs_le (j : ℕ) (Q : Finset ℕ)
    (c : ℕ → ℝ) (hc : ∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ))
    (ξ : ℝ) (hω : ∀ q ∈ Q, c q ≠ 0 → ξ < (q.primeFactors.card : ℝ))
    (m n : ℕ) (a : ℤ) (hne : (m : ℤ) * n - a ≠ 0) :
    (∑ q ∈ Q, if Int.ModEq q ((m : ℤ) * n) a then |c q| else 0) ≤
      (2 : ℝ) ^ (-ξ) * fouvryTau (2 * j + 1) ((m : ℤ) * n - a).natAbs := by
  calc
    _ ≤ ∑ q ∈ Q, (2 : ℝ) ^ (-ξ) *
        (if Int.ModEq q ((m : ℤ) * n) a then |(fouvryTau (2 * j) q : ℝ)| else 0) := by
      apply sum_le_sum
      intro q hq
      split_ifs
      · simpa only [abs_of_nonneg (show (0 : ℝ) ≤ fouvryTau (2 * j) q from
          Nat.cast_nonneg _)] using
          modulusHighOmega_abs_le_rankin j Q c hc ξ hω hq
      · simp
    _ = (2 : ℝ) ^ (-ξ) * ∑ q ∈ Q,
        if Int.ModEq q ((m : ℤ) * n) a then |(fouvryTau (2 * j) q : ℝ)| else 0 :=
      (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_modEq_abs_le_fouvryTau (2 * j) Q
        (fun q => (fouvryTau (2 * j) q : ℝ)) (fun q _ => by simp) m n a hne)
      (Real.rpow_nonneg (by norm_num) _)

set_option maxHeartbeats 800000 in

theorem modulusHighOmega_signedError_bound (i k j : ℕ)
    {U V x : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V) (hx : 1 ≤ x)
    (hUV : U * V ≤ x) (hUx : U ≤ x) (hVx : V ≤ x)
    (S N Q : Finset ℕ) (hS : S ⊆ Ioc 0 ⌊U⌋₊)
    (hN : N ⊆ Ioc 0 ⌊V⌋₊) (hQ : Q ⊆ Ioc 0 ⌊x⌋₊)
    (α β c : ℕ → ℝ)
    (hα : ∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ))
    (hβ : ∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ))
    (hc : ∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ))
    (a : ℤ) (ha : |(a : ℝ)| ≤ x)
    (hclean : ∀ n ∈ N, β n ≠ 0 → ¬(n : ℤ) ∣ a)
    (ξ : ℝ) (hω : ∀ q ∈ Q, c q ≠ 0 → ξ < (q.primeFactors.card : ℝ)) :
    |signedError S N Q α β c a| ≤
      6 * (2 : ℝ) ^ (-ξ) * x *
        (1 + Real.log (2 * x)) ^ modulusHighOmegaLogExponent i k j := by
  let H : ℝ := 1 + Real.log (2 * x)
  let C : ℝ := ∑ q ∈ Q, |c q| / (q.totient : ℝ)
  let P : ℕ → ℕ → ℝ := fun m n =>
    ∑ q ∈ Q, if Int.ModEq q ((m : ℤ) * n) a then |c q| else 0
  let D : ℕ := (i + k) ^ 2 + (2 * j + 1) ^ 2
  let E : ℕ := i + k + 4 * j
  have hgain : 0 ≤ (2 : ℝ) ^ (-ξ) := Real.rpow_nonneg (by norm_num) _
  have hH : 1 ≤ H := by
    have := Real.log_nonneg (show 1 ≤ 2 * x by linarith)
    dsimp [H]
    linarith
  have hH0 : 0 ≤ H := by linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hP (m n : ℕ) : 0 ≤ P m n := by
    apply sum_nonneg
    intro q _
    split_ifs <;> positivity
  have hlog {y : ℝ} (hy : 1 ≤ y) (hyx : y ≤ x) : 1 + Real.log y ≤ H := by
    have := Real.log_le_log (show 0 < y by linarith) (show y ≤ 2 * x by linarith)
    dsimp [H]
    linarith
  have hprod : ∀ m ∈ S, ∀ n ∈ N, 0 < m * n ∧ m * n ≤ ⌊x⌋₊ := by
    intro m hm n hn
    obtain ⟨hm0, hmU⟩ := mem_Ioc.mp (hS hm)
    obtain ⟨hn0, hnV⟩ := mem_Ioc.mp (hN hn)
    refine ⟨Nat.mul_pos hm0 hn0, Nat.le_floor ?_⟩
    have hm' : (m : ℝ) ≤ U :=
      (by exact_mod_cast hmU : (m : ℝ) ≤ ⌊U⌋₊).trans (Nat.floor_le (by linarith))
    have hn' : (n : ℝ) ≤ V :=
      (by exact_mod_cast hnV : (n : ℝ) ≤ ⌊V⌋₊).trans (Nat.floor_le (by linarith))
    push_cast
    exact (mul_le_mul hm' hn' (Nat.cast_nonneg _) (by linarith)).trans hUV
  have hCbound : C ≤ (2 : ℝ) ^ (-ξ) * H ^ (4 * j) := by
    calc
      _ ≤ ∑ q ∈ Q, ((2 : ℝ) ^ (-ξ) * fouvryTau (2 * j) q) / q.totient :=
        sum_le_sum (fun q hq => div_le_div_of_nonneg_right
          (modulusHighOmega_abs_le_rankin j Q c hc ξ hω hq) (Nat.cast_nonneg _))
      _ = (2 : ℝ) ^ (-ξ) * ∑ q ∈ Q,
          (fouvryTau (2 * j) q : ℝ) / q.totient := by
        rw [mul_sum]
        apply sum_congr rfl
        intro q _
        ring
      _ ≤ (2 : ℝ) ^ (-ξ) * ∑ q ∈ Ioc 0 ⌊x⌋₊,
          (fouvryTau (2 * j) q : ℝ) / q.totient :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg hQ (fun _ _ _ => by positivity)) hgain
      _ ≤ (2 : ℝ) ^ (-ξ) * (1 + Real.log x) ^ (4 * j) :=
        mul_le_mul_of_nonneg_left
          (by simpa only [show 2 * (2 * j) = 4 * j by omega] using
            sum_fouvryTau_div_totient_le_real (2 * j) hx) hgain
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by have := Real.log_nonneg hx; linarith) (hlog hx le_rfl) _) hgain
  have hmassS : (∑ m ∈ S, (fouvryTau i m : ℝ)) ≤ U * H ^ i :=
    (highOmega_sum_tau_le i hU S hS).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by have := Real.log_nonneg hU; linarith) (hlog hU hUx) _)
        (by linarith))
  have hmassN : (∑ n ∈ N, (fouvryTau k n : ℝ)) ≤ V * H ^ k :=
    (highOmega_sum_tau_le k hV N hN).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by have := Real.log_nonneg hV; linarith) (hlog hV hVx) _)
        (by linarith))
  have hshift :
      (∑ n ∈ N, ∑ m ∈ S, (fouvryTau k n : ℝ) * fouvryTau i m *
        fouvryTau (2 * j + 1) ((m : ℤ) * n - a).natAbs) ≤ 5 * x * H ^ D := by
    calc
      _ = ∑ m ∈ S, ∑ n ∈ N, (fouvryTau i m : ℝ) * fouvryTau k n *
          fouvryTau (2 * j + 1) (((m * n : ℕ) : ℤ) - a).natAbs := by
        rw [sum_comm]
        apply sum_congr rfl
        intro m _
        apply sum_congr rfl
        intro n _
        push_cast
        ring
      _ ≤ ∑ t ∈ Ioc 0 ⌊x⌋₊, (fouvryTau (i + k) t : ℝ) *
          fouvryTau (2 * j + 1) ((t : ℤ) - a).natAbs :=
        highOmega_convolution_le i k S N ⌊x⌋₊ hprod
          (fun t => (fouvryTau (2 * j + 1) ((t : ℤ) - a).natAbs : ℝ))
          (fun _ => Nat.cast_nonneg _)
      _ ≤ _ := highOmega_shifted_tau_sum_le (i + k) (2 * j + 1) hx a ha
  have hmain : (∑ n ∈ N, (fouvryTau k n : ℝ)) *
      (∑ m ∈ S, (fouvryTau i m : ℝ)) * H ^ (4 * j) ≤ x * H ^ E := by
    calc
      _ ≤ (V * H ^ k) * (U * H ^ i) * H ^ (4 * j) := by gcongr
      _ = (U * V) * H ^ E := by dsimp [E]; simp only [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hUV (pow_nonneg hH0 _)
  have hrow (n : ℕ) (hn : n ∈ N) (m : ℕ) (hm : m ∈ S) :
      |β n| * (|α m| * (P m n + C)) ≤
        (2 : ℝ) ^ (-ξ) * ((fouvryTau k n : ℝ) * fouvryTau i m *
          ((fouvryTau (2 * j + 1) ((m : ℤ) * n - a).natAbs : ℝ) + H ^ (4 * j))) := by
    by_cases hb : β n = 0
    · rw [hb, abs_zero, zero_mul]
      positivity
    have hpbound : P m n ≤
        (2 : ℝ) ^ (-ξ) * fouvryTau (2 * j + 1) ((m : ℤ) * n - a).natAbs :=
      sum_modulusHighOmega_modEq_abs_le j Q c hc ξ hω m n a
        (mul_sub_ne_zero_of_not_dvd m n a (hclean n hn hb))
    calc
      _ ≤ (fouvryTau k n : ℝ) * ((fouvryTau i m : ℝ) *
          ((2 : ℝ) ^ (-ξ) * fouvryTau (2 * j + 1) ((m : ℤ) * n - a).natAbs +
            (2 : ℝ) ^ (-ξ) * H ^ (4 * j))) := by
        apply mul_le_mul (hβ n hn)
        · exact mul_le_mul (hα m hm) (add_le_add hpbound hCbound)
            (add_nonneg (hP m n) hC) (Nat.cast_nonneg _)
        · exact mul_nonneg (abs_nonneg _) (add_nonneg (hP m n) hC)
        · positivity
      _ = _ := by ring
  have hD : H ^ D ≤ H ^ modulusHighOmegaLogExponent i k j :=
    pow_le_pow_right₀ hH (by dsimp [D, modulusHighOmegaLogExponent]; omega)
  have hE : H ^ E ≤ H ^ modulusHighOmegaLogExponent i k j :=
    pow_le_pow_right₀ hH (by dsimp [E, modulusHighOmegaLogExponent]; omega)
  calc
    _ ≤ ∑ n ∈ N, |β n| * ∑ m ∈ S, |α m| * (P m n + C) :=
      signedError_abs_le_product_majorant S N Q α β c a
    _ ≤ ∑ n ∈ N, ∑ m ∈ S, (2 : ℝ) ^ (-ξ) *
        ((fouvryTau k n : ℝ) * fouvryTau i m *
          ((fouvryTau (2 * j + 1) ((m : ℤ) * n - a).natAbs : ℝ) + H ^ (4 * j))) := by
      apply sum_le_sum
      intro n hn
      rw [mul_sum]
      exact sum_le_sum (fun m hm => hrow n hn m hm)
    _ = (2 : ℝ) ^ (-ξ) *
        ((∑ n ∈ N, ∑ m ∈ S, (fouvryTau k n : ℝ) * fouvryTau i m *
          fouvryTau (2 * j + 1) ((m : ℤ) * n - a).natAbs) +
          (∑ n ∈ N, (fouvryTau k n : ℝ)) *
            (∑ m ∈ S, (fouvryTau i m : ℝ)) * H ^ (4 * j)) := by
      simp only [mul_add, sum_add_distrib, mul_sum, sum_mul, mul_assoc]
      congr 1
      exact sum_comm
    _ ≤ (2 : ℝ) ^ (-ξ) * (5 * x * H ^ D + x * H ^ E) :=
      mul_le_mul_of_nonneg_left (add_le_add hshift hmain) hgain
    _ ≤ (2 : ℝ) ^ (-ξ) *
        (5 * x * H ^ modulusHighOmegaLogExponent i k j +
          x * H ^ modulusHighOmegaLogExponent i k j) := by gcongr
    _ = _ := by dsimp [H]; ring

theorem betaClean_modulusHighOmega_signedError_bound (i k j : ℕ)
    {U V x : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V) (hx : 1 ≤ x)
    (hUV : U * V ≤ x) (hUx : U ≤ x) (hVx : V ≤ x)
    (S N Q : Finset ℕ) (hS : S ⊆ Ioc 0 ⌊U⌋₊)
    (hN : N ⊆ Ioc 0 ⌊V⌋₊) (hQ : Q ⊆ Ioc 0 ⌊x⌋₊)
    (α β c : ℕ → ℝ)
    (hα : ∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ))
    (hβ : ∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ))
    (hc : ∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ))
    (a : ℤ) (ha : |(a : ℝ)| ≤ x)
    (ξ : ℝ) (hω : ∀ q ∈ Q, c q ≠ 0 → ξ < (q.primeFactors.card : ℝ)) :
    |signedError S N Q α (betaClean β a) c a| ≤
      6 * (2 : ℝ) ^ (-ξ) * x *
        (1 + Real.log (2 * x)) ^ modulusHighOmegaLogExponent i k j :=
  modulusHighOmega_signedError_bound i k j hU hV hx hUV hUx hVx S N Q hS hN hQ
    α (betaClean β a) c hα (betaClean_abs_le_fouvryTau hβ a) hc a ha
    (fun _ _ hn => betaClean_nonzero_not_dvd hn) ξ hω

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKDivisor

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem wMaskedOriginal_abs_le_largeGCD_pair_mass_kscale (j : ℕ)
    {ε Cscale : ℝ} (hε : 0 < ε) (hCscale : 1 ≤ Cscale) :
    ∃ C : ℝ, 0 < C ∧ ∀ M T x : ℝ, 1 ≤ M → 1 ≤ T → 1 ≤ x → M*T ≤ x →
      ∀ N Q : Finset ℕ, N ⊆ Ioc 0 ⌊T⌋₊ →
      ∀ β c : ℕ → ℝ, (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      ∀ a : ℤ, |(a : ℝ)| ≤ Cscale*x → (∀ n ∈ N, β n ≠ 0 → ¬(n : ℤ) ∣ a) →
      ∀ (Y : ℝ) (P : WOriginalTuple → Prop),
        (∀ t ∈ wOriginalTuples N Q a, P t → Y < (t.2.1.gcd t.2.2 : ℝ)) →
      |wMaskedOriginal M N Q β c a P| ≤
        C*M*x^ε*∑ p ∈ largeGCDPairs N Y, |β p.1*β p.2| := by
  obtain ⟨D,hD,hbound⟩ := wMaskedOriginal_abs_le_largeGCD_pair_mass j hε
  refine ⟨D*Cscale^ε, by positivity, ?_⟩
  intro M T x hM hT hx hMT N Q hN β c hc a ha hsupport Y P hP
  have hxx : x ≤ Cscale*x := le_mul_of_one_le_left (by linarith) hCscale
  have hb := hbound M T (Cscale*x) hM hT (hx.trans hxx) (hMT.trans hxx)
    N Q hN β c hc a ha hsupport Y P hP
  rw [Real.mul_rpow (by linarith : 0 ≤ Cscale) (by linarith : 0 ≤ x)] at hb
  convert hb using 1
  ring

theorem kscale_log_cost {Cscale x : ℝ} (hC : 1 ≤ Cscale) (hx : 1 ≤ x) (p : ℕ) :
    (1+Real.log (2*Cscale*x))^p ≤
      (1+Real.log Cscale)^p*(1+Real.log (2*x))^p := by
  have hlogC := Real.log_nonneg hC
  have hlogx := Real.log_nonneg (show 1 ≤ 2*x by linarith)
  have he : Real.log (2*Cscale*x) = Real.log Cscale+Real.log (2*x) := by
    rw [show 2*Cscale*x=Cscale*(2*x) by ring,
      Real.log_mul (by linarith : Cscale ≠ 0) (by positivity : 2*x ≠ 0)]
  rw [he, ← mul_pow]
  apply pow_le_pow_left₀ (by linarith)
  nlinarith

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKLargeGCDOriginal

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem wMaskedOriginal_abs_le_largeGCD_kscale
    {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {ε Cscale : ℝ}
    (hε : 0 < ε) (hCscale : 1 ≤ Cscale) :
    ∃ C : ℝ, 0 < C ∧ ∀ M T Y x : ℝ,
      1 ≤ M → 1 ≤ T → 0 < Y → 1 ≤ x → M * T ≤ x →
      ∀ N Q : Finset ℕ, N ⊆ Ioc 0 ⌊T⌋₊ →
      ∀ β c : ℕ → ℝ, (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
        (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      ∀ a : ℤ, |(a : ℝ)| ≤ Cscale * x →
      (∀ n ∈ N, β n ≠ 0 → ¬(n : ℤ) ∣ a) →
      ∀ P : WOriginalTuple → Prop,
        (∀ t ∈ wOriginalTuples N Q a, P t → Y < (t.2.1.gcd t.2.2 : ℝ)) →
      |wMaskedOriginal M N Q β c a P| ≤ C * M * x ^ ε *
        (T ^ 2 * (1 + Real.log T) ^ (k ^ 2 - 1) *
          Real.sqrt ((1 + Real.log T) / Y)) := by
  obtain ⟨C, hC, hb⟩ := wMaskedOriginal_abs_le_largeGCD_pair_mass_kscale j hε hCscale
  refine ⟨C, hC, ?_⟩
  intro M T Y x hM hT hY hx hMT N Q hN β c hβ hc a ha hs P hP
  exact (hb M T x hM hT hx hMT N Q hN β c hc a ha hs Y P hP).trans
    (mul_le_mul_of_nonneg_left (sum_abs_largeGCDPairs_le hk hT hY N hN β hβ)
      (by positivity))

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKLargeGCDExclusion

noncomputable section

open Classical Finset Filter

open scoped Topology

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem wMaskedTruncated_abs_le_largeGCD_kscale
    {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) (l : ℕ)
    {ε Cscale : ℝ} (hε : 0 < ε) (hCscale : 1 ≤ Cscale) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ M T L Y Z x : ℝ,
      1 ≤ M → 1 ≤ T → 1 ≤ L → 0 < Y → 0 < Z → 1 ≤ x → M * T ≤ x →
      ∀ N Q : Finset ℕ, N ⊆ Ioc 0 ⌊T⌋₊ → Q ⊆ Ioc 0 ⌊L⌋₊ →
      ∀ β c : ℕ → ℝ, (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      ∀ a : ℤ, |(a : ℝ)| ≤ Cscale * x → (∀ n ∈ N, β n ≠ 0 → ¬(n : ℤ) ∣ a) →
      ∀ P : WOriginalTuple → Prop,
      (∀ t ∈ wOriginalTuples N Q a, P t → Y < (t.2.1.gcd t.2.2 : ℝ)) →
      |wMaskedTruncated M (wUniformCutoff M Z) N Q β c a P| ≤
        C * M * x ^ ε *
          (T ^ 2 * (1 + Real.log T) ^ (k ^ 2 - 1) *
            Real.sqrt ((1 + Real.log T) / Y)) +
        |M * dyadicCutoffMass| *
          (T ^ 2 * (1 + Real.log T) ^ (k ^ 2 - 1) *
            Real.sqrt ((1 + Real.log T) / Y)) *
          (1 + Real.log L) ^ (2 * j ^ 2 + 1) +
        D * ((L * (1 + Real.log L) ^ (j - 1)) ^ 2 *
          (T * (1 + Real.log T) ^ (k - 1)) ^ 2) / Z ^ l := by
  obtain ⟨C, hC, hOriginal⟩ := wMaskedOriginal_abs_le_largeGCD_kscale hk j hε hCscale
  obtain ⟨D, hD, hTail⟩ := wMaskedTail_uniformCutoff_fouvryTau l
  refine ⟨C, D, hC, hD, ?_⟩
  intro M T L Y Z x hM hT hL hY hZ hx hMT N Q hN hQ β c hβ hc a ha hs P hP
  have hM0 : 0 < M := by linarith
  have he := wMaskedOriginal_eq_zero_add_truncated_add_tail hM0
    (wUniformCutoff M Z) N Q β c a P
    (fun q hq ↦ (mem_Ioc.mp (hQ hq)).1.ne')
  have ht : wMaskedTruncated M (wUniformCutoff M Z) N Q β c a P =
      (wMaskedOriginal M N Q β c a P - wMaskedZeroMode M N Q β c a P) -
        wMaskedTail M (wUniformCutoff M Z) N Q β c a P := by linarith
  rw [ht]
  calc
    _ ≤ |wMaskedOriginal M N Q β c a P - wMaskedZeroMode M N Q β c a P| +
        |wMaskedTail M (wUniformCutoff M Z) N Q β c a P| := abs_sub _ _
    _ ≤ |wMaskedOriginal M N Q β c a P| + |wMaskedZeroMode M N Q β c a P| +
        |wMaskedTail M (wUniformCutoff M Z) N Q β c a P| := by
      exact add_le_add (abs_sub _ _) le_rfl
    _ ≤ _ := add_le_add
      (add_le_add (hOriginal M T Y x hM hT hY hx hMT N Q hN β c hβ hc a ha hs P hP)
        (wMaskedZeroMode_abs_le_largeGCD hk j hT hL hY M N Q hN hQ β c hβ hc a P hP))
      (hTail M Z hM0 hZ k j hk hj T L hT hL N Q hN hQ β c hβ hc a P)

private theorem wu1495_eventually_log_mul_rpow_le (K : ℝ) (hK : 0 ≤ K) (n : ℕ)
    {b d : ℝ} (hbd : b < d) :
    ∀ᶠ x : ℝ in atTop, K * (1 + Real.log x) ^ n * x ^ b ≤ x ^ d := by
  have hb := ((isLittleO_log_rpow_rpow_atTop (n : ℝ)
    (sub_pos.mpr hbd)).const_mul_left (K * 2 ^ n)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hb, eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with x hx hx1 hlog
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := by linarith
  have hb' : K * 2 ^ n * Real.log x ^ n ≤ x ^ (d - b) := by
    simpa only [Real.rpow_natCast, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (by positivity : 0 ≤ K * 2 ^ n * Real.log x ^ n),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _)] using hx
  calc
    _ ≤ K * (2 * Real.log x) ^ n * x ^ b := by
      gcongr
      linarith
    _ = (K * 2 ^ n * Real.log x ^ n) * x ^ b := by rw [mul_pow]; ring
    _ ≤ x ^ (d - b) * x ^ b :=
      mul_le_mul_of_nonneg_right hb' (Real.rpow_nonneg hx0.le _)
    _ = x ^ d := by rw [← Real.rpow_add hx0]; congr 1; ring

private theorem wu1495_sqrt_log_div_rpow_le {x T η : ℝ}
    (hx : 1 ≤ x) (hT : 1 ≤ T) (hTx : T ≤ x) :
    Real.sqrt ((1 + Real.log T) / x ^ η) ≤
      (1 + Real.log x) * x ^ (-η / 2) := by
  have hx0 : 0 < x := by linarith
  have hH : 1 ≤ 1 + Real.log x := by have := Real.log_nonneg hx; linarith
  have hHT : 1 + Real.log T ≤ 1 + Real.log x := by
    have := Real.log_le_log (by linarith : 0 < T) hTx
    linarith
  have hs : Real.sqrt (1 + Real.log T) ≤ 1 + Real.log x := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by linarith, ?_⟩
    nlinarith
  have hp : Real.sqrt (x ^ η) = x ^ (η / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
    congr 1
    ring
  rw [Real.sqrt_div (by have := Real.log_nonneg hT; positivity), hp]
  calc
    _ ≤ (1 + Real.log x) / x ^ (η / 2) :=
      div_le_div_of_nonneg_right hs (Real.rpow_nonneg hx0.le _)
    _ = _ := by rw [div_eq_mul_inv, ← Real.rpow_neg hx0.le]; congr 2; ring

theorem eventually_wMaskedTruncated_largeGCD_power_saving_kscale
    {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) {η Cscale : ℝ} (hη : 0 < η) (hCscale : 1 ≤ Cscale) :
    ∀ᶠ x : ℝ in atTop, ∀ M T : ℝ,
      1 ≤ M → 1 ≤ T → M * T ≤ x →
      ∀ N Q : Finset ℕ, N ⊆ Ioc 0 ⌊T⌋₊ → Q ⊆ Ioc 0 ⌊x⌋₊ →
      ∀ β c : ℕ → ℝ, (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      ∀ a : ℤ, |(a : ℝ)| ≤ Cscale * x → (∀ n ∈ N, β n ≠ 0 → ¬(n : ℤ) ∣ a) →
      ∀ P : WOriginalTuple → Prop,
      (∀ t ∈ wOriginalTuples N Q a, P t → x ^ η < (t.2.1.gcd t.2.2 : ℝ)) →
      |wMaskedTruncated M (wUniformCutoff M (x ^ η)) N Q β c a P| ≤
        3 * M * T ^ 2 * x ^ (-η / 8) := by
  obtain ⟨l, hl⟩ := exists_nat_gt ((2 + η) / η)
  have hl' : 2 + η < η * (l : ℝ) := by
    have := (div_lt_iff₀ hη).mp hl
    nlinarith
  obtain ⟨C, D, hC, hD, hb⟩ :=
    wMaskedTruncated_abs_le_largeGCD_kscale hk hj l (show 0 < η / 8 by linarith) hCscale
  let p := k ^ 2 - 1
  let s := 2 * j ^ 2 + 1
  let v := 2 * (j - 1) + 2 * (k - 1)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    wu1495_eventually_log_mul_rpow_le C hC.le (p + 1)
      (show η / 8 - η / 2 < -η / 8 by linarith),
    wu1495_eventually_log_mul_rpow_le |dyadicCutoffMass| (abs_nonneg _) (p + 1 + s)
      (show -η / 2 < -η / 8 by linarith),
    wu1495_eventually_log_mul_rpow_le D hD.le v
      (show 2 - η * (l : ℝ) < -η / 8 by linarith)] with x hx hOrig hZero hTail
  intro M T hM hT hMT N Q hN hQ β c hβ hc a ha hs P hP
  have hx0 : 0 < x := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hTx : T ≤ x := (le_mul_of_one_le_left hT0 hM).trans hMT
  have hlogT := Real.log_nonneg hT
  have hlogx := Real.log_nonneg hx
  let H := 1 + Real.log x
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hHT : 1 + Real.log T ≤ H := by
    have := Real.log_le_log (by linarith : 0 < T) hTx
    dsimp [H]
    linarith
  have hSqrt := wu1495_sqrt_log_div_rpow_le (η := η) hx hT hTx
  have hOrig' : C * M * x ^ (η / 8) *
      (T ^ 2 * (1 + Real.log T) ^ p * Real.sqrt ((1 + Real.log T) / x ^ η)) ≤
        M * T ^ 2 * x ^ (-η / 8) := by
    calc
      _ ≤ C * M * x ^ (η / 8) * (T ^ 2 * H ^ p * (H * x ^ (-η / 2))) := by
        gcongr
      _ = M * T ^ 2 * (C * H ^ (p + 1) * x ^ (η / 8 - η / 2)) := by
        rw [Real.rpow_sub hx0, show -η / 2 = -(η / 2) by ring, Real.rpow_neg hx0.le]
        simp only [pow_succ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hOrig (by positivity)
  have hZero' : |M * dyadicCutoffMass| *
      (T ^ 2 * (1 + Real.log T) ^ p * Real.sqrt ((1 + Real.log T) / x ^ η)) *
        H ^ s ≤ M * T ^ 2 * x ^ (-η / 8) := by
    rw [abs_mul, abs_of_nonneg hM0]
    calc
      _ ≤ M * |dyadicCutoffMass| *
          (T ^ 2 * H ^ p * (H * x ^ (-η / 2))) * H ^ s := by gcongr
      _ = M * T ^ 2 * (|dyadicCutoffMass| * H ^ (p + 1 + s) * x ^ (-η / 2)) := by
        simp only [pow_add, pow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hZero (by positivity)
  have hTail' : D * ((x * H ^ (j - 1)) ^ 2 *
      (T * (1 + Real.log T) ^ (k - 1)) ^ 2) / (x ^ η) ^ l ≤
        M * T ^ 2 * x ^ (-η / 8) := by
    calc
      _ ≤ D * ((x * H ^ (j - 1)) ^ 2 * (T * H ^ (k - 1)) ^ 2) /
          (x ^ η) ^ l := by gcongr
      _ = T ^ 2 * (D * H ^ v * x ^ (2 - η * (l : ℝ))) := by
        rw [Real.rpow_sub hx0, Real.rpow_mul_natCast hx0.le, Real.rpow_two]
        have hv : v = (j - 1) * 2 + (k - 1) * 2 := by dsimp [v]; omega
        rw [hv]
        simp only [pow_add, pow_mul, mul_pow]
        ring
      _ ≤ T ^ 2 * x ^ (-η / 8) :=
        mul_le_mul_of_nonneg_left hTail (sq_nonneg _)
      _ ≤ _ := by
        simpa only [one_mul, mul_assoc] using
          mul_le_mul_of_nonneg_right hM
            (show 0 ≤ T ^ 2 * x ^ (-η / 8) by positivity)
  have h := hb M T x (x ^ η) (x ^ η) x hM hT hx
    (Real.rpow_pos_of_pos hx0 _) (Real.rpow_pos_of_pos hx0 _) hx hMT
    N Q hN hQ β c hβ hc a ha hs P hP
  calc
    _ ≤ _ := h
    _ ≤ 3 * M * T ^ 2 * x ^ (-η / 8) := by
      dsimp [p, s, H] at hOrig' hZero' hTail'
      linarith

theorem wMaskedTruncated_largeGCD_alpha_log_payment_kscale
    {i k j : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k) (hj : 1 ≤ j)
    (A : ℕ) {η Cscale : ℝ} (hη : 0 < η) (hCscale : 1 ≤ Cscale) :
    ∀ᶠ x : ℝ in atTop, ∀ M T : ℝ,
      1 ≤ M → 1 ≤ T → M * T ≤ x →
      ∀ S N Q : Finset ℕ,
      (∀ m ∈ S, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
      N ⊆ Ioc 0 ⌊T⌋₊ → Q ⊆ Ioc 0 ⌊x⌋₊ →
      ∀ α β c : ℕ → ℝ,
      (∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ)) →
      (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      ∀ a : ℤ, |(a : ℝ)| ≤ Cscale * x → (∀ n ∈ N, β n ≠ 0 → ¬(n : ℤ) ∣ a) →
      ∀ P : WOriginalTuple → Prop,
      (∀ t ∈ wOriginalTuples N Q a, P t → x ^ η < (t.2.1.gcd t.2.2 : ℝ)) →
      (∑ m ∈ S, α m ^ 2) *
        |wMaskedTruncated M (wUniformCutoff M (x ^ η)) N Q β c a P| ≤
          x ^ 2 / Real.log x ^ A := by
  let u := i ^ 2 - 1
  let K : ℝ := 6 * 2 ^ u
  filter_upwards [eventually_wMaskedTruncated_largeGCD_power_saving_kscale hk hj hη hCscale,
    wu1495_eventually_log_mul_rpow_le K (by dsimp [K]; positivity) (u + A)
      (show -η / 8 < 0 by linarith),
    eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with x hW hb hx hlog
  intro M T hM hT hMT S N Q hS hN hQ α β c hα hβ hc a ha hs P hP
  have hx0 : 0 < x := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hlog0 : 0 < Real.log x := by linarith
  have hMx : M ≤ x := (le_mul_of_one_le_right hM0 hT).trans hMT
  let H := 1 + Real.log x
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hHM : 1 + Real.log (2 * M) ≤ 2 * H := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : M ≠ 0)]
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
    have := Real.log_le_log (by linarith : 0 < M) hMx
    dsimp [H]
    linarith
  have hAlpha : (∑ m ∈ S, α m ^ 2) ≤ 2 * M * (2 * H) ^ u := by
    apply (sum_alpha_sq_dyadic_le hi hM S hS α hα).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀
      (by have := Real.log_nonneg (show 1 ≤ 2 * M by linarith); positivity) hHM _
  have hTrunc := hW M T hM hT hMT N Q hN hQ β c hβ hc a ha hs P hP
  have hb' : K * H ^ (u + A) * x ^ (-η / 8) ≤ 1 := by
    simpa only [Real.rpow_zero] using hb
  have hlogH : Real.log x ^ A ≤ H ^ A :=
    pow_le_pow_left₀ hlog0.le (by dsimp [H]; linarith) _
  apply (le_div_iff₀ (pow_pos hlog0 A)).mpr
  calc
    _ ≤ (2 * M * (2 * H) ^ u) *
        (3 * M * T ^ 2 * x ^ (-η / 8)) * H ^ A := by
      exact mul_le_mul (mul_le_mul hAlpha hTrunc (abs_nonneg _) (by positivity))
        hlogH (by positivity) (by positivity)
    _ = (M * T) ^ 2 * (K * H ^ (u + A) * x ^ (-η / 8)) := by
      dsimp [K]
      simp only [mul_pow, pow_add]
      ring
    _ ≤ x ^ 2 * 1 :=
      mul_le_mul (pow_le_pow_left₀ (mul_nonneg hM0 hT0) hMT 2) hb'
        (by positivity) (sq_nonneg _)
    _ = _ := mul_one _

theorem wMaskedTruncated_largeGCD_alpha_real_log_payment_kscale
    {i k j : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k) (hj : 1 ≤ j)
    (A : ℝ) {η Cscale : ℝ} (hη : 0 < η) (hCscale : 1 ≤ Cscale) :
    ∀ᶠ x : ℝ in atTop, ∀ M T : ℝ,
      1 ≤ M → 1 ≤ T → M * T ≤ x →
      ∀ S N Q : Finset ℕ,
      (∀ m ∈ S, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
      N ⊆ Ioc 0 ⌊T⌋₊ → Q ⊆ Ioc 0 ⌊x⌋₊ →
      ∀ α β c : ℕ → ℝ,
      (∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ)) →
      (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      ∀ a : ℤ, |(a : ℝ)| ≤ Cscale * x → (∀ n ∈ N, β n ≠ 0 → ¬(n : ℤ) ∣ a) →
      ∀ P : WOriginalTuple → Prop,
      (∀ t ∈ wOriginalTuples N Q a, P t → x ^ η < (t.2.1.gcd t.2.2 : ℝ)) →
      (∑ m ∈ S, α m ^ 2) *
        |wMaskedTruncated M (wUniformCutoff M (x ^ η)) N Q β c a P| ≤
          x ^ 2 / (Real.log x) ^ A := by
  filter_upwards [wMaskedTruncated_largeGCD_alpha_log_payment_kscale hi hk hj ⌈A⌉₊ hη hCscale,
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with x hp hlog
  intro M T hM hT hMT S N Q hS hN hQ α β c hα hβ hc a ha hs P hP
  apply (hp M T hM hT hMT S N Q hS hN hQ α β c hα hβ hc a ha hs P hP).trans
  apply div_le_div_of_nonneg_left (sq_nonneg x)
    (Real.rpow_pos_of_pos (by linarith : 0 < Real.log x) A)
  simpa only [Real.rpow_natCast] using
    Real.rpow_le_rpow_of_exponent_le hlog (Nat.le_ceil A)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHighOmegaPayment

noncomputable section

open Classical Finset Filter

open scoped Topology

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def highOmegaCutoff (x : ℝ) : ℝ := Real.log x ^ (1 / 5 : ℝ)

theorem highOmega_eventually_log_payment (K : ℝ) (hK : 0 ≤ K) (B A : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      K * (2 : ℝ) ^ (-highOmegaCutoff x) * (1 + Real.log (2 * x)) ^ B ≤
        1 / Real.log x ^ A := by
  let C : ℝ := 2 + Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; linarith
  have hsmall := ((isLittleO_pow_exp_pos_mul_atTop (5 * (A + B)) hlog2).const_mul_left
    (K * C ^ B)).bound (show (0 : ℝ) < 1 by norm_num)
  have ht : Tendsto highOmegaCutoff atTop atTop :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 5 by norm_num)).comp Real.tendsto_log_atTop
  filter_upwards [ht.eventually hsmall, eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with x hb hx hlog
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < Real.log x := by linarith
  have hpower : highOmegaCutoff x ^ (5 * (A + B)) = Real.log x ^ (A + B) := by
    dsimp [highOmegaCutoff]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl0.le]
    have he : (1 / 5 : ℝ) * ((5 * (A + B) : ℕ) : ℝ) = ((A + B : ℕ) : ℝ) := by
      push_cast
      ring
    rw [he, Real.rpow_natCast]
  have hb' : K * C ^ B * Real.log x ^ (A + B) ≤ (2 : ℝ) ^ highOmegaCutoff x := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply (le_abs_self _).trans
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul, hpower] using hb
  have hH : 0 ≤ 1 + Real.log (2 * x) := by
    have := Real.log_nonneg (show 1 ≤ 2 * x by linarith)
    linarith
  have hHle : 1 + Real.log (2 * x) ≤ C * Real.log x := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx0.ne']
    dsimp [C]
    nlinarith
  have htotal : K * (1 + Real.log (2 * x)) ^ B * Real.log x ^ A ≤
      (2 : ℝ) ^ highOmegaCutoff x := by
    calc
      _ ≤ K * (C * Real.log x) ^ B * Real.log x ^ A := by gcongr
      _ = K * C ^ B * Real.log x ^ (A + B) := by rw [mul_pow, pow_add]; ring
      _ ≤ _ := hb'
  apply (le_div_iff₀ (pow_pos hl0 A)).mpr
  calc
    _ = (2 : ℝ) ^ (-highOmegaCutoff x) *
        (K * (1 + Real.log (2 * x)) ^ B * Real.log x ^ A) := by ring
    _ ≤ (2 : ℝ) ^ (-highOmegaCutoff x) * (2 : ℝ) ^ highOmegaCutoff x :=
      mul_le_mul_of_nonneg_left htotal (Real.rpow_nonneg (by norm_num) _)
    _ = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      simp

theorem signedError_eq_lowOmega_add_highOmega
    (S N Q : Finset ℕ) (α β c : ℕ → ℝ) (a : ℤ) (ξ : ℝ) :
    signedError S N Q α β c a =
      signedError S N Q α (betaLowOmega β ξ) c a +
        signedError S N Q α (betaHighOmega β ξ) c a := by
  conv_lhs => arg 5; ext n; rw [beta_eq_lowOmega_add_highOmega β ξ n]
  exact signedError_add_beta S N Q α _ _ c a

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHighOmegaSW

noncomputable section

open Classical Finset Filter

open scoped Topology

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem highOmega_uniform_bound (K : ℝ) (hK : 0 ≤ K) (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      K * (2 : ℝ) ^ (-highOmegaCutoff x) * (1 + Real.log (2 * x)) ^ B ≤ C := by
  obtain ⟨X₀, hX₀⟩ := (highOmega_eventually_log_payment K hK B 0).exists_forall_of_atTop
  let X := max X₀ 2
  have hX : 2 ≤ X := le_max_right _ _
  have hH : 0 ≤ 1 + Real.log (2 * X) := by
    have := Real.log_nonneg (show 1 ≤ 2 * X by linarith)
    linarith
  refine ⟨1 + K * (1 + Real.log (2 * X)) ^ B, by positivity, fun x hx => ?_⟩
  by_cases hlarge : X₀ ≤ x
  · have hb := hX₀ x hlarge
    simp only [pow_zero, div_one] at hb
    exact hb.trans (le_add_of_nonneg_right (mul_nonneg hK (pow_nonneg hH _)))
  · have hxX : x ≤ X := (le_of_not_ge hlarge).trans (le_max_left _ _)
    have hcut : 0 ≤ highOmegaCutoff x :=
      Real.rpow_nonneg (Real.log_nonneg hx) _
    have hpow : (2 : ℝ) ^ (-highOmegaCutoff x) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
        (show -highOmegaCutoff x ≤ 0 by linarith)
    have hlog : 1 + Real.log (2 * x) ≤ 1 + Real.log (2 * X) := by
      gcongr
    have hlog0 : 0 ≤ 1 + Real.log (2 * x) := by
      have := Real.log_nonneg (show 1 ≤ 2 * x by linarith)
      linarith
    calc
      _ ≤ K * 1 * (1 + Real.log (2 * X)) ^ B := by gcongr
      _ ≤ _ := by nlinarith

theorem sum_abs_betaHighOmega_uniform_log_payment (k B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x T : ℝ, 1 ≤ T → T ≤ x →
      ∀ N : Finset ℕ, N ⊆ Ioc 0 ⌊2 * T⌋₊ → ∀ β : ℕ → ℝ,
      (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∑ n ∈ N, |betaHighOmega β (highOmegaCutoff x) n|) ≤
        C * T / Real.log (2 * T) ^ B := by
  obtain ⟨C, hC, hb⟩ := highOmega_uniform_bound 2 (by norm_num) (2 * k + B)
  refine ⟨C, hC, fun x T hT hTx N hN β hβ => ?_⟩
  have hx : 1 ≤ x := hT.trans hTx
  have hlog0 : 0 < Real.log (2 * T) := Real.log_pos (by linarith)
  have hH0 : 0 ≤ 1 + Real.log (2 * T) := by linarith
  have hHle : 1 + Real.log (2 * T) ≤ 1 + Real.log (2 * x) := by
    gcongr
  have hm := sum_abs_betaHighOmega_le k (by linarith : 1 ≤ 2 * T) N hN β hβ
    (highOmegaCutoff x)
  apply (le_div_iff₀ (pow_pos hlog0 B)).mpr
  calc
    _ ≤ ((2 : ℝ) ^ (-highOmegaCutoff x) * (2 * T) *
        (1 + Real.log (2 * T)) ^ (2 * k)) * (1 + Real.log (2 * T)) ^ B := by
      gcongr
      linarith
    _ = T * (2 * (2 : ℝ) ^ (-highOmegaCutoff x) *
        (1 + Real.log (2 * T)) ^ (2 * k + B)) := by rw [pow_add]; ring
    _ ≤ T * (2 * (2 : ℝ) ^ (-highOmegaCutoff x) *
        (1 + Real.log (2 * x)) ^ (2 * k + B)) := by gcongr
    _ ≤ T * C := mul_le_mul_of_nonneg_left (hb x hx) (by linarith)
    _ = _ := mul_comm _ _

theorem betaLowOmega_AP_abs_le (N : Finset ℕ) (β : ℕ → ℝ) (ξ : ℝ)
    {d : ℕ} (hd : 0 < d) (h b : ℕ) :
    |betaCoprimeAPDiscrepancy N (betaLowOmega β ξ) d h b| ≤
      |betaCoprimeAPDiscrepancy N β d h b| +
        2 * ∑ n ∈ N, |betaHighOmega β ξ n| := by
  have he : betaCoprimeAPDiscrepancy N β d h b =
      betaCoprimeAPDiscrepancy N (betaLowOmega β ξ) d h b +
        betaCoprimeAPDiscrepancy N (betaHighOmega β ξ) d h b := by
    conv_lhs => arg 2; ext n; rw [beta_eq_lowOmega_add_highOmega β ξ n]
    exact betaCoprimeAPDiscrepancy_add N _ _ d h b
  have he' : betaCoprimeAPDiscrepancy N (betaLowOmega β ξ) d h b =
      betaCoprimeAPDiscrepancy N β d h b -
        betaCoprimeAPDiscrepancy N (betaHighOmega β ξ) d h b := by linarith
  rw [he']
  exact (abs_sub _ _).trans (add_le_add le_rfl
    (betaCoprimeAPDiscrepancy_abs_le_twice_mass N (betaHighOmega β ξ) hd h b))

theorem BetaCoprimeSWFamily.betaLowOmega_uniform
    {ι : Type*} {κ k : ℕ} {T : ι → ℝ}
    {N : ι → Finset ℕ} {β : ι → ℕ → ℝ}
    (hSW : BetaCoprimeSWFamily κ T N β)
    (hT : ∀ z, 1 ≤ T z)
    (hN : ∀ z, N z ⊆ Ioc 0 ⌊2 * T z⌋₊)
    (hβ : ∀ z, ∀ n ∈ N z, |β z n| ≤ (fouvryTau k n : ℝ)) :
    ∀ B : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ z : ι, ∀ x : ℝ, T z ≤ x →
      ∀ d h : ℕ, 0 < d → 0 < h → ∀ b : ℕ, b.Coprime d →
        |betaCoprimeAPDiscrepancy (N z) (betaLowOmega (β z) (highOmegaCutoff x)) d h b| ≤
          C * T z * (fouvryTau (κ + 1) h : ℝ) / Real.log (2 * T z) ^ B := by
  intro B
  obtain ⟨C, hC, hAP⟩ := hSW B
  obtain ⟨D, hD, hmass⟩ := sum_abs_betaHighOmega_uniform_log_payment k B
  refine ⟨C + 2 * D, by positivity, ?_⟩
  intro z x hTx d h hd hh b hb
  have hlog : 0 < Real.log (2 * T z) ^ B :=
    pow_pos (Real.log_pos (by have := hT z; linarith)) B
  have htau : (fouvryTau κ h : ℝ) ≤ (fouvryTau (κ + 1) h : ℝ) := by
    exact_mod_cast fouvryTau_le_succ κ h
  have htau1 : (1 : ℝ) ≤ (fouvryTau (κ + 1) h : ℝ) := by
    exact_mod_cast one_le_fouvryTau_succ κ hh.ne'
  have hAP' : |betaCoprimeAPDiscrepancy (N z) (β z) d h b| ≤
      C * T z * (fouvryTau (κ + 1) h : ℝ) / Real.log (2 * T z) ^ B := by
    apply (hAP z d h hd hh b hb).trans
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left htau (by have := hT z; positivity)) hlog.le
  have hmass' := hmass x (T z) (hT z) hTx (N z) (hN z) (β z) (hβ z)
  calc
    _ ≤ |betaCoprimeAPDiscrepancy (N z) (β z) d h b| +
        2 * ∑ n ∈ N z, |betaHighOmega (β z) (highOmegaCutoff x) n| :=
      betaLowOmega_AP_abs_le (N z) (β z) (highOmegaCutoff x) hd h b
    _ ≤ C * T z * (fouvryTau (κ + 1) h : ℝ) / Real.log (2 * T z) ^ B +
        2 * (D * T z / Real.log (2 * T z) ^ B) := by gcongr
    _ ≤ C * T z * (fouvryTau (κ + 1) h : ℝ) / Real.log (2 * T z) ^ B +
        2 * (D * T z * (fouvryTau (κ + 1) h : ℝ) / Real.log (2 * T z) ^ B) := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
      apply div_le_div_of_nonneg_right _ hlog.le
      exact le_mul_of_one_le_right (by have := hT z; positivity) htau1
    _ = _ := by ring

structure BetaLowOmegaIndex {ι : Type*} (T : ι → ℝ) where
  index : ι
  scale : ℝ
  T_le_scale : T index ≤ scale

theorem BetaCoprimeSWFamily.betaLowOmega
    {ι : Type*} {κ k : ℕ} {T : ι → ℝ}
    {N : ι → Finset ℕ} {β : ι → ℕ → ℝ}
    (hSW : BetaCoprimeSWFamily κ T N β)
    (hT : ∀ z, 1 ≤ T z)
    (hN : ∀ z, N z ⊆ Ioc 0 ⌊2 * T z⌋₊)
    (hβ : ∀ z, ∀ n ∈ N z, |β z n| ≤ (fouvryTau k n : ℝ)) :
    BetaCoprimeSWFamily (κ + 1)
      (fun z : BetaLowOmegaIndex T => T z.index)
      (fun z : BetaLowOmegaIndex T => N z.index)
      (fun z : BetaLowOmegaIndex T => betaLowOmega (β z.index) (highOmegaCutoff z.scale)) := by
  intro B
  obtain ⟨C, hC, hb⟩ := hSW.betaLowOmega_uniform hT hN hβ B
  exact ⟨C, hC, fun z => hb z.index z.scale z.T_le_scale⟩

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryBetaCleanPayment

noncomputable section

open Classical Finset Filter

open scoped Topology

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem betaPayment_eventually_log_mul_rpow_le (K : ℝ) (hK : 0 ≤ K) (B : ℕ)
    {b d : ℝ} (hbd : b < d) :
    ∀ᶠ x : ℝ in atTop, K * (1 + Real.log x) ^ B * x ^ b ≤ x ^ d := by
  have hb := ((isLittleO_log_rpow_rpow_atTop (B : ℝ)
    (sub_pos.mpr hbd)).const_mul_left (K * 2 ^ B)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hb, eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with x hx hx1 hlog
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := by linarith
  have hb' : K * 2 ^ B * Real.log x ^ B ≤ x ^ (d - b) := by
    simpa only [Real.rpow_natCast, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (by positivity : 0 ≤ K * 2 ^ B * Real.log x ^ B),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _)] using hx
  calc
    _ ≤ K * (2 * Real.log x) ^ B * x ^ b := by
      gcongr
      linarith
    _ = (K * 2 ^ B * Real.log x ^ B) * x ^ b := by rw [mul_pow]; ring
    _ ≤ x ^ (d - b) * x ^ b :=
      mul_le_mul_of_nonneg_right hb' (Real.rpow_nonneg hx0.le _)
    _ = x ^ d := by rw [← Real.rpow_add hx0]; congr 1; ring

theorem betaPayment_eventually_tau_le (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, 0 < n → (n : ℝ) ≤ 2 * x →
      (fouvryTau k n : ℝ) ≤ x ^ δ := by
  obtain ⟨C, hC, hbound⟩ :=
    fouvryTau_le_const_rpow (k := k + 1) (by omega)
      (show 0 < δ / 2 by linarith)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (show 0 < δ / 2 by linarith)).eventually_ge_atTop
      (C * (2 : ℝ) ^ (δ / 2))] with x hx hconst
  intro n hn hnx
  have hx0 : 0 < x := by linarith
  calc
    _ ≤ (fouvryTau (k + 1) n : ℝ) := by exact_mod_cast fouvryTau_le_succ k n
    _ ≤ C * (n : ℝ) ^ (δ / 2) := hbound n hn
    _ ≤ C * (2 * x) ^ (δ / 2) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hnx (by linarith)) hC.le
    _ = (C * (2 : ℝ) ^ (δ / 2)) * x ^ (δ / 2) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx0.le, mul_assoc]
    _ ≤ x ^ (δ / 2) * x ^ (δ / 2) :=
      mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hx0.le _)
    _ = x ^ δ := by rw [← Real.rpow_add hx0]; congr 1; ring

theorem betaPayment_card_dyadic_le {M : ℝ} (hM : 1 ≤ M) (S : Finset ℕ)
    (hS : ∀ m ∈ S, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) :
    (S.card : ℝ) ≤ 2 * M := by
  have hsub : S ⊆ Ioc 0 ⌊2 * M⌋₊ := by
    intro m hm
    apply mem_Ioc.mpr
    refine ⟨?_, Nat.le_floor (hS m hm).2⟩
    have : (0 : ℝ) < m := by have := (hS m hm).1; linarith
    exact_mod_cast this
  have hcard := card_le_card hsub
  simp only [Nat.card_Ioc, Nat.sub_zero] at hcard
  exact (show (S.card : ℝ) ≤ (⌊2 * M⌋₊ : ℝ) by exact_mod_cast hcard).trans
    (Nat.floor_le (by linarith))

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryBetaCleanTail

noncomputable section

open Classical Finset Filter

open scoped Topology

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem smoothWNonzeroMode_sub_truncated_eq_full_tail
    (M : ℝ) (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) :
    smoothWNonzeroMode M N Q β c a - truncatedWNonzeroMode M H N Q β c a =
      wMaskedTail M H N Q β c a (fun _ ↦ True) := by
  simp only [smoothWNonzeroMode, truncatedWNonzeroMode, wMaskedTail,
    wMaskedTuples, filter_true, wOriginalTuples, sum_filter, sum_product,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro n₁ _
  apply sum_congr rfl
  intro n₂ _
  by_cases hc : WCompatible q r n₁ n₂
  · simp only [ite_eq_left hc, wTupleCoefficient, Complex.sub_re]
    ring
  · simp only [ite_eq_right hc, sub_self]

theorem wMaskedTail_uniformCutoff_alpha_log_payment
    (i k j A : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ M : ℝ, 0 < M →
      ∀ S N Q : Finset ℕ,
      S ⊆ Ioc 0 ⌊x⌋₊ → N ⊆ Ioc 0 ⌊x⌋₊ → Q ⊆ Ioc 0 ⌊x⌋₊ →
      ∀ α β c : ℕ → ℝ,
      (∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ)) →
      (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      ∀ a : ℤ, ∀ P : WOriginalTuple → Prop,
      (∑ m ∈ S, α m ^ 2) *
        |wMaskedTail M (wUniformCutoff M (x ^ η)) N Q β c a P| ≤
          x ^ 2 / Real.log x ^ A := by
  obtain ⟨l, hl⟩ := exists_nat_gt (6 / η)
  have hlη : 6 < η * (l : ℝ) := by
    have := (div_lt_iff₀ hη).mp hl
    nlinarith
  obtain ⟨C, hC, htail⟩ := wMaskedTail_uniformCutoff_fouvryTau l
  let D : ℕ := (i + 1) ^ 2 - 1 + 2 * j + 2 * k
  have hlogpay := betaPayment_eventually_log_mul_rpow_le C hC.le (D + A)
    (b := 0) (d := 1) (by norm_num)
  filter_upwards [hlogpay, eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with x hpay hx hlog
  intro M hM S N Q hS hN hQ α β c hα hβ hc a P
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 < Real.log x := by linarith
  have hbase : 0 ≤ 1 + Real.log x := by linarith
  have hZ : 0 < x ^ η := Real.rpow_pos_of_pos hx0 _
  have hα' : ∀ m ∈ S, |α m| ≤ (fouvryTau (i + 1) m : ℝ) := by
    intro m hm
    exact (hα m hm).trans (by exact_mod_cast fouvryTau_le_succ i m)
  have hβ' : ∀ n ∈ N, |β n| ≤ (fouvryTau (k + 1) n : ℝ) := by
    intro n hn
    exact (hβ n hn).trans (by exact_mod_cast fouvryTau_le_succ k n)
  have hc' : ∀ q ∈ Q, |c q| ≤ (fouvryTau (j + 1) q : ℝ) := by
    intro q hq
    exact (hc q hq).trans (by exact_mod_cast fouvryTau_le_succ j q)
  have hαsq := sum_alpha_sq_le_fouvryTau (by omega : 1 ≤ i + 1) hx S hS α hα'
  have ht := htail M (x ^ η) hM hZ (k + 1) (j + 1) (by omega) (by omega)
    x x hx hx N Q hN hQ β c hβ' hc' a P
  simp only [Nat.add_sub_cancel] at ht
  have hbound :
      (∑ m ∈ S, α m ^ 2) *
          |wMaskedTail M (wUniformCutoff M (x ^ η)) N Q β c a P| ≤
        C * x ^ 5 * (1 + Real.log x) ^ D / (x ^ η) ^ l := by
    calc
      _ ≤ (x * (1 + Real.log x) ^ ((i + 1) ^ 2 - 1)) *
          (C * ((x * (1 + Real.log x) ^ j) ^ 2 *
            (x * (1 + Real.log x) ^ k) ^ 2) / (x ^ η) ^ l) :=
        mul_le_mul hαsq ht (abs_nonneg _) (by positivity)
      _ = _ := by
        simp only [D, pow_add, mul_pow, ← pow_mul, Nat.mul_comm]
        ring
  apply hbound.trans
  apply (div_le_div_iff₀ (pow_pos hZ l) (pow_pos hlog0 A)).mpr
  have hpay' : C * (1 + Real.log x) ^ (D + A) ≤ x := by
    simpa only [Real.rpow_zero, Real.rpow_one, mul_one] using hpay
  have hnum :
      C * x ^ 5 * (1 + Real.log x) ^ D * Real.log x ^ A ≤ x ^ 6 := by
    calc
      _ ≤ C * x ^ 5 * (1 + Real.log x) ^ D * (1 + Real.log x) ^ A := by
        gcongr
        linarith
      _ = x ^ 5 * (C * (1 + Real.log x) ^ (D + A)) := by rw [pow_add]; ring
      _ ≤ x ^ 5 * x := mul_le_mul_of_nonneg_left hpay' (by positivity)
      _ = x ^ 6 := by ring
  have hdenom : x ^ 6 ≤ (x ^ η) ^ l := by
    rw [← Real.rpow_natCast x 6, ← Real.rpow_natCast (x ^ η) l,
      ← Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx hlη.le
  exact hnum.trans (hdenom.trans (by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (one_le_pow₀ hx : 1 ≤ x ^ 2) (pow_nonneg hZ.le l)))

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKDeltaPayment

noncomputable section

open Classical Finset Filter

open scoped Topology

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private theorem wu1502_kDelta_length_payment {x U ρ η : ℝ}
    (hx : 1 ≤ x) (hU : 0 ≤ U) (hlow : x ^ ρ ≤ U) (hρη : ρ ≤ η) :
    1 ≤ U * x ^ (-ρ) ∧ U / x ^ η + 1 ≤ 2 * U * x ^ (-ρ) := by
  have hx0 : 0 < x := by linarith
  have hcancel : x ^ ρ * x ^ (-ρ) = 1 := by
    rw [← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero]
  have hone : 1 ≤ U * x ^ (-ρ) := by
    rw [← hcancel]
    exact mul_le_mul_of_nonneg_right hlow (Real.rpow_nonneg hx0.le _)
  refine ⟨hone, ?_⟩
  have hdiv : U / x ^ η ≤ U * x ^ (-ρ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hx0.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) hU
  linarith

theorem eventually_wMaskedOriginal_zero_largeDelta_power_saving_kscale
    {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {ρ η Cscale : ℝ}
    (hρ : 0 < ρ) (hρη : ρ ≤ η) (hCscale : 1 ≤ Cscale) :
    ∀ᶠ x : ℝ in atTop, ∀ M T : ℝ,
      1 ≤ M → 1 ≤ T → M * T ≤ x → x ^ ρ ≤ M → x ^ ρ ≤ T →
      ∀ N Q : Finset ℕ, N ⊆ Ioc 0 ⌊T⌋₊ → Q ⊆ Ioc 0 ⌊x⌋₊ →
      ∀ β c : ℕ → ℝ, (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      ∀ a : ℤ, |(a : ℝ)| ≤ Cscale * x → (∀ n ∈ N, β n ≠ 0 → ¬(n : ℤ) ∣ a) →
      ∀ P : WOriginalTuple → Prop,
      (∀ t ∈ wOriginalTuples N Q a, P t → x ^ η < (t.1.1.gcd t.1.2 : ℝ)) →
      |wMaskedOriginal M N Q β c a P| + |wMaskedZeroMode M N Q β c a P| ≤
        2 * M * T ^ 2 * x ^ (-ρ / 2) := by
  obtain ⟨C, hC, hb⟩ :=
    wMaskedOriginal_abs_le_largeDelta_kscale hk j (show 0 < ρ / 4 by linarith) hCscale
  let p := k ^ 2 - 1 + 2 * (k - 1)
  let s := 2 * j ^ 2 + 1
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    betaPayment_eventually_log_mul_rpow_le (3 * C) (by positivity) p
      (b := ρ / 4 - ρ) (d := -ρ / 2) (by linarith),
    betaPayment_eventually_log_mul_rpow_le (2 * |dyadicCutoffMass|) (by positivity)
      (k ^ 2 - 1 + s) (b := -ρ) (d := -ρ / 2) (by linarith)]
    with x hx hpayOriginal hpayZero
  intro M T hM hT hMT hρM hρT N Q hN hQ β c hβ hc a ha hs P hP
  have hx0 : 0 < x := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hTx : T ≤ x := (le_mul_of_one_le_left hT0 hM).trans hMT
  let H := 1 + Real.log x
  have hH : 1 ≤ H := by dsimp [H]; linarith [Real.log_nonneg hx]
  have hHT0 : 0 ≤ 1 + Real.log T := by linarith [Real.log_nonneg hT]
  have hHT : 1 + Real.log T ≤ H := by
    dsimp [H]
    linarith [Real.log_le_log (by linarith : 0 < T) hTx]
  have hPa : (1 + Real.log T) ^ (k ^ 2 - 1) ≤ H ^ p :=
    (pow_le_pow_left₀ hHT0 hHT _).trans (pow_le_pow_right₀ hH (by dsimp [p]; omega))
  have hPb : ((1 + Real.log T) ^ (k - 1)) ^ 2 ≤ H ^ p := by
    rw [← pow_mul]
    exact (pow_le_pow_left₀ hHT0 hHT _).trans
      (pow_le_pow_right₀ hH (by dsimp [p]; omega))
  have hMp := wu1502_kDelta_length_payment hx hM0 hρM hρη
  have hTp := wu1502_kDelta_length_payment hx hT0 hρT hρη
  have hdiag : M * T ≤ M * T ^ 2 * x ^ (-ρ) := by
    have := mul_le_mul_of_nonneg_left hTp.1 (mul_nonneg hM0 hT0)
    nlinarith
  have hO :
      |wMaskedOriginal M N Q β c a P| ≤ M * T ^ 2 * x ^ (-ρ / 2) := by
    calc
      _ ≤ C * x ^ (ρ / 4) *
          (M * T * (1 + Real.log T) ^ (k ^ 2 - 1) +
            (M / x ^ η + 1) * (T * (1 + Real.log T) ^ (k - 1)) ^ 2) :=
        hb M T x hM hT hx hMT N Q hN β c hβ hc a ha hs (x ^ η)
          (Real.rpow_pos_of_pos hx0 _) P hP
      _ ≤ C * x ^ (ρ / 4) *
          ((M * T ^ 2 * x ^ (-ρ)) * H ^ p +
            (2 * M * x ^ (-ρ)) * (T ^ 2 * H ^ p)) := by
        rw [mul_pow]
        gcongr
        exact hMp.2
      _ = M * T ^ 2 * (3 * C * H ^ p * x ^ (ρ / 4 - ρ)) := by
        rw [Real.rpow_sub hx0, Real.rpow_neg hx0.le]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpayOriginal (by positivity)
  have hZ :
      |wMaskedZeroMode M N Q β c a P| ≤ M * T ^ 2 * x ^ (-ρ / 2) := by
    calc
      _ ≤ |M * dyadicCutoffMass| *
          ((T / x ^ η + 1) * (T * (1 + Real.log T) ^ (k ^ 2 - 1))) *
            H ^ s :=
        wMaskedZeroMode_abs_le_largeDelta hk j hT hx
          (Real.rpow_pos_of_pos hx0 _) M N Q hN hQ β c hβ hc a P hP
      _ = M * |dyadicCutoffMass| *
          ((T / x ^ η + 1) * (T * (1 + Real.log T) ^ (k ^ 2 - 1))) *
            H ^ s := by rw [abs_mul, abs_of_nonneg hM0]
      _ ≤ M * |dyadicCutoffMass| *
          ((2 * T * x ^ (-ρ)) * (T * H ^ (k ^ 2 - 1))) * H ^ s := by
        gcongr
        exact hTp.2
      _ = M * T ^ 2 *
          (2 * |dyadicCutoffMass| * H ^ (k ^ 2 - 1 + s) * x ^ (-ρ)) := by
        rw [pow_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpayZero (by positivity)
  linarith

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryBetaCleanFirstGCD

noncomputable section

open Classical Finset Filter

open scoped Topology

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem truncatedWNonzeroMode_eq_firstGCD_small_add_large
    (M Y : ℝ) (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) :
    truncatedWNonzeroMode M H N Q β c a =
      wMaskedTruncated M H N Q β c a (fun t ↦ (t.2.1.gcd t.2.2 : ℝ) ≤ Y) +
        wMaskedTruncated M H N Q β c a (fun t ↦ Y < (t.2.1.gcd t.2.2 : ℝ)) := by
  rw [truncatedWNonzeroMode_eq_originalTuples]
  unfold wMaskedTruncated wMaskedTuples
  have hmask :
      (fun t : WOriginalTuple ↦ Y < (t.2.1.gcd t.2.2 : ℝ)) =
        (fun t : WOriginalTuple ↦ ¬((t.2.1.gcd t.2.2 : ℝ) ≤ Y)) := by
    funext t
    exact propext not_le.symm
  rw [hmask, sum_filter_add_sum_filter_not]

theorem smoothWNonzeroMode_eq_firstGCD_small_add_large_add_tail
    (M Y : ℝ) (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) :
    smoothWNonzeroMode M N Q β c a =
      wMaskedTruncated M H N Q β c a (fun t ↦ (t.2.1.gcd t.2.2 : ℝ) ≤ Y) +
        wMaskedTruncated M H N Q β c a (fun t ↦ Y < (t.2.1.gcd t.2.2 : ℝ)) +
          wMaskedTail M H N Q β c a (fun _ ↦ True) := by
  have h := smoothWNonzeroMode_sub_truncated_eq_full_tail M H N Q β c a
  rw [truncatedWNonzeroMode_eq_firstGCD_small_add_large M Y H N Q β c a] at h
  linarith

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHighOmegaReduction

noncomputable section

open Classical Finset Filter

open scoped Topology

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem betaClean_lowOmega_comm (β : ℕ → ℝ) (a : ℤ) (ξ : ℝ) :
    betaClean (betaLowOmega β ξ) a = betaLowOmega (betaClean β a) ξ := by
  funext n
  simp only [betaClean, betaLowOmega]
  split_ifs <;> rfl

theorem betaClean_highOmega_comm (β : ℕ → ℝ) (a : ℤ) (ξ : ℝ) :
    betaClean (betaHighOmega β ξ) a = betaHighOmega (betaClean β a) ξ := by
  funext n
  simp only [betaClean, betaHighOmega]
  split_ifs <;> rfl

theorem wMaskedTruncated_betaLowOmega
    (M ξ : ℝ) (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ)
    (β c : ℕ → ℝ) (a : ℤ) (P : WOriginalTuple → Prop) :
    wMaskedTruncated M H N Q (betaLowOmega β ξ) c a P =
      wMaskedTruncated M H N Q β c a (fun t =>
        P t ∧ (t.2.1.primeFactors.card : ℝ) ≤ ξ ∧
          (t.2.2.primeFactors.card : ℝ) ≤ ξ) := by
  simp only [wMaskedTruncated, wMaskedTuples, sum_filter]
  apply sum_congr rfl
  intro t _
  by_cases hP : P t <;>
    by_cases h₁ : (t.2.1.primeFactors.card : ℝ) ≤ ξ <;>
    by_cases h₂ : (t.2.2.primeFactors.card : ℝ) ≤ ξ <;>
    simp [hP, h₁, h₂, wOriginalTerm, betaLowOmega]

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKDeltaDyadic

noncomputable section

open Classical Finset Filter

open scoped Topology

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem betaClean_wMaskedTruncated_largeDelta_dyadic_kscale
    (i k j A : ℕ) {ε η Cscale : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hCscale : 1 ≤ Cscale) :
    ∀ᶠ x : ℝ in atTop, ∀ M T L : ℝ,
      1 ≤ M → 1 ≤ T → 1 ≤ L → 4 * M * T = x →
      x ^ ε ≤ T → T ≤ x ^ (1 / 9 : ℝ) → L ≤ x ^ (5 / 9 : ℝ) →
      ∀ S N Q : Finset ℕ,
      (∀ m ∈ S, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
      (∀ n ∈ N, T ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T) →
      Q ⊆ Ioc 0 ⌊L⌋₊ →
      ∀ α β c : ℕ → ℝ,
      (∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ)) →
      (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      ∀ a : ℤ, |(a : ℝ)| ≤ Cscale * x → ∀ P : WOriginalTuple → Prop,
      (∀ t ∈ wOriginalTuples N Q a, P t →
        x ^ η < (t.1.1.gcd t.1.2 : ℝ)) →
      (∑ m ∈ S, α m ^ 2) *
        |wMaskedTruncated M (wUniformCutoff M (x ^ η)) N Q
          (betaClean β a) c a P| ≤ x ^ 2 / Real.log x ^ A := by
  let ρ : ℝ := min ε (min η (1 / 2))
  let u : ℕ := (i + 1) ^ 2 - 1
  have hρ : 0 < ρ := lt_min hε (lt_min hη (by norm_num))
  have hρε : ρ ≤ ε := min_le_left _ _
  have hρη : ρ ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hρhalf : ρ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [
    eventually_wMaskedOriginal_zero_largeDelta_power_saving_kscale
      (by omega : 1 ≤ k + 1) j hρ hρη hCscale,
    wMaskedTail_uniformCutoff_alpha_log_payment i k j (A + 1) hη,
    betaPayment_eventually_log_mul_rpow_le 4 (by norm_num) (u + (A + 1))
      (b := -ρ / 2) (d := 0) (by linarith),
    betaPayment_eventually_log_mul_rpow_le 4 (by norm_num) 0
      (b := (1 / 9 : ℝ) + 1 / 2) (d := 1) (by norm_num),
    eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 : ℝ)]
    with x hpower htail hpay hlong hx hlog
  intro M T L hM hT _hL hscale hlow hhigh hlevel S N Q hS hN hQ
    α β c hα hβ hc a hax P hP
  have hx0 : 0 < x := by linarith
  have hM0 : 0 < M := by linarith
  have hT0 : 0 < T := by linarith
  have hMT : M * (2 * T) ≤ x := by nlinarith
  have hMx : 2 * M ≤ x := by nlinarith
  have hTx : 2 * T ≤ x := by nlinarith
  have hLx : L ≤ x := hlevel.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx (show (5 / 9 : ℝ) ≤ 1 by norm_num))
  have hhalfM : x ^ (1 / 2 : ℝ) ≤ M := by
    have hbound : 4 * T * x ^ (1 / 2 : ℝ) ≤ 4 * T * M := by
      calc
        4 * T * x ^ (1 / 2 : ℝ) ≤
            4 * x ^ (1 / 9 : ℝ) * x ^ (1 / 2 : ℝ) := by gcongr
        _ = 4 * x ^ ((1 / 9 : ℝ) + 1 / 2) := by
          rw [mul_assoc, ← Real.rpow_add hx0]
        _ ≤ x := by simpa only [pow_zero, mul_one, Real.rpow_one] using hlong
        _ = 4 * T * M := by rw [← hscale]; ring
    exact le_of_mul_le_mul_left hbound (by positivity)
  have hρM : x ^ ρ ≤ M :=
    (Real.rpow_le_rpow_of_exponent_le hx hρhalf).trans hhalfM
  have hρT : x ^ ρ ≤ 2 * T :=
    ((Real.rpow_le_rpow_of_exponent_le hx hρε).trans hlow).trans (by linarith)
  have hNupper : N ⊆ Ioc 0 ⌊2 * T⌋₊ := by
    intro n hn
    refine mem_Ioc.mpr ⟨?_, Nat.le_floor (hN n hn).2⟩
    have : (0 : ℝ) < n := by have := (hN n hn).1; linarith
    exact_mod_cast this
  have hSx : S ⊆ Ioc 0 ⌊x⌋₊ := by
    intro m hm
    refine mem_Ioc.mpr ⟨?_, Nat.le_floor ((hS m hm).2.trans hMx)⟩
    have : (0 : ℝ) < m := by have := (hS m hm).1; linarith
    exact_mod_cast this
  have hNx : N ⊆ Ioc 0 ⌊x⌋₊ :=
    hNupper.trans (Ioc_subset_Ioc_right (Nat.floor_mono hTx))
  have hQx : Q ⊆ Ioc 0 ⌊x⌋₊ :=
    hQ.trans (Ioc_subset_Ioc_right (Nat.floor_mono hLx))
  have hclean : ∀ n ∈ N, |betaClean β a n| ≤ (fouvryTau k n : ℝ) :=
    fun n hn ↦ (abs_betaClean_le _ _ _).trans (hβ n hn)
  have hclean' : ∀ n ∈ N, |betaClean β a n| ≤ (fouvryTau (k + 1) n : ℝ) :=
    fun n hn ↦ (hclean n hn).trans (by exact_mod_cast fouvryTau_le_succ k n)
  have hα' : ∀ m ∈ S, |α m| ≤ (fouvryTau (i + 1) m : ℝ) :=
    fun m hm ↦ (hα m hm).trans (by exact_mod_cast fouvryTau_le_succ i m)
  have hheadPower := hpower M (2 * T) hM (by linarith) hMT hρM hρT
    N Q hNupper hQx (betaClean β a) c hclean' hc a hax
    (fun _ _ hn ↦ betaClean_nonzero_not_dvd hn) P hP
  have htailPay := htail M hM0 S N Q hSx hNx hQx α (betaClean β a) c
    hα hclean hc a P
  let H := 1 + Real.log x
  have hH : 0 ≤ H := by dsimp [H]; linarith
  have hlog0 : 0 < Real.log x := by linarith
  have hAlpha : (∑ m ∈ S, α m ^ 2) ≤ 2 * M * H ^ u := by
    apply (sum_alpha_sq_dyadic_le (by omega : 1 ≤ i + 1) hM S hS α hα').trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (by linarith [Real.log_nonneg (show 1 ≤ 2 * M by linarith)])
    dsimp [H]
    linarith [Real.log_le_log (by positivity : 0 < 2 * M) hMx]
  exact wMaskedTruncated_dyadic_power_payment hM0 hT0 (by linarith) hMT hlog
    (sum_nonneg (fun _ _ ↦ sq_nonneg _)) hAlpha
    (by simpa only [Real.rpow_zero] using hpay)
    (wUniformCutoff M (x ^ η)) N Q (betaClean β a) c a P
    (fun q hq ↦ (mem_Ioc.mp (hQx hq)).1.ne') hheadPower htailPay

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWLargeDeltaReduction

noncomputable section

open Classical Finset Filter

open scoped Topology

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem wMaskedTruncated_eq_delta_small_add_large
    (M Y : ℝ) (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ)
    (β c : ℕ → ℝ) (a : ℤ) (P : WOriginalTuple → Prop) :
    wMaskedTruncated M H N Q β c a P =
      wMaskedTruncated M H N Q β c a
        (fun t ↦ P t ∧ (t.1.1.gcd t.1.2 : ℝ) ≤ Y) +
      wMaskedTruncated M H N Q β c a
        (fun t ↦ P t ∧ Y < (t.1.1.gcd t.1.2 : ℝ)) := by
  simp only [wMaskedTruncated, wMaskedTuples, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  by_cases hp : P t <;> by_cases hd : (t.1.1.gcd t.1.2 : ℝ) ≤ Y <;>
    simp [hp, hd, not_lt_of_ge, lt_of_not_ge]

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryFloorCutoff

noncomputable section

open Classical Finset Filter

open scoped Topology FourierTransform

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def wFloorCutoff (M Z : ℝ) (q r : ℕ) : ℕ :=
  ⌊(q.lcm r : ℝ) / M * Z⌋₊

theorem wFloorCutoff_le_uniformCutoff (M Z : ℝ) (q r : ℕ) :
    wFloorCutoff M Z q r ≤ wUniformCutoff M Z q r :=
  Nat.floor_le_ceil _

theorem wFloorCutoff_scale {M Z : ℝ} (hM : 0 < M) (hZ : 0 ≤ Z)
    {q r : ℕ} (hl : 0 < q.lcm r) :
    (M / (q.lcm r : ℝ)) * wFloorCutoff M Z q r ≤ Z := by
  have hl' : (0 : ℝ) < q.lcm r := by exact_mod_cast hl
  calc
    _ ≤ (M / (q.lcm r : ℝ)) * ((q.lcm r : ℝ) / M * Z) :=
      mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (div_pos hM hl').le
    _ = Z := by field_simp

theorem wFloorCutoff_retained_scale {M Z : ℝ} (hM : 0 < M) (hZ : 0 ≤ Z)
    {q r : ℕ} (hl : 0 < q.lcm r) {h : ℤ}
    (hh : h.natAbs ≤ wFloorCutoff M Z q r) :
    M * |(h : ℝ)| / (q.lcm r : ℝ) ≤ Z := by
  have hh' : |(h : ℝ)| ≤ (wFloorCutoff M Z q r : ℝ) := by
    have hi : |h| ≤ (wFloorCutoff M Z q r : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hh
    exact_mod_cast hi
  have hl' : (0 : ℝ) < q.lcm r := by exact_mod_cast hl
  calc
    _ = (M / (q.lcm r : ℝ)) * |(h : ℝ)| := by ring
    _ ≤ (M / (q.lcm r : ℝ)) * wFloorCutoff M Z q r :=
      mul_le_mul_of_nonneg_left hh' (div_pos hM hl').le
    _ ≤ Z := wFloorCutoff_scale hM hZ hl

theorem wFloorCutoff_mem_Icc_scale {M Z : ℝ} (hM : 0 < M) (hZ : 0 ≤ Z)
    {q r : ℕ} (hl : 0 < q.lcm r) {h : ℤ}
    (hh : h ∈ Icc (-(wFloorCutoff M Z q r : ℤ)) (wFloorCutoff M Z q r)) :
    M * |(h : ℝ)| / (q.lcm r : ℝ) ≤ Z := by
  apply wFloorCutoff_retained_scale hM hZ hl
  have hi := abs_le.mpr (mem_Icc.mp hh)
  rw [← Int.natCast_natAbs] at hi
  exact_mod_cast hi

theorem wFloorCutoff_first_omitted_scale {M : ℝ} (hM : 0 < M) (Z : ℝ)
    {q r : ℕ} (hl : 0 < q.lcm r) :
    Z < (M / (q.lcm r : ℝ)) * (wFloorCutoff M Z q r + 1) := by
  have hl' : (0 : ℝ) < q.lcm r := by exact_mod_cast hl
  calc
    Z = (M / (q.lcm r : ℝ)) * ((q.lcm r : ℝ) / M * Z) := by field_simp
    _ < _ := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one _) (div_pos hM hl')

theorem dyadicPoissonTail_first_omitted_uniform (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ x : ℝ, ∀ H : ℕ,
      Summable (fun h : ℤ ↦ ‖dyadicPoissonTail t x H h‖) ∧
        ‖∑' h : ℤ, dyadicPoissonTail t x H h‖ ≤
          C / (1 + t * ((H : ℝ) + 1)) ^ k := by
  obtain ⟨C, hC, hdecay⟩ :=
    schwartz_norm_le_rapidDecay (𝓕 dyadicCutoffSchwartz) (k + 2)
  refine ⟨2 * C, by positivity, fun t ht x H ↦ ?_⟩
  obtain ⟨hs, hb⟩ := poissonNonzeroDecay_summable_tsum_le ht
  have hp (h : ℤ) :
      ‖dyadicPoissonTail t x H h‖ ≤
        (C / (1 + t * ((H : ℝ) + 1)) ^ k) * poissonNonzeroDecay t h := by
    by_cases hh : h.natAbs ≤ H
    · simp only [dyadicPoissonTail, ite_eq_left hh, norm_zero]
      unfold poissonNonzeroDecay
      split_ifs <;> positivity
    · have hne : h ≠ 0 := by intro hz; subst h; simp at hh
      have hH : (H : ℝ) + 1 ≤ |(h : ℝ)| := by
        have hi : (H : ℤ) + 1 ≤ |h| := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_of_not_ge hh))
        exact_mod_cast hi
      have hbase : 1 + t * ((H : ℝ) + 1) ≤ 1 + |t * (h : ℝ)| := by
        rw [abs_mul, abs_of_pos ht]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hH ht.le) 1
      have hpow : (1 + t * ((H : ℝ) + 1)) ^ k ≤ (1 + |t * (h : ℝ)|) ^ k :=
        pow_le_pow_left₀ (by positivity) hbase k
      simp only [dyadicPoissonTail, ite_eq_right hh, dyadicCutoffPoissonRemainder,
        ite_eq_right hne, norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        fourier_apply, Circle.norm_coe, mul_one, poissonNonzeroDecay]
      calc
        _ ≤ t * (C / (1 + |t * (h : ℝ)|) ^ (k + 2)) :=
          mul_le_mul_of_nonneg_left (hdecay (t * h)) ht.le
        _ = (C * t / (1 + |t * (h : ℝ)|) ^ 2) /
            (1 + |t * (h : ℝ)|) ^ k := by
          simp only [pow_add, div_eq_mul_inv, mul_inv_rev]
          ring
        _ ≤ (C * t / (1 + |t * (h : ℝ)|) ^ 2) /
            (1 + t * ((H : ℝ) + 1)) ^ k :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
        _ = _ := by ring
  have hn : Summable (fun h : ℤ ↦ ‖dyadicPoissonTail t x H h‖) :=
    (hs.mul_left (C / (1 + t * ((H : ℝ) + 1)) ^ k)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hp
  refine ⟨hn, (norm_tsum_le_tsum_norm hn).trans ?_⟩
  calc
    _ ≤ ∑' h : ℤ, (C / (1 + t * ((H : ℝ) + 1)) ^ k) * poissonNonzeroDecay t h :=
      hn.tsum_le_tsum hp (hs.mul_left _)
    _ = (C / (1 + t * ((H : ℝ) + 1)) ^ k) * ∑' h : ℤ, poissonNonzeroDecay t h :=
      tsum_mul_left
    _ ≤ (C / (1 + t * ((H : ℝ) + 1)) ^ k) * 2 :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

theorem wPoissonFrequency_floorCutoff_error (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M Z : ℝ, 0 < M → 0 ≤ Z →
      ∀ q r : ℕ, ∀ a : ℤ, ∀ n₁ n₂ H : ℕ, wFloorCutoff M Z q r ≤ H →
      ‖(∑' h : ℤ, wPoissonFrequency M a q r n₁ n₂ h) -
          ∑ h ∈ Icc (-(H : ℤ)) H, wPoissonFrequency M a q r n₁ n₂ h‖ ≤
        C / (1 + Z) ^ k := by
  obtain ⟨C, hC, hb⟩ := dyadicPoissonTail_first_omitted_uniform k
  refine ⟨C, hC, fun M Z hM hZ q r a n₁ n₂ H hH ↦ ?_⟩
  by_cases hl : q.lcm r = 0
  · simp only [wPoissonFrequency, hl, Nat.cast_zero, div_zero,
      dyadicCutoffPoissonRemainder, zero_smul, zero_mul, ite_self,
      tsum_zero, sum_const_zero, sub_self, norm_zero]
    positivity
  · have hl' : (0 : ℝ) < q.lcm r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hl)
    have ht : 0 < M / (q.lcm r : ℝ) := div_pos hM hl'
    have hs : Z ≤ (M / (q.lcm r : ℝ)) * ((H : ℝ) + 1) := by
      apply (wFloorCutoff_first_omitted_scale hM Z (Nat.pos_of_ne_zero hl)).le.trans
      apply mul_le_mul_of_nonneg_left _ ht.le
      have hH' : (wFloorCutoff M Z q r : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
      linarith
    unfold wPoissonFrequency
    rw [dyadicPoissonRemainder_eq_truncation ht, add_sub_cancel_left]
    exact (hb _ ht _ H).2.trans
      (div_le_div_of_nonneg_left hC.le (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith) k))

theorem wMaskedTruncated_ceil_sub_floor_uniform (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M Z : ℝ, 0 < M → 0 ≤ Z →
      ∀ N Q : Finset ℕ, ∀ β c : ℕ → ℝ, ∀ a : ℤ,
      ∀ P : WOriginalTuple → Prop,
      |wMaskedTruncated M (wUniformCutoff M Z) N Q β c a P -
          wMaskedTruncated M (wFloorCutoff M Z) N Q β c a P| ≤
        C * ((∑ q ∈ Q, |c q|) ^ 2 * (∑ n ∈ N, |β n|) ^ 2) / (1 + Z) ^ l := by
  obtain ⟨C, hC, hb⟩ := wPoissonFrequency_floorCutoff_error l
  refine ⟨2 * C, by positivity, fun M Z hM hZ N Q β c a P ↦ ?_⟩
  have hterm (t : WOriginalTuple) :
      |wOriginalTerm M (wUniformCutoff M Z) β c a t -
          wOriginalTerm M (wFloorCutoff M Z) β c a t| ≤
        |wTupleCoefficient β c t| * (2 * C / (1 + Z) ^ l) := by
    let f : ℤ → ℂ := wPoissonFrequency M a t.1.1 t.1.2 t.2.1 t.2.2
    have hc := hb M Z hM hZ t.1.1 t.1.2 a t.2.1 t.2.2
      (wUniformCutoff M Z t.1.1 t.1.2) (wFloorCutoff_le_uniformCutoff M Z _ _)
    have hf := hb M Z hM hZ t.1.1 t.1.2 a t.2.1 t.2.2
      (wFloorCutoff M Z t.1.1 t.1.2) le_rfl
    have hfreq :
        ‖(∑ h ∈ Icc (-(wUniformCutoff M Z t.1.1 t.1.2 : ℤ))
            (wUniformCutoff M Z t.1.1 t.1.2), f h) -
          ∑ h ∈ Icc (-(wFloorCutoff M Z t.1.1 t.1.2 : ℤ))
            (wFloorCutoff M Z t.1.1 t.1.2), f h‖ ≤ 2 * C / (1 + Z) ^ l := by
      have he : (∑ h ∈ Icc (-(wUniformCutoff M Z t.1.1 t.1.2 : ℤ))
            (wUniformCutoff M Z t.1.1 t.1.2), f h) -
          ∑ h ∈ Icc (-(wFloorCutoff M Z t.1.1 t.1.2 : ℤ))
            (wFloorCutoff M Z t.1.1 t.1.2), f h =
          ((∑' h : ℤ, f h) -
            ∑ h ∈ Icc (-(wFloorCutoff M Z t.1.1 t.1.2 : ℤ))
              (wFloorCutoff M Z t.1.1 t.1.2), f h) -
          ((∑' h : ℤ, f h) -
            ∑ h ∈ Icc (-(wUniformCutoff M Z t.1.1 t.1.2 : ℤ))
              (wUniformCutoff M Z t.1.1 t.1.2), f h) := by ring
      rw [he]
      exact (norm_sub_le _ _).trans ((add_le_add hf hc).trans (by ring_nf; rfl))
    simp only [wOriginalTerm, wTupleCoefficient, ← mul_sub, ← Complex.sub_re]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((Complex.abs_re_le_norm _).trans hfreq) (abs_nonneg _)
  calc
    _ = |∑ t ∈ wMaskedTuples N Q a P,
        (wOriginalTerm M (wUniformCutoff M Z) β c a t -
          wOriginalTerm M (wFloorCutoff M Z) β c a t)| := by
      rw [wMaskedTruncated, wMaskedTruncated, sum_sub_distrib]
    _ ≤ ∑ t ∈ wMaskedTuples N Q a P,
        |wTupleCoefficient β c t| * (2 * C / (1 + Z) ^ l) :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun t _ ↦ hterm t))
    _ = (∑ t ∈ wMaskedTuples N Q a P, |wTupleCoefficient β c t|) *
        (2 * C / (1 + Z) ^ l) := (sum_mul _ _ _).symm
    _ ≤ ((∑ q ∈ Q, |c q|) ^ 2 * (∑ n ∈ N, |β n|) ^ 2) *
        (2 * C / (1 + Z) ^ l) :=
      mul_le_mul_of_nonneg_right
        (sum_wMaskedTuples_abs_coefficient_le N Q β c a P) (by positivity)
    _ = _ := by ring

theorem wMaskedTruncated_ceil_sub_floor_fouvryTau (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M Z : ℝ, 0 < M → 0 < Z →
      ∀ k j : ℕ, 1 ≤ k → 1 ≤ j → ∀ T L : ℝ, 1 ≤ T → 1 ≤ L →
      ∀ N Q : Finset ℕ, N ⊆ Ioc 0 ⌊T⌋₊ → Q ⊆ Ioc 0 ⌊L⌋₊ →
      ∀ β c : ℕ → ℝ, (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) → ∀ a : ℤ,
      ∀ P : WOriginalTuple → Prop,
      |wMaskedTruncated M (wUniformCutoff M Z) N Q β c a P -
          wMaskedTruncated M (wFloorCutoff M Z) N Q β c a P| ≤
        C * ((L * (1 + Real.log L) ^ (j - 1)) ^ 2 *
          (T * (1 + Real.log T) ^ (k - 1)) ^ 2) / Z ^ l := by
  obtain ⟨C, hC, hb⟩ := wMaskedTruncated_ceil_sub_floor_uniform l
  refine ⟨C, hC, fun M Z hM hZ k j hk hj T L hT hL N Q hN hQ β c hβ hc a P ↦ ?_⟩
  calc
    _ ≤ C * ((∑ q ∈ Q, |c q|) ^ 2 * (∑ n ∈ N, |β n|) ^ 2) / (1 + Z) ^ l :=
      hb M Z hM hZ.le N Q β c a P
    _ ≤ C * ((∑ q ∈ Q, |c q|) ^ 2 * (∑ n ∈ N, |β n|) ^ 2) / Z ^ l :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hZ l)
        (pow_le_pow_left₀ hZ.le (by linarith) l)
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (pow_pos hZ l).le
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact mul_le_mul
        (pow_le_pow_left₀ (sum_nonneg (fun _ _ ↦ abs_nonneg _))
          (sum_abs_le_fouvryTau_mean hj hL Q hQ c hc) 2)
        (pow_le_pow_left₀ (sum_nonneg (fun _ _ ↦ abs_nonneg _))
          (sum_abs_le_fouvryTau_mean hk hT N hN β hβ) 2)
        (sq_nonneg _) (sq_nonneg _)

theorem wMaskedTruncated_ceil_sub_floor_alpha_log_payment
    (i k j A : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ M : ℝ, 0 < M →
      ∀ S N Q : Finset ℕ,
      S ⊆ Ioc 0 ⌊x⌋₊ → N ⊆ Ioc 0 ⌊x⌋₊ → Q ⊆ Ioc 0 ⌊x⌋₊ →
      ∀ α β c : ℕ → ℝ,
      (∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ)) →
      (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      ∀ a : ℤ, ∀ P : WOriginalTuple → Prop,
      (∑ m ∈ S, α m ^ 2) *
        |wMaskedTruncated M (wUniformCutoff M (x ^ η)) N Q β c a P -
          wMaskedTruncated M (wFloorCutoff M (x ^ η)) N Q β c a P| ≤
          x ^ 2 / Real.log x ^ A := by
  obtain ⟨l, hl⟩ := exists_nat_gt (6 / η)
  have hlη : 6 < η * (l : ℝ) := by
    have := (div_lt_iff₀ hη).mp hl
    nlinarith
  obtain ⟨C, hC, hdiff⟩ := wMaskedTruncated_ceil_sub_floor_fouvryTau l
  let D : ℕ := (i + 1) ^ 2 - 1 + 2 * j + 2 * k
  have hlogpay := betaPayment_eventually_log_mul_rpow_le C hC.le (D + A)
    (b := 0) (d := 1) (by norm_num)
  filter_upwards [hlogpay, eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with x hpay hx hlog
  intro M hM S N Q hS hN hQ α β c hα hβ hc a P
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 < Real.log x := by linarith
  have hbase : 0 ≤ 1 + Real.log x := by linarith
  have hZ : 0 < x ^ η := Real.rpow_pos_of_pos hx0 _
  have hα' : ∀ m ∈ S, |α m| ≤ (fouvryTau (i + 1) m : ℝ) := by
    intro m hm
    exact (hα m hm).trans (by exact_mod_cast fouvryTau_le_succ i m)
  have hβ' : ∀ n ∈ N, |β n| ≤ (fouvryTau (k + 1) n : ℝ) := by
    intro n hn
    exact (hβ n hn).trans (by exact_mod_cast fouvryTau_le_succ k n)
  have hc' : ∀ q ∈ Q, |c q| ≤ (fouvryTau (j + 1) q : ℝ) := by
    intro q hq
    exact (hc q hq).trans (by exact_mod_cast fouvryTau_le_succ j q)
  have hαsq := sum_alpha_sq_le_fouvryTau (by omega : 1 ≤ i + 1) hx S hS α hα'
  have ht := hdiff M (x ^ η) hM hZ (k + 1) (j + 1) (by omega) (by omega)
    x x hx hx N Q hN hQ β c hβ' hc' a P
  simp only [Nat.add_sub_cancel] at ht
  have hbound :
      (∑ m ∈ S, α m ^ 2) *
          |wMaskedTruncated M (wUniformCutoff M (x ^ η)) N Q β c a P -
            wMaskedTruncated M (wFloorCutoff M (x ^ η)) N Q β c a P| ≤
        C * x ^ 5 * (1 + Real.log x) ^ D / (x ^ η) ^ l := by
    calc
      _ ≤ (x * (1 + Real.log x) ^ ((i + 1) ^ 2 - 1)) *
          (C * ((x * (1 + Real.log x) ^ j) ^ 2 *
            (x * (1 + Real.log x) ^ k) ^ 2) / (x ^ η) ^ l) :=
        mul_le_mul hαsq ht (abs_nonneg _) (by positivity)
      _ = _ := by
        simp only [D, pow_add, mul_pow, ← pow_mul, Nat.mul_comm]
        ring
  apply hbound.trans
  apply (div_le_div_iff₀ (pow_pos hZ l) (pow_pos hlog0 A)).mpr
  have hpay' : C * (1 + Real.log x) ^ (D + A) ≤ x := by
    simpa only [Real.rpow_zero, Real.rpow_one, mul_one] using hpay
  have hnum :
      C * x ^ 5 * (1 + Real.log x) ^ D * Real.log x ^ A ≤ x ^ 6 := by
    calc
      _ ≤ C * x ^ 5 * (1 + Real.log x) ^ D * (1 + Real.log x) ^ A := by
        gcongr
        linarith
      _ = x ^ 5 * (C * (1 + Real.log x) ^ (D + A)) := by rw [pow_add]; ring
      _ ≤ x ^ 5 * x := mul_le_mul_of_nonneg_left hpay' (by positivity)
      _ = x ^ 6 := by ring
  have hdenom : x ^ 6 ≤ (x ^ η) ^ l := by
    rw [← Real.rpow_natCast x 6, ← Real.rpow_natCast (x ^ η) l,
      ← Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx hlη.le
  exact hnum.trans (hdenom.trans (by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (one_le_pow₀ hx : 1 ≤ x ^ 2) (pow_nonneg hZ.le l)))

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryModulusSupport

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem deltaOne_mem_largeSquareDivisorSet (r N₁ N₂ : ℕ)
    {q T : ℕ} {Y : ℝ} (hq : q ∈ Ioc 0 T) (hY : 0 ≤ Y)
    (hlarge : Y < ((wGCDData q r N₁ N₂).δ₁ : ℝ)) :
    q ∈ largeSquareDivisorSet T (Real.sqrt Y) :=
  wGCDData_mem_largeSquareDivisorSet 0 0 r hq hY hlarge

theorem deltaTwo_mem_largeSquareDivisorSet (q N₁ N₂ : ℕ)
    {r T : ℕ} {Y : ℝ} (hr : r ∈ Ioc 0 T) (hY : 0 ≤ Y)
    (hlarge : Y < ((wGCDData q r N₁ N₂).δ₂ : ℝ)) :
    r ∈ largeSquareDivisorSet T (Real.sqrt Y) := by
  apply wGCDData_mem_largeSquareDivisorSet 0 0 q hr hY
  simpa only [wGCDData, Nat.gcd_comm] using hlarge

theorem sum_abs_lcm_weight_sparse_le {L Z A B : ℝ}
    (hL : 1 ≤ L) (hZ : 0 < Z) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (Q S : Finset ℕ) (hQ : Q ⊆ Ioc 0 ⌊L⌋₊) (hSQ : S ⊆ Q)
    (hS : S ⊆ largeSquareDivisorSet ⌊L⌋₊ Z)
    (c : ℕ → ℝ) (hc : ∀ q ∈ Q, |c q| ≤ A)
    (hτ : ∀ q ∈ S, (fouvryTau 2 q : ℝ) ≤ B) :
    (∑ q ∈ S, ∑ r ∈ Q, |c q * c r / (q.lcm r : ℝ)|) ≤
      2 * A ^ 2 * B * (1 + Real.log L) ^ 2 / Z := by
  have hlog : 0 ≤ 1 + Real.log L := by linarith [Real.log_nonneg hL]
  have hh : (∑ q ∈ S, (1 : ℝ) / q) ≤ (2 / Z) * (1 + Real.log L) :=
    (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)).trans
      (sum_one_div_largeSquareDivisorSet_le hL hZ)
  calc
    _ ≤ ∑ q ∈ S, ∑ r ∈ Q, A ^ 2 * ((1 : ℝ) / (q.lcm r : ℝ)) := by
      apply sum_le_sum
      intro q hq
      apply sum_le_sum
      intro r hr
      rw [abs_div, abs_mul, Nat.abs_cast]
      calc
        _ ≤ (A * A) / (q.lcm r : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul (hc q (hSQ hq)) (hc r hr) (abs_nonneg _) hA)
            (Nat.cast_nonneg _)
        _ = _ := by ring
    _ = A ^ 2 * ∑ q ∈ S, ∑ r ∈ Q, (1 : ℝ) / (q.lcm r : ℝ) := by
      simp only [mul_sum]
    _ ≤ A ^ 2 * ∑ q ∈ S, (fouvryTau 2 q : ℝ) / q * (1 + Real.log L) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg A)
      apply sum_le_sum
      intro q hq
      exact sum_one_div_lcm_le_tau_log hL Q hQ (mem_Ioc.mp (hQ (hSQ hq))).1
    _ ≤ A ^ 2 * ∑ q ∈ S, B / q * (1 + Real.log L) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg A)
      apply sum_le_sum
      intro q hq
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (hτ q hq) (Nat.cast_nonneg q)) hlog
    _ = A ^ 2 * B * (1 + Real.log L) * (∑ q ∈ S, (1 : ℝ) / q) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro _ _
      ring
    _ ≤ A ^ 2 * B * (1 + Real.log L) * ((2 / Z) * (1 + Real.log L)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

theorem sum_abs_lcm_weight_sparse_uniform (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ L x Z : ℝ, 1 ≤ L → L ≤ x → 0 < Z →
      ∀ Q S : Finset ℕ, Q ⊆ Ioc 0 ⌊L⌋₊ → S ⊆ Q →
        S ⊆ largeSquareDivisorSet ⌊L⌋₊ Z →
      ∀ c : ℕ → ℝ, (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      (∑ q ∈ S, ∑ r ∈ Q, |c q * c r / (q.lcm r : ℝ)|) ≤
        C * x ^ ε * (1 + Real.log L) ^ 2 / Z := by
  obtain ⟨D, hD, hdiv⟩ := fouvryTau_le_const_rpow (k := j + 1) (by omega)
    (show 0 < ε / 3 by linarith)
  obtain ⟨E, hE, htwo⟩ := fouvryTau_le_const_rpow (k := 2) (by norm_num)
    (show 0 < ε / 3 by linarith)
  refine ⟨2 * D ^ 2 * E, by positivity, ?_⟩
  intro L x Z hL hLx hZ Q S hQ hSQ hS c hc
  have hx : 0 < x := lt_of_lt_of_le (by linarith : 0 < L) hLx
  have hqx (q : ℕ) (hq : q ∈ Q) : (q : ℝ) ≤ x :=
    (by exact_mod_cast (mem_Ioc.mp (hQ hq)).2 : (q : ℝ) ≤ ⌊L⌋₊).trans
      ((Nat.floor_le (by linarith)).trans hLx)
  have hpow (q : ℕ) (hq : q ∈ Q) : (q : ℝ) ^ (ε / 3) ≤ x ^ (ε / 3) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (hqx q hq) (by linarith)
  have hc' (q : ℕ) (hq : q ∈ Q) : |c q| ≤ D * x ^ (ε / 3) := by
    calc
      _ ≤ (fouvryTau j q : ℝ) := hc q hq
      _ ≤ (fouvryTau (j + 1) q : ℝ) := by exact_mod_cast fouvryTau_le_succ j q
      _ ≤ D * (q : ℝ) ^ (ε / 3) := hdiv q (mem_Ioc.mp (hQ hq)).1
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpow q hq) hD.le
  have hτ (q : ℕ) (hq : q ∈ S) : (fouvryTau 2 q : ℝ) ≤ E * x ^ (ε / 3) :=
    (htwo q (mem_Ioc.mp (hQ (hSQ hq))).1).trans
      (mul_le_mul_of_nonneg_left (hpow q (hSQ hq)) hE.le)
  have he : (x ^ (ε / 3)) ^ 2 * x ^ (ε / 3) = x ^ ε := by
    rw [← pow_succ, ← Real.rpow_mul_natCast hx.le]
    congr 1
    norm_num
  calc
    _ ≤ 2 * (D * x ^ (ε / 3)) ^ 2 * (E * x ^ (ε / 3)) *
        (1 + Real.log L) ^ 2 / Z :=
      sum_abs_lcm_weight_sparse_le hL hZ (by positivity) (by positivity)
        Q S hQ hSQ hS c hc' hτ
    _ = _ := by
      rw [mul_pow]
      calc
        _ = (2 * D ^ 2 * E) * ((x ^ (ε / 3)) ^ 2 * x ^ (ε / 3)) *
            (1 + Real.log L) ^ 2 / Z := by ring
        _ = _ := by rw [he]

theorem sum_abs_lcm_weight_sparse_pairs_uniform (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
   ∃ C : ℝ, 0 < C ∧ ∀ L x Z : ℝ, 1 ≤ L → L ≤ x → 0 < Z →
     ∀ Q : Finset ℕ, Q ⊆ Ioc 0 ⌊L⌋₊ →
     ∀ c : ℕ → ℝ, (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
     ∀ F : Finset (ℕ × ℕ), F ⊆ Q ×ˢ Q →
       (∀ p ∈ F, p.1 ∈ largeSquareDivisorSet ⌊L⌋₊ Z ∨
         p.2 ∈ largeSquareDivisorSet ⌊L⌋₊ Z) →
     (∑ p ∈ F, |c p.1 * c p.2 / (p.1.lcm p.2 : ℝ)|) ≤
       C * x ^ ε * (1 + Real.log L) ^ 2 / Z := by
 obtain ⟨C, hC, hbound⟩ := sum_abs_lcm_weight_sparse_uniform j hε
 refine ⟨2 * C, by positivity, ?_⟩
 intro L x Z hL hLx hZ Q hQ c hc F hF hFs
 let S := Q.filter (fun q => q ∈ largeSquareDivisorSet ⌊L⌋₊ Z)
 let f : ℕ × ℕ → ℝ := fun p => |c p.1 * c p.2 / (p.1.lcm p.2 : ℝ)|
 let E := ∑ q ∈ S, ∑ r ∈ Q, |c q * c r / (q.lcm r : ℝ)|
 have hleft :
     (∑ p ∈ Q ×ˢ Q, if p.1 ∈ largeSquareDivisorSet ⌊L⌋₊ Z then f p else 0) =
       E := by
   simp only [sum_product, E, S, sum_filter, f, sum_ite_irrel, sum_const_zero]
 have hright :
     (∑ p ∈ Q ×ˢ Q, if p.2 ∈ largeSquareDivisorSet ⌊L⌋₊ Z then f p else 0) =
       E := by
   rw [sum_product, sum_comm]
   simpa only [sum_product, f, Nat.lcm_comm, mul_comm] using hleft
 have hE : E ≤ C * x ^ ε * (1 + Real.log L) ^ 2 / Z :=
   hbound L x Z hL hLx hZ Q S hQ (filter_subset _ _)
     (fun _ hq => (mem_filter.mp hq).2) c hc
 calc
   _ ≤ ∑ p ∈ F,
       ((if p.1 ∈ largeSquareDivisorSet ⌊L⌋₊ Z then f p else 0) +
         (if p.2 ∈ largeSquareDivisorSet ⌊L⌋₊ Z then f p else 0)) := by
     apply sum_le_sum
     intro p hp
     have hf : 0 ≤ f p := abs_nonneg _
     have hs := hFs p hp
     change f p ≤ _
     rcases hs with hs | hs <;> simp only [ite_eq_left hs] <;> split_ifs <;> linarith
   _ ≤ ∑ p ∈ Q ×ˢ Q,
       ((if p.1 ∈ largeSquareDivisorSet ⌊L⌋₊ Z then f p else 0) +
         (if p.2 ∈ largeSquareDivisorSet ⌊L⌋₊ Z then f p else 0)) := by
     apply sum_le_sum_of_subset_of_nonneg hF
     intro p _ _
     have hf : 0 ≤ f p := abs_nonneg _
     split_ifs <;> linarith
   _ = E + E := by rw [sum_add_distrib, hleft, hright]
   _ ≤ C * x ^ ε * (1 + Real.log L) ^ 2 / Z +
       C * x ^ ε * (1 + Real.log L) ^ 2 / Z := add_le_add hE hE
   _ = _ := by ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWModulusSupportZero

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem wMaskedZeroMode_abs_le_modulus_pair_mass
    (M : ℝ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ)
    (P : WOriginalTuple → Prop) (F : Finset (ℕ × ℕ))
    (hP : ∀ t ∈ wOriginalTuples N Q a, P t → t.1 ∈ F) :
    |wMaskedZeroMode M N Q β c a P| ≤
      |M * dyadicCutoffMass| *
        (∑ p ∈ F, |c p.1 * c p.2 / (p.1.lcm p.2 : ℝ)|) *
        (∑ n ∈ N, |β n|) ^ 2 := by
  let G : WOriginalTuple → ℝ := fun t =>
    |M * dyadicCutoffMass| *
      |c t.1.1 * c t.1.2 / (t.1.1.lcm t.1.2 : ℝ)| * |β t.2.1 * β t.2.2|
  have hG (t : WOriginalTuple) : 0 ≤ G t := by dsimp [G]; positivity
  calc
    _ ≤ ∑ t ∈ wMaskedTuples N Q a P, G t := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro t _
      apply le_of_eq
      dsimp [G, wTupleCoefficient]
      simp only [abs_mul, abs_div, Nat.abs_cast]
      ring
    _ ≤ ∑ t ∈ F ×ˢ (N ×ˢ N), G t := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro t ht
        obtain ⟨ho, hp⟩ := mem_filter.mp ht
        exact mem_product.mpr ⟨hP t ho hp, (mem_product.mp (mem_filter.mp ho).1).2⟩
      · intro t _ _
        exact hG t
    _ = _ := by
      simp only [G, sum_product, abs_mul, ← mul_sum, ← sum_mul, pow_two]

theorem wMaskedZeroMode_abs_le_modulus_support (j : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ L x Y : ℝ, 1 ≤ L → L ≤ x → 0 < Y →
      ∀ M : ℝ, ∀ N Q : Finset ℕ, Q ⊆ Ioc 0 ⌊L⌋₊ →
      ∀ β c : ℕ → ℝ, (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      ∀ a : ℤ, ∀ P : WOriginalTuple → Prop,
        (∀ t ∈ wOriginalTuples N Q a, P t →
          Y < ((wGCDTuple t).δ₁ : ℝ) ∨ Y < ((wGCDTuple t).δ₂ : ℝ)) →
      |wMaskedZeroMode M N Q β c a P| ≤
        C * |M * dyadicCutoffMass| * x ^ ε *
          (∑ n ∈ N, |β n|) ^ 2 * (1 + Real.log L) ^ 2 / Real.sqrt Y := by
  obtain ⟨C, hC, hbound⟩ := sum_abs_lcm_weight_sparse_pairs_uniform j hε
  refine ⟨C, hC, ?_⟩
  intro L x Y hL hLx hY M N Q hQ β c hc a P hP
  let F := (Q ×ˢ Q).filter (fun p =>
    p.1 ∈ largeSquareDivisorSet ⌊L⌋₊ (Real.sqrt Y) ∨
      p.2 ∈ largeSquareDivisorSet ⌊L⌋₊ (Real.sqrt Y))
  have hPF : ∀ t ∈ wOriginalTuples N Q a, P t → t.1 ∈ F := by
    intro t ht hp
    obtain ⟨hqr, _⟩ := mem_product.mp (mem_filter.mp ht).1
    obtain ⟨hq, hr⟩ := mem_product.mp hqr
    have hqQ : t.1.1 ∈ Q := (mem_filter.mp hq).1
    have hrQ : t.1.2 ∈ Q := (mem_filter.mp hr).1
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hqQ, hrQ⟩, ?_⟩
    rcases hP t ht hp with hδ | hδ
    · exact Or.inl (deltaOne_mem_largeSquareDivisorSet _ _ _ (hQ hqQ) hY.le hδ)
    · exact Or.inr (deltaTwo_mem_largeSquareDivisorSet _ _ _ (hQ hrQ) hY.le hδ)
  have hF :
      (∑ p ∈ F, |c p.1 * c p.2 / (p.1.lcm p.2 : ℝ)|) ≤
        C * x ^ ε * (1 + Real.log L) ^ 2 / Real.sqrt Y :=
    hbound L x (Real.sqrt Y) hL hLx (Real.sqrt_pos.mpr hY) Q hQ c hc F
      (filter_subset _ _) (fun _ hp => (mem_filter.mp hp).2)
  calc
    _ ≤ |M * dyadicCutoffMass| *
        (∑ p ∈ F, |c p.1 * c p.2 / (p.1.lcm p.2 : ℝ)|) *
        (∑ n ∈ N, |β n|) ^ 2 :=
      wMaskedZeroMode_abs_le_modulus_pair_mass M N Q β c a P F hPF
    _ ≤ |M * dyadicCutoffMass| *
        (C * x ^ ε * (1 + Real.log L) ^ 2 / Real.sqrt Y) *
        (∑ n ∈ N, |β n|) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hF (abs_nonneg _)) (sq_nonneg _)
    _ = _ := by ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryFactorConvolution

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def factorConvolution (γ ζ : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ p ∈ q.divisorsAntidiagonal, γ p.1 * ζ p.2

def factorSupported (R : ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ n, γ n ≠ 0 → 0 < n ∧ (n : ℝ) ≤ R

def SignedWellFactorable (k : ℕ) (L : ℝ) (c : ℕ → ℝ) : Prop :=
  (∀ q, |c q| ≤ (fouvryTau k q : ℝ)) ∧
    ∀ R S : ℝ, 1 ≤ R → 1 ≤ S → R * S = L →
      ∃ γ ζ : ℕ → ℝ,
        factorSupported R γ ∧ factorSupported S ζ ∧
        (∀ r, |γ r| ≤ (fouvryTau k r : ℝ)) ∧
        (∀ s, |ζ s| ≤ (fouvryTau k s : ℝ)) ∧ c = factorConvolution γ ζ

theorem factorConvolution_abs_le (j k : ℕ) (γ ζ : ℕ → ℝ)
    (hγ : ∀ r, |γ r| ≤ (fouvryTau j r : ℝ))
    (hζ : ∀ s, |ζ s| ≤ (fouvryTau k s : ℝ)) (q : ℕ) :
    |factorConvolution γ ζ q| ≤ (fouvryTau (j + k) q : ℝ) := by
  calc
    _ ≤ ∑ p ∈ q.divisorsAntidiagonal, |γ p.1 * ζ p.2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ q.divisorsAntidiagonal,
        (fouvryTau j p.1 : ℝ) * fouvryTau k p.2 := by
      apply sum_le_sum
      intro p _
      rw [abs_mul]
      exact mul_le_mul (hγ _) (hζ _) (abs_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by
      simp only [fouvryTau, pow_add, ArithmeticFunction.mul_apply,
        Nat.cast_sum, Nat.cast_mul]

theorem factorConvolution_supported {R S : ℝ} {γ ζ : ℕ → ℝ}
    (hγ : factorSupported R γ) (hζ : factorSupported S ζ) :
    factorSupported (R * S) (factorConvolution γ ζ) := by
  intro q hq
  by_contra h
  apply hq
  apply sum_eq_zero
  intro p hp
  obtain ⟨hpq, hq0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  by_cases hg : γ p.1 = 0
  · simp [hg]
  by_cases hz : ζ p.2 = 0
  · simp [hz]
  obtain ⟨_, hr⟩ := hγ _ hg
  obtain ⟨_, hs⟩ := hζ _ hz
  have hprod : (q : ℝ) ≤ R * S := by
    rw [← hpq, Nat.cast_mul]
    exact mul_le_mul hr hs (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hr)
  exact (h ⟨Nat.pos_of_ne_zero hq0, hprod⟩).elim

theorem factorConvolution_eq_low_add_high (γ ζ : ℕ → ℝ) (ξ : ℝ) :
    factorConvolution γ ζ =
      fun q => factorConvolution γ (betaLowOmega ζ ξ) q +
        factorConvolution γ (betaHighOmega ζ ξ) q := by
  funext q
  unfold factorConvolution
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  rw [← mul_add, ← beta_eq_lowOmega_add_highOmega]

theorem factorConvolution_sub_low (γ ζ : ℕ → ℝ) (ξ : ℝ) :
    (fun q => factorConvolution γ ζ q -
      factorConvolution γ (betaLowOmega ζ ξ) q) =
      factorConvolution γ (betaHighOmega ζ ξ) := by
  funext q
  have h := congrFun (factorConvolution_eq_low_add_high γ ζ ξ) q
  linarith

theorem factorConvolution_high_nonzero {γ ζ : ℕ → ℝ} {ξ : ℝ} {q : ℕ}
    (h : factorConvolution γ (betaHighOmega ζ ξ) q ≠ 0) :
    ξ < (q.primeFactors.card : ℝ) := by
  by_contra hq
  apply h
  apply sum_eq_zero
  intro p hp
  obtain ⟨he, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  have hd : p.2 ∣ q := ⟨p.1, by simpa [mul_comm] using he.symm⟩
  have hc : (p.2.primeFactors.card : ℝ) ≤ (q.primeFactors.card : ℝ) := by
    exact_mod_cast card_le_card (Nat.primeFactors_mono hd hn)
  have hh : ¬ξ < (p.2.primeFactors.card : ℝ) := by linarith
  simp [betaHighOmega, hh]

theorem factorLowOmega_supported {S : ℝ} {ζ : ℕ → ℝ}
    (hζ : factorSupported S ζ) (ξ : ℝ) :
    factorSupported S (betaLowOmega ζ ξ) := by
  intro n hn
  apply hζ
  intro hz
  exact hn (by simp [betaLowOmega, hz])

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthInjection

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

theorem truncatedSixth_first_two {N a b c d r : ℕ} {z w u : ℝ}
    (ht : (a, b, c, d) ∈ s3DistinctQuadruples N (s3SecondRange N z w u))
    (hr : r ∈ sieveCarrier N (a * b * c * d) N (b : ℝ)) :
    (a, b, c) ∈ firstTwoTriples (divisorsIn (primeWindow N z w) (N - r)) := by
  obtain ⟨ha, haN, hza, hb, hbN, hc, hcN, hd, _, _, hab, hbc, hcd, hcw, _⟩ :=
    mem_s3_second_quadruples.mp ht
  obtain ⟨_, _, hD, hs⟩ := mem_filter.mp hr
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  have hbc' : (b : ℝ) < c := by exact_mod_cast hbc
  have han : a ∣ N - r := (((dvd_mul_right a b).trans (dvd_mul_right (a * b) c)).trans
    (dvd_mul_right (a * b * c) d)).trans hD
  have hbn : b ∣ N - r := (((dvd_mul_left b a).trans (dvd_mul_right (a * b) c)).trans
    (dvd_mul_right (a * b * c) d)).trans hD
  have hcn : c ∣ N - r := ((dvd_mul_left c (a * b)).trans
    (dvd_mul_right (a * b * c) d)).trans hD
  apply mem_firstTwoTriples.mpr
  refine ⟨mem_filter.mpr ⟨mem_primeWindow.mpr
      ⟨ha, haN, hza, hab'.trans (hbc'.trans hcw)⟩, han⟩,
    mem_filter.mpr ⟨mem_primeWindow.mpr
      ⟨hb, hbN, hza.trans hab'.le, hbc'.trans hcw⟩, hbn⟩,
    mem_filter.mpr ⟨mem_primeWindow.mpr
      ⟨hc, hcN, (hza.trans hab'.le).trans hbc'.le, hcw⟩, hcn⟩, hab, hbc, ?_⟩
  intro q hq hqb
  obtain ⟨hqwin, hqn⟩ := mem_filter.mp hq
  obtain ⟨hqp, hqN, _, _⟩ := mem_primeWindow.mp hqwin
  by_contra hqa
  have hqD : q.Coprime (a * b * c * d) :=
    Nat.coprime_mul_iff_right.mpr
      ⟨Nat.coprime_mul_iff_right.mpr
        ⟨Nat.coprime_mul_iff_right.mpr
          ⟨(Nat.coprime_primes hqp ha).mpr hqa,
            (Nat.coprime_primes hqp hb).mpr (ne_of_lt hqb)⟩,
          (Nat.coprime_primes hqp hc).mpr (ne_of_lt (hqb.trans hbc))⟩,
        (Nat.coprime_primes hqp hd).mpr (ne_of_lt ((hqb.trans hbc).trans hcd))⟩
  exact hs q hqp hqN (by exact_mod_cast hqb) ((dvd_quotient_iff hD hqD).mpr hqn)

theorem truncatedSixth_pair_carrier {N a b c d r : ℕ} {z w u : ℝ}
    (ht : (a, b, c, d) ∈ s3DistinctQuadruples N (s3SecondRange N z w u))
    (hr : r ∈ sieveCarrier N (a * b * c * d) N (b : ℝ)) :
    r ∈ sieveCarrier N (c * d) N z := by
  obtain ⟨ha, _, hza, hb, _, _, _, _, _, _, hab, _⟩ :=
    mem_s3_second_quadruples.mp ht
  obtain ⟨hrR, hrp, hD, hs⟩ := mem_filter.mp hr
  have hCD : c * d ∣ N - r :=
    (dvd_mul_left (c * d) (a * b)).trans (by simpa only [mul_assoc] using hD)
  have hAB : a * b ∣ (N - r) / (c * d) :=
    (Nat.dvd_div_iff_mul_dvd hCD).mpr (by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hD)
  have hzb : z ≤ (b : ℝ) := hza.trans (by exact_mod_cast hab.le)
  have hs' : Sifted N (((N - r) / (c * d)) / (a * b)) z := by
    rw [Nat.div_div_eq_div_mul, show c * d * (a * b) = a * b * c * d by ring]
    exact fun q hq hqN hqz => hs q hq hqN (hqz.trans_le hzb)
  refine mem_filter.mpr ⟨hrR, hrp, hCD, (sifted_quotient_iff hAB ?_).mp hs'⟩
  intro q hq _ hqz
  have hqa : q < a := by exact_mod_cast hqz.trans_le hza
  exact Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.coprime_primes hq ha).mpr (ne_of_lt hqa),
      (Nat.coprime_primes hq hb).mpr (ne_of_lt (hqa.trans hab))⟩

def truncatedSixthAtomMap (x : (_t : ℕ × ℕ × ℕ × ℕ) × ℕ) :
    (_t : ℕ × ℕ) × ℕ :=
  ⟨(x.1.2.2.1, x.1.2.2.2), x.2⟩

theorem truncatedSixthAtomMap_mem {N : ℕ} {z w u V : ℝ}
    {x : (_t : ℕ × ℕ × ℕ × ℕ) × ℕ}
    (hx : x ∈ truncatedSixthExcessAtoms N z w u V) :
    truncatedSixthAtomMap x ∈ truncatedSixthOmittedAtoms N z w u V := by
  rcases x with ⟨⟨a, b, c, d⟩, r⟩
  obtain ⟨ht, hr⟩ := mem_sigma.mp hx
  obtain ⟨ht, hV⟩ := mem_filter.mp ht
  obtain ⟨_, _, hza, _, _, hc, hcN, hd, hdN, hdu, hab, hbc, _, hcw, hwd⟩ :=
    mem_s3_second_quadruples.mp ht
  apply mem_sigma.mpr
  refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, hV⟩,
    truncatedSixth_pair_carrier ht hr⟩
  · exact mem_primeWindow.mpr
      ⟨hc, hcN, hza.trans (by exact_mod_cast (hab.trans hbc).le), hcw⟩
  · exact mem_primeWindow.mpr ⟨hd, hdN, hwd, hdu⟩

theorem truncatedSixthAtomMap_injOn (N : ℕ) (z w u V : ℝ) :
    Set.InjOn truncatedSixthAtomMap (truncatedSixthExcessAtoms N z w u V) := by
  rintro ⟨⟨a, b, c, d⟩, r⟩ hx ⟨⟨a', b', c', d'⟩, r'⟩ hy heq
  have hcd := congrArg Sigma.fst heq
  have hr := congrArg (fun x : (_t : ℕ × ℕ) × ℕ => x.2) heq
  have hc : c = c' := congrArg Prod.fst hcd
  have hd : d = d' := congrArg Prod.snd hcd
  dsimp only [truncatedSixthAtomMap] at hr
  subst c'; subst d'; subst r'
  obtain ⟨hxT, hxR⟩ := mem_sigma.mp hx
  obtain ⟨hyT, hyR⟩ := mem_sigma.mp hy
  have hfirst := truncatedSixth_first_two (mem_filter.mp hxT).1 hxR
  have hsecond := truncatedSixth_first_two (mem_filter.mp hyT).1 hyR
  obtain ⟨ha, hb⟩ := firstTwoTriples_first_two_unique hfirst hsecond
  subst a'; subst b'
  rfl

theorem truncatedSixth_excess_le_omitted (N : ℕ) (z w u V : ℝ) :
    truncatedSixthExcessMass N z w u V ≤ truncatedSixthOmittedMass N z w u V := by
  rw [← truncatedSixthExcessAtoms_card, ← truncatedSixthOmittedAtoms_card]
  exact_mod_cast card_le_card_of_injOn truncatedSixthAtomMap
    (fun _ hx => truncatedSixthAtomMap_mem hx) (truncatedSixthAtomMap_injOn N z w u V)

end Wu2008DoubleSieve

end

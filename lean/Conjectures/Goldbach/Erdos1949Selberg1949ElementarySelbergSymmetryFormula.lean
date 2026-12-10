import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.Hoheisel1930FirstSublinearPrimeGapPower
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.PrimeDistributionChebyshev

namespace Conjectures.Goldbach.Erdos1949Selberg1949ElementarySelbergSymmetryFormulaAux

noncomputable def psi (Y : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 Y, ArithmeticFunction.vonMangoldt n

theorem sum_shift (f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ k ∈ Finset.range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem abel_aux (d g : ℕ → ℝ) (hD : ∀ n, 0 ≤ ∑ k ∈ Finset.range n, d k)
    (hg : ∀ k, g (k + 1) ≤ g k) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), d k) * g N ≤ ∑ k ∈ Finset.range (N + 1), d k * g k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ (fun k => d k * g k) (N + 1), Finset.sum_range_succ d (N + 1)]
    have h1 := mul_le_mul_of_nonneg_left (hg N) (hD (N + 1))
    nlinarith [ih, h1]

theorem abel (d g : ℕ → ℝ) (hD : ∀ n, 0 ≤ ∑ k ∈ Finset.range n, d k)
    (hg : ∀ k, g (k + 1) ≤ g k) (hg0 : ∀ k, 0 ≤ g k) (N : ℕ) :
    0 ≤ ∑ k ∈ Finset.range N, d k * g k := by
  cases N with
  | zero => simp
  | succ N => exact le_trans (mul_nonneg (hD (N + 1)) (hg0 N)) (abel_aux d g hD hg N)

theorem step (x : ℝ) (hx : 1 ≤ x) :
    8 / 3 * (x - 1) ^ (3 / 8 : ℝ) + 1 / x ^ (5 / 8 : ℝ) ≤ 8 / 3 * x ^ (3 / 8 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hinv : 1 / x ≤ 1 := by
    rw [div_le_one hx0]
    exact hx
  have hinv0 : 0 ≤ 1 / x := div_nonneg zero_le_one hx0.le
  have h1 : x - 1 = x * (1 + -(1 / x)) := by
    rw [mul_add, mul_one, mul_neg, mul_one_div_cancel hx0.ne']
    ring
  have hnn : 0 ≤ 1 + -(1 / x) := by linarith
  have hb := rpow_one_add_le_one_add_mul_self (s := -(1 / x)) (by linarith)
    (p := 3 / 8) (by norm_num) (by norm_num)
  have e3 : x ^ (3 / 8 : ℝ) = x / x ^ (5 / 8 : ℝ) := by
    have h := Real.rpow_sub hx0 1 (5 / 8 : ℝ)
    rw [Real.rpow_one] at h
    rw [← h]
    norm_num
  have hp5 : 0 < x ^ (5 / 8 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have e2 : 1 / x ^ (5 / 8 : ℝ) = x ^ (3 / 8 : ℝ) * (1 / x) := by
    rw [e3]
    field_simp
  rw [h1, Real.mul_rpow hx0.le hnn, e2]
  have hp : 0 ≤ x ^ (3 / 8 : ℝ) := Real.rpow_nonneg hx0.le _
  have h2 := mul_le_mul_of_nonneg_left hb hp
  linarith

theorem sum_g_le (N : ℕ) :
    ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) ^ (5 / 8 : ℝ) ≤ 8 / 3 * (N : ℝ) ^ (3 / 8 : ℝ) := by
  induction N with
  | zero =>
    rw [Finset.sum_range_zero]
    positivity
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h := step ((N : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) N])
    rw [add_sub_cancel_right] at h
    push_cast
    linarith

theorem psi_zero : psi 0 = 0 := by simp [psi]

theorem psi_le (D : ℝ) (hD : 0 ≤ D)
    (h1 : ∀ Y : ℕ, 1 ≤ Y → |psi Y - (Y : ℝ)| ≤ D * (Y : ℝ) ^ (5 / 8 : ℝ)) (n : ℕ) :
    psi n ≤ (1 + D) * (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · rw [h, psi_zero]
    simp
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    have h2 := (abs_le.mp (h1 n h)).2
    have h3 : (n : ℝ) ^ (5 / 8 : ℝ) ≤ (n : ℝ) := by
      have h4 := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (5 / 8 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at h4
    have h5 := mul_le_mul_of_nonneg_left h3 hD
    linarith

theorem KL (D : ℝ) (hD : 0 ≤ D) (hψ : ∀ n : ℕ, psi n ≤ D * (n : ℝ)) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N,
        ArithmeticFunction.vonMangoldt n * ((N : ℝ) / (n : ℝ)) ^ (5 / 8 : ℝ) ≤
      8 / 3 * D * (N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · rw [h0]
    simp
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hpos
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      ArithmeticFunction.vonMangoldt n * ((N : ℝ) / (n : ℝ)) ^ (5 / 8 : ℝ) =
        (N : ℝ) ^ (5 / 8 : ℝ) *
          (ArithmeticFunction.vonMangoldt n * (1 / (n : ℝ) ^ (5 / 8 : ℝ))) := by
    intro n _
    rw [Real.div_rpow hN0.le (Nat.cast_nonneg n)]
    ring
  have hshift : ∑ n ∈ Finset.Icc 1 N,
      ArithmeticFunction.vonMangoldt n * (1 / (n : ℝ) ^ (5 / 8 : ℝ)) =
      ∑ k ∈ Finset.range N,
        ArithmeticFunction.vonMangoldt (k + 1) * (1 / ((k : ℝ) + 1) ^ (5 / 8 : ℝ)) := by
    rw [sum_shift]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Nat.cast_add, Nat.cast_one]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hshift]
  have hDn : ∀ n, 0 ≤ ∑ k ∈ Finset.range n, (D - ArithmeticFunction.vonMangoldt (k + 1)) := by
    intro n
    have e : ∑ k ∈ Finset.range n, ArithmeticFunction.vonMangoldt (k + 1) = psi n :=
      (sum_shift (fun m => ArithmeticFunction.vonMangoldt m) n).symm
    rw [Finset.sum_sub_distrib, e]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h := hψ n
    linarith
  have hg : ∀ k : ℕ, 1 / (((k + 1 : ℕ) : ℝ) + 1) ^ (5 / 8 : ℝ) ≤
      1 / ((k : ℝ) + 1) ^ (5 / 8 : ℝ) := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    apply one_div_le_one_div_of_le (Real.rpow_pos_of_pos hk _)
    apply Real.rpow_le_rpow hk.le _ (by norm_num)
    push_cast
    linarith
  have hg0 : ∀ k : ℕ, 0 ≤ 1 / ((k : ℝ) + 1) ^ (5 / 8 : ℝ) := fun k => by positivity
  have hab := abel (fun k => D - ArithmeticFunction.vonMangoldt (k + 1))
    (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ (5 / 8 : ℝ)) hDn hg hg0 N
  have hsplit : ∑ k ∈ Finset.range N, (D - ArithmeticFunction.vonMangoldt (k + 1)) *
        (1 / ((k : ℝ) + 1) ^ (5 / 8 : ℝ)) =
      D * ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) ^ (5 / 8 : ℝ) -
        ∑ k ∈ Finset.range N,
          ArithmeticFunction.vonMangoldt (k + 1) * (1 / ((k : ℝ) + 1) ^ (5 / 8 : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hab' : 0 ≤ D * ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) ^ (5 / 8 : ℝ) -
        ∑ k ∈ Finset.range N,
          ArithmeticFunction.vonMangoldt (k + 1) * (1 / ((k : ℝ) + 1) ^ (5 / 8 : ℝ)) := by
    rw [← hsplit]
    exact hab
  have hsg := sum_g_le N
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ∑ k ∈ Finset.range N,
      ArithmeticFunction.vonMangoldt (k + 1) * (1 / ((k : ℝ) + 1) ^ (5 / 8 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) ^ (5 / 8 : ℝ) :=
    ⟨_, rfl⟩
  rw [← hSdef, ← hGdef] at hab'
  rw [← hGdef] at hsg
  rw [← hSdef]
  have h58 : (N : ℝ) ^ (5 / 8 : ℝ) * (N : ℝ) ^ (3 / 8 : ℝ) = N := by
    rw [← Real.rpow_add hN0]
    norm_num
  have hp : 0 ≤ (N : ℝ) ^ (5 / 8 : ℝ) := Real.rpow_nonneg hN0.le _
  calc (N : ℝ) ^ (5 / 8 : ℝ) * S ≤ (N : ℝ) ^ (5 / 8 : ℝ) * (D * G) :=
        mul_le_mul_of_nonneg_left (by linarith) hp
    _ ≤ (N : ℝ) ^ (5 / 8 : ℝ) * (D * (8 / 3 * (N : ℝ) ^ (3 / 8 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsg hD) hp
    _ = 8 / 3 * D * ((N : ℝ) ^ (5 / 8 : ℝ) * (N : ℝ) ^ (3 / 8 : ℝ)) := by ring
    _ = 8 / 3 * D * (N : ℝ) := by rw [h58]

theorem main (D M : ℝ) (hD : 1 ≤ D)
    (h1 : ∀ Y : ℕ, 1 ≤ Y → |psi Y - (Y : ℝ)| ≤ D * (Y : ℝ) ^ (5 / 8 : ℝ))
    (h3 : ∀ N : ℕ, 1 ≤ N →
      |∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n / (n : ℝ) -
        Real.log (N : ℝ)| ≤ M) :
    ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 2 ≤ N →
        |(Finset.sum (Finset.Icc 1 N) (fun n : ℕ =>
            ArithmeticFunction.vonMangoldt n * Real.log (n : ℝ))) +
          (Finset.sum (Finset.Icc 1 N) (fun m : ℕ =>
            ArithmeticFunction.vonMangoldt m *
              Finset.sum (Finset.Icc 1 (N / m)) (fun n : ℕ =>
                ArithmeticFunction.vonMangoldt n))) -
          2 * (N : ℝ) * Real.log (N : ℝ)| ≤ C * (N : ℝ) := by
  have hD0 : 0 ≤ D := by linarith
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (h3 1 le_rfl)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 8 / 3 * (1 + D) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    positivity
  refine ⟨8 / 3 * D + 8 / 5 * K + M + (D + 1) * K + 1, by positivity, ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := by omega
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = ∑ n ∈ Finset.Icc 1 N,
      ArithmeticFunction.vonMangoldt n * ((N : ℝ) / (n : ℝ)) ^ (5 / 8 : ℝ) := ⟨_, rfl⟩
  have hL : L ≤ K * (N : ℝ) := by
    rw [hLdef, hK]
    have h := KL (1 + D) (by linarith) (psi_le D hD0 h1) N
    linarith
  have hfacts : ∀ n ∈ Finset.Icc 1 N, (0 : ℝ) < (n : ℝ) ∧ (1 : ℝ) ≤ (N : ℝ) / (n : ℝ) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn.2
    exact ⟨hn0, (one_le_div hn0).mpr hnN⟩
  have hL0 : 0 ≤ L := by
    rw [hLdef]
    apply Finset.sum_nonneg
    intro n hn
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (Real.rpow_nonneg (by linarith [(hfacts n hn).2]) _)
  obtain ⟨R1, hR1def⟩ : ∃ R1 : ℝ, R1 = ∑ n ∈ Finset.Icc 1 N,
      ArithmeticFunction.vonMangoldt n * Real.log ((N : ℝ) / (n : ℝ)) := ⟨_, rfl⟩
  have hA : ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * Real.log (n : ℝ) =
      psi N * Real.log (N : ℝ) - R1 := by
    rw [hR1def, psi, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨hn0, _⟩ := hfacts n hn
    rw [Real.log_div hN0.ne' hn0.ne']
    ring
  have hR1nn : 0 ≤ R1 := by
    rw [hR1def]
    apply Finset.sum_nonneg
    intro n hn
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_nonneg (hfacts n hn).2)
  have hR1le : R1 ≤ 8 / 5 * L := by
    rw [hR1def, hLdef, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    obtain ⟨hn0, hge⟩ := hfacts n hn
    have hlog := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ (N : ℝ) / (n : ℝ))
      (by norm_num : (0 : ℝ) < 5 / 8)
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have h := mul_le_mul_of_nonneg_left hlog hΛ
    calc ArithmeticFunction.vonMangoldt n * Real.log ((N : ℝ) / (n : ℝ))
        ≤ ArithmeticFunction.vonMangoldt n * (((N : ℝ) / (n : ℝ)) ^ (5 / 8 : ℝ) / (5 / 8)) := h
      _ = 8 / 5 * (ArithmeticFunction.vonMangoldt n * ((N : ℝ) / (n : ℝ)) ^ (5 / 8 : ℝ)) := by
          ring
  have hψN := h1 N hN1
  have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  have hlogN : Real.log (N : ℝ) ≤ 8 / 3 * (N : ℝ) ^ (3 / 8 : ℝ) := by
    have h := Real.log_le_rpow_div hN0.le (by norm_num : (0 : ℝ) < 3 / 8)
    linarith
  have h58 : (N : ℝ) ^ (5 / 8 : ℝ) * (N : ℝ) ^ (3 / 8 : ℝ) = N := by
    rw [← Real.rpow_add hN0]
    norm_num
  have hp58 : 0 ≤ (N : ℝ) ^ (5 / 8 : ℝ) := Real.rpow_nonneg hN0.le _
  have hAerr : |(psi N - (N : ℝ)) * Real.log (N : ℝ)| ≤ 8 / 3 * D * (N : ℝ) := by
    rw [abs_mul, abs_of_nonneg hlogN0]
    calc |psi N - (N : ℝ)| * Real.log (N : ℝ)
        ≤ (D * (N : ℝ) ^ (5 / 8 : ℝ)) * (8 / 3 * (N : ℝ) ^ (3 / 8 : ℝ)) :=
          mul_le_mul hψN hlogN hlogN0 (mul_nonneg hD0 hp58)
      _ = 8 / 3 * D * ((N : ℝ) ^ (5 / 8 : ℝ) * (N : ℝ) ^ (3 / 8 : ℝ)) := by ring
      _ = 8 / 3 * D * (N : ℝ) := by rw [h58]
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = ∑ n ∈ Finset.Icc 1 N,
      ArithmeticFunction.vonMangoldt n / (n : ℝ) := ⟨_, rfl⟩
  have hT := h3 N hN1
  rw [← hTdef] at hT
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = ∑ m ∈ Finset.Icc 1 N,
      ArithmeticFunction.vonMangoldt m * (psi (N / m) - (N : ℝ) / (m : ℝ)) := ⟨_, rfl⟩
  have hB : ∑ m ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt m *
        ∑ n ∈ Finset.Icc 1 (N / m), ArithmeticFunction.vonMangoldt n =
      (N : ℝ) * T + E := by
    rw [hTdef, hEdef, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    have e : ∑ n ∈ Finset.Icc 1 (N / m), ArithmeticFunction.vonMangoldt n = psi (N / m) := rfl
    rw [e]
    ring
  have hEle : |E| ≤ (D + 1) * L := by
    rw [hEdef, hLdef, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro m hm
    obtain ⟨hm0, hge⟩ := hfacts m hm
    have hmI := Finset.mem_Icc.mp hm
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt m := ArithmeticFunction.vonMangoldt_nonneg
    have hY1 : 1 ≤ N / m := Nat.div_pos hmI.2 (by omega)
    have hYle : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := Nat.cast_div_le
    have hYgt : (N : ℝ) / (m : ℝ) < ((N / m : ℕ) : ℝ) + 1 := by
      have h := Nat.lt_floor_add_one ((N : ℝ) / (m : ℝ))
      rwa [Nat.floor_div_eq_div] at h
    have hY0 : (0 : ℝ) ≤ ((N / m : ℕ) : ℝ) := Nat.cast_nonneg _
    have hpow : ((N / m : ℕ) : ℝ) ^ (5 / 8 : ℝ) ≤ ((N : ℝ) / (m : ℝ)) ^ (5 / 8 : ℝ) :=
      Real.rpow_le_rpow hY0 hYle (by norm_num)
    have hone : (1 : ℝ) ≤ ((N : ℝ) / (m : ℝ)) ^ (5 / 8 : ℝ) :=
      Real.one_le_rpow hge (by norm_num)
    have hψ := abs_le.mp (h1 (N / m) hY1)
    have hDp := mul_le_mul_of_nonneg_left hpow hD0
    have habs : |psi (N / m) - (N : ℝ) / (m : ℝ)| ≤
        (D + 1) * ((N : ℝ) / (m : ℝ)) ^ (5 / 8 : ℝ) := by
      rw [abs_le]
      constructor <;> linarith [hψ.1, hψ.2]
    rw [abs_mul, abs_of_nonneg hΛ]
    calc ArithmeticFunction.vonMangoldt m * |psi (N / m) - (N : ℝ) / (m : ℝ)|
        ≤ ArithmeticFunction.vonMangoldt m * ((D + 1) * ((N : ℝ) / (m : ℝ)) ^ (5 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left habs hΛ
      _ = (D + 1) * (ArithmeticFunction.vonMangoldt m * ((N : ℝ) / (m : ℝ)) ^ (5 / 8 : ℝ)) := by
          ring
  rw [hA, hB]
  have hT' := abs_le.mp hT
  have hE' := abs_le.mp hEle
  have hAe := abs_le.mp hAerr
  have hNT1 := mul_le_mul_of_nonneg_left hT'.1 hN0.le
  have hNT2 := mul_le_mul_of_nonneg_left hT'.2 hN0.le
  have hKL : (D + 1) * L ≤ (D + 1) * (K * (N : ℝ)) :=
    mul_le_mul_of_nonneg_left hL (by linarith)
  rw [abs_le]
  constructor <;> linarith [hAe.1, hAe.2, hE'.1, hE'.2]

theorem h1_of (C : ℝ) (hC : 0 < C)
    (hψ : ∀ Y : ℕ, 2 ≤ Y →
      |(∑ k ∈ Finset.range (Y + 1), ArithmeticFunction.vonMangoldt k) - (Y : ℝ)| ≤
        C * Real.sqrt (Y : ℝ) * (Real.log (2 * (Y : ℝ))) ^ 2)
    (Y : ℕ) (hY : 1 ≤ Y) :
    |psi Y - (Y : ℝ)| ≤ max (512 * C) 1 * (Y : ℝ) ^ (5 / 8 : ℝ) := by
  have hrange : ∀ Z : ℕ, ∑ k ∈ Finset.range (Z + 1), ArithmeticFunction.vonMangoldt k =
      psi Z := by
    intro Z
    rw [Finset.sum_range_succ', ArithmeticFunction.map_zero, add_zero]
    exact (sum_shift (fun m => ArithmeticFunction.vonMangoldt m) Z).symm
  rcases Nat.lt_or_ge Y 2 with hlt | hge
  · have hY1 : Y = 1 := by omega
    subst hY1
    have h0 : psi 1 = 0 := by simp [psi]
    rw [h0, Nat.cast_one, Real.one_rpow, mul_one, zero_sub, abs_neg, abs_one]
    exact le_max_right _ _
  · have hb := Conjectures.Goldbach.Hoheisel1930FirstSublinearPrimeGapPowerAux.psi_bound hC
      (fun Z => ∑ k ∈ Finset.range (Z + 1), ArithmeticFunction.vonMangoldt k) hψ Y hge
    simp only [hrange] at hb
    have hp : 0 ≤ (Y : ℝ) ^ (5 / 8 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)

end Conjectures.Goldbach.Erdos1949Selberg1949ElementarySelbergSymmetryFormulaAux

theorem Conjectures.Goldbach.Erdos1949Selberg1949ElementarySelbergSymmetryFormula : (letI := Classical.propDecidable;
∃ C : ℝ, 0 < C ∧
  ∀ N : ℕ, 2 ≤ N →
    |(Finset.sum (Finset.Icc 1 N) (fun n : ℕ =>
        ArithmeticFunction.vonMangoldt n * Real.log (n : ℝ))) +
      (Finset.sum (Finset.Icc 1 N) (fun m : ℕ =>
        ArithmeticFunction.vonMangoldt m *
          Finset.sum (Finset.Icc 1 (N / m)) (fun n : ℕ =>
            ArithmeticFunction.vonMangoldt n))) -
      2 * (N : ℝ) * Real.log (N : ℝ)| ≤ C * (N : ℝ)) := by
  obtain ⟨C, hC, hAP⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine Conjectures.Goldbach.Erdos1949Selberg1949ElementarySelbergSymmetryFormulaAux.main (max (512 * C) 1) (Real.log 4 + 8) (le_max_right _ _) ?_ ?_
  · intro Y hY
    exact Conjectures.Goldbach.Erdos1949Selberg1949ElementarySelbergSymmetryFormulaAux.h1_of C hC
      (fun Z hZ => Conjectures.Goldbach.Hoheisel1930FirstSublinearPrimeGapPowerAux.ap_one C Z
        (hAP 1 0 Z Nat.one_pos (Nat.coprime_one_right 0) hZ)) Y hY
  · intro N hN
    have h := AnalyticNumberTheory.PrimeDistribution.abs_sum_vonMangoldt_div_sub_log_le
      (x := (N : ℝ)) (by exact_mod_cast hN)
    rwa [Nat.floor_natCast] at h

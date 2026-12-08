import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.FiniteSingularProductLower
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.KcDeviationAdditiveStructure.P0
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B1
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B2
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B4
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B3d

namespace KCDevAdd

open Complex Real Finset MeasureTheory Set Filter
open scoped BigOperators Topology Interval Classical

/-! ### Part 1: Prime-power discrepancy for FSum^2 -/

private lemma b5_sum_biUnion_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤
        (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have hsub : t a ∪ s.biUnion t = t a ∪ (s.biUnion t \ t a) := by simp
      rw [hsub, Finset.sum_union disjoint_sdiff_self_right]
      exact add_le_add le_rfl
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset : s.biUnion t \ t a ⊆ s.biUnion t)
          (fun _ _ _ => hf _))
    linarith

private lemma b5_sum_image_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (g : α → β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.image g, f b ≤ ∑ a ∈ s, f (g a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem hmem]
      linarith [hf (g a)]
    · rw [Finset.sum_insert hmem]
      linarith

private lemma b5_wPrime_le_vonMangoldt (k : ℕ) :
    0 ≤ wPrime k ∧ wPrime k ≤ ArithmeticFunction.vonMangoldt k := by
  unfold wPrime
  split_ifs with hp
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    exact ⟨Real.log_nonneg (by exact_mod_cast hp.one_le), le_rfl⟩
  · exact ⟨le_rfl, ArithmeticFunction.vonMangoldt_nonneg⟩

private lemma b5_vonMangoldt_sub_wPrime_eq_zero {k : ℕ} (hk : ¬ (IsPrimePow k ∧ ¬ k.Prime)) :
    ArithmeticFunction.vonMangoldt k - wPrime k = 0 := by
  by_cases hp : k.Prime
  · simp [wPrime, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · have hnp : ¬ IsPrimePow k := fun h => hk ⟨h, hp⟩
    rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp]
    simp [wPrime, hp]

private lemma b5_sum_proper_prime_powers (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (ArithmeticFunction.vonMangoldt k - wPrime k) ≤
      Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
  have hn_pos : 0 < n := by omega
  have hn_ne : n ≠ 0 := by omega
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  let S : Finset ℕ := (Finset.range (Nat.sqrt n + 1)).filter Nat.Prime
  let J : ℕ → Finset ℕ := fun p => Finset.Icc 2 (Nat.log p n)
  let U : Finset ℕ := S.biUnion (fun p => (J p).image (fun j => p ^ j))
  let F : Finset ℕ := (Finset.range (n + 1)).filter (fun k => IsPrimePow k ∧ ¬ k.Prime)
  have hF_sub : F ⊆ U := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkr, hpp, hnp⟩
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)
    rcases hpp with ⟨p, j, hp', hjpos, rfl⟩
    have hp : p.Prime := Nat.prime_iff.mpr hp'
    have hj2 : 2 ≤ j := by
      by_contra hlt
      have hj1 : j = 1 := by omega
      subst hj1
      simp at hnp
      exact hnp hp
    have hp2_le : p * p ≤ n := by
      calc
        p * p = p ^ 2 := by ring
        _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj2
        _ ≤ n := hkn
    have hpS : p ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr hp2_le)), hp⟩
    have hjJ : j ∈ J p :=
      Finset.mem_Icc.mpr ⟨hj2, Nat.le_log_of_pow_le hp.one_lt hkn⟩
    exact Finset.mem_biUnion.mpr ⟨p, hpS, Finset.mem_image.mpr ⟨j, hjJ, rfl⟩⟩
  have hterm_nn : ∀ k, 0 ≤ ArithmeticFunction.vonMangoldt k - wPrime k := fun k =>
    sub_nonneg.mpr (b5_wPrime_le_vonMangoldt k).2
  have hF_eq : ∑ k ∈ Finset.range (n + 1), (ArithmeticFunction.vonMangoldt k - wPrime k) =
      ∑ k ∈ F, (ArithmeticFunction.vonMangoldt k - wPrime k) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k hkr hkF
    have hnot : ¬ (IsPrimePow k ∧ ¬ k.Prime) := fun h => hkF (Finset.mem_filter.mpr ⟨hkr, h⟩)
    exact b5_vonMangoldt_sub_wPrime_eq_zero hnot
  have hS_card : (S.card : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hsub : S ⊆ Finset.Icc 1 (Nat.sqrt n) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpr, hpp⟩
      exact Finset.mem_Icc.mpr ⟨hpp.one_le, Nat.lt_succ_iff.mp (Finset.mem_range.mp hpr)⟩
    have hcard : S.card ≤ Nat.sqrt n := by
      calc
        S.card ≤ (Finset.Icc 1 (Nat.sqrt n)).card := Finset.card_le_card hsub
        _ = Nat.sqrt n := by simp
    have hsq : ((Nat.sqrt n : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by
      have : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
      have hcast : ((Nat.sqrt n * Nat.sqrt n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      simpa only [Nat.cast_mul, sq] using hcast
    exact (Nat.cast_le.mpr hcard).trans (Real.le_sqrt_of_sq_le hsq)
  have hinner : ∀ p ∈ S, ∑ j ∈ J p, ArithmeticFunction.vonMangoldt (p ^ j) ≤ Real.log (n : ℝ) := by
    intro p hpS
    have hp : p.Prime := (Finset.mem_filter.mp hpS).2
    have hval : ∀ j ∈ J p, ArithmeticFunction.vonMangoldt (p ^ j) = Real.log (p : ℝ) := by
      intro j hj
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    have hJcard : ((J p).card : ℝ) ≤ (Nat.log p n : ℝ) := by
      have : (J p).card ≤ Nat.log p n := by
        dsimp [J]
        rw [Nat.card_Icc]
        omega
      exact_mod_cast this
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
    have hpow_le : ((p : ℝ) ^ (Nat.log p n)) ≤ (n : ℝ) := by
      have hnat : p ^ Nat.log p n ≤ n := Nat.pow_log_le_self p hn_ne
      exact_mod_cast hnat
    have hlog_pow : (Nat.log p n : ℝ) * Real.log (p : ℝ) ≤ Real.log (n : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos hp_pos _) hpow_le
    exact (mul_le_mul_of_nonneg_right hJcard hlogp_nn).trans hlog_pow
  calc
    ∑ k ∈ Finset.range (n + 1), (ArithmeticFunction.vonMangoldt k - wPrime k)
        = ∑ k ∈ F, (ArithmeticFunction.vonMangoldt k - wPrime k) := hF_eq
    _ ≤ ∑ k ∈ F, ArithmeticFunction.vonMangoldt k :=
        Finset.sum_le_sum (fun k _ => sub_le_self _ (b5_wPrime_le_vonMangoldt k).1)
    _ ≤ ∑ k ∈ U, ArithmeticFunction.vonMangoldt k :=
        Finset.sum_le_sum_of_subset_of_nonneg hF_sub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ ∑ p ∈ S, ∑ k ∈ (J p).image (fun j => p ^ j), ArithmeticFunction.vonMangoldt k :=
        b5_sum_biUnion_le S _ _ (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ ∑ p ∈ S, ∑ j ∈ J p, ArithmeticFunction.vonMangoldt (p ^ j) :=
        Finset.sum_le_sum (fun p _ => b5_sum_image_le (J p) _ _ (fun _ => ArithmeticFunction.vonMangoldt_nonneg))
    _ ≤ ∑ _p ∈ S, Real.log (n : ℝ) := Finset.sum_le_sum hinner
    _ = (S.card : ℝ) * Real.log (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.sqrt (n : ℝ) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right hS_card hlog_nn

private lemma b5_vonMangoldt_le_log_of_le {k n : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    ArithmeticFunction.vonMangoldt k ≤ Real.log (n : ℝ) := by
  by_cases hk : k = 0
  · subst hk
    simpa using Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ))
  · exact (ArithmeticFunction.vonMangoldt_le_log (n := k)).trans
      (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hk) (by exact_mod_cast hkn))

private lemma b5_prime_power_discrepancy :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ (N : ℝ) (n : ℕ),
      9 ≤ N → N ≤ (n : ℝ) → (n : ℝ) ≤ 2 * N →
      ‖fourierCoeff (fun x : AddCircle (1 : ℝ) => (FSum N x) ^ 2) (n : ℤ) -
        ((Real.exp (-(n : ℝ) / N) * RPrime n : ℝ) : ℂ)‖ ≤ C1 * N ^ (5 / 8 : ℝ) := by
  let C1 : ℝ := 2 * Real.sqrt 2 * (16 * (2 : ℝ) ^ (1 / 16 : ℝ)) ^ 2
  refine ⟨C1, by dsimp [C1]; positivity, ?_⟩
  intro N n hN hNn hn2N
  have hN1 : 1 ≤ N := by linarith
  have hNpos : 0 < N := by linarith
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hcoeff : fourierCoeff (fun x : AddCircle (1 : ℝ) => (FSum N x) ^ 2) (n : ℤ) =
      ((Real.exp (-(n : ℝ) / N) * ∑ k ∈ Finset.range (n + 1),
        ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (n - k) : ℝ) : ℂ) :=
    GoldbachDensityCircle.mangoldt_series_coefficient hN1 n
  rw [hcoeff, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hdiff_eq :
      Real.exp (-(n : ℝ) / N) *
          (∑ k ∈ Finset.range (n + 1),
            ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (n - k)) -
        Real.exp (-(n : ℝ) / N) * RPrime n =
      Real.exp (-(n : ℝ) / N) *
        ∑ k ∈ Finset.range (n + 1),
          (ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (n - k) -
            wPrime k * wPrime (n - k)) := by
    unfold RPrime
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  rw [hdiff_eq]
  have hterm_nn : ∀ k ∈ Finset.range (n + 1),
      0 ≤ ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (n - k) -
        wPrime k * wPrime (n - k) := by
    intro k _
    have h1 := b5_wPrime_le_vonMangoldt k
    have h2 := b5_wPrime_le_vonMangoldt (n - k)
    nlinarith
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (n + 1),
      (ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (n - k) -
        wPrime k * wPrime (n - k)) := Finset.sum_nonneg hterm_nn
  rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hsum_nn)]
  have hexp_le1 : Real.exp (-(n : ℝ) / N) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by rw [neg_div]; exact neg_nonpos.mpr (div_nonneg hn_pos.le hNpos.le))
  have hterm_le : ∀ k ∈ Finset.range (n + 1),
      ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (n - k) -
        wPrime k * wPrime (n - k) ≤
      (ArithmeticFunction.vonMangoldt k - wPrime k) * Real.log (n : ℝ) +
        Real.log (n : ℝ) * (ArithmeticFunction.vonMangoldt (n - k) - wPrime (n - k)) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 := b5_wPrime_le_vonMangoldt k
    have h2 := b5_wPrime_le_vonMangoldt (n - k)
    have hlk : wPrime k ≤ Real.log (n : ℝ) := h1.2.trans (b5_vonMangoldt_le_log_of_le hn1 hkn)
    have hlnk : ArithmeticFunction.vonMangoldt (n - k) ≤ Real.log (n : ℝ) :=
      b5_vonMangoldt_le_log_of_le hn1 (Nat.sub_le n k)
    have hident :
        ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (n - k) -
          wPrime k * wPrime (n - k) =
        (ArithmeticFunction.vonMangoldt k - wPrime k) * ArithmeticFunction.vonMangoldt (n - k) +
          wPrime k * (ArithmeticFunction.vonMangoldt (n - k) - wPrime (n - k)) := by ring
    rw [hident]
    exact add_le_add
      (mul_le_mul_of_nonneg_left hlnk (sub_nonneg.mpr h1.2))
      (mul_le_mul_of_nonneg_right hlk (sub_nonneg.mpr h2.2))
  have hrefl : ∑ k ∈ Finset.range (n + 1),
      (ArithmeticFunction.vonMangoldt (n - k) - wPrime (n - k)) =
      ∑ k ∈ Finset.range (n + 1), (ArithmeticFunction.vonMangoldt k - wPrime k) := by
    simpa only [Nat.add_sub_cancel] using
      Finset.sum_range_reflect (fun k => ArithmeticFunction.vonMangoldt k - wPrime k) (n + 1)
  have hsum_bd : ∑ k ∈ Finset.range (n + 1),
      (ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (n - k) -
        wPrime k * wPrime (n - k)) ≤
      2 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
    have h1 := Finset.sum_le_sum hterm_le
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hrefl] at h1
    have h2 := b5_sum_proper_prime_powers n hn1
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    nlinarith
  have hsqrt_bd : Real.sqrt (n : ℝ) ≤ Real.sqrt 2 * N ^ (1 / 2 : ℝ) := by
    calc
      Real.sqrt (n : ℝ) ≤ Real.sqrt (2 * N) := Real.sqrt_le_sqrt hn2N
      _ = Real.sqrt 2 * Real.sqrt N := Real.sqrt_mul (by norm_num) N
      _ = Real.sqrt 2 * N ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow N]
  have hlog_bd : Real.log (n : ℝ) ≤ (16 * (2 : ℝ) ^ (1 / 16 : ℝ)) * N ^ (1 / 16 : ℝ) := by
    have h1 : Real.log (n : ℝ) ≤ Real.log (2 * N) := Real.log_le_log hn_pos hn2N
    have h2 := Real.log_le_rpow_div (show (0 : ℝ) ≤ 2 * N by linarith)
      (show (0 : ℝ) < 1 / 16 by norm_num)
    have h3 : (2 * N) ^ (1 / 16 : ℝ) / (1 / 16 : ℝ) =
        (16 * (2 : ℝ) ^ (1 / 16 : ℝ)) * N ^ (1 / 16 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hNpos.le]
      ring
    linarith
  have hlog2_bd : (Real.log (n : ℝ)) ^ 2 ≤
      (16 * (2 : ℝ) ^ (1 / 16 : ℝ)) ^ 2 * N ^ (1 / 8 : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hsq := pow_le_pow_left₀ hlog_nn hlog_bd 2
    rw [mul_pow, ← Real.rpow_natCast (N ^ (1 / 16 : ℝ)) 2, ← Real.rpow_mul hNpos.le] at hsq
    norm_num at hsq
    exact hsq
  calc
    Real.exp (-(n : ℝ) / N) *
        ∑ k ∈ Finset.range (n + 1),
          (ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (n - k) -
            wPrime k * wPrime (n - k))
        ≤ 1 * (2 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2) :=
          mul_le_mul hexp_le1 hsum_bd hsum_nn zero_le_one
    _ = 2 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := one_mul _
    _ ≤ 2 * (Real.sqrt 2 * N ^ (1 / 2 : ℝ)) *
          ((16 * (2 : ℝ) ^ (1 / 16 : ℝ)) ^ 2 * N ^ (1 / 8 : ℝ)) := by gcongr
    _ = C1 * (N ^ (1 / 2 : ℝ) * N ^ (1 / 8 : ℝ)) := by dsimp [C1]; ring
    _ = C1 * N ^ (5 / 8 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num

/-! ### Part 2: Weighted Euler bound with exponent 7/8 -/

private lemma b5_rpow_times_atom_le {n p : ℕ} (hp : p.Prime) (h : ¬ p ∣ n) :
    (p : ℝ) ^ (7 / 8 : ℝ) * |GoldbachDensity.localTerm n p| ≤ 4 * (p : ℝ) ^ (-(9 / 8 : ℝ)) := by
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p : ℝ) := by linarith
  have hd : 0 < (p : ℝ) - 1 := by linarith
  have he : (p : ℝ) ^ (-(9 / 8 : ℝ)) = (p : ℝ) ^ (7 / 8 : ℝ) / (p : ℝ) ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_sub hp0]
    norm_num
  rw [he, GoldbachDensity.localTerm, ite_eq_right h, abs_div, abs_neg, abs_one,
    abs_of_nonneg (sq_nonneg _), mul_one_div, mul_div_assoc']
  apply (div_le_div_iff₀ (sq_pos_of_pos hd) (sq_pos_of_pos hp0)).2
  have hh : (p : ℝ) ^ 2 ≤ 4 * ((p : ℝ) - 1) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp2) (by linarith : 0 ≤ 3 * (p : ℝ) - 2)]
  have hrp : 0 ≤ (p : ℝ) ^ (7 / 8 : ℝ) := Real.rpow_nonneg hp0.le _
  nlinarith only [mul_le_mul_of_nonneg_left hh hrp]

private lemma b5_rpow_times_atom_le_two {n p : ℕ} (hp : p.Prime) (h : p ∣ n) :
    (p : ℝ) ^ (7 / 8 : ℝ) * |GoldbachDensity.localTerm n p| ≤ 2 := by
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp1 : 1 ≤ (p : ℝ) := by linarith
  have hd : 0 < (p : ℝ) - 1 := by linarith
  have hrp : (p : ℝ) ^ (7 / 8 : ℝ) ≤ (p : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num : (7 / 8 : ℝ) ≤ 1)
  rw [GoldbachDensity.localTerm, ite_eq_left h, abs_of_nonneg (one_div_pos.mpr hd).le, mul_one_div]
  apply (div_le_iff₀ hd).2
  linarith

private lemma b5_prime_divisor_product_le {n : ℕ} (hn : 0 < n) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) {ε : ℝ} (he : 0 < ε) :
    (∏ p ∈ S, if p ∣ n then (p : ℝ) ^ ε else 1) ≤ (n : ℝ) ^ ε := by
  let D := S.filter (fun p => p ∣ n)
  have hD : D ⊆ n.primeFactors := by
    intro p hp
    have h := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hS p h.1, h.2, hn.ne'⟩
  rw [← Finset.prod_filter]
  have hprod : ∀ U : Finset ℕ, (∏ p ∈ U, (p : ℝ) ^ ε) = ((∏ p ∈ U, p : ℕ) : ℝ) ^ ε := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | insert a U ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Nat.cast_mul,
        Real.mul_rpow (by positivity) (by positivity)]
  rw [hprod]
  apply Real.rpow_le_rpow (by positivity) _ he.le
  exact_mod_cast Nat.le_of_dvd hn
    ((Finset.prod_dvd_prod_of_subset _ _ id hD).trans (Nat.prod_primeFactors_dvd n))

private lemma b5_weighted_euler_bound :
    ∃ CE : ℝ, 0 < CE ∧ ∀ (n P : ℕ), 0 < n →
      (∏ p ∈ GoldbachDensity.primesThrough P,
        (1 + (p : ℝ) ^ (7 / 8 : ℝ) * |GoldbachDensity.localTerm n p|)) ≤
        CE * (n : ℝ) ^ (1 / 32 : ℝ) := by
  have he : (0 : ℝ) < 1 / 32 := by norm_num
  have htop := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (htop.eventually_ge_atTop 3)
  let f := fun p : ℕ => 4 * (p : ℝ) ^ (-(9 / 8 : ℝ))
  have hf : Summable f :=
    (Real.summable_nat_rpow.mpr (by norm_num : -(9 / 8 : ℝ) < -1)).mul_left 4
  let A := ∑' p, f p
  refine ⟨Real.exp A * 3 ^ K, by positivity, ?_⟩
  intro n P hn
  let S := GoldbachDensity.primesThrough P
  have hS : ∀ p ∈ S, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
  let b := fun p : ℕ => if p < K then (3 : ℝ) else 1
  let c := fun p : ℕ => if p ∣ n then (p : ℝ) ^ (1 / 32 : ℝ) else 1
  have fpos (p : ℕ) : 0 ≤ f p := by dsimp [f]; positivity
  have b1 (p : ℕ) : 1 ≤ b p := by dsimp [b]; split_ifs <;> norm_num
  have hpbound (p : ℕ) (hp : p ∈ S) :
      1 + (p : ℝ) ^ (7 / 8 : ℝ) * |GoldbachDensity.localTerm n p| ≤ Real.exp (f p) * b p * c p := by
    have hexp : 1 ≤ Real.exp (f p) := Real.one_le_exp (fpos p)
    by_cases hd : p ∣ n
    · have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast (hS p hp).one_le
      have hc : 1 ≤ c p := by simpa [c, hd] using Real.one_le_rpow hp1 he.le
      have h3 : 1 + (p : ℝ) ^ (7 / 8 : ℝ) * |GoldbachDensity.localTerm n p| ≤ 3 := by
        linarith [b5_rpow_times_atom_le_two (hS p hp) hd]
      apply h3.trans
      by_cases hk : p < K
      · dsimp only [b]
        rw [ite_eq_left hk]
        nlinarith only [hexp, hc, mul_le_mul hexp hc (by norm_num) (Real.exp_pos _).le]
      · have := hK p (le_of_not_gt hk)
        simp only [b, ite_eq_right hk, mul_one, c, ite_eq_left hd] at *
        exact this.trans (le_mul_of_one_le_left (by positivity) hexp)
    · rw [show c p = 1 by simp [c, hd], mul_one]
      exact ((add_le_add le_rfl (b5_rpow_times_atom_le (hS p hp) hd)).trans (by
        linarith only [Real.add_one_le_exp (f p)] : 1 + f p ≤ Real.exp (f p))).trans
          (le_mul_of_one_le_right (Real.exp_pos _).le (b1 p))
  have h1 : ∏ p ∈ S, Real.exp (f p) ≤ Real.exp A := by
    rw [← Real.exp_sum]
    exact Real.exp_le_exp.mpr (hf.sum_le_tsum S (fun i _ => fpos i))
  have h2 : ∏ p ∈ S, b p ≤ (3 : ℝ) ^ K := by
    dsimp [b]
    rw [← Finset.prod_filter, Finset.prod_const]
    apply pow_le_pow_right₀ (by norm_num)
    simpa using Finset.card_le_card (show S.filter (fun p => p < K) ⊆ Finset.range K from
      fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
  have h3 := b5_prime_divisor_product_le hn S hS he
  calc
    _ ≤ ∏ p ∈ S, Real.exp (f p) * b p * c p :=
        Finset.prod_le_prod₀ (fun p _ => by positivity) hpbound
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    _ ≤ (Real.exp A * 3 ^ K) * (n : ℝ) ^ (1 / 32 : ℝ) := by
      apply mul_le_mul (mul_le_mul h1 h2 (Finset.prod_nonneg fun p _ => (b1 p).trans' zero_le_one)
        (Real.exp_pos _).le) h3 _ (by positivity)
      apply Finset.prod_nonneg; intro p _; split_ifs <;> positivity

private lemma b5_weighted_singular_sum (n P : ℕ) :
    (∑ s ∈ (GoldbachDensity.primesThrough P).powerset,
      ((GoldbachDensity.modulusOf s : ℝ) ^ (7 / 8 : ℝ)) * |GoldbachDensity.localProduct n s|) =
      ∏ p ∈ GoldbachDensity.primesThrough P,
        (1 + (p : ℝ) ^ (7 / 8 : ℝ) * |GoldbachDensity.localTerm n p|) := by
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro s hs
  induction s using Finset.induction_on with
  | empty => simp [GoldbachDensity.modulusOf, GoldbachDensity.localProduct]
  | insert a s ha ih =>
    have hs' := Finset.mem_powerset.mp hs
    have hh := ih (Finset.mem_powerset.mpr ((Finset.subset_insert _ _).trans hs'))
    simp only [GoldbachDensity.modulusOf, GoldbachDensity.localProduct, Finset.prod_insert ha,
      Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg _), abs_mul] at *
    linear_combination ((a : ℝ) ^ (7 / 8 : ℝ) * |GoldbachDensity.localTerm n a|) * hh

/-! ### Part 3: Major-arc Fourier coefficient expansion for JModel^2 -/

private noncomputable def b5_arithAmp (q : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)

private noncomputable def b5_ramMass (n q : ℕ) : ℂ :=
  b5_arithAmp q ^ 2 *
    ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), GoldbachDensity.rationalPhase n q a

private noncomputable def b5_arcIntegral (N P : ℝ) (q n : ℕ) : ℂ :=
  let h := GoldbachDensityCircle.arcWidth N P q
  ∫ b : ℝ in -h..h,
    Complex.exp ((↑(-2 * Real.pi * b * (n : ℝ)) : ℂ) * I) /
      (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (b : ℂ) * I) ^ 2

private lemma b5_totient_primeSupport {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    (GoldbachDensity.modulusOf S).totient = ∏ p ∈ S, (p - 1) := by
  induction S using Finset.induction_on with
  | empty => simp [GoldbachDensity.modulusOf]
  | insert p S hp ih =>
    have hP := hS p (Finset.mem_insert_self ..)
    have hS' : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    change (∏ q ∈ insert p S, q).totient = _
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.totient_mul, Nat.totient_prime hP,
      ← ih hS']
    · rfl
    · apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hP (hS' q hq)).mpr (fun e => hp (e ▸ hq))

private lemma b5_ramMass_support (n : ℕ) {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    b5_ramMass n (GoldbachDensity.modulusOf S) = (GoldbachDensity.localProduct n S : ℂ) := by
  let q := GoldbachDensity.modulusOf S
  have hF : q.primeFactors = S := Nat.primeFactors_prod hS
  have hsquare : Squarefree q := by
    have hh := Nat.squarefree_prod_primeFactors q
    rw [hF] at hh
    exact hh
  have hμ : (((ArithmeticFunction.moebius q : ℤ) : ℂ)) ^ 2 = 1 := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsquare]
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hφ : (q.totient : ℂ) = ∏ p ∈ S, ((p : ℂ) - 1) := by
    rw [show q.totient = ∏ p ∈ S, (p - 1) from b5_totient_primeSupport hS, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (hS p hp).one_le, Nat.cast_one]
  have hR : (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
      GoldbachDensity.rationalPhase n q a) =
      ∏ p ∈ S, ((if p ∣ n then (p : ℂ) else 0) - 1) :=
    GoldbachDensity.squarefree_ramanujan_sum S hS n
  change b5_arithAmp q ^ 2 * _ = _
  rw [b5_arithAmp, div_pow, hμ, hR, hφ, ← Finset.prod_pow]
  unfold GoldbachDensity.localProduct
  push_cast
  rw [one_div_mul_eq_div, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp1 : ((p : ℂ) - 1) ≠ 0 := by
    have h2 : (2 : ℕ) ≤ p := (hS p hp).two_le
    intro hzero
    have hpeq : (p : ℂ) = 1 := sub_eq_zero.mp hzero
    have hnat : p = 1 := by exact_mod_cast hpeq
    omega
  by_cases h : p ∣ n
  · simp only [GoldbachDensity.localTerm, ite_eq_left h]
    push_cast
    field_simp [hp1]
  · simp [GoldbachDensity.localTerm, h]

private lemma b5_ramMass_nonSquarefree (n : ℕ) {q : ℕ} (h : ¬ Squarefree q) :
    b5_ramMass n q = 0 := by
  simp [b5_ramMass, b5_arithAmp, ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]

private lemma b5_sum_moduli_by_support (n Q : ℕ) (I : ℕ → ℂ) :
    (∑ q ∈ Finset.Icc 1 Q, b5_ramMass n q * I q) =
      ∑ s ∈ (GoldbachDensity.primesThrough Q).powerset,
        if GoldbachDensity.modulusOf s ≤ Q then
          (GoldbachDensity.localProduct n s : ℂ) * I (GoldbachDensity.modulusOf s)
        else 0 := by
  let T := (Finset.Icc 1 Q).filter Squarefree
  let U := ((GoldbachDensity.primesThrough Q).powerset).filter
    (fun s => GoldbachDensity.modulusOf s ≤ Q)
  have hprime {s : Finset ℕ} (hs : s ∈ U) : ∀ p ∈ s, Nat.Prime p :=
    fun p hp => (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1) hp)).2
  have hF {s : Finset ℕ} (hs : s ∈ U) : (GoldbachDensity.modulusOf s).primeFactors = s :=
    Nat.primeFactors_prod (hprime hs)
  have heq : T = U.image GoldbachDensity.modulusOf := by
    ext q
    constructor
    · intro h
      obtain ⟨hi, hsq⟩ := Finset.mem_filter.mp h
      obtain ⟨hql, hqu⟩ := Finset.mem_Icc.mp hi
      have he : GoldbachDensity.modulusOf q.primeFactors = q :=
        Nat.prod_primeFactors_of_squarefree hsq
      refine Finset.mem_image.mpr ⟨q.primeFactors,
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, by rwa [he]⟩, he⟩
      intro p hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hqu)),
          (Nat.mem_primeFactors.mp hp).1⟩
    · intro h
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
      have hsqp := Nat.squarefree_prod_primeFactors (GoldbachDensity.modulusOf s)
      rw [hF hs] at hsqp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Finset.prod_pos (fun p hp => (hprime hs p hp).pos), (Finset.mem_filter.mp hs).2⟩, hsqp⟩
  have hinj : Set.InjOn GoldbachDensity.modulusOf (U : Set (Finset ℕ)) := by
    intro s hs t ht he
    exact (hF hs).symm.trans ((congrArg Nat.primeFactors he).trans (hF ht))
  calc
    _ = ∑ q ∈ T, b5_ramMass n q * I q := by
      symm
      apply Finset.sum_subset (Finset.filter_subset ..)
      intro q hq hnq
      have hs : ¬ Squarefree q := fun h => hnq (Finset.mem_filter.mpr ⟨hq, h⟩)
      simp [b5_ramMass_nonSquarefree n hs]
    _ = ∑ s ∈ U, b5_ramMass n (GoldbachDensity.modulusOf s) * I (GoldbachDensity.modulusOf s) := by
      rw [heq, Finset.sum_image hinj]
    _ = ∑ s ∈ U, (GoldbachDensity.localProduct n s : ℂ) * I (GoldbachDensity.modulusOf s) :=
      Finset.sum_congr rfl (fun s hs => by rw [b5_ramMass_support n (hprime hs)])
    _ = _ := Finset.sum_filter ..

private lemma b5_JModel_square_coeff {N : ℝ} (hN : 9 ≤ N) (n : ℕ) :
    fourierCoeff (fun x : AddCircle (1 : ℝ) => (JModel N x) ^ 2) (n : ℤ) =
      ∑ s ∈ (GoldbachDensity.primesThrough (QArc N)).powerset,
        if GoldbachDensity.modulusOf s ≤ QArc N then
          (GoldbachDensity.localProduct n s : ℂ) *
            b5_arcIntegral N (PArc N) (GoldbachDensity.modulusOf s) n
        else 0 := by
  have hNpos : 0 < N := by linarith
  have hPnn : 0 ≤ PArc N := (PArc_pos hN).le
  have hsmall : 2 * PArc N * (QArc N : ℝ) < N := two_PArc_QArc_lt hN
  unfold JModel
  rw [GoldbachDensityCircle.arcModel_square_coeff N (PArc N) (QArc N) _
    (GoldbachDensity.majorProfile_continuous hNpos) hNpos hPnn hsmall (n : ℤ),
    GoldbachDensityCircle.sum_arcIndices]
  apply Eq.trans _ (b5_sum_moduli_by_support n (QArc N) (fun q => b5_arcIntegral N (PArc N) q n))
  apply Finset.sum_congr rfl
  intro q _
  have hphase : ∀ a : ℕ,
      fourier (-(n : ℤ)) (GoldbachDensityCircle.arcCenter (q, a) : AddCircle (1 : ℝ)) =
        GoldbachDensity.rationalPhase n q a := by
    intro a
    rw [fourier_coe_apply, GoldbachDensity.rationalPhase, GoldbachDensityCircle.arcCenter]
    push_cast
    congr 1
    ring
  have hint :
      (∫ t : ℝ in -(GoldbachDensityCircle.arcWidth N (PArc N) q)..
          GoldbachDensityCircle.arcWidth N (PArc N) q,
        fourier (-(n : ℤ)) (t : AddCircle (1 : ℝ)) * GoldbachDensity.majorProfile N q t ^ 2) =
      b5_arithAmp q ^ 2 * b5_arcIntegral N (PArc N) q n := by
    unfold b5_arcIntegral
    dsimp only
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [fourier_coe_apply, GoldbachDensity.majorProfile, b5_arithAmp, div_pow]
    push_cast
    have hph : 2 * (Real.pi : ℂ) * I * (-(n : ℂ)) * (t : ℂ) / 1 =
        -2 * (Real.pi : ℂ) * (t : ℂ) * (n : ℂ) * I := by ring
    rw [hph]
    ring
  simp_rw [hphase, hint]
  rw [← Finset.sum_mul, b5_ramMass]
  ring

/-! ### Part 4: Archimedean truncation error for JModel^2 -/

private lemma b5_archimedean_truncation_error {CE : ℝ} (hCE : 0 < CE)
    (hweight : ∀ (n P : ℕ), 0 < n →
      (∏ p ∈ GoldbachDensity.primesThrough P,
        (1 + (p : ℝ) ^ (7 / 8 : ℝ) * |GoldbachDensity.localTerm n p|)) ≤
        CE * (n : ℝ) ^ (1 / 32 : ℝ))
    {N : ℝ} {n : ℕ} (hN : 9 ≤ N) (hNn : N ≤ (n : ℝ)) (hn2N : (n : ℝ) ≤ 2 * N) :
    ‖fourierCoeff (fun x : AddCircle (1 : ℝ) => (JModel N x) ^ 2) (n : ℤ) -
      ((GoldbachDensity.truncatedSingular n (QArc N) *
        ((n : ℝ) * Real.exp (-(n : ℝ) / N)) : ℝ) : ℂ)‖ ≤
      (2 * CE * (2 : ℝ) ^ (1 / 32 : ℝ)) * N ^ (5 / 8 : ℝ) := by
  have hNpos : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hsq_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hn_pos : 0 < n := by
    have : (0 : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  let Q := QArc N
  let T := (GoldbachDensity.primesThrough Q).powerset
  let v : ℂ := (((n : ℝ) * Real.exp (-(n : ℝ) / N) : ℝ) : ℂ)
  let d : Finset ℕ → ℂ := fun s =>
    if GoldbachDensity.modulusOf s ≤ Q then
      (GoldbachDensity.localProduct n s : ℂ) *
        (b5_arcIntegral N (PArc N) (GoldbachDensity.modulusOf s) n - v)
    else 0
  have heq : fourierCoeff (fun x : AddCircle (1 : ℝ) => (JModel N x) ^ 2) (n : ℤ) -
      ((GoldbachDensity.truncatedSingular n Q * ((n : ℝ) * Real.exp (-(n : ℝ) / N)) : ℝ) : ℂ) =
      ∑ s ∈ T, d s := by
    rw [b5_JModel_square_coeff hN n]
    unfold GoldbachDensity.truncatedSingular
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : GoldbachDensity.modulusOf s ≤ Q <;> simp [d, v, Q, h, mul_sub]
  have hQ_le_sq : (Q : ℝ) ≤ Real.sqrt N := by
    have hfl : (Q : ℝ) ≤ Real.sqrt N / 3 := Nat.floor_le (by positivity)
    linarith
  have herr : ∀ s ∈ T, ‖d s‖ ≤
      (2 * N ^ (9 / 16 : ℝ)) *
        ((GoldbachDensity.modulusOf s : ℝ) ^ (7 / 8 : ℝ) * |GoldbachDensity.localProduct n s|) := by
    intro s hs
    have hq_pos : 0 < GoldbachDensity.modulusOf s :=
      Finset.prod_pos (fun _ hp => (Finset.mem_filter.mp ((Finset.mem_powerset.mp hs) hp)).2.pos)
    have hqr : 0 < (GoldbachDensity.modulusOf s : ℝ) := Nat.cast_pos.mpr hq_pos
    dsimp only [d]
    split_ifs with h
    · have hh : 0 < GoldbachDensityCircle.arcWidth N (PArc N) (GoldbachDensity.modulusOf s) := by
        unfold GoldbachDensityCircle.arcWidth
        exact div_pos (PArc_pos hN) (mul_pos hqr hNpos)
      have hcut := GoldbachDensity.truncated_archimedean_error
        (inv_pos.mpr hNpos) (Nat.cast_pos.mpr hn_pos) hh
      have hv : (n : ℂ) * Complex.exp ((-(N⁻¹ : ℝ) : ℂ) * (n : ℂ)) = v := by
        unfold v
        push_cast
        congr 2
        ring
      simp only [Complex.ofReal_natCast] at hcut
      rw [hv] at hcut
      have h2h : 2 / GoldbachDensityCircle.arcWidth N (PArc N) (GoldbachDensity.modulusOf s) =
          2 * (GoldbachDensity.modulusOf s : ℝ) * Real.sqrt N := by
        unfold GoldbachDensityCircle.arcWidth PArc
        have hsq2 : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
        field_simp [hsq_pos.ne']
        nlinarith only [hsq2]
      have hcut' : ‖b5_arcIntegral N (PArc N) (GoldbachDensity.modulusOf s) n - v‖ ≤
          2 * (GoldbachDensity.modulusOf s : ℝ) * Real.sqrt N :=
        hcut.trans_eq h2h
      have hq_le_sq : (GoldbachDensity.modulusOf s : ℝ) ≤ Real.sqrt N :=
        (Nat.cast_le.mpr h).trans hQ_le_sq
      have hq18 : (GoldbachDensity.modulusOf s : ℝ) ^ (1 / 8 : ℝ) ≤ N ^ (1 / 16 : ℝ) := by
        calc
          (GoldbachDensity.modulusOf s : ℝ) ^ (1 / 8 : ℝ)
              ≤ (Real.sqrt N) ^ (1 / 8 : ℝ) :=
                Real.rpow_le_rpow hqr.le hq_le_sq (by norm_num)
          _ = (N ^ (1 / 2 : ℝ)) ^ (1 / 8 : ℝ) := by rw [Real.sqrt_eq_rpow]
          _ = N ^ (1 / 16 : ℝ) := by rw [← Real.rpow_mul hNpos.le]; norm_num
      have hq_split : (GoldbachDensity.modulusOf s : ℝ) =
          (GoldbachDensity.modulusOf s : ℝ) ^ (1 / 8 : ℝ) *
            (GoldbachDensity.modulusOf s : ℝ) ^ (7 / 8 : ℝ) := by
        rw [← Real.rpow_add hqr]
        norm_num
      have hbound : 2 * (GoldbachDensity.modulusOf s : ℝ) * Real.sqrt N ≤
          (2 * N ^ (9 / 16 : ℝ)) * (GoldbachDensity.modulusOf s : ℝ) ^ (7 / 8 : ℝ) := by
        calc
          2 * (GoldbachDensity.modulusOf s : ℝ) * Real.sqrt N
              = 2 * ((GoldbachDensity.modulusOf s : ℝ) ^ (1 / 8 : ℝ) *
                  (GoldbachDensity.modulusOf s : ℝ) ^ (7 / 8 : ℝ)) * N ^ (1 / 2 : ℝ) := by
                rw [← hq_split, Real.sqrt_eq_rpow]
          _ ≤ 2 * (N ^ (1 / 16 : ℝ) *
                  (GoldbachDensity.modulusOf s : ℝ) ^ (7 / 8 : ℝ)) * N ^ (1 / 2 : ℝ) := by gcongr
          _ = 2 * (N ^ (1 / 16 : ℝ) * N ^ (1 / 2 : ℝ)) *
                (GoldbachDensity.modulusOf s : ℝ) ^ (7 / 8 : ℝ) := by ring
          _ = (2 * N ^ (9 / 16 : ℝ)) * (GoldbachDensity.modulusOf s : ℝ) ^ (7 / 8 : ℝ) := by
                rw [← Real.rpow_add hNpos]; norm_num
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      apply (mul_le_mul_of_nonneg_left (hcut'.trans hbound) (abs_nonneg _)).trans_eq
      ring
    · rw [norm_zero]
      positivity
  rw [heq]
  have hsum : ‖∑ s ∈ T, d s‖ ≤ (2 * N ^ (9 / 16 : ℝ)) * (CE * (n : ℝ) ^ (1 / 32 : ℝ)) := by
    apply (norm_sum_le ..).trans ((Finset.sum_le_sum herr).trans _)
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [show T = (GoldbachDensity.primesThrough Q).powerset from rfl, b5_weighted_singular_sum]
    exact hweight n Q hn_pos
  have hn_rp : (n : ℝ) ^ (1 / 32 : ℝ) ≤ (2 : ℝ) ^ (1 / 32 : ℝ) * N ^ (1 / 32 : ℝ) := by
    calc
      (n : ℝ) ^ (1 / 32 : ℝ) ≤ (2 * N) ^ (1 / 32 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) hn2N (by norm_num)
      _ = (2 : ℝ) ^ (1 / 32 : ℝ) * N ^ (1 / 32 : ℝ) :=
        Real.mul_rpow (by norm_num) hNpos.le
  have hN_mono : N ^ (19 / 32 : ℝ) ≤ N ^ (5 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  calc
    ‖∑ s ∈ T, d s‖ ≤ (2 * N ^ (9 / 16 : ℝ)) * (CE * (n : ℝ) ^ (1 / 32 : ℝ)) := hsum
    _ ≤ (2 * N ^ (9 / 16 : ℝ)) * (CE * ((2 : ℝ) ^ (1 / 32 : ℝ) * N ^ (1 / 32 : ℝ))) := by gcongr
    _ = (2 * CE * (2 : ℝ) ^ (1 / 32 : ℝ)) * (N ^ (9 / 16 : ℝ) * N ^ (1 / 32 : ℝ)) := by ring
    _ = (2 * CE * (2 : ℝ) ^ (1 / 32 : ℝ)) * N ^ (19 / 32 : ℝ) := by
          rw [← Real.rpow_add hNpos]; norm_num
    _ ≤ (2 * CE * (2 : ℝ) ^ (1 / 32 : ℝ)) * N ^ (5 / 8 : ℝ) := by gcongr

/-! ### Part 5: Convergence of finite Euler products to SSing and tail bound -/

private lemma b5_twinFactor_pos (p : ℕ) : 0 < twinFactor p := by
  unfold twinFactor
  split_ifs with h
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.2
    have hd : (2 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hdiv : (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) hsq
    linarith
  · norm_num

private lemma b5_hasProd_twinFactor : HasProd twinFactor C2Const := by
  have hlog_bd : ∀ p : ℕ, 0 ≤ -Real.log (twinFactor p) ∧
      -Real.log (twinFactor p) ≤ 8 * (p : ℝ) ^ (-(2 : ℝ)) := by
    intro p
    unfold twinFactor
    split_ifs with h
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.2
      have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
      have hd : (2 : ℝ) ≤ (p : ℝ) - 1 := by linarith
      have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      let u : ℝ := 1 / ((p : ℝ) - 1) ^ 2
      have hu0 : 0 ≤ u := by dsimp [u]; positivity
      have hu_le : u ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
      have h1u_pos : 0 < 1 - u := by linarith
      have h1u_le1 : 1 - u ≤ 1 := by linarith
      have hlog_neg : Real.log (1 - u) ≤ 0 := Real.log_nonpos h1u_pos.le h1u_le1
      have hlog_inv : -Real.log (1 - u) = Real.log ((1 - u)⁻¹) := by
        rw [Real.log_inv]
      have hinv_bd : Real.log ((1 - u)⁻¹) ≤ 2 * u := by
        have hstep := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)
        have hfrac : (1 - u)⁻¹ - 1 ≤ 2 * u := by
          have : (1 - u)⁻¹ - 1 = u / (1 - u) := by
            field_simp [h1u_pos.ne']
            ring
          rw [this, div_le_iff₀ h1u_pos]
          nlinarith
        linarith
      have h2u_bd : 2 * u ≤ 8 * (p : ℝ) ^ (-(2 : ℝ)) := by
        dsimp [u]
        rw [Real.rpow_neg hp0.le, Real.rpow_two, ← div_eq_mul_inv]
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (sq_pos_of_pos hp0)]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hp3) (by linarith : (0 : ℝ) ≤ 3 * (p : ℝ) - 2)]
      exact ⟨by linarith, by rw [hlog_inv]; exact hinv_bd.trans h2u_bd⟩
    · simp only [Real.log_one, neg_zero]
      exact ⟨le_rfl, by positivity⟩
  have hmaj : Summable (fun p : ℕ => 8 * (p : ℝ) ^ (-(2 : ℝ))) :=
    (Real.summable_nat_rpow.mpr (by norm_num : -(2 : ℝ) < -1)).mul_left 8
  have hsum_neg : Summable (fun p : ℕ => -Real.log (twinFactor p)) :=
    hmaj.of_nonneg_of_le (fun p => (hlog_bd p).1) (fun p => (hlog_bd p).2)
  have hsum : Summable (fun p : ℕ => Real.log (twinFactor p)) := by
    simpa only [neg_neg] using hsum_neg.neg
  have hprod_exp : HasProd twinFactor (Real.exp (∑' p : ℕ, Real.log (twinFactor p))) := by
    change Tendsto (fun s : Finset ℕ => ∏ p ∈ s, twinFactor p) atTop
      (𝓝 (Real.exp (∑' p : ℕ, Real.log (twinFactor p))))
    have heq : (fun s : Finset ℕ => ∏ p ∈ s, twinFactor p) =
        (fun s : Finset ℕ => Real.exp (∑ p ∈ s, Real.log (twinFactor p))) := by
      funext s
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl (fun p _ => (Real.exp_log (b5_twinFactor_pos p)).symm)
    rw [heq]
    exact (Real.continuous_exp.continuousAt.tendsto).comp hsum.hasSum
  have hC2 : C2Const = Real.exp (∑' p : ℕ, Real.log (twinFactor p)) := hprod_exp.tprod_eq
  rwa [← hC2] at hprod_exp

private lemma b5_tendsto_prod_twinFactor :
    Tendsto (fun R : ℕ => ∏ p ∈ Finset.range (R + 1), twinFactor p) atTop (𝓝 C2Const) := by
  have hrange : Tendsto (fun R : ℕ => Finset.range (R + 1)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup id, fun R hR => ?_⟩
    intro x hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.le_sup (f := id) hx).trans hR))
  exact b5_hasProd_twinFactor.comp hrange

private lemma b5_finite_product_eq_SSing_factor {n R : ℕ} (hn : 2 ≤ n) (heven : Even n)
    (hR : n ≤ R) :
    ∏ p ∈ GoldbachDensity.primesThrough R, (1 + GoldbachDensity.localTerm n p) =
      2 * (∏ p ∈ Finset.range (R + 1), twinFactor p) *
        ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  have hn_ne : n ≠ 0 := by omega
  let P_odd := (GoldbachDensity.primesThrough R).filter (fun p => 2 < p)
  have h2mem : 2 ∈ GoldbachDensity.primesThrough R :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  have h2not : 2 ∉ P_odd := by simp [P_odd]
  have hsplit : GoldbachDensity.primesThrough R = insert 2 P_odd := by
    ext p
    simp only [P_odd, Finset.mem_insert, Finset.mem_filter, GoldbachDensity.primesThrough,
      Finset.mem_range]
    constructor
    · rintro ⟨hlt, hp⟩
      have hge := hp.two_le
      by_cases h2 : p = 2
      · exact Or.inl h2
      · exact Or.inr ⟨⟨hlt, hp⟩, by omega⟩
    · rintro (rfl | ⟨⟨hlt, hp⟩, _⟩)
      · exact ⟨by omega, Nat.prime_two⟩
      · exact ⟨hlt, hp⟩
  rw [hsplit, Finset.prod_insert h2not]
  have h2val : 1 + GoldbachDensity.localTerm n 2 = 2 := by
    have h2dvd : 2 ∣ n := even_iff_two_dvd.mp heven
    simp [GoldbachDensity.localTerm, h2dvd]
    norm_num
  rw [h2val]
  have hterm : ∀ p ∈ P_odd,
      1 + GoldbachDensity.localTerm n p =
        twinFactor p * (if p ∣ n then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpr, hp2⟩
    have hp_prime : p.Prime := (Finset.mem_filter.mp hpr).2
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
    have hpt : Nat.Prime p ∧ 2 < p := ⟨hp_prime, hp2⟩
    by_cases hd : p ∣ n
    · simp only [GoldbachDensity.localTerm, twinFactor, ite_eq_left hd, ite_eq_left hpt]
      field_simp [h1, h2]
      ring
    · simp only [GoldbachDensity.localTerm, twinFactor, ite_eq_right hd, ite_eq_left hpt, mul_one]
      ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
  have htwin_eq : ∏ p ∈ P_odd, twinFactor p = ∏ p ∈ Finset.range (R + 1), twinFactor p := by
    have hfilt : (Finset.range (R + 1)).filter (fun p => Nat.Prime p ∧ 2 < p) = P_odd := by
      ext p
      simp only [P_odd, GoldbachDensity.primesThrough, Finset.mem_filter]
      tauto
    rw [← hfilt]
    apply Finset.prod_subset (Finset.filter_subset _ _)
    intro p _ hpnot
    have hnot : ¬ (Nat.Prime p ∧ 2 < p) := fun h => by
      have hmem : p ∈ Finset.range (R + 1) := by assumption
      exact hpnot (Finset.mem_filter.mpr ⟨hmem, h⟩)
    simp [twinFactor, hnot]
  have hpf_eq : P_odd.filter (fun p => p ∣ n) = n.primeFactors.filter (fun p => 2 < p) := by
    ext p
    simp only [P_odd, GoldbachDensity.primesThrough, Finset.mem_filter, Finset.mem_range,
      Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨⟨_, hp⟩, hp2⟩, hdvd⟩
      exact ⟨⟨hp, hdvd, hn_ne⟩, hp2⟩
    · rintro ⟨⟨hp, hdvd, _⟩, hp2⟩
      have hple : p ≤ n := Nat.le_of_dvd (by omega) hdvd
      exact ⟨⟨⟨by omega, hp⟩, hp2⟩, hdvd⟩
  rw [htwin_eq, ← Finset.prod_filter, hpf_eq, mul_assoc]

private lemma b5_tendsto_finite_singular {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    Tendsto (fun R : ℕ => ∏ p ∈ GoldbachDensity.primesThrough R,
        (1 + GoldbachDensity.localTerm n p))
      atTop (𝓝 (SSing n)) := by
  let K : ℝ := ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
  have hlim : Tendsto (fun R : ℕ => 2 * (∏ p ∈ Finset.range (R + 1), twinFactor p) * K)
      atTop (𝓝 (2 * C2Const * K)) :=
    (b5_tendsto_prod_twinFactor.const_mul 2).mul_const K
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop n] with R hR
  exact (b5_finite_product_eq_SSing_factor hn heven hR).symm

private lemma b5_singular_tail_bound {CE : ℝ}
    (hweight : ∀ (n P : ℕ), 0 < n →
      (∏ p ∈ GoldbachDensity.primesThrough P,
        (1 + (p : ℝ) ^ (7 / 8 : ℝ) * |GoldbachDensity.localTerm n p|)) ≤
        CE * (n : ℝ) ^ (1 / 32 : ℝ))
    {n Q : ℕ} (hn : 2 ≤ n) (heven : Even n) (hQ : 0 < Q) :
    |SSing n - GoldbachDensity.truncatedSingular n Q| ≤
      CE * (n : ℝ) ^ (1 / 32 : ℝ) / (Q : ℝ) ^ (7 / 8 : ℝ) := by
  have hn_pos : 0 < n := by omega
  have hQr : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hQpow : (0 : ℝ) < (Q : ℝ) ^ (7 / 8 : ℝ) := Real.rpow_pos_of_pos hQr _
  have hlim : Tendsto (fun R : ℕ =>
      |(∏ p ∈ GoldbachDensity.primesThrough R, (1 + GoldbachDensity.localTerm n p)) -
        GoldbachDensity.truncatedSingular n Q|)
      atTop (𝓝 |SSing n - GoldbachDensity.truncatedSingular n Q|) :=
    ((b5_tendsto_finite_singular hn heven).sub_const _).abs
  apply le_of_tendsto hlim
  filter_upwards [Filter.eventually_ge_atTop Q] with R hQR
  have hsub_pr : GoldbachDensity.primesThrough Q ⊆ GoldbachDensity.primesThrough R := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpr, hpp⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hpr; omega), hpp⟩
  have hsub_pow : (GoldbachDensity.primesThrough Q).powerset ⊆
      (GoldbachDensity.primesThrough R).powerset := Finset.powerset_mono.mpr hsub_pr
  have htrunc_eq : GoldbachDensity.truncatedSingular n Q =
      ∑ s ∈ (GoldbachDensity.primesThrough R).powerset,
        if GoldbachDensity.modulusOf s ≤ Q then GoldbachDensity.localProduct n s else 0 := by
    unfold GoldbachDensity.truncatedSingular
    apply Finset.sum_subset hsub_pow
    intro s hsR hsQ
    have hnot : ¬ GoldbachDensity.modulusOf s ≤ Q := by
      intro hle
      apply hsQ
      rw [Finset.mem_powerset]
      intro p hp
      have hpR := (Finset.mem_powerset.mp hsR) hp
      have hpp : p.Prime := (Finset.mem_filter.mp hpR).2
      have hmod_pos : 0 < GoldbachDensity.modulusOf s :=
        Finset.prod_pos (fun q hq => (Finset.mem_filter.mp ((Finset.mem_powerset.mp hsR) hq)).2.pos)
      have hple : p ≤ GoldbachDensity.modulusOf s :=
        Nat.le_of_dvd hmod_pos (Finset.dvd_prod_of_mem id hp)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpp⟩
    exact ite_eq_right hnot
  rw [Finset.prod_one_add, htrunc_eq, ← Finset.sum_sub_distrib]
  apply (le_div_iff₀' hQpow).2
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) hQpow.le)
  rw [Finset.mul_sum]
  apply le_trans _ ((b5_weighted_singular_sum n R).le.trans (hweight n R hn_pos))
  apply Finset.sum_le_sum
  intro s _
  change (Q : ℝ) ^ (7 / 8 : ℝ) *
      |GoldbachDensity.localProduct n s -
        if GoldbachDensity.modulusOf s ≤ Q then GoldbachDensity.localProduct n s else 0| ≤ _
  split_ifs with h
  · simp only [sub_self, abs_zero, mul_zero]
    positivity
  · rw [sub_zero]
    have hlt : (Q : ℝ) ≤ (GoldbachDensity.modulusOf s : ℝ) := by
      exact_mod_cast (not_le.mp h).le
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hQr.le hlt (by norm_num)) (abs_nonneg _)

/-! ### Part 6: Combine all pieces into Lemma 16 -/

private lemma b5_fourierCoeff_sub_sq {N : ℝ} (hN : 9 ≤ N) (n : ℕ) :
    fourierCoeff (fun x : AddCircle (1 : ℝ) => (JModel N x) ^ 2 - (FSum N x) ^ 2) (n : ℤ) =
      fourierCoeff (fun x : AddCircle (1 : ℝ) => (JModel N x) ^ 2) (n : ℤ) -
        fourierCoeff (fun x : AddCircle (1 : ℝ) => (FSum N x) ^ 2) (n : ℤ) := by
  have hNpos : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hJ : MemLp (JModel N) 2 AddCircle.haarAddCircle :=
    GoldbachDensityCircle.arcModel_memLp N (PArc N) (QArc N) (GoldbachDensity.majorProfile N)
      (GoldbachDensity.majorProfile_continuous hNpos) 2
  have hF : MemLp (FSum N) 2 AddCircle.haarAddCircle :=
    (GoldbachDensityCircle.series_continuous
      (GoldbachDensityCircle.mangoldtWeight_summable hN1)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint : ∀ W : AddCircle (1 : ℝ) → ℂ, MemLp W 2 AddCircle.haarAddCircle →
      Integrable (fun t => W t ^ 2) AddCircle.haarAddCircle := fun W hW => by
    simpa only [pow_two, Pi.mul_apply] using
      (memLp_one_iff_integrable.mp (hW.fun_mul hW : MemLp (fun t => W t * W t) 1 AddCircle.haarAddCircle))
  simp only [fourierCoeff, smul_sub]
  exact integral_sub ((hint (JModel N) hJ).fourier_smul _) ((hint (FSum N) hF).fourier_smul _)

theorem lemma16_coeff_discrepancy :
    ∃ Cdisc : ℝ, 1 ≤ Cdisc ∧ ∀ (N : ℝ) (n : ℕ),
      9 ≤ N → N ≤ (n : ℝ) → (n : ℝ) ≤ 2 * N → Even n →
      ‖fourierCoeff (fun x : AddCircle (1 : ℝ) => (JModel N x) ^ 2 - (FSum N x) ^ 2) (n : ℤ) +
        ((Real.exp (-(n : ℝ) / N) * (RPrime n - (n : ℝ) * SSing n) : ℝ) : ℂ)‖ ≤
        Cdisc * N ^ (5 / 8 : ℝ) := by
  obtain ⟨C1, hC1, hpp⟩ := b5_prime_power_discrepancy
  obtain ⟨CE, hCE, hweight⟩ := b5_weighted_euler_bound
  let C_arch : ℝ := 2 * CE * (2 : ℝ) ^ (1 / 32 : ℝ)
  let C_tail : ℝ := 2 * CE * (2 : ℝ) ^ (1 / 32 : ℝ) * (6 : ℝ) ^ (7 / 8 : ℝ)
  let Cdisc : ℝ := max 1 (C_arch + C_tail + C1)
  refine ⟨Cdisc, le_max_left _ _, ?_⟩
  intro N n hN hNn hn2N heven
  have hNpos : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hQpos : 0 < QArc N := lt_of_lt_of_le zero_lt_one (QArc_pos hN)
  have hQ_ge : Real.sqrt N / 6 ≤ (QArc N : ℝ) := by
    have hfl1 : (1 : ℝ) ≤ (QArc N : ℝ) := by exact_mod_cast QArc_pos hN
    have hlt : Real.sqrt N / 3 < (QArc N : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt N / 3)
    linarith
  have hQ_pow_inv : 1 / (QArc N : ℝ) ^ (7 / 8 : ℝ) ≤
      (6 : ℝ) ^ (7 / 8 : ℝ) * N ^ (-(7 / 16 : ℝ)) := by
    have hsq_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
    have hdiv_pos : 0 < Real.sqrt N / 6 := by positivity
    have hpow_le : (Real.sqrt N / 6) ^ (7 / 8 : ℝ) ≤ (QArc N : ℝ) ^ (7 / 8 : ℝ) :=
      Real.rpow_le_rpow hdiv_pos.le hQ_ge (by norm_num)
    have hpow_eq : (Real.sqrt N / 6) ^ (7 / 8 : ℝ) =
        N ^ (7 / 16 : ℝ) / (6 : ℝ) ^ (7 / 8 : ℝ) := by
      rw [Real.div_rpow hsq_pos.le (by norm_num), Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
      norm_num
    calc
      1 / (QArc N : ℝ) ^ (7 / 8 : ℝ)
          ≤ 1 / (Real.sqrt N / 6) ^ (7 / 8 : ℝ) :=
            one_div_le_one_div_of_le (Real.rpow_pos_of_pos hdiv_pos _) hpow_le
      _ = (6 : ℝ) ^ (7 / 8 : ℝ) / N ^ (7 / 16 : ℝ) := by rw [hpow_eq, one_div_div]
      _ = (6 : ℝ) ^ (7 / 8 : ℝ) * N ^ (-(7 / 16 : ℝ)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hNpos.le]
  have htail_norm :
      ‖((GoldbachDensity.truncatedSingular n (QArc N) *
          ((n : ℝ) * Real.exp (-(n : ℝ) / N)) : ℝ) : ℂ) -
        ((Real.exp (-(n : ℝ) / N) * ((n : ℝ) * SSing n) : ℝ) : ℂ)‖ ≤
      C_tail * N ^ (5 / 8 : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hfac : GoldbachDensity.truncatedSingular n (QArc N) *
          ((n : ℝ) * Real.exp (-(n : ℝ) / N)) -
        Real.exp (-(n : ℝ) / N) * ((n : ℝ) * SSing n) =
        -((SSing n - GoldbachDensity.truncatedSingular n (QArc N)) *
          ((n : ℝ) * Real.exp (-(n : ℝ) / N))) := by ring
    rw [hfac, abs_neg, abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.exp_pos _).le)]
    have hexp_le1 : Real.exp (-(n : ℝ) / N) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr
        (by rw [neg_div]; exact neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg n) hNpos.le))
    have hne_le : (n : ℝ) * Real.exp (-(n : ℝ) / N) ≤ 2 * N := by
      calc
        (n : ℝ) * Real.exp (-(n : ℝ) / N) ≤ (n : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hexp_le1 (Nat.cast_nonneg n)
        _ = (n : ℝ) := mul_one _
        _ ≤ 2 * N := hn2N
    have hn_rp : (n : ℝ) ^ (1 / 32 : ℝ) ≤ (2 : ℝ) ^ (1 / 32 : ℝ) * N ^ (1 / 32 : ℝ) := by
      calc
        (n : ℝ) ^ (1 / 32 : ℝ) ≤ (2 * N) ^ (1 / 32 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) hn2N (by norm_num)
        _ = (2 : ℝ) ^ (1 / 32 : ℝ) * N ^ (1 / 32 : ℝ) :=
          Real.mul_rpow (by norm_num) hNpos.le
    have htail := b5_singular_tail_bound hweight hn2 heven hQpos
    have hN_mono : N ^ (19 / 32 : ℝ) ≤ N ^ (5 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hcomb : CE * (n : ℝ) ^ (1 / 32 : ℝ) / (QArc N : ℝ) ^ (7 / 8 : ℝ) ≤
        CE * ((2 : ℝ) ^ (1 / 32 : ℝ) * N ^ (1 / 32 : ℝ)) *
          ((6 : ℝ) ^ (7 / 8 : ℝ) * N ^ (-(7 / 16 : ℝ))) := by
      rw [div_eq_mul_inv, ← one_div]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hn_rp hCE.le) hQ_pow_inv
        (by positivity) (by positivity)
    calc
      |SSing n - GoldbachDensity.truncatedSingular n (QArc N)| *
          ((n : ℝ) * Real.exp (-(n : ℝ) / N))
          ≤ (CE * (n : ℝ) ^ (1 / 32 : ℝ) / (QArc N : ℝ) ^ (7 / 8 : ℝ)) * (2 * N) :=
            mul_le_mul htail hne_le (by positivity) (by positivity)
      _ ≤ (CE * ((2 : ℝ) ^ (1 / 32 : ℝ) * N ^ (1 / 32 : ℝ)) *
            ((6 : ℝ) ^ (7 / 8 : ℝ) * N ^ (-(7 / 16 : ℝ)))) * (2 * N) := by gcongr
      _ = C_tail * (N * (N ^ (1 / 32 : ℝ) * N ^ (-(7 / 16 : ℝ)))) := by dsimp [C_tail]; ring
      _ = C_tail * N ^ (19 / 32 : ℝ) := by
            have hNpow : N * (N ^ (1 / 32 : ℝ) * N ^ (-(7 / 16 : ℝ))) = N ^ (19 / 32 : ℝ) := by
              rw [← Real.rpow_add hNpos]
              calc
                N * N ^ ((1 / 32 : ℝ) + -(7 / 16 : ℝ))
                    = N ^ (1 : ℝ) * N ^ ((1 / 32 : ℝ) + -(7 / 16 : ℝ)) := by rw [Real.rpow_one]
                _ = N ^ (1 + ((1 / 32 : ℝ) + -(7 / 16 : ℝ))) := by rw [← Real.rpow_add hNpos]
                _ = N ^ (19 / 32 : ℝ) := by norm_num
            rw [hNpow]
      _ ≤ C_tail * N ^ (5 / 8 : ℝ) := by gcongr
  have harch := b5_archimedean_truncation_error hCE hweight hN hNn hn2N
  have hpp_bd := hpp N n hN hNn hn2N
  rw [b5_fourierCoeff_sub_sq hN n]
  let A := fourierCoeff (fun x : AddCircle (1 : ℝ) => (JModel N x) ^ 2) (n : ℤ)
  let B := fourierCoeff (fun x : AddCircle (1 : ℝ) => (FSum N x) ^ 2) (n : ℤ)
  let M_trunc : ℂ := ((GoldbachDensity.truncatedSingular n (QArc N) *
      ((n : ℝ) * Real.exp (-(n : ℝ) / N)) : ℝ) : ℂ)
  let M_sing : ℂ := ((Real.exp (-(n : ℝ) / N) * ((n : ℝ) * SSing n) : ℝ) : ℂ)
  let M_prime : ℂ := ((Real.exp (-(n : ℝ) / N) * RPrime n : ℝ) : ℂ)
  have hsplit_eq : (A - B) + ((Real.exp (-(n : ℝ) / N) * (RPrime n - (n : ℝ) * SSing n) : ℝ) : ℂ) =
      (A - M_trunc) + (M_trunc - M_sing) - (B - M_prime) := by
    dsimp only [M_trunc, M_sing, M_prime]
    push_cast
    ring
  change ‖(A - B) + _‖ ≤ _
  rw [hsplit_eq]
  have htri : ‖(A - M_trunc) + (M_trunc - M_sing) - (B - M_prime)‖ ≤
      ‖A - M_trunc‖ + ‖M_trunc - M_sing‖ + ‖B - M_prime‖ := by
    calc
      ‖(A - M_trunc) + (M_trunc - M_sing) - (B - M_prime)‖
          ≤ ‖(A - M_trunc) + (M_trunc - M_sing)‖ + ‖B - M_prime‖ := norm_sub_le _ _
      _ ≤ ‖A - M_trunc‖ + ‖M_trunc - M_sing‖ + ‖B - M_prime‖ := by
          exact add_le_add (norm_add_le _ _) le_rfl
  have hC_ge : C_arch + C_tail + C1 ≤ Cdisc := le_max_right _ _
  calc
    ‖(A - M_trunc) + (M_trunc - M_sing) - (B - M_prime)‖
        ≤ ‖A - M_trunc‖ + ‖M_trunc - M_sing‖ + ‖B - M_prime‖ := htri
    _ ≤ C_arch * N ^ (5 / 8 : ℝ) + C_tail * N ^ (5 / 8 : ℝ) + C1 * N ^ (5 / 8 : ℝ) := by
        exact add_le_add (add_le_add harch htail_norm) hpp_bd
    _ = (C_arch + C_tail + C1) * N ^ (5 / 8 : ℝ) := by ring
    _ ≤ Cdisc * N ^ (5 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hNpos.le _)

end KCDevAdd

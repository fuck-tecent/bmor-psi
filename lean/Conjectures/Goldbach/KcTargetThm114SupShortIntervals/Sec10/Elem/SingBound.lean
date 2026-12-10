import Mathlib
import Conjectures.Goldbach.KcOmegaMertensSmooth.MertensB
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.Marks
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Elem.Basic
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Elem.Sieve.MertensUp

/-! Block (d), KTd: the bound `S(N) ≪ (log log N)²` for the singular series, from Mertens'
product (`Mertens.prod_one_minus_div_prime_eq`, `Mertens.E₃.abs_le` of
Conjectures.Goldbach.KcOmegaMertensSmooth.MertensB) and `ω(N) ≤ 2 log N`
(`primeFactors_card_le_two_log` of Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.Marks). -/

namespace KcSec10.SingBound

open Finset KcSec10.SieveMertens

lemma mertens_lower : ∃ c : ℝ, 0 < c ∧ ∀ z : ℝ, 2 ≤ z →
    c / Real.log z ≤ ∏ p ∈ primesUpTo z, (1 - (1 : ℝ) / p) := by
  obtain ⟨C, hC⟩ := Mertens.E₃.abs_le
  refine ⟨Real.exp (-Real.eulerMascheroniConstant) * Real.exp (-(|C| / Real.log 2)),
    by positivity, ?_⟩
  intro z hz
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [primesUpTo_eq, Mertens.prod_one_minus_div_prime_eq (by linarith)]
  apply div_le_div_of_nonneg_right _ hlz.le
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  have h1 := hC z hz
  have h2 : |C| / Real.log z ≤ |C| / Real.log 2 :=
    div_le_div_of_nonneg_left (abs_nonneg C) hl2 (Real.log_le_log (by norm_num) hz)
  have h3 : |Mertens.E₃ z| ≤ |C| / Real.log z :=
    le_trans h1 (div_le_div_of_nonneg_right (le_abs_self C) hlz.le)
  linarith [neg_abs_le (Mertens.E₃ z)]

/-- The local factor of `S(N)`. -/
noncomputable def sfac (p : ℕ) : ℝ := if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1

lemma sfac_one_le (p : ℕ) : 1 ≤ sfac p := by
  unfold sfac
  split_ifs with h
  · have h2 : (2 : ℝ) < p := by exact_mod_cast h
    rw [le_div_iff₀ (by linarith)]; linarith
  · exact le_rfl

lemma sfac_le_inv_sq (p : ℕ) (hp : p.Prime) : sfac p ≤ 1 / (1 - (1 : ℝ) / p) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hq : (1 - (1 : ℝ) / p) ^ 2 = ((p : ℝ) - 1) ^ 2 / (p : ℝ) ^ 2 := by
    field_simp
  have hpos : 0 < ((p : ℝ) - 1) ^ 2 / (p : ℝ) ^ 2 := by
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  rw [hq, one_div_div]
  unfold sfac
  split_ifs with h
  · have h3 : (3 : ℝ) ≤ p := by
      have : 3 ≤ p := h
      exact_mod_cast this
    rw [div_le_div_iff₀ (by linarith) (by nlinarith)]
    nlinarith
  · rw [le_div_iff₀ (by nlinarith)]
    nlinarith

lemma sfac_le_large (p : ℕ) (y : ℝ) (hy : 3 ≤ y) (hp : y < p) :
    sfac p ≤ 1 + 1 / (y - 2) := by
  have hp2 : 2 < p := by
    have : (2 : ℝ) < p := by linarith
    exact_mod_cast this
  simp only [sfac, if_pos hp2]
  have hne : (p : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) < p := by exact_mod_cast hp2
    linarith
  have e : ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 + 1 / ((p : ℝ) - 2) := by
    field_simp
    ring
  rw [e]
  have : 1 / ((p : ℝ) - 2) ≤ 1 / (y - 2) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  linarith

/-- `S(N) ≤ C (log (2 log N + 3))²`. -/
lemma sing_le : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    KcThm114.Sing N ≤ C * Real.log (2 * Real.log (N : ℝ) + 3) ^ 2 := by
  obtain ⟨c, hc, hML⟩ := mertens_lower
  have htc := KcThm114.twinConst_pos
  refine ⟨2 * KcThm114.twinConst * Real.exp 1 / c ^ 2, by positivity, ?_⟩
  intro N hN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  set L := Real.log (N : ℝ) with hL
  have hL0 : 0 < L := Real.log_pos hN1
  set y := 2 * L + 3 with hy
  have hy3 : 3 ≤ y := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hS : KcThm114.Sing N = 2 * KcThm114.twinConst * ∏ p ∈ N.primeFactors, sfac p := by
    simp only [KcThm114.Sing, KcThm114.twinConst, KcThm114.twinFactor, sfac]
  set small := N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ y)
  set large := N.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y)
  have hsplit : ∏ p ∈ N.primeFactors, sfac p = (∏ p ∈ small, sfac p) * ∏ p ∈ large, sfac p :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  -- the large primes
  have hω : (N.primeFactors.card : ℝ) ≤ 2 * L :=
    KcThm26.MinRed.primeFactors_card_le_two_log (by omega)
  have hlarge : ∏ p ∈ large, sfac p ≤ Real.exp 1 := by
    have hcard : (large.card : ℝ) ≤ y - 2 := by
      have : large.card ≤ N.primeFactors.card := Finset.card_filter_le _ _
      have : (large.card : ℝ) ≤ (N.primeFactors.card : ℝ) := by exact_mod_cast this
      linarith
    calc ∏ p ∈ large, sfac p ≤ ∏ _p ∈ large, (1 + 1 / (y - 2)) := by
          apply Finset.prod_le_prod₀ (fun p _ => le_trans zero_le_one (sfac_one_le p))
          intro p hp
          have := (Finset.mem_filter.mp hp).2
          exact sfac_le_large p y hy3 (lt_of_not_ge this)
      _ = (1 + 1 / (y - 2)) ^ large.card := Finset.prod_const _
      _ ≤ Real.exp (1 / (y - 2)) ^ large.card := by
          apply pow_le_pow_left₀ (by have hy2 : 0 < y - 2 := (by linarith); positivity)
          have := Real.add_one_le_exp (1 / (y - 2))
          linarith
      _ = Real.exp ((large.card : ℝ) * (1 / (y - 2))) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr
          rw [mul_one_div, div_le_one (by linarith)]
          exact hcard
  -- the small primes
  have hsub : small ⊆ primesUpTo y := by
    intro p hp
    obtain ⟨hpN, hpy⟩ := Finset.mem_filter.mp hp
    simp only [primesUpTo, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, Nat.prime_of_mem_primeFactors hpN⟩
    have := Nat.le_floor hpy
    omega
  have hsmall : ∏ p ∈ small, sfac p ≤ (Real.log y / c) ^ 2 := by
    have h1 : ∏ p ∈ small, sfac p ≤ ∏ p ∈ primesUpTo y, sfac p :=
      Finset.prod_le_prod_of_subset_of_one_le₀ hsub
        (fun p _ => le_trans zero_le_one (sfac_one_le p)) (fun p _ _ => sfac_one_le p)
    have hP : ∀ p ∈ primesUpTo y, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
    have hpos : ∀ p ∈ primesUpTo y, 0 < 1 - (1 : ℝ) / p := by
      intro p hp
      have : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    have h2 : ∏ p ∈ primesUpTo y, sfac p ≤ ∏ p ∈ primesUpTo y, 1 / (1 - (1 : ℝ) / p) ^ 2 :=
      Finset.prod_le_prod₀ (fun p _ => le_trans zero_le_one (sfac_one_le p))
        (fun p hp => sfac_le_inv_sq p (hP p hp))
    have h3 : ∏ p ∈ primesUpTo y, 1 / (1 - (1 : ℝ) / p) ^ 2 =
        1 / (∏ p ∈ primesUpTo y, (1 - (1 : ℝ) / p)) ^ 2 := by
      rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow]
    have hlow := hML y (by linarith)
    have hc' : 0 < c / Real.log y := by positivity
    have h4 : 1 / (∏ p ∈ primesUpTo y, (1 - (1 : ℝ) / p)) ^ 2 ≤ 1 / (c / Real.log y) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hc'.le hlow 2)
    have h5 : 1 / (c / Real.log y) ^ 2 = (Real.log y / c) ^ 2 := by
      field_simp
    linarith
  have hs0 : 0 ≤ ∏ p ∈ small, sfac p :=
    Finset.prod_nonneg (fun p _ => le_trans zero_le_one (sfac_one_le p))
  have hl0 : 0 ≤ ∏ p ∈ large, sfac p :=
    Finset.prod_nonneg (fun p _ => le_trans zero_le_one (sfac_one_le p))
  rw [hS, hsplit]
  calc 2 * KcThm114.twinConst * ((∏ p ∈ small, sfac p) * ∏ p ∈ large, sfac p)
      ≤ 2 * KcThm114.twinConst * ((Real.log y / c) ^ 2 * Real.exp 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hsmall hlarge hl0 (by positivity)
    _ = 2 * KcThm114.twinConst * Real.exp 1 / c ^ 2 * Real.log y ^ 2 := by
        field_simp

end KcSec10.SingBound

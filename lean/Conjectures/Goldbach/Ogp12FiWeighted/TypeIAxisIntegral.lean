import Conjectures.Goldbach.Ogp12FiWeighted.TypeIGrh
import Conjectures.Goldbach.Ogp12FiWeighted.DivisorSum

namespace Conjectures.Goldbach.Ogp12FiWeighted_aux

open Finset ArithmeticFunction MeasureTheory
open Conjectures.Goldbach.SingleNPrimeSquareConditionalBridgeGrh.Helpers
noncomputable section

def typeIPrimes (X t : ℝ) (q u : ℕ) := (range (⌊t⌋₊ + 1)).filter fun n =>
  n % q = u ∧ n.Prime ∧ X ^ (3 / 8 : ℝ) < (n : ℝ)

lemma typeIPrimes_mem {X t : ℝ} {q u n : ℕ} (ht : 0 ≤ t) :
    n ∈ typeIPrimes X t q u ↔ (n : ℝ) ≤ t ∧ n % q = u ∧ n.Prime ∧ X ^ (3 / 8 : ℝ) < (n : ℝ) := by
  rw [typeIPrimes, mem_filter, mem_range, Nat.lt_succ_iff, Nat.le_floor_iff ht]

lemma typeIPrimes_error {X t : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X)
    (_ht : 0 ≤ t) (ht' : t ≤ Real.sqrt X) {q u : ℕ} (hu : u < q) :
    |(∑ n ∈ range (⌊t⌋₊ + 1) with n % q = u % q, vonMangoldt n) -
      ∑ n ∈ typeIPrimes X t q u, Real.log n| ≤
        4 * Real.log X ^ 2 * X ^ (3 / 8 : ℝ) := by
  let S := (range (⌊t⌋₊ + 1)).filter fun n => n % q = u
  let T := typeIPrimes X t q u
  have hsub : T ⊆ S := fun n hn => mem_filter.mpr
    ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.1⟩
  have hlog : ∑ n ∈ T, Real.log n = ∑ n ∈ T, vonMangoldt n :=
    sum_congr rfl fun n hn => (vonMangoldt_apply_prime (mem_filter.mp hn).2.2.1).symm
  have hsmall := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X)
    (by norm_num : (3 / 8 : ℝ) ≤ 1)
  rw [Real.rpow_one] at hsmall
  have hx0 : 0 < X := by linarith
  have hL : 0 < Real.log X := by linarith
  have hN := sqrt_bounds hx
  let R := ⌊Real.sqrt X⌋₊
  have hR : 2 ≤ R := Nat.le_floor (by simpa using hN.1)
  have hR' : (R : ℝ) ≤ Real.sqrt X := Nat.floor_le (by positivity)
  let U := Icc 1 ⌊X ^ (3 / 8 : ℝ)⌋₊
  have h1 : ∑ n ∈ U, vonMangoldt n ≤ X ^ (3 / 8 : ℝ) * Real.log X := by
    refine (sum_le_card_nsmul U _ (Real.log X) (fun n hn => vonMangoldt_le_log.trans
      (Real.log_le_log (Nat.cast_pos.mpr (mem_Icc.mp hn).1)
        (((Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp hn).2).trans hsmall)))).trans ?_
    rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    gcongr
    exact Nat.floor_le (by positivity)
  have h2 : ∑ n ∈ powers R, vonMangoldt n ≤ 2 * X ^ (3 / 8 : ℝ) * Real.log X ^ 2 := by
    have hr : Real.sqrt R ≤ X ^ (3 / 8 : ℝ) := by
      refine (Real.sqrt_le_sqrt hR').trans ?_
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hrl : 0 ≤ Real.log R := Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
    refine (sum_proper_prime_power_vonMangoldt_le R hR).trans ?_
    gcongr
    exact hR'.trans hN.2
  rw [Nat.mod_eq_of_lt hu, hlog, ← sum_sdiff_eq_sub hsub,
    abs_of_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg)]
  have hmass : ∑ n ∈ S \ T, vonMangoldt n ≤ ∑ n ∈ U ∪ powers R, vonMangoldt n := by
    rw [← sum_filter_of_ne (p := fun n => vonMangoldt n ≠ 0) (fun n _ hn => hn)]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => vonMangoldt_nonneg
    intro n hn
    obtain ⟨hn, hv⟩ := mem_filter.mp hn
    obtain ⟨hs, hnot⟩ := mem_sdiff.mp hn
    have hpow := vonMangoldt_ne_zero_iff.mp hv
    have hpos := hpow.pos
    by_cases ha : n ≤ ⌊X ^ (3 / 8 : ℝ)⌋₊
    · exact mem_union_left _ (mem_Icc.mpr ⟨hpos, ha⟩)
    obtain ⟨hb, hc⟩ := mem_filter.mp hs
    exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos,
      (Nat.lt_succ_iff.mp (mem_range.mp hb)).trans (Nat.floor_mono ht')⟩, hpow,
      fun hp => hnot (mem_filter.mpr ⟨hb, hc, hp, (Nat.floor_lt (by positivity)).mp (by omega)⟩)⟩)
  have hu' : 0 ≤ ∑ n ∈ U ∩ powers R, vonMangoldt n := sum_nonneg fun _ _ => vonMangoldt_nonneg
  refine hmass.trans (((le_add_of_nonneg_right hu').trans_eq sum_union_inter).trans
    ((add_le_add h1 h2).trans ?_))
  nlinarith only [mul_le_mul_of_nonneg_left (by nlinarith : Real.log X ≤ 2 * Real.log X ^ 2)
    (by positivity : 0 ≤ X ^ (3 / 8 : ℝ))]

theorem typeIPrime_bound : ∃ A : ℝ, 0 < A ∧ ∀ {X : ℝ}, 4 ≤ X → 1 ≤ Real.log X →
    ∀ {q u : ℕ}, (q : ℝ) ≤ X → u < q → u.Coprime q → ∀ t : ℝ, 0 ≤ t → t ≤ Real.sqrt X →
      |(∑ n ∈ typeIPrimes X t q u, Real.log n) - t / q.totient| ≤
        A * Real.log X ^ 2 * X ^ (3 / 8 : ℝ) := by
  obtain ⟨C, hC, hap⟩ := GrhProgressionError typeIGrh
  refine ⟨7 + 9 * C, by positivity, ?_⟩
  intro X hx hl q u hq hu hcop t ht ht'
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hL : 0 < Real.log X := by linarith
  have hq' : 1 ≤ q := by omega
  have hφ : 1 ≤ (q.totient : ℝ) := Nat.one_le_cast.mpr (Nat.totient_pos.mpr hq')
  have hφ' : 0 < (q.totient : ℝ) := by linarith
  have hr := Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 3 / 8)
  have hprod : 1 ≤ Real.log X ^ 2 * X ^ (3 / 8 : ℝ) := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hl) hr
  by_cases hn : 2 ≤ ⌊t⌋₊
  · have hfloor := Nat.floor_le ht
    have hlog : Real.log (2 * (q : ℝ) * ⌊t⌋₊) ≤ 3 * Real.log X := by
      have htX := hfloor.trans (ht'.trans (sqrt_bounds hx).2)
      rw [show (3 : ℝ) = ↑(3 : ℕ) by norm_num, ← Real.log_pow, pow_succ, sq]
      exact Real.log_le_log (by positivity) (by gcongr; linarith)
    have hlog' : 0 ≤ Real.log (2 * (q : ℝ) * ⌊t⌋₊) := Real.log_nonneg
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (Nat.one_le_cast.mpr hq')) (Nat.one_le_cast.mpr (by omega)))
    have hs : Real.sqrt ⌊t⌋₊ ≤ X ^ (3 / 8 : ℝ) := by
      refine (Real.sqrt_le_sqrt (hfloor.trans ht')).trans ?_
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have ha := (hap q u ⌊t⌋₊ hq' hcop hn).trans
      (show _ ≤ C * X ^ (3 / 8 : ℝ) * (3 * Real.log X) ^ 2 by gcongr)
    have hb : |(⌊t⌋₊ : ℝ) / q.totient - t / q.totient| ≤ 1 := by
      rw [← sub_div, abs_div, abs_of_nonneg hφ'.le, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hfloor),
        div_le_iff₀ hφ']
      linarith [Nat.lt_floor_add_one t]
    have he := typeIPrimes_error hx hl ht ht' hu
    rw [abs_sub_comm] at he
    exact (abs_sub_le _ _ _).trans ((add_le_add he ((abs_sub_le _ _ _).trans
      (add_le_add ha hb))).trans (by linarith only [hprod]))
  · have hempty : typeIPrimes X t q u = ∅ := eq_empty_iff_forall_notMem.mpr fun n hn' => by
      obtain ⟨hn', _, hp, _⟩ := mem_filter.mp hn'
      have := mem_range.mp hn'
      have := hp.two_le
      omega
    rw [hempty, sum_empty, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    refine (div_le_self ht hφ).trans ?_
    have ht2 : t < 2 := by simpa using (Nat.floor_lt ht).mp (lt_of_not_ge hn)
    rw [mul_assoc]
    exact ht2.le.trans ((by linarith : (2 : ℝ) ≤ 7 + 9 * C).trans
      (le_mul_of_one_le_right (by positivity) hprod))

def arcHeight (X t : ℝ) := Real.sqrt (X - t ^ 2)

lemma arcHeight_bounds (X t : ℝ) : 0 ≤ arcHeight X t ∧ arcHeight X t ≤ Real.sqrt X :=
  ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))⟩

lemma arcHeight_swap {X t u : ℝ} (hx : 0 ≤ X) (ht : t ∈ Set.Icc 0 (Real.sqrt X))
    (hu : u ∈ Set.Icc 0 (Real.sqrt X)) : t ≤ arcHeight X u ↔ u ≤ arcHeight X t := by
  unfold arcHeight
  rw [Real.le_sqrt ht.1 (sub_nonneg.mpr ((Real.le_sqrt hu.1 hx).mp hu.2)),
    Real.le_sqrt hu.1 (sub_nonneg.mpr ((Real.le_sqrt ht.1 hx).mp ht.2))]
  constructor <;> intro h <;> linarith

theorem arcHeight_integral {X : ℝ} (hx : 0 ≤ X) :
    ∫ t in (0 : ℝ)..Real.sqrt X, arcHeight X t = Real.pi / 4 * X := by
  let R := Real.sqrt X
  have hR : R ^ 2 = X := Real.sq_sqrt hx
  have hcont : Continuous (arcHeight 1) := by unfold arcHeight; fun_prop
  have hsym := intervalIntegral.integral_comp_neg (arcHeight 1) (a := 0) (b := 1)
  simp only [arcHeight, neg_sq, neg_zero] at hsym
  have hs := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)
  unfold arcHeight at hs
  rw [integral_sqrt_one_sub_sq, ← hsym] at hs
  have he : (∫ t in (0 : ℝ)..1, arcHeight 1 t) = Real.pi / 4 := by
    unfold arcHeight; linarith
  have hscale (t : ℝ) : arcHeight X (R * t) = R * arcHeight 1 t := by
    unfold arcHeight
    rw [show X - (R * t) ^ 2 = R ^ 2 * (1 - t ^ 2) by linear_combination -hR,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg X)]
  have h := intervalIntegral.smul_integral_comp_mul_left (arcHeight X) (a := 0) (b := 1) R
  simp only [hscale, smul_eq_mul, mul_zero, mul_one, intervalIntegral.integral_const_mul, he] at h
  change (∫ t in (0 : ℝ)..R, arcHeight X t) = _
  rw [← h]; linear_combination Real.pi / 4 * hR

def arcMass (X : ℝ) (q u : ℕ) := ∑ n ∈ typeIPrimes X (Real.sqrt X) q u,
  Real.log n * arcHeight X n

set_option maxHeartbeats 500000 in
theorem arcMass_estimate : ∃ A : ℝ, 0 < A ∧ ∀ {X : ℝ}, 4 ≤ X → 1 ≤ Real.log X →
    ∀ {q u : ℕ}, (q : ℝ) ≤ X → u < q → u.Coprime q →
      |arcMass X q u - Real.pi / 4 * X / q.totient| ≤
        A * Real.log X ^ 2 * X ^ (7 / 8 : ℝ) := by
  obtain ⟨A, hA, happ⟩ := typeIPrime_bound
  refine ⟨A, hA, ?_⟩
  intro X hx hl q u hq hu hcop
  have hx0 : 0 < X := by linarith
  let R := Real.sqrt X
  let S := typeIPrimes X R q u
  let layer (n : ℕ) := Set.indicator {t : ℝ | t ≤ arcHeight X n} fun _ => Real.log n
  have hanti (n : ℕ) (hn : n ∈ S) : Antitone (layer n) := by
    intro t w htw
    have hn' := (mem_filter.mp hn).2.2.1.two_le
    have hn0 := Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ n) : 1 ≤ (n : ℝ))
    simp only [layer, Set.indicator, Set.mem_ofPred_eq]
    split_ifs <;> first | exact le_rfl | exact hn0 | linarith
  have hsum : Antitone (fun t => ∑ n ∈ S, layer n t) :=
    fun _ _ h => sum_le_sum fun n hn => hanti n hn h
  have hid : arcMass X q u = ∫ t in (0 : ℝ)..R, ∑ n ∈ S, layer n t := by
    rw [intervalIntegral.integral_finsetSum (fun n hn => (hanti n hn).intervalIntegrable)]
    refine sum_congr rfl fun n _ => ?_
    unfold layer
    rw [intervalIntegral.integral_indicator (show arcHeight X n ∈ Set.Icc 0 R from
      arcHeight_bounds X n), intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  have hcont : Continuous (fun t => arcHeight X t / q.totient) := by unfold arcHeight; fun_prop
  rw [hid, ← arcHeight_integral hx0.le, ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_sub hsum.intervalIntegrable (hcont.intervalIntegrable 0 R),
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := A * Real.log X ^ 2 * X ^ (3 / 8 : ℝ)) ?_).trans_eq ?_
  · intro t ht
    rw [Set.uIoc_of_le (Real.sqrt_nonneg _)] at ht
    have ht' : t ∈ Set.Icc 0 R := ⟨ht.1.le, ht.2⟩
    have he : S.filter (fun n : ℕ => t ≤ arcHeight X n) = typeIPrimes X (arcHeight X t) q u := by
      ext n
      rw [mem_filter, typeIPrimes_mem (Real.sqrt_nonneg _), typeIPrimes_mem (arcHeight_bounds X t).1]
      have ha (hn : (n : ℝ) ≤ R) := arcHeight_swap hx0.le ht' ⟨Nat.cast_nonneg n, hn⟩
      exact ⟨fun h => ⟨(ha h.1.1).mp h.2, h.1.2⟩, fun h =>
        let hn := h.1.trans (arcHeight_bounds X t).2
        ⟨⟨hn, h.2⟩, (ha hn).mpr h.1⟩⟩
    simp only [Real.norm_eq_abs, layer, Set.indicator, Set.mem_ofPred_eq, ← sum_filter, he]
    exact happ hx hl hq hu hcop _ (arcHeight_bounds X t).1 (arcHeight_bounds X t).2
  · rw [sub_zero, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, mul_assoc,
      ← Real.rpow_add hx0]; norm_num

end
end Conjectures.Goldbach.Ogp12FiWeighted_aux

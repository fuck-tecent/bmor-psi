import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.Ogp12DiagonalWeighted.DivisorSum

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset ArithmeticFunction MeasureTheory
noncomputable section

private theorem typeIGrh : Goldbach.GRH :=
  fun q _ χ s h1 h2 h3 => LFunction_eq_zero_re q χ s h1 h2 h3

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
    have hr : Real.sqrt (Real.sqrt X) ≤ X ^ (3 / 8 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hcard := powers_le hR hR' hN.2
    have hsum : ∑ n ∈ powers R, vonMangoldt n ≤ ((powers R).card : ℝ) * Real.log X := by
      refine (sum_le_card_nsmul (powers R) _ (Real.log X) (fun n hn => vonMangoldt_le_log.trans
        (Real.log_le_log (Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hn).1).1)
          ((Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hn).1).2).trans (hR'.trans hN.2))))).trans_eq ?_
      rw [nsmul_eq_mul]
    calc
      ∑ n ∈ powers R, vonMangoldt n
        ≤ ((powers R).card : ℝ) * Real.log X := hsum
      _ ≤ (Real.sqrt (Real.sqrt X) * (2 * Real.log X)) * Real.log X :=
          mul_le_mul_of_nonneg_right hcard hL.le
      _ ≤ (X ^ (3 / 8 : ℝ) * (2 * Real.log X)) * Real.log X := by gcongr
      _ = 2 * X ^ (3 / 8 : ℝ) * Real.log X ^ 2 := by ring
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

def arcHeight (a b : ℕ) (X t : ℝ) : ℝ := Real.sqrt ((X - (a : ℝ) * t ^ 2) / (b : ℝ))

lemma arcHeight_bounds {a b : ℕ} (hb : 0 < b) (X t : ℝ) :
    0 ≤ arcHeight a b X t ∧ arcHeight a b X t ≤ Real.sqrt (X / (b : ℝ)) := by
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt ?_⟩
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hb'.le

lemma arcHeight_le_sqrt {a b : ℕ} (hb : 0 < b) {X : ℝ} (hx : 0 ≤ X) (t : ℝ) :
    arcHeight a b X t ≤ Real.sqrt X := by
  refine (arcHeight_bounds hb X t).2.trans (Real.sqrt_le_sqrt ?_)
  exact div_le_self hx (Nat.one_le_cast.mpr hb)

lemma arcHeight_swap {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {X t u : ℝ} (hx : 0 ≤ X)
    (ht : t ∈ Set.Icc 0 (Real.sqrt (X / (b : ℝ))))
    (hu : u ∈ Set.Icc 0 (Real.sqrt (X / (a : ℝ)))) :
    t ≤ arcHeight a b X u ↔ u ≤ arcHeight b a X t := by
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hu2 : (a : ℝ) * u ^ 2 ≤ X := by
    have := (le_div_iff₀ ha').mp ((Real.le_sqrt hu.1 (div_nonneg hx ha'.le)).mp hu.2)
    linarith
  have ht2 : (b : ℝ) * t ^ 2 ≤ X := by
    have := (le_div_iff₀ hb').mp ((Real.le_sqrt ht.1 (div_nonneg hx hb'.le)).mp ht.2)
    linarith
  unfold arcHeight
  rw [Real.le_sqrt ht.1 (div_nonneg (sub_nonneg.mpr hu2) hb'.le),
    Real.le_sqrt hu.1 (div_nonneg (sub_nonneg.mpr ht2) ha'.le),
    le_div_iff₀ hb', le_div_iff₀ ha']
  constructor <;> intro h <;> linarith

theorem arcHeight_integral {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {X : ℝ} (hx : 0 ≤ X) :
    ∫ t in (0 : ℝ)..Real.sqrt (X / (a : ℝ)), arcHeight a b X t =
      Real.pi / 4 * X / Real.sqrt ((a : ℝ) * b) := by
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  let R := Real.sqrt (X / (a : ℝ))
  let S := Real.sqrt (X / (b : ℝ))
  have hR : R ^ 2 = X / (a : ℝ) := Real.sq_sqrt (div_nonneg hx ha'.le)
  have hS : S ^ 2 = X / (b : ℝ) := Real.sq_sqrt (div_nonneg hx hb'.le)
  have hcont : Continuous (fun s : ℝ => Real.sqrt (1 - s ^ 2)) := by fun_prop
  have hsym := intervalIntegral.integral_comp_neg (fun s : ℝ => Real.sqrt (1 - s ^ 2)) (a := 0) (b := 1)
  simp only [neg_sq, neg_zero] at hsym
  have hs := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)
  rw [integral_sqrt_one_sub_sq, ← hsym] at hs
  have he : (∫ s in (0 : ℝ)..1, Real.sqrt (1 - s ^ 2)) = Real.pi / 4 := by linarith
  have hscale (s : ℝ) : arcHeight a b X (R * s) = S * Real.sqrt (1 - s ^ 2) := by
    unfold arcHeight
    have hnum : (X - (a : ℝ) * (R * s) ^ 2) / (b : ℝ) = (X / (b : ℝ)) * (1 - s ^ 2) := by
      have haR : (a : ℝ) * R ^ 2 = X := by rw [hR]; field_simp
      rw [mul_pow, ← mul_assoc, haR]
      field_simp
    rw [hnum, Real.sqrt_mul (div_nonneg hx hb'.le)]
  have h := intervalIntegral.smul_integral_comp_mul_left (arcHeight a b X) (a := 0) (b := 1) R
  simp only [hscale, smul_eq_mul, mul_zero, mul_one, intervalIntegral.integral_const_mul, he] at h
  change (∫ t in (0 : ℝ)..R, arcHeight a b X t) = _
  rw [← h]
  have hRS : R * S = X / Real.sqrt ((a : ℝ) * b) := by
    dsimp [R, S]
    rw [← Real.sqrt_mul (div_nonneg hx ha'.le), div_mul_div_comm, ← sq,
      Real.sqrt_div (sq_nonneg X), Real.sqrt_sq hx]
  rw [show R * (S * (Real.pi / 4)) = (R * S) * (Real.pi / 4) by ring, hRS]
  ring

def arcMass (a b : ℕ) (X : ℝ) (q u : ℕ) : ℝ :=
  ∑ n ∈ typeIPrimes X (Real.sqrt (X / (a : ℝ))) q u, Real.log n * arcHeight a b X n

set_option maxHeartbeats 500000 in
theorem arcMass_estimate {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ A : ℝ, 0 < A ∧ ∀ {X : ℝ}, 4 ≤ X → 1 ≤ Real.log X →
      ∀ {q u : ℕ}, (q : ℝ) ≤ X → u < q → u.Coprime q →
        |arcMass a b X q u - Real.pi / 4 * X / Real.sqrt ((a : ℝ) * b) / q.totient| ≤
          A * Real.log X ^ 2 * X ^ (7 / 8 : ℝ) := by
  obtain ⟨A, hA, happ⟩ := typeIPrime_bound
  refine ⟨A, hA, ?_⟩
  intro X hx hl q u hq hu hcop
  have hx0 : 0 < X := by linarith
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  let Ra := Real.sqrt (X / (a : ℝ))
  let Rb := Real.sqrt (X / (b : ℝ))
  let S := typeIPrimes X Ra q u
  let layer (n : ℕ) := Set.indicator {t : ℝ | t ≤ arcHeight a b X n} fun _ => Real.log n
  have hanti (n : ℕ) (hn : n ∈ S) : Antitone (layer n) := by
    intro t w htw
    have hn' := (mem_filter.mp hn).2.2.1.two_le
    have hn0 := Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ n) : 1 ≤ (n : ℝ))
    simp only [layer, Set.indicator, Set.mem_ofPred_eq]
    split_ifs <;> first | exact le_rfl | exact hn0 | linarith
  have hsum : Antitone (fun t => ∑ n ∈ S, layer n t) :=
    fun _ _ h => sum_le_sum fun n hn => hanti n hn h
  have hid : arcMass a b X q u = ∫ t in (0 : ℝ)..Rb, ∑ n ∈ S, layer n t := by
    rw [intervalIntegral.integral_finsetSum (fun n hn => (hanti n hn).intervalIntegrable)]
    refine sum_congr rfl fun n _ => ?_
    unfold layer
    rw [intervalIntegral.integral_indicator (show arcHeight a b X n ∈ Set.Icc 0 Rb from
      arcHeight_bounds hb X n), intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  have hcont : Continuous (fun t => arcHeight b a X t / q.totient) := by
    unfold arcHeight; fun_prop
  have hint : (∫ t in (0 : ℝ)..Rb, arcHeight b a X t) =
      Real.pi / 4 * X / Real.sqrt ((a : ℝ) * b) := by
    rw [arcHeight_integral hb ha hx0.le, mul_comm (b : ℝ) (a : ℝ)]
  rw [hid, ← hint, ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_sub hsum.intervalIntegrable (hcont.intervalIntegrable 0 Rb),
    ← Real.norm_eq_abs]
  have hRb_le : Rb ≤ Real.sqrt X := Real.sqrt_le_sqrt (div_le_self hx0.le (Nat.one_le_cast.mpr hb))
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := A * Real.log X ^ 2 * X ^ (3 / 8 : ℝ)) ?_).trans ?_
  · intro t ht
    rw [Set.uIoc_of_le (Real.sqrt_nonneg _)] at ht
    have ht' : t ∈ Set.Icc 0 Rb := ⟨ht.1.le, ht.2⟩
    have he : S.filter (fun n : ℕ => t ≤ arcHeight a b X n) =
        typeIPrimes X (arcHeight b a X t) q u := by
      ext n
      rw [mem_filter, typeIPrimes_mem (Real.sqrt_nonneg _),
        typeIPrimes_mem (arcHeight_bounds ha X t).1]
      have hsw (hn : (n : ℝ) ≤ Ra) := arcHeight_swap ha hb hx0.le ht' ⟨Nat.cast_nonneg n, hn⟩
      exact ⟨fun h => ⟨(hsw h.1.1).mp h.2, h.1.2⟩, fun h =>
        let hn := h.1.trans (arcHeight_bounds ha X t).2
        ⟨⟨hn, h.2⟩, (hsw hn).mpr h.1⟩⟩
    simp only [Real.norm_eq_abs, layer, Set.indicator, Set.mem_ofPred_eq, ← sum_filter, he]
    exact happ hx hl hq hu hcop _ (arcHeight_bounds ha X t).1 (arcHeight_le_sqrt ha hx0.le t)
  · rw [sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      A * Real.log X ^ 2 * X ^ (3 / 8 : ℝ) * Rb
        ≤ A * Real.log X ^ 2 * X ^ (3 / 8 : ℝ) * Real.sqrt X :=
          mul_le_mul_of_nonneg_left hRb_le (by positivity)
      _ = A * Real.log X ^ 2 * X ^ (7 / 8 : ℝ) := by
          rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hx0]; norm_num

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

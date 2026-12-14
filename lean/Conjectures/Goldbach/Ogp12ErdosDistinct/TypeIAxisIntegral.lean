import Conjectures.Goldbach.Ogp12ErdosDistinct.TypeIGrh
import Conjectures.Goldbach.Ogp12ErdosDistinct.DivisorSum

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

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

def arcMass (X : ℝ) (q u : ℕ) := ∑ n ∈ typeIPrimes X (Real.sqrt X) q u, arcHeight X n

lemma arcProfile_two (X : ℝ) : 0 ≤ arcProfile X 2 ∧ arcProfile X 2 ≤ 2 * Real.sqrt X := by
  have hl : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  refine ⟨div_nonneg (arcHeight_bounds X 2).1 hl.le, (div_le_iff₀ hl).mpr ?_⟩
  rw [mul_comm (2 : ℝ), mul_assoc]
  exact (arcHeight_bounds X 2).2.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _)
    (by linarith [Real.log_two_gt_d9]))

set_option maxHeartbeats 600000 in
lemma arc_abel {X E φ : ℝ} {N : ℕ} (hn : 2 ≤ N) (hr : Real.sqrt X < (↑(N + 1) : ℝ))
    (hφ : 1 ≤ φ) {S : Finset ℕ} (hs : S ⊆ Ico 2 (N + 1))
    (h : ∀ j ∈ Ico 2 (N + 1), |(∑ n ∈ S with n ≤ j, Real.log n) - j / φ| ≤ E) :
    |(∑ n ∈ S, Real.log n * arcProfile X n) - area X / 2 / φ| ≤ (E + 2) * arcProfile X 2 := by
  let D := Ico 2 (N + 1)
  let f (n : ℕ) := arcProfile X n
  let drop (j : ℕ) := f j - f (j + 1)
  have hz : f (N + 1) = 0 := by
    unfold f
    rw [arcProfile, arcHeight_zero hr, zero_div]
  have hdrop (j : ℕ) (hj : j ∈ D) : 0 ≤ drop j := by
    have hj' : (2 : ℝ) ≤ j := by exact_mod_cast (mem_Ico.mp hj).1
    have hsucc := Nat.cast_le (α := ℝ) |>.mpr (Nat.le_succ j)
    exact sub_nonneg.mpr (arcProfile_anti X hj' (hj'.trans hsucc) hsucc)
  have ht (k : ℕ) (hk : k ≤ N) : ∑ j ∈ Ico k (N + 1), drop j = f k := by
    have he := sum_Ico_sub f (Nat.le_succ_of_le hk)
    rw [sum_sub_distrib, hz] at he
    unfold drop
    rw [sum_sub_distrib]; linarith
  have hsum : ∑ j ∈ D, drop j = f 2 := ht 2 hn
  have hab (T : Finset ℕ) (hT : T ⊆ D) (g : ℕ → ℝ) :
      (∑ n ∈ T, g n * f n) = ∑ j ∈ D, (∑ n ∈ T with n ≤ j, g n) * drop j := by
    simp_rw [sum_mul, sum_filter]
    rw [sum_comm (s := D)]
    refine sum_congr rfl fun n hmem => ?_
    obtain ⟨hn', hnN⟩ := mem_Ico.mp (hT hmem)
    have he : D.filter (fun j => n ≤ j) = Ico n (N + 1) := by
      ext j; rw [mem_filter, mem_Ico, mem_Ico]; omega
    rw [← sum_filter, ← mul_sum, he, ht n (by omega)]
  have hbase := hab D (Subset.refl _) (fun _ => 1)
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at hbase
  have herr : |(∑ n ∈ S, Real.log n * f n) - (∑ n ∈ D, f n) / φ| ≤ (E + 1) * f 2 := by
    rw [hab S hs (fun n => Real.log n), hbase, sum_div, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← hsum, mul_sum]
    refine sum_le_sum fun j hj => ?_
    have he : D.filter (fun n => n ≤ j) = Icc 2 j := by
      have hj' := mem_Ico.mp hj
      ext n; rw [mem_filter, mem_Ico, mem_Icc]; omega
    have hj' := (mem_Ico.mp hj).1
    have hc : ((Icc 2 j).card : ℝ) = j - 1 := by
      rw [Nat.card_Icc, Nat.cast_sub (by omega)]; push_cast; ring
    rw [he, hc, mul_div_right_comm, ← sub_mul, abs_mul, abs_of_nonneg (hdrop j hj)]
    apply mul_le_mul_of_nonneg_right _ (hdrop j hj)
    refine (abs_sub_le _ (j / φ) _).trans (add_le_add (h j hj) ?_)
    rw [← sub_div, sub_sub_cancel, abs_div, abs_one, abs_of_pos (by linarith : 0 < φ)]
    exact div_le_self zero_le_one hφ
  have hn' : 2 ≤ N + 1 := by omega
  have hanti : AntitoneOn (arcProfile X) (Set.Icc (↑(2 : ℕ)) (↑(N + 1))) := by
    rw [Nat.cast_ofNat]
    exact (arcProfile_anti X).mono Set.Icc_subset_Ici_self
  have hi : area X / 2 = ∫ u in (↑(2 : ℕ) : ℝ)..↑(N + 1), arcProfile X u := by
    rw [area_eq X _ hr.le, intervalIntegral.integral_of_le (Nat.cast_le.mpr hn'),
      ← integral_Icc_eq_integral_Ioc, Nat.cast_ofNat]
    ring
  have hi1 : area X / 2 ≤ ∑ j ∈ D, f j := hi.le.trans (hanti.integral_le_sum_Ico hn')
  have hi2 : ∑ j ∈ D, f (j + 1) ≤ area X / 2 := (hanti.sum_le_integral_Ico hn').trans hi.ge
  have hi3 : |(∑ j ∈ D, f j) / φ - area X / 2 / φ| ≤ f 2 := by
    rw [← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hi1) (by linarith))]
    refine (div_le_self (sub_nonneg.mpr hi1) hφ).trans ?_
    unfold drop at hsum
    rw [sum_sub_distrib] at hsum
    linarith only [hi2, hsum]
  refine (abs_sub_le _ _ _).trans ((add_le_add herr hi3).trans_eq ?_)
  simp only [f, Nat.cast_ofNat]; ring

theorem arcMass_estimate : ∃ A : ℝ, 0 < A ∧ ∀ {X : ℝ}, 4 ≤ X → 1 ≤ Real.log X →
    ∀ {q u : ℕ}, (q : ℝ) ≤ X → u < q → u.Coprime q →
      |arcMass X q u - area X / 2 / q.totient| ≤
        A * Real.log X ^ 2 * X ^ (7 / 8 : ℝ) := by
  obtain ⟨A, hA, happ⟩ := typeIPrime_bound
  refine ⟨2 * (A + 2), by positivity, ?_⟩
  intro X hx hl q u hq hu hcop
  have hx0 : 0 < X := by linarith
  have hφ : 1 ≤ (q.totient : ℝ) := Nat.one_le_cast.mpr (Nat.totient_pos.mpr (by omega))
  let R := Real.sqrt X
  let N := ⌊R⌋₊
  let S := typeIPrimes X R q u
  have hn : 2 ≤ N := Nat.le_floor (by simpa using (sqrt_bounds hx).1)
  have hr : R < (↑(N + 1) : ℝ) := by push_cast; exact Nat.lt_floor_add_one R
  have hs : S ⊆ Ico 2 (N + 1) := fun n h => mem_Ico.mpr
    ⟨(mem_filter.mp h).2.2.1.two_le, mem_range.mp (mem_filter.mp h).1⟩
  have he : arcMass X q u = ∑ n ∈ S, Real.log n * arcProfile X n := by
    refine sum_congr rfl fun n h => ?_
    have hn' := Real.log_pos (Nat.one_lt_cast.mpr (mem_filter.mp h).2.2.1.one_lt)
    rw [arcProfile, mul_div_cancel₀ _ hn'.ne']
  let L := Real.log X ^ 2 * X ^ (3 / 8 : ℝ)
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl)
    (Real.one_le_rpow (by linarith) (by norm_num))
  rw [he]
  refine (arc_abel (E := A * L) hn hr hφ hs ?_).trans ?_
  · intro j hj
    have hjN : j ≤ N := Nat.le_of_lt_succ (mem_Ico.mp hj).2
    have hjR : (j : ℝ) ≤ R := (Nat.le_floor_iff (Real.sqrt_nonneg _)).mp hjN
    have hfilter : S.filter (fun n => n ≤ j) = typeIPrimes X j q u := by
      ext n
      rw [mem_filter, typeIPrimes_mem (Real.sqrt_nonneg _), typeIPrimes_mem (Nat.cast_nonneg _),
        Nat.cast_le]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨(Nat.cast_le.mpr h.1).trans hjR, h.2⟩, h.1⟩⟩
    rw [hfilter]
    simpa only [L, mul_assoc] using happ hx hl hq hu hcop j (Nat.cast_nonneg _) hjR
  · refine (mul_le_mul (show A * L + 2 ≤ (A + 2) * L by linarith) (arcProfile_two X).2
      (arcProfile_two X).1 (mul_nonneg (by positivity) (by linarith))).trans_eq ?_
    rw [Real.sqrt_eq_rpow, show (7 / 8 : ℝ) = 3 / 8 + 1 / 2 by norm_num, Real.rpow_add hx0]
    unfold L; ring

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi

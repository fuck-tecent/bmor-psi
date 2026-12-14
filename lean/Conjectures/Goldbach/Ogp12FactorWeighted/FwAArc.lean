import Conjectures.Goldbach.Ogp12FactorWeighted.FwBase
import Conjectures.Goldbach.Ogp12FiWeighted.TypeIAxisIntegral

/- Adapted from TypeIAxisIntegral in Conjectures.Goldbach.Ogp12FiWeighted,
   based on OurGoldbachProofs/fouvry-iwaniec-bv-and-artin, Apache-2.0. -/
namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter
open ArithmeticFunction MeasureTheory
noncomputable section

def fwPrimes (X t : ℝ) (q u : ℕ) := (range (⌊t⌋₊ + 1)).filter fun n =>
  n % q = u ∧ n.Prime ∧ X ^ (7 / 16 : ℝ) < (n : ℝ)

lemma fwPrimes_mem {X t : ℝ} {q u n : ℕ} (ht : 0 ≤ t) :
    n ∈ fwPrimes X t q u ↔ (n : ℝ) ≤ t ∧ n % q = u ∧ n.Prime ∧ X ^ (7 / 16 : ℝ) < (n : ℝ) := by
  rw [fwPrimes, mem_filter, mem_range, Nat.lt_succ_iff, Nat.le_floor_iff ht]

lemma fwQuarter_le {X : ℝ} (hx : 1 ≤ X) {q : ℕ} (hq : 0 < q)
    (hqX : (q : ℝ) ≤ X ^ (5 / 32 : ℝ)) :
    X ^ (1 / 4 : ℝ) ≤ X ^ (7 / 16 : ℝ) / q := by
  have h0 : 0 < X := by linarith
  rw [le_div_iff₀ (Nat.cast_pos.mpr hq)]
  refine (mul_le_mul_of_nonneg_left hqX (by positivity : 0 ≤ X ^ (1 / 4 : ℝ))).trans ?_
  rw [← Real.rpow_add h0]
  exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)

lemma fwPrimes_error {X t : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X)
    (ht' : t ≤ Real.sqrt X) {q u : ℕ} (hu : u < q)
    (hqX : (q : ℝ) ≤ X ^ (5 / 32 : ℝ)) :
    |(∑ n ∈ range (⌊t⌋₊ + 1) with n % q = u % q, vonMangoldt n) -
      ∑ n ∈ fwPrimes X t q u, Real.log n| ≤
        4 * Real.log X ^ 2 * (X ^ (7 / 16 : ℝ) / q) := by
  let S := (range (⌊t⌋₊ + 1)).filter fun n => n % q = u
  let T := fwPrimes X t q u
  have hsub : T ⊆ S := fun n hn => mem_filter.mpr
    ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.1⟩
  have hlog : ∑ n ∈ T, Real.log n = ∑ n ∈ T, vonMangoldt n :=
    sum_congr rfl fun n hn => (vonMangoldt_apply_prime (mem_filter.mp hn).2.2.1).symm
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hL : 0 < Real.log X := by linarith
  have hq : 0 < q := by omega
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hQ := fwQuarter_le hx1 hq hqX
  have hQ1 := (Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans hQ
  have hN := sqrt_bounds hx
  let R := ⌊Real.sqrt X⌋₊
  have hR : 2 ≤ R := Nat.le_floor (by simpa using hN.1)
  have hR' : (R : ℝ) ≤ Real.sqrt X := Nat.floor_le (by positivity)
  let U := (Icc 1 ⌊X ^ (7 / 16 : ℝ)⌋₊).filter fun n => n % q = u
  have hu' : (U.card : ℝ) ≤ 2 * (X ^ (7 / 16 : ℝ) / q) := by
    have hh : U.card ≤ ⌊X ^ (7 / 16 : ℝ)⌋₊ / q + 1 := by
      rw [← card_range (⌊X ^ (7 / 16 : ℝ)⌋₊ / q + 1)]
      refine card_le_card_of_injOn (fun n => n / q) ?_ ?_
      · intro n hn
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hn).1).2))
      · intro n hn m hm he
        change n / q = m / q at he
        have hr := (mem_filter.mp hn).2.trans (mem_filter.mp hm).2.symm
        have h := Nat.div_add_mod n q
        rw [he, hr, Nat.div_add_mod] at h
        exact h.symm
    refine (Nat.cast_le.mpr hh).trans ?_
    rw [Nat.cast_add, Nat.cast_one, two_mul]
    exact add_le_add (Nat.cast_div_le.trans (div_le_div_of_nonneg_right
      (Nat.floor_le (by positivity)) hq0.le)) hQ1
  have hp : ((powers R).card : ℝ) ≤ X ^ (7 / 16 : ℝ) / q * (2 * Real.log X) := by
    refine (powers_le hR hR' hN.2).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
    exact le_trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/2:ℝ) * (1/2) ≤ 1/4)) hQ
  rw [Nat.mod_eq_of_lt hu, hlog, ← sum_sdiff_eq_sub hsub,
    abs_of_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg)]
  let D := (S \ T).filter fun n => vonMangoldt n ≠ 0
  have hd : D ⊆ U ∪ powers R := by
    intro n hn
    obtain ⟨hn, hv⟩ := mem_filter.mp hn
    obtain ⟨hs, hnot⟩ := mem_sdiff.mp hn
    have hpow := vonMangoldt_ne_zero_iff.mp hv
    have hpos := hpow.pos
    obtain ⟨hb, hc⟩ := mem_filter.mp hs
    by_cases ha : n ≤ ⌊X ^ (7 / 16 : ℝ)⌋₊
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, ha⟩, hc⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos,
      (Nat.lt_succ_iff.mp (mem_range.mp hb)).trans (Nat.floor_mono ht')⟩, hpow,
      fun p => hnot (mem_filter.mpr ⟨hb, hc, p, (Nat.floor_lt (by positivity)).mp (by omega)⟩)⟩)
  have hcard : (D.card : ℝ) ≤ 4 * Real.log X * (X ^ (7 / 16 : ℝ) / q) := by
    refine (Nat.cast_le.mpr ((card_le_card hd).trans (card_union_le _ _))).trans ?_
    rw [Nat.cast_add]
    refine (add_le_add hu' hp).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ X ^ (7 / 16 : ℝ) / q)]
  rw [← sum_filter_of_ne (p := fun n => vonMangoldt n ≠ 0) (fun n _ hn => hn)]
  refine (sum_le_card_nsmul D _ (Real.log X) (fun n hn => ?_)).trans ?_
  · have hp := (vonMangoldt_ne_zero_iff.mp (mem_filter.mp hn).2).pos
    have hnt := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hn).1).1).1)
    exact vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.mpr hp)
      ((Nat.cast_le.mpr (hnt.trans (Nat.floor_mono ht'))).trans (hR'.trans hN.2)))
  · rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcard hL.le).trans_eq (by ring)

theorem fwPrime_bound : ∃ A : ℝ, 0 < A ∧ ∀ {X : ℝ}, 4 ≤ X → 1 ≤ Real.log X →
    ∀ {q u : ℕ}, (q : ℝ) ≤ X ^ (5 / 32 : ℝ) → u < q → u.Coprime q → ∀ t : ℝ, 0 ≤ t → t ≤ Real.sqrt X →
      |(∑ n ∈ fwPrimes X t q u, Real.log n) - t / q.totient| ≤
        A * Real.log X ^ 2 * (X ^ (7 / 16 : ℝ) / q) := by
  obtain ⟨C, hC, hap⟩ := GrhProgressionError typeIGrh
  refine ⟨7 + 9 * C, by positivity, ?_⟩
  intro X hx hl q u hqX hu hcop t ht ht'
  have hq : (q : ℝ) ≤ X := hqX.trans ((Real.rpow_le_rpow_of_exponent_le
    (by linarith : 1 ≤ X) (by norm_num : (5 / 32 : ℝ) ≤ 1)).trans_eq (Real.rpow_one X))
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hL : 0 < Real.log X := by linarith
  have hq' : 1 ≤ q := by omega
  have hφ : 1 ≤ (q.totient : ℝ) := Nat.one_le_cast.mpr (Nat.totient_pos.mpr hq')
  have hφ' : 0 < (q.totient : ℝ) := by linarith
  have huq := fwQuarter_le hx1 (show 0 < q by omega) hqX
  have hr := (Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans huq
  have hprod : 1 ≤ Real.log X ^ 2 * (X ^ (7 / 16 : ℝ) / q) := one_le_mul_of_one_le_of_one_le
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
    have hs : Real.sqrt ⌊t⌋₊ ≤ X ^ (7 / 16 : ℝ) / q := by
      refine le_trans ?_ huq
      refine (Real.sqrt_le_sqrt (hfloor.trans ht')).trans ?_
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have ha := (hap q u ⌊t⌋₊ hq' hcop hn).trans
      (show _ ≤ C * (X ^ (7 / 16 : ℝ) / q) * (3 * Real.log X) ^ 2 by gcongr)
    have hb : |(⌊t⌋₊ : ℝ) / q.totient - t / q.totient| ≤ 1 := by
      rw [← sub_div, abs_div, abs_of_nonneg hφ'.le, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hfloor),
        div_le_iff₀ hφ']
      linarith [Nat.lt_floor_add_one t]
    have he := fwPrimes_error hx hl ht' hu hqX
    rw [abs_sub_comm] at he
    exact (abs_sub_le _ _ _).trans ((add_le_add he ((abs_sub_le _ _ _).trans
      (add_le_add ha hb))).trans (by linarith only [hprod]))
  · have hempty : fwPrimes X t q u = ∅ := eq_empty_iff_forall_notMem.mpr fun n hn' => by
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

def fwArcMass (X : ℝ) (q u : ℕ) := ∑ n ∈ fwPrimes X (Real.sqrt X) q u,
  Real.log n * arcHeight X n

set_option maxHeartbeats 500000 in
theorem fwArcMass_estimate : ∃ A : ℝ, 0 < A ∧ ∀ {X : ℝ}, 4 ≤ X → 1 ≤ Real.log X →
    ∀ {q u : ℕ}, (q : ℝ) ≤ X ^ (5 / 32 : ℝ) → u < q → u.Coprime q →
      |fwArcMass X q u - Real.pi / 4 * X / q.totient| ≤
        A * Real.log X ^ 2 * (X ^ (15 / 16 : ℝ) / q) := by
  obtain ⟨A, hA, happ⟩ := fwPrime_bound
  refine ⟨A, hA, ?_⟩
  intro X hx hl q u hq hu hcop
  have hx0 : 0 < X := by linarith
  let R := Real.sqrt X
  let S := fwPrimes X R q u
  let layer (n : ℕ) := Set.indicator {t : ℝ | t ≤ arcHeight X n} fun _ => Real.log n
  have hanti (n : ℕ) (hn : n ∈ S) : Antitone (layer n) := by
    intro t w htw
    have hn' := (mem_filter.mp hn).2.2.1.two_le
    have hn0 := Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ n) : 1 ≤ (n : ℝ))
    simp only [layer, Set.indicator, Set.mem_ofPred_eq]
    split_ifs <;> first | exact le_rfl | exact hn0 | linarith
  have hsum : Antitone (fun t => ∑ n ∈ S, layer n t) :=
    fun _ _ h => sum_le_sum fun n hn => hanti n hn h
  have hid : fwArcMass X q u = ∫ t in (0 : ℝ)..R, ∑ n ∈ S, layer n t := by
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
    (C := A * Real.log X ^ 2 * (X ^ (7 / 16 : ℝ) / q)) ?_).trans_eq ?_
  · intro t ht
    rw [Set.uIoc_of_le (Real.sqrt_nonneg _)] at ht
    have ht' : t ∈ Set.Icc 0 R := ⟨ht.1.le, ht.2⟩
    have he : S.filter (fun n : ℕ => t ≤ arcHeight X n) = fwPrimes X (arcHeight X t) q u := by
      ext n
      rw [mem_filter, fwPrimes_mem (Real.sqrt_nonneg _), fwPrimes_mem (arcHeight_bounds X t).1]
      have ha (hn : (n : ℝ) ≤ R) := arcHeight_swap hx0.le ht' ⟨Nat.cast_nonneg n, hn⟩
      exact ⟨fun h => ⟨(ha h.1.1).mp h.2, h.1.2⟩, fun h =>
        let hn := h.1.trans (arcHeight_bounds X t).2
        ⟨⟨hn, h.2⟩, (ha hn).mpr h.1⟩⟩
    simp only [Real.norm_eq_abs, layer, Set.indicator, Set.mem_ofPred_eq, ← sum_filter, he]
    exact happ hx hl hq hu hcop _ (arcHeight_bounds X t).1 (arcHeight_bounds X t).2
  · rw [sub_zero, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, mul_assoc,
      div_mul_eq_mul_div, ← Real.rpow_add hx0]
    norm_num

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux

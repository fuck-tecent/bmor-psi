import Conjectures.Goldbach.Ogp12SmallPrimes.Counts

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux

open Finset Filter ArithmeticFunction
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (div_mod_inj powers powers_le sqrt_bounds sqrt_cost smallCut largeCut vaughan)
noncomputable section

variable {b q c : ℕ} {X θ : ℝ} {z : ℕ × ℤ}

lemma primes_empty (hb : 1 ≤ b) {y : ℝ} (hy : y < 4) : primes b y q c = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
  obtain ⟨hz, hu, _⟩ := mem_filter.mp hz
  have hn := (prime_value (b := b) hu).2.trans ((mem_box hb).mp hz).2.1
  have h4 : (4 : ℝ) ≤ y := by simpa using (Nat.le_floor_iff' (by decide : 4 ≠ 0)).mp hn
  exact hy.not_ge h4

lemma prime_increment (hb : 1 ≤ b) (hx : 1 ≤ X) (hq : 1 ≤ q) {s t D : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ X) (hd : t - s ≤ D) (hqd : (q : ℝ) ≤ D) (c : ℕ) :
    primeLog b t q c - primeLog b s q c ≤ 16 * Real.log X * D / q := by
  let start := ⌊s⌋₊ + 1
  let T := (Icc start ⌊t⌋₊).filter fun n => n % q = c % q
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hcard : T.card ≤ ⌊D⌋₊ / q + 1 := by
    rw [← card_range (⌊D⌋₊ / q + 1)]
    refine card_le_card_of_injOn (fun n => (n - start) / q) ?_ ?_
    · intro n hn
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp (mem_filter.mp hn).1
      have hnr := (Nat.cast_le.mpr hhi).trans (Nat.floor_le (hs.trans hst))
      have hsr : s < (start : ℝ) := by simpa [start] using Nat.lt_floor_add_one s
      refine mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_floor ?_)))
      rw [Nat.cast_sub hlo]; linarith
    · intro n hn m hm he
      obtain ⟨hn, hnr⟩ := mem_filter.mp hn
      obtain ⟨hm, hmr⟩ := mem_filter.mp hm
      have hlo := (mem_Icc.mp hn).1
      have hlo' := (mem_Icc.mp hm).1
      have := div_mod_inj he (Nat.ModEq.sub_right hlo hlo' (hnr.trans hmr.symm))
      omega
  have hbound : (T.card : ℝ) ≤ D / q + D / q := by
    refine (Nat.cast_le.mpr hcard).trans ?_
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.cast_div_le.trans (div_le_div_of_nonneg_right
      (Nat.floor_le (hq'.le.trans hqd)) hq'.le)) ((one_le_div hq').mpr hqd)
  unfold primeLog
  rw [← sum_sdiff_eq_sub (primes_mono hb hst)]
  refine le_trans (b := T.card * (8 * Real.log X)) ?_ ((mul_le_mul_of_nonneg_right hbound
    (mul_nonneg (by norm_num) (Real.log_nonneg hx))).trans_eq (by ring))
  refine mass_values hb ((filter_subset _ _).trans (Icc_subset_Icc (Nat.succ_pos _) (Nat.floor_mono ht))) ?_
  intro z hz
  obtain ⟨hz, hnot⟩ := mem_sdiff.mp hz
  obtain ⟨hz, hu, hp⟩ := mem_filter.mp hz
  obtain ⟨_, hn, hc⟩ := (mem_box hb).mp hz
  refine ⟨hu.pos, prime_coprime hu hp, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, hn⟩, hc⟩⟩
  exact Nat.succ_le_of_lt (lt_of_not_ge fun h => hnot (mem_filter.mpr
    ⟨(mem_box hb).mpr ⟨hu.pos, h, hc⟩, hu, hp⟩))

lemma primeLog_bound (hb : 1 ≤ b) (hx : 1 ≤ X) (hq : 1 ≤ q) (hqx : (q : ℝ) ≤ X) (c : ℕ) :
    primeLog b X q c ≤ 16 * Real.log X * X / q := by
  have h := prime_increment hb hx hq le_rfl (zero_le_one.trans hx) le_rfl
    (sub_zero X).le hqx c
  simpa only [primeLog, primes_empty hb (by norm_num : (0 : ℝ) < 4), sum_empty, sub_zero] using h

lemma nonunit_bound (hb : 1 ≤ b) (hx : 4 ≤ X) (hl : 1 ≤ Real.log X)
    (hq : 1 ≤ q) (hqx : (q : ℝ) ≤ Real.sqrt X) (hc : ¬ c.Coprime q) :
    primeLog b X q c ≤ cost X := by
  have hsub : Icc 1 q ⊆ Icc 1 ⌊X⌋₊ := Icc_subset_Icc le_rfl
    (Nat.le_floor (hqx.trans (sqrt_bounds hx).2))
  refine le_trans (b := ((Icc 1 q).card : ℝ) * (8 * Real.log X)) (mass_values hb hsub ?_) ?_
  · intro z hz
    obtain ⟨hz, hu, hp⟩ := mem_filter.mp hz
    have he : Nat.ModEq q (value b z) c := ((mem_box hb).mp hz).2.2
    have hd : value b z ∣ q := by
      by_contra hn
      exact hc (show c.gcd q = 1 by rw [← he.gcd_eq]; exact hp.coprime_iff_not_dvd.mpr hn)
    exact ⟨hu.pos, prime_coprime hu hp, mem_Icc.mpr ⟨hp.pos, Nat.le_of_dvd hq hd⟩⟩
  · rw [Nat.card_Icc, Nat.add_sub_cancel, mul_comm, cost]
    have hl0 : 0 < Real.log X := by linarith
    exact mul_le_mul (by nlinarith [pow_le_pow_right₀ hl (by decide : 1 ≤ 3)])
      (hqx.trans (sqrt_cost (by linarith))) (by positivity) (by positivity)

lemma primitive_coprime (hb : 1 ≤ b) (hbx : (b : ℝ) ≤ X ^ (3 / 8 : ℝ)) (hz : z ∈ primitive b X q c) :
    z.1.Coprime (value b z) := by
  obtain ⟨hz, hv, _⟩ := mem_filter.mp hz
  obtain ⟨_, hu, hcut⟩ := mem_filter.mp hz
  have hbu : b < z.1 := Nat.cast_lt.mp (hbx.trans_lt hcut)
  have hpb : z.1.Coprime b := hu.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hb hbu)
  rw [value_eq]
  apply hu.coprime_iff_not_dvd.mpr
  intro hd
  exact (hu.coprime_iff_not_dvd.mp (hpb.mul_right (hv.pow_right 2)))
    ((Nat.dvd_add_right (dvd_pow_self _ (by decide : 2 ≠ 0))).mp hd)

lemma prime_primitive (hu : z.1.Prime) (hp : (value b z).Prime) :
    z.1.Coprime z.2.natAbs ∧ Odd (value b z) := by
  have hn := (prime_value (b := b) hu).2
  refine ⟨hu.coprime_iff_not_dvd.mpr ?_, hp.odd_of_ne_two (by omega)⟩
  intro hd
  apply hu.coprime_iff_not_dvd.mp (prime_coprime hu hp)
  rw [value_eq]
  exact dvd_add (dvd_pow_self _ (by decide : 2 ≠ 0))
    (dvd_mul_of_dvd_right (dvd_pow hd (by decide : 2 ≠ 0)) _)

lemma strip_bound (hb : 1 ≤ b) (hx : 4 ≤ X) (q c : ℕ) :
    ∑ z ∈ primes b X q c \ primitive b X q c, vonMangoldt (value b z) ≤
      3 * Real.log X * X ^ (7 / 8 : ℝ) := by
  let R := ⌊Real.sqrt X⌋₊
  let U := Icc 1 ⌊X ^ (3 / 8 : ℝ)⌋₊
  let V := Icc (-(R : ℤ)) (R : ℤ)
  have hx0 : 0 < X := by linarith
  have hsub : primes b X q c \ primitive b X q c ⊆ U ×ˢ V := by
    intro z hz
    obtain ⟨hz, hnot⟩ := mem_sdiff.mp hz
    obtain ⟨hz, hu, hp⟩ := mem_filter.mp hz
    have hcut : (z.1 : ℝ) ≤ X ^ (3 / 8 : ℝ) := le_of_not_gt fun h => hnot (mem_filter.mpr
      ⟨mem_filter.mpr ⟨hz, hu, h⟩, prime_primitive hu hp⟩)
    have hv : z.2.natAbs ≤ R := by
      have hn := ((mem_box hb).mp hz).2.1
      rw [value_eq] at hn
      apply Nat.le_floor
      rw [Real.le_sqrt (by positivity) hx0.le, ← Nat.cast_pow]
      exact (Nat.cast_le.mpr ((Nat.le_mul_of_pos_left (z.2.natAbs ^ 2) hb).trans
        ((Nat.le_add_left _ _).trans hn))).trans (Nat.floor_le hx0.le)
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hu.pos, Nat.le_floor hcut⟩, mem_Icc.mpr (by omega)⟩
  have hV : (V.card : ℝ) ≤ 3 * Real.sqrt X := by
    have he : V.card = 2 * R + 1 := by unfold V; rw [Int.card_Icc]; omega
    have hr : (R : ℝ) ≤ Real.sqrt X := Nat.floor_le (Real.sqrt_nonneg _)
    rw [he]; push_cast; linarith [(sqrt_bounds hx).1]
  have hU : (U.card : ℝ) ≤ X ^ (3 / 8 : ℝ) := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]; exact Nat.floor_le (by positivity)
  refine (sum_le_card_nsmul _ _ (Real.log X) fun z hz => ?_).trans ?_
  · obtain ⟨hz, _, hp⟩ := mem_filter.mp (mem_sdiff.mp hz).1
    exact vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.mpr hp.pos)
      ((Nat.le_floor_iff hx0.le).mp ((mem_box hb).mp hz).2.1))
  · rw [nsmul_eq_mul]
    have hc := (Nat.cast_le (α := ℝ)).mpr (card_le_card hsub)
    rw [card_product, Nat.cast_mul] at hc
    refine (mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul hU hV (by positivity) (by positivity)))
      (Real.log_nonneg (by linarith : 1 ≤ X))).trans_eq ?_
    rw [Real.sqrt_eq_rpow, show (7 / 8 : ℝ) = 3 / 8 + 1 / 2 by norm_num, Real.rpow_add hx0]
    ring

lemma power_bound (hb : 1 ≤ b) (hx : 4 ≤ X) (hbx : (b : ℝ) ≤ X ^ (3 / 8 : ℝ)) (q c : ℕ) :
    ∑ z ∈ primitive b X q c \ primes b X q c, vonMangoldt (value b z) ≤
      16 * Real.log X ^ 2 * Real.sqrt X := by
  let S := primitive b X q c \ primes b X q c
  have hp := powers_le (N := ⌊X⌋₊) (Nat.le_floor (by push_cast; linarith))
    (Nat.floor_le (by linarith : 0 ≤ X)) le_rfl
  have hL := Real.log_nonneg (by linarith : 1 ≤ X)
  refine le_trans (b := ∑ z ∈ S with vonMangoldt (value b z) ≠ 0, vonMangoldt (value b z))
    (le_of_eq (sum_subset (filter_subset _ _) fun z hz hnot => by simpa [hz] using hnot).symm) ?_
  refine le_trans (b := ((powers ⌊X⌋₊).card : ℝ) * (8 * Real.log X)) (mass_values hb (filter_subset _ _) ?_)
    ((mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 8 * Real.log X)).trans_eq (by ring))
  intro z hz
  obtain ⟨hz, hne⟩ := mem_filter.mp hz
  obtain ⟨hz, hnot⟩ := mem_sdiff.mp hz
  obtain ⟨hbox, hu, _⟩ := mem_filter.mp (mem_filter.mp hz).1
  exact ⟨hu.pos, primitive_coprime hb hbx hz, mem_filter.mpr ⟨box_value hb hbox,
    vonMangoldt_ne_zero_iff.mp hne, fun hp => hnot (mem_filter.mpr ⟨hbox, hu, hp⟩)⟩⟩

theorem boundary (hb : 1 ≤ b) (hx : 4 ≤ X) (hl : 1 ≤ Real.log X)
    (hbx : (b : ℝ) ≤ X ^ (3 / 8 : ℝ)) (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) (q c : ℕ) :
    |primeLog b X q c - (first b X θ q c + second b X θ q c)| ≤ cost X := by
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hu : 1 ≤ smallCut X θ := Nat.le_floor (by simpa using Real.one_le_rpow hx1 (sub_nonneg.mpr hθ'.le))
  have hv : 1 ≤ largeCut X := Nat.le_floor (by simpa using Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 5 / 8))
  have hsum : first b X θ q c + second b X θ q c = ∑ z ∈ primitive b X q c, vonMangoldt (value b z) := by
    rw [first, second, ← sum_add_distrib]
    refine sum_congr rfl fun z hz => (vaughan hu hv ?_).symm
    obtain ⟨_, hp, hcut⟩ := mem_filter.mp (mem_filter.mp hz).1
    have he : X ^ (1 / 8 - θ) ≤ X ^ (3 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    exact lt_trans ((Nat.floor_lt (by positivity : 0 ≤ X ^ (1 / 8 - θ))).mpr (he.trans_lt hcut))
      (prime_value hp).1
  rw [hsum, primeLog, ← sum_sdiff_sub_sum_sdiff]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg),
    abs_of_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg)]
  refine (add_le_add (strip_bound hb hx q c) (power_bound hb hx hbx q c)).trans ?_
  have hl0 : 0 < Real.log X := by linarith
  unfold cost
  have hs := mul_le_mul_of_nonneg_left (sqrt_cost hx1) (sq_nonneg (Real.log X))
  have hl1 : Real.log X ≤ Real.log X ^ 3 := by simpa using pow_le_pow_right₀ hl (by decide : 1 ≤ 3)
  have hl2 := pow_le_pow_right₀ hl (by decide : 2 ≤ 3)
  linarith only [hs, mul_le_mul_of_nonneg_right hl1 (by positivity : 0 ≤ X ^ (7 / 8 : ℝ)),
    mul_le_mul_of_nonneg_right hl2 (by positivity : 0 ≤ X ^ (7 / 8 : ℝ)),
    show 0 ≤ Real.log X ^ 3 * X ^ (7 / 8 : ℝ) by positivity]

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux

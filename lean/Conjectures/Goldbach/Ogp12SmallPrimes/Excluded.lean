import Conjectures.Goldbach.Ogp12SmallPrimes.Slices

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse

open Finset Filter
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau oscillation residual character_indicator harmonic_majorant tau_moment one_le_tau divisorWeight smallCut largeCut moduli unitModuli mem_moduli log_large power_saving sqrt_bounds rangeCost)
open Gaussian (oddModulus diskPrimes excludedCost weight_bound typeIGain typeIGain_pos
  typeI_cut_bounds typeI_floor_sqrt typeI_block_range typeI_disk_budget oddModulus_bounds
  oddModulus_lift label_oddModulus diskCost)
noncomputable section

variable {β : ℕ}

lemma mode_abs {d : ℕ} (hd : 1 ≤ d) (z : ℕ × ℤ) : |modes β d z| ≤
    (if d ∣ value β z then ((roots β d).card : ℝ) else 0) + (roots β d).card / (d : ℝ) := by
  let : NeZero d := ⟨by omega⟩
  rw [modes, dite_eq_right (by omega : d ≠ 0)]
  have h (ν : ℕ) (hν : ν ∈ roots β d) : |oscillation (residual d ν z)| ≤
      (if d ∣ value β z then (1 : ℝ) else 0) + 1 / d := by
    rw [show oscillation (residual d ν z) = (if residual d ν z = 0 then (1 : ℝ) else 0) - 1 / d by
      rw [character_indicator]; ring]
    refine (abs_sub _ _).trans (add_le_add ?_ (le_of_eq (abs_of_nonneg (by positivity))))
    by_cases he : residual d ν z = 0
    · simp [he, root_dvd hν he]
    · rw [ite_eq_right he, abs_zero]; split <;> simp
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans_eq ?_)
  rw [sum_const, nsmul_eq_mul]
  split <;> ring

lemma mode_total {D : Finset ℕ} {N : ℕ} (hn : 1 ≤ N) (hd : D ⊆ Icc 1 N)
    {z : ℕ × ℤ} (hz : 1 ≤ value β z) :
    ∑ d ∈ D, |modes β d z| ≤ 2 * tau (value β z) ^ 2 + 2 * (1 + Real.log N) ^ 2 := by
  refine (sum_le_sum fun d h => mode_abs (β := β) (mem_Icc.mp (hd h)).1 z).trans ?_
  rw [sum_add_distrib, ← sum_filter]
  apply add_le_add
  · have hs : D.filter (fun d => d ∣ value β z) ⊆ (value β z).divisors := fun d h =>
      Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2, by omega⟩
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
    refine le_trans (b := ∑ _d ∈ (value β z).divisors, 2 * tau (value β z))
      (sum_le_sum fun d h => (roots_divisor_bound β (Nat.pos_of_mem_divisors h)).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd
          (by omega : value β z ≠ 0) (Nat.dvd_of_mem_divisors h)))) (by norm_num))) ?_
    rw [sum_const, nsmul_eq_mul]; unfold tau; exact le_of_eq (by ring)
  · have hh : ∑ d ∈ Icc 1 N, tau d / d ≤ (1 + Real.log N) ^ 2 := by simpa using harmonic_majorant hn 1
    refine (sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => by positivity)).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num)))
    rw [mul_sum]
    refine sum_le_sum fun d h => ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (roots_divisor_bound β (mem_Icc.mp h).1) (by positivity)

lemma mode_total_log {X : ℝ} (hx : 1 ≤ X) (hl : 1 ≤ Real.log X) {D : Finset ℕ}
    (hd : D ⊆ Icc 1 ⌊X⌋₊) {z : ℕ × ℤ} (hz : 1 ≤ value β z) :
    ∑ d ∈ D, |modes β d z| ≤ 10 * Real.log X ^ 2 * tau (value β z) ^ 2 := by
  have hn : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hx)
  have ht := one_le_pow₀ (one_le_tau hz) (n := 2)
  have hl' := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hn) (Nat.floor_le (by linarith : 0 ≤ X))
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + Real.log ⌊X⌋₊)
    (by linarith : 1 + Real.log ⌊X⌋₊ ≤ 2 * Real.log X) 2
  refine (mode_total hn hd hz).trans ?_
  linarith only [he, mul_le_mul_of_nonneg_right (one_le_pow₀ hl (n := 2)) (sq_nonneg (tau (value β z))),
    mul_le_mul_of_nonneg_left ht (sq_nonneg (Real.log X))]

def oddDisk (β : ℕ) (X : ℝ) (q c : ℕ) := ((box β X q c).filter fun z =>
  z.1.Prime ∧ X ^ (3 / 8 : ℝ) < (z.1 : ℝ)).filter fun z => Odd (value β z)

variable [NeZero β]

lemma axis_le {X : ℝ} (hx : 4 ≤ X) {z : ℕ × ℤ} {q c : ℕ} (hz : z ∈ box β X q c) :
    z.1 ≤ ⌊Real.sqrt X⌋₊ ∧ z.2.natAbs ≤ ⌊Real.sqrt X⌋₊ := by
  have hn := ((mem_box (NeZero.pos β)).mp hz).2.1
  rw [value_eq] at hn
  have hb (n : ℕ) (he : n ^ 2 ≤ ⌊X⌋₊) : n ≤ ⌊Real.sqrt X⌋₊ := by
    apply Nat.le_floor
    rw [Real.le_sqrt (by positivity) (by linarith), ← Nat.cast_pow]
    exact (Nat.cast_le.mpr he).trans (Nat.floor_le (by linarith))
  exact ⟨hb _ (by omega), hb _ ((Nat.le_mul_of_pos_left _ (NeZero.pos β)).trans (by omega))⟩

lemma oddDisk_eq {X : ℝ} (hx : 4 ≤ X) {q c b : ℕ}
    (hb : ∀ n, Nat.ModEq (oddModulus q) n b ↔ Nat.ModEq q n c ∧ Odd n) :
    oddDisk β X q c = fullDisk β (diskPrimes X) ⌊X⌋₊ (oddModulus q) b := by
  ext z
  constructor
  · intro hz
    obtain ⟨hz, ho⟩ := mem_filter.mp hz
    obtain ⟨hz, hp⟩ := mem_filter.mp hz
    have haxis := (axis_le hx hz).1
    obtain ⟨hn, he, hh⟩ := (mem_box (NeZero.pos β)).mp hz
    exact disk_mem.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hn, haxis⟩, hp⟩, hn, he, (hb _).mpr ⟨hh, ho⟩⟩
  · intro hz
    obtain ⟨hp, hn, he, hh⟩ := disk_mem.mp hz
    obtain ⟨hm, ho⟩ := (hb _).mp hh
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_box (NeZero.pos β)).mpr ⟨hn, he, hm⟩, (mem_filter.mp hp).2⟩, ho⟩

def excludedDisk (β : ℕ) (X : ℝ) (q c : ℕ) := oddDisk β X q c \ primitive β X q c

omit [NeZero β] in
lemma excluded_subset (β : ℕ) (X : ℝ) (q c : ℕ) : excludedDisk β X q c ⊆ box β X q c :=
  fun _ hz => (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hz).1).1).1

lemma excluded_card {X : ℝ} (hx : 4 ≤ X) (q c : ℕ) :
    ((excludedDisk β X q c).card : ℝ) ≤ 3 * X ^ (5 / 8 : ℝ) := by
  have hx0 : 0 < X := by linarith
  have hr := Real.one_le_rpow (by linarith : 1 ≤ X) (by norm_num : (0 : ℝ) ≤ 1 / 8)
  let M := ⌊X ^ (1 / 8 : ℝ)⌋₊
  let U := Icc (-(M : ℤ)) (M : ℤ)
  let R := Icc 1 ⌊Real.sqrt X⌋₊ ×ˢ U
  have hs : excludedDisk β X q c ⊆ R.image (fun p => (p.1, (p.1 : ℤ) * p.2)) := by
    rintro ⟨n, m⟩ hz
    obtain ⟨hz, hnot⟩ := mem_sdiff.mp hz
    obtain ⟨hz, ho⟩ := mem_filter.mp hz
    obtain ⟨hpair, hp, hn⟩ := mem_filter.mp hz
    have hd : n ∣ m.natAbs := by
      by_contra h
      exact hnot (mem_filter.mpr ⟨hz, hp.coprime_iff_not_dvd.mpr h, ho⟩)
    obtain ⟨k, rfl⟩ := Int.natCast_dvd.mpr hd
    obtain ⟨hn', hm⟩ := axis_le hx hpair
    refine mem_image.mpr ⟨(n, k), mem_product.mpr ⟨mem_Icc.mpr ⟨hp.pos, hn'⟩, mem_Icc.mpr ?_⟩, rfl⟩
    have hbound : (((n : ℤ) * k).natAbs : ℝ) ≤ Real.sqrt X :=
      (Nat.cast_le.mpr hm).trans (Nat.floor_le (Real.sqrt_nonneg _))
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul] at hbound
    have hless : (k.natAbs : ℝ) ≤ X ^ (1 / 8 : ℝ) := by
      apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hp.pos : (0 : ℝ) < n)
      refine hbound.trans ?_
      rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = 3 / 8 + 1 / 8 by norm_num, Real.rpow_add hx0]
      exact mul_le_mul_of_nonneg_right hn.le (by positivity)
    have : k.natAbs ≤ M := Nat.le_floor hless
    omega
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans ?_
  have he : U.card = 2 * M + 1 := by rw [Int.card_Icc]; omega
  rw [show R = _ from rfl, card_product, Nat.card_Icc, Nat.add_sub_cancel, he, Nat.cast_mul]
  have hu : ((2 * M + 1 : ℕ) : ℝ) ≤ 3 * X ^ (1 / 8 : ℝ) := by
    push_cast; unfold M; linarith [Nat.floor_le (by positivity : 0 ≤ X ^ (1 / 8 : ℝ))]
  refine (mul_le_mul (Nat.floor_le (Real.sqrt_nonneg _)) hu (by positivity) (by positivity)).trans_eq ?_
  rw [Real.sqrt_eq_rpow, mul_left_comm, ← Real.rpow_add hx0]; norm_num


lemma excluded_fiber {X : ℝ} {q c n : ℕ} (hn : 1 ≤ n) :
    ((excludedDisk β X q c).filter fun z => value β z = n).card ≤ 4 * n.divisors.card := by
  let S := (excludedDisk β X q c).filter fun z => value β z = n
  have hf : S.card ≤ (n.divisors ×ˢ (univ : Finset Bool)).card := by
    refine card_le_card_of_injOn (fun z => (z.1, decide (0 ≤ z.2))) ?_ ?_
    · intro z hz
      obtain ⟨hz, he⟩ := mem_filter.mp hz
      obtain ⟨hz, hnot⟩ := mem_sdiff.mp hz
      obtain ⟨hz, ho⟩ := mem_filter.mp hz
      have hp := (mem_filter.mp hz).2.1
      have hd : z.1 ∣ z.2.natAbs := by
        by_contra h
        exact hnot (mem_filter.mpr ⟨hz, hp.coprime_iff_not_dvd.mpr h, ho⟩)
      refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨?_, by omega⟩, mem_univ _⟩
      rw [← he, value_eq]
      exact dvd_add (dvd_pow_self _ (by decide : 2 ≠ 0)) (dvd_mul_of_dvd_right
        (dvd_pow hd (by decide : 2 ≠ 0)) _)
    · intro z hz w hw he
      simp only [Prod.mk.injEq, decide_eq_decide] at he
      have hs := (mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm
      rw [value_eq, value_eq, he.1] at hs
      have ha := Nat.eq_of_mul_eq_mul_left (NeZero.pos β) (Nat.add_left_cancel hs)
      have hnorm : z.2.natAbs = w.2.natAbs := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp ha
      exact Prod.ext he.1 (by omega)
  simp only [card_product, card_univ, Fintype.card_bool] at hf
  change S.card ≤ _
  omega

lemma disk_tau_moment {X : ℝ} (hx : 1 ≤ X) (q c : ℕ) :
    ∑ z ∈ excludedDisk β X q c, (tau (value β z) ^ 2) ^ 2 ≤ 4 * (X * (1 + Real.log X) ^ 32) := by
  let S := excludedDisk β X q c
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tau_moment hx 5) (by norm_num))
  rw [← sum_fiberwise_of_maps_to (fun z hz => box_value (NeZero.pos β) (excluded_subset β X q c hz)), mul_sum]
  refine sum_le_sum fun n hn => ?_
  let F := S.filter fun z => value β z = n
  have he : (∑ z ∈ F, (tau (value β z) ^ 2) ^ 2) = ∑ _z ∈ F, tau n ^ 4 := by
    refine sum_congr rfl fun z hz => ?_; rw [(mem_filter.mp hz).2]; ring
  rw [he, sum_const, nsmul_eq_mul]
  have hc : (F.card : ℝ) ≤ 4 * tau n := by
    unfold tau; exact_mod_cast excluded_fiber (β := β) (X := X) (q := q) (c := c) (mem_Icc.mp hn).1
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

lemma excluded_moment {X : ℝ} (hx : 4 ≤ X) (q c : ℕ) :
    ∑ z ∈ excludedDisk β X q c, tau (value β z) ^ 2 ≤ 4 * X ^ (13 / 16 : ℝ) * (1 + Real.log X) ^ 16 := by
  have hx0 : 0 < X := by linarith
  have hl := Real.log_nonneg (by linarith : 1 ≤ X)
  refine le_of_sq_le_sq (sq_sum_le_card_mul_sum_sq.trans ((mul_le_mul (excluded_card (β := β) hx q c)
    (disk_tau_moment (β := β) (by linarith) q c) (by positivity) (by positivity)).trans ?_))
    (by positivity)
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hx0.le, show (13 / 16 : ℝ) * ↑(2 : ℕ) = 5 / 8 + 1 by norm_num,
    Real.rpow_add hx0, Real.rpow_one]
  linarith only [show 0 ≤ X ^ (5 / 8 : ℝ) * X * (1 + Real.log X) ^ 32 by positivity]

theorem excluded_bound1 {X : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X) {U V : ℕ} (hd : U * V ≤ ⌊X⌋₊)
    (q c : ℕ) : |∑ d ∈ labels U V q, ∑ z ∈ excludedDisk β X q c, diskTerm1 β U V d z| ≤ excludedCost X := by
  have h0 : 0 < X := by linarith
  have hL : 0 < Real.log X := by linarith
  have hsub : labels U V q ⊆ Icc 1 ⌊X⌋₊ := Subset.trans (filter_subset _ _) (Icc_subset_Icc_right hd)
  have hlog (n : ℕ) (hn : n ∈ Icc 1 ⌊X⌋₊) : Real.log n ≤ Real.log X :=
    Real.log_le_log (Nat.cast_pos.mpr (mem_Icc.mp hn).1)
      ((Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le h0.le))
  rw [sum_comm]
  calc
    _ ≤ ∑ z ∈ excludedDisk β X q c, 30 * Real.log X ^ 4 * tau (value β z) ^ 2 := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => ?_)
      have hp := excluded_subset β X q c hz
      have hn := box_value (NeZero.pos β) hp
      have hm := mode_total_log (by linarith : 1 ≤ X) hl hsub (mem_Icc.mp hn).1
      refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
        ((mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ Real.log X * (3 * Real.log X))).trans_eq (by ring)))
      rw [mul_sum]
      refine sum_le_sum fun d hh => ?_
      rw [diskTerm1, abs_mul]
      have hw := weight_bound (U := U) (V := V) (mem_Icc.mp (hsub hh)).1 (hlog _ (hsub hh))
        (mem_Icc.mp hn).1 (hlog _ hn)
      have hw' : |divisorWeight U V (value β z) d| ≤ Real.log X * (3 * Real.log X) :=
        hw.trans (le_mul_of_one_le_left (by positivity) hl)
      exact mul_le_mul_of_nonneg_right hw' (abs_nonneg _)
    _ ≤ 30 * Real.log X ^ 4 * (4 * X ^ (13 / 16 : ℝ) * (2 * Real.log X) ^ 16) := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ((excluded_moment (β := β) hx q c).trans ?_) (by positivity)
      gcongr; linarith
    _ = _ := by rw [excludedCost, mul_pow]; ring

theorem highSum1_reduce {X θ : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X)
    (hd : smallCut X θ * largeCut X ≤ ⌊X⌋₊) (q c : ℕ) :
    |highSum β X θ q c| ≤ |∑ d ∈ labels (smallCut X θ) (largeCut X) q, ∑ z ∈ oddDisk β X q c,
      diskTerm1 β (smallCut X θ) (largeCut X) d z| + excludedCost X := by
  have hs : primitive β X q c ⊆ oddDisk β X q c := fun _ hz =>
    mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.2⟩
  have he (d : ℕ) : ∑ z ∈ primitive β X q c, diskTerm1 β (smallCut X θ) (largeCut X) d z =
      (∑ z ∈ oddDisk β X q c, diskTerm1 β (smallCut X θ) (largeCut X) d z) -
        ∑ z ∈ excludedDisk β X q c, diskTerm1 β (smallCut X θ) (largeCut X) d z := by
    rw [excludedDisk, sum_sdiff_eq_sub hs]; ring
  change |∑ d ∈ labels (smallCut X θ) (largeCut X) q, ∑ z ∈ primitive β X q c,
    diskTerm1 β (smallCut X θ) (largeCut X) d z| ≤ _
  simp_rw [he, sum_sub_distrib]
  exact (abs_sub _ _).trans (add_le_add_right (excluded_bound1 (β := β) hx hl hd q c) _)

set_option maxHeartbeats 600000 in
theorem high_bound {X θ : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X)
    (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) (ha : 32 ≤ X ^ typeIGain θ)
    {q c : ℕ} (hq : q ∈ moduli X θ) (hc : c.Coprime q) :
    |highSum β X θ q c| ≤
      β * (400000000 * Real.log X ^ 4 * X ^ (1 - typeIGain θ) * (tau q / q)) + excludedCost X := by
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hl0 : 0 < Real.log X := by linarith
  have ha1 : 1 ≤ X ^ typeIGain θ := by linarith
  let D := smallCut X θ * largeCut X
  let Q := oddModulus q
  let Y := ⌊Real.sqrt X⌋₊
  have hY2 : 2 ≤ Y := Nat.le_floor (by simpa using (sqrt_bounds hx).1)
  obtain ⟨hd, hd', hdx⟩ := typeI_cut_bounds hx1 hθ hθ'
  obtain ⟨hq, hq'⟩ := (mem_moduli hx1).mp hq
  have hQ : 0 < Q := lt_of_lt_of_le hq (oddModulus_bounds hq).1
  have hqx : (Q : ℝ) ≤ 2 * X ^ θ := by
    refine (Nat.cast_le.mpr (oddModulus_bounds hq).2.1).trans ?_
    push_cast; gcongr
  obtain ⟨hqa, hqn, hpow, hcut⟩ := typeI_block_range hx hθ hθ' ha hqx hd'
  have hy : Q ≤ Y := Nat.cast_le (α := ℝ) |>.mp ((le_mul_of_one_le_right (by positivity) ha1).trans hqa)
  have hY := hQ.trans_le hy
  obtain ⟨b, hb, he⟩ := oddModulus_lift hc
  refine (highSum1_reduce (β := β) hx hl hdx q c).trans (add_le_add_left ?_ _)
  rw [oddDisk_eq hx he]
  have hbudget := typeI_disk_budget hx hl hd hdx hq hqa
  have hN : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hx1)
  have hlog : Real.log ⌊X⌋₊ ≤ Real.log X := Real.log_le_log (Nat.cast_pos.mpr hN) (Nat.floor_le hx0.le)
  have hlabel : ∀ d ∈ labels (smallCut X θ) (largeCut X) q, d ∈ Icc 1 D ∧ d.Coprime Q := by
    intro d hh
    obtain ⟨hm, ho, hcop⟩ := mem_filter.mp hh
    exact ⟨hm, label_oddModulus ho hcop⟩
  have hB : 0 ≤ 2 * diskCost Q D Y (X ^ typeIGain θ) (Real.log X) := by
    have hld : 0 ≤ Real.log D := Real.log_nonneg (Nat.one_le_cast.mpr hd)
    unfold diskCost rangeCost tau; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (by linarith only [hbudget] :
      4 * Real.log X * (2 * diskCost Q D Y (X ^ typeIGain θ) (Real.log X)) ≤ _) (Nat.cast_nonneg β))
  rw [mul_left_comm (β : ℝ)]
  refine weighted_disk1 hN hlog hl0.le (mul_nonneg (Nat.cast_nonneg β) hB) ?_ ?_
  · intro d hh
    obtain ⟨h1, h2⟩ := mem_Icc.mp (hlabel d hh).1
    exact ⟨h1, (Real.log_le_log (Nat.cast_pos.mpr h1) (Nat.cast_le.mpr (h2.trans hdx))).trans hlog⟩
  · intro j hj
    have hm : ∀ d ∈ labels (smallCut X θ) (largeCut X) q, d % β ∈ range β :=
      fun d _ => mem_range.mpr (Nat.mod_lt d (NeZero.pos β))
    rw [← sum_fiberwise_of_maps_to hm]
    refine le_trans (sum_le_sum (g := fun _ => 2 * diskCost Q D Y (X ^ typeIGain θ) (Real.log X)) ?_)
      (by rw [sum_const, nsmul_eq_mul, card_range])
    intro color _
    refine fullDisk_bound1 (β := β) (color := color) hQ hd hY2
      ((Nat.sqrt_le_sqrt hj).trans (typeI_floor_sqrt hx).2.2)
      (fun d hd => hlabel d (mem_filter.mp hd).1) (fun d hd => (mem_filter.mp hd).2)
      hy hb ha1 hl0.le hpow ?_ ?_ ?_
    · intro n hn
      obtain ⟨hn, hp, hh⟩ := mem_filter.mp hn
      exact ⟨hp, hcut.trans_lt (mul_lt_mul_of_pos_right hh (Nat.cast_pos.mpr hY)), (mem_Icc.mp hn).2⟩
    · intro n hn
      obtain ⟨_, hp, hh⟩ := mem_filter.mp hn
      refine ⟨(Nat.cast_lt.mp (hqn.trans_lt hh)).le, ?_⟩
      exact hp.coprime_iff_not_dvd.mpr fun h => (Nat.cast_lt.mp (hqn.trans_lt hh)).not_ge (Nat.le_of_dvd hQ h)
    · intro n hn
      obtain ⟨hn, hp, _⟩ := mem_filter.mp hn
      rw [abs_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hp.pos))]
      exact Real.log_le_log (Nat.cast_pos.mpr hp.pos) ((Nat.cast_le.mpr (mem_Icc.mp hn).2).trans
        ((typeI_floor_sqrt hx).1.trans (sqrt_bounds hx).2))

omit [NeZero β] in
theorem high_saving {θ E : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) :
    UnitSaving θ E (fun β X => highSum β X θ) := by
  have hδ := typeIGain_pos hθ'
  intro j
  filter_upwards [eventually_ge_atTop 4, log_large 2,
    (tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop 32),
    power_saving (by linarith : 1 - typeIGain θ < 1) 1600000000 (⌈E⌉₊ + 6) (j + 1),
    power_saving (by linarith : 13 / 16 + θ < 1) (120 * 2 ^ 16) 20 (j + 1)] with X hx hl ha h1 h2
  intro β hb hbx c
  let : NeZero β := ⟨by omega⟩
  have hβ : (β : ℝ) ≤ Real.log X ^ ⌈E⌉₊ := by
    rw [← Real.rpow_natCast]
    exact hbx.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil E))
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hl0 : 0 < Real.log X := by linarith
  obtain ⟨hn, hnX⟩ := modulus_range hx1 hθ (by linarith)
  have hsub : unitModuli X θ c ⊆ Icc 1 ⌊X ^ θ⌋₊ := filter_subset _ _
  have ht : ∑ q ∈ unitModuli X θ c, tau q / q ≤ (2 * Real.log X) ^ 2 := by
    have hlog := Real.log_le_log (Nat.cast_pos.mpr hn) hnX
    have hl' := Real.log_nonneg (Nat.one_le_cast.mpr hn)
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold tau; positivity)).trans ?_
    have he : ∑ q ∈ Icc 1 ⌊X ^ θ⌋₊, tau q / q ≤ (1 + Real.log ⌊X ^ θ⌋₊) ^ 2 := by
      simpa using harmonic_majorant hn 1
    exact he.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  have hcard : ((unitModuli X θ c).card : ℝ) ≤ X ^ θ := by
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    rw [Nat.card_Icc, Nat.add_sub_cancel]; exact Nat.floor_le (by positivity)
  refine (sum_le_sum fun q hq => high_bound (β := β) hx (by linarith) hθ hθ' ha (mem_filter.mp hq).1
    (mem_filter.mp hq).2).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul]
  refine le_trans ?_ ((add_le_add h1 h2).trans ?_)
  · rw [Real.rpow_add hx0 (13 / 16) θ]
    rw [pow_add]
    exact add_le_add ((mul_le_mul hβ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 400000000 * Real.log X ^ 4 *
      X ^ (1 - typeIGain θ))) (by unfold tau; positivity) (by positivity)).trans_eq (by ring))
      ((mul_le_mul_of_nonneg_right hcard (by unfold excludedCost; positivity : 0 ≤ excludedCost X)).trans_eq
        (by unfold excludedCost; ring))
  · rw [pow_succ]; field_simp; linarith

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse

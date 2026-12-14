import Conjectures.Goldbach.Ogp12FiWeighted.TypeIWeights

namespace Conjectures.Goldbach.Ogp12FiWeighted_aux

open Finset
noncomputable section

def oddModulus (q : ℕ) := parityScale q * q

lemma oddModulus_bounds {q : ℕ} (hq : 0 < q) : q ≤ oddModulus q ∧ oddModulus q ≤ 2 * q ∧
    tau (oddModulus q) ≤ 2 * tau q := by
  have ht : tau (parityScale q) ≤ 2 := by
    unfold parityScale; split
    · rw [tau, show (2 : ℕ).divisors.card = 2 by decide]; norm_num
    · simp [tau]
  refine ⟨Nat.le_mul_of_pos_left _ (parityScale_pos _), Nat.mul_le_mul_right q ?_,
    (tau_submul _ _).trans (mul_le_mul_of_nonneg_right ht (zero_le_one.trans
      (one_le_tau hq)))⟩
  unfold parityScale; split <;> decide

lemma oddModulus_lift {q c : ℕ} (hc : c.Coprime q) : ∃ b : ℕ, b.Coprime (oddModulus q) ∧
    ∀ n : ℕ, Nat.ModEq (oddModulus q) n b ↔ Nat.ModEq q n c ∧ Odd n := by
  unfold oddModulus parityScale
  split
  next ho =>
    let b := Nat.chineseRemainder (Nat.coprime_two_left.mpr ho) 1 c
    have h1 : b.val.Coprime 2 := b.property.1.gcd_eq.trans (Nat.coprime_one_left _)
    have h2 : b.val.Coprime q := b.property.2.gcd_eq.trans hc
    refine ⟨b, h1.mul_right h2, fun n => ?_⟩
    rw [← Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_two_left.mpr ho), Nat.odd_iff]
    exact ⟨fun h => ⟨h.2.trans b.property.2, h.1.trans b.property.1⟩,
      fun h => ⟨Nat.ModEq.trans (show Nat.ModEq 2 n 1 from h.2) b.property.1.symm,
        h.1.trans b.property.2.symm⟩⟩
  next ho =>
    rw [one_mul]
    refine ⟨c, hc, fun n => ⟨fun h => ⟨h, ?_⟩, And.left⟩⟩
    have hcop : n.Coprime q := h.gcd_eq.trans hc
    exact Nat.coprime_two_right.mp (hcop.of_dvd_right (by rw [Nat.odd_iff] at ho; omega))

lemma label_oddModulus {d q : ℕ} (ho : Odd d) (hd : d.Coprime q) : d.Coprime (oddModulus q) := by
  rw [oddModulus, Nat.coprime_mul_iff_right]
  refine ⟨?_, hd⟩
  unfold parityScale; split
  · exact Nat.coprime_two_right.mpr ho
  · exact Nat.coprime_one_right _

def diskPrimes (X : ℝ) := (Icc 1 ⌊Real.sqrt X⌋₊).filter fun n : ℕ =>
  n.Prime ∧ X ^ (3 / 8 : ℝ) < (n : ℝ)

def oddDisk (X : ℝ) (q c : ℕ) := (retained X q c).filter fun z => Odd (normSq z)

lemma oddDisk_eq {X : ℝ} (hx : 4 ≤ X) {q c b : ℕ}
    (hb : ∀ n, Nat.ModEq (oddModulus q) n b ↔ Nat.ModEq q n c ∧ Odd n) :
    oddDisk X q c = fullDisk (diskPrimes X) ⌊X⌋₊ (oddModulus q) b := by
  ext z
  constructor
  · intro hz
    obtain ⟨hz, ho⟩ := mem_filter.mp hz
    obtain ⟨hz, hp⟩ := mem_filter.mp hz
    have haxis := (axis_le hx hz).1
    obtain ⟨hn, he, hh⟩ := mem_pairs.mp hz
    exact disk_mem.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hn, haxis⟩, hp⟩, hn, he, (hb _).mpr ⟨hh, ho⟩⟩
  · intro hz
    obtain ⟨hp, hn, he, hh⟩ := disk_mem.mp hz
    obtain ⟨hm, ho⟩ := (hb _).mp hh
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_pairs.mpr ⟨hn, he, hm⟩, (mem_filter.mp hp).2⟩, ho⟩

def excludedDisk (X : ℝ) (q c : ℕ) := oddDisk X q c \ primitivePairs X q c

lemma excluded_subset (X : ℝ) (q c : ℕ) : excludedDisk X q c ⊆ pairs X q c :=
  fun _ hz => (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hz).1).1).1

lemma excluded_card {X : ℝ} (hx : 4 ≤ X) (q c : ℕ) :
    ((excludedDisk X q c).card : ℝ) ≤ 3 * X ^ (5 / 8 : ℝ) := by
  have hx0 : 0 < X := by linarith
  have hr := Real.one_le_rpow (by linarith : 1 ≤ X) (by norm_num : (0 : ℝ) ≤ 1 / 8)
  let M := ⌊X ^ (1 / 8 : ℝ)⌋₊
  let U := Icc (-(M : ℤ)) (M : ℤ)
  let R := Icc 1 ⌊Real.sqrt X⌋₊ ×ˢ U
  have hs : excludedDisk X q c ⊆ R.image (fun p => (p.1, (p.1 : ℤ) * p.2)) := by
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

lemma disk_tau_moment {X : ℝ} (hx : 1 ≤ X) {q c : ℕ} {S : Finset (ℕ × ℤ)} (hs : S ⊆ pairs X q c) :
    ∑ z ∈ S, (tau (normSq z) ^ 2) ^ 2 ≤ 4 * (X * (1 + Real.log X) ^ 32) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tau_moment hx 5) (by norm_num))
  rw [← sum_fiberwise_of_maps_to (fun z hz => norm_mem (hs hz)), mul_sum]
  refine sum_le_sum fun n hn => ?_
  let F := S.filter fun z => normSq z = n
  have he : (∑ z ∈ F, (tau (normSq z) ^ 2) ^ 2) = ∑ _z ∈ F, tau n ^ 4 := by
    refine sum_congr rfl fun z hz => ?_; rw [(mem_filter.mp hz).2]; ring
  rw [he, sum_const, nsmul_eq_mul]
  have hc : (F.card : ℝ) ≤ 4 * tau n := by unfold tau; exact_mod_cast fiber_card S (mem_Icc.mp hn).1
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

lemma excluded_moment {X : ℝ} (hx : 4 ≤ X) (q c : ℕ) :
    ∑ z ∈ excludedDisk X q c, tau (normSq z) ^ 2 ≤ 4 * X ^ (13 / 16 : ℝ) * (1 + Real.log X) ^ 16 := by
  have hx0 : 0 < X := by linarith
  have hl := Real.log_nonneg (by linarith : 1 ≤ X)
  refine le_of_sq_le_sq (sq_sum_le_card_mul_sum_sq.trans ((mul_le_mul (excluded_card hx q c)
    (disk_tau_moment (by linarith) (excluded_subset X q c)) (by positivity) (by positivity)).trans ?_))
    (by positivity)
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hx0.le, show (13 / 16 : ℝ) * ↑(2 : ℕ) = 5 / 8 + 1 by norm_num,
    Real.rpow_add hx0, Real.rpow_one]
  linarith only [show 0 ≤ X ^ (5 / 8 : ℝ) * X * (1 + Real.log X) ^ 32 by positivity]

lemma mode_total_log {X : ℝ} (hx : 1 ≤ X) (hl : 1 ≤ Real.log X) {D : Finset ℕ}
    (hd : D ⊆ Icc 1 ⌊X⌋₊) {z : ℕ × ℤ} (hz : 1 ≤ normSq z) :
    ∑ d ∈ D, |modes d z| ≤ 10 * Real.log X ^ 2 * tau (normSq z) ^ 2 := by
  have hn : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hx)
  have ht := one_le_pow₀ (one_le_tau hz) (n := 2)
  have hl' := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hn) (Nat.floor_le (by linarith : 0 ≤ X))
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + Real.log ⌊X⌋₊)
    (by linarith : 1 + Real.log ⌊X⌋₊ ≤ 2 * Real.log X) 2
  refine (mode_total hn hd hz).trans ?_
  linarith only [he, mul_le_mul_of_nonneg_right (one_le_pow₀ hl (n := 2)) (sq_nonneg (tau (normSq z))),
    mul_le_mul_of_nonneg_left ht (sq_nonneg (Real.log X))]

def excludedCost (X : ℝ) := 120 * 2 ^ 16 * Real.log X ^ 20 * X ^ (13 / 16 : ℝ)

theorem excluded_bound {X : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X) {U V : ℕ} (hd : U * V ≤ ⌊X⌋₊)
    (q c : ℕ) : |∑ d ∈ labels U V q, ∑ z ∈ excludedDisk X q c, diskTerm U V d z| ≤ excludedCost X := by
  have h0 : 0 < X := by linarith
  have hL : 0 < Real.log X := by linarith
  have hsub : labels U V q ⊆ Icc 1 ⌊X⌋₊ := Subset.trans (filter_subset _ _) (Icc_subset_Icc_right hd)
  have hlog (n : ℕ) (hn : n ∈ Icc 1 ⌊X⌋₊) : Real.log n ≤ Real.log X :=
    Real.log_le_log (Nat.cast_pos.mpr (mem_Icc.mp hn).1)
      ((Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le h0.le))
  rw [sum_comm]
  calc
    _ ≤ ∑ z ∈ excludedDisk X q c, 30 * Real.log X ^ 4 * tau (normSq z) ^ 2 := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => ?_)
      have hp := excluded_subset X q c hz
      have hn := norm_mem hp
      have hu := (mem_product.mp (mem_filter.mp hp).1).1
      have hm := mode_total_log (by linarith : 1 ≤ X) hl hsub (mem_Icc.mp hn).1
      refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
        ((mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ Real.log X * (3 * Real.log X))).trans_eq (by ring)))
      rw [mul_sum]
      refine sum_le_sum fun d hh => ?_
      rw [diskTerm, abs_mul, abs_mul, abs_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (mem_Icc.mp hu).1))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hlog _ hu)
        (weight_bound (mem_Icc.mp (hsub hh)).1 (hlog _ (hsub hh)) (mem_Icc.mp hn).1 (hlog _ hn))
        (abs_nonneg _) hL.le) (abs_nonneg _)
    _ ≤ 30 * Real.log X ^ 4 * (4 * X ^ (13 / 16 : ℝ) * (2 * Real.log X) ^ 16) := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ((excluded_moment hx q c).trans ?_) (by positivity)
      gcongr; linarith
    _ = _ := by rw [excludedCost, mul_pow]; ring

theorem highSum_reduce {X θ : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X)
    (hd : smallCut X θ * largeCut X ≤ ⌊X⌋₊) (q c : ℕ) :
    |highSum X θ q c| ≤ |∑ d ∈ labels (smallCut X θ) (largeCut X) q, ∑ z ∈ oddDisk X q c,
      diskTerm (smallCut X θ) (largeCut X) d z| + excludedCost X := by
  have hs : primitivePairs X q c ⊆ oddDisk X q c := fun _ hz =>
    mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.2⟩
  have he (d : ℕ) : ∑ z ∈ primitivePairs X q c, diskTerm (smallCut X θ) (largeCut X) d z =
      (∑ z ∈ oddDisk X q c, diskTerm (smallCut X θ) (largeCut X) d z) -
        ∑ z ∈ excludedDisk X q c, diskTerm (smallCut X θ) (largeCut X) d z := by
    rw [excludedDisk, sum_sdiff_eq_sub hs]; ring
  change |∑ d ∈ labels (smallCut X θ) (largeCut X) q, ∑ z ∈ primitivePairs X q c,
    diskTerm (smallCut X θ) (largeCut X) d z| ≤ _
  simp_rw [he, sum_sub_distrib]
  exact (abs_sub _ _).trans (add_le_add_right (excluded_bound hx hl hd q c) _)

end
end Conjectures.Goldbach.Ogp12FiWeighted_aux

import Conjectures.Goldbach.Ogp12FactorPrimes.FpAFirst
import Conjectures.Goldbach.Ogp12FactorWeighted.FwATypeI
import Conjectures.Goldbach.Ogp12FiPrimes.TypeIHigh

/- Adapted from Ogp12FiPrimes and Ogp12FactorWeighted (TypeIHigh, FwAHigh, FwATypeI),
   following OurGoldbachProofs/fouvry-iwaniec-bv-and-artin. -/
namespace Conjectures.Goldbach.Ogp12FactorPrimes_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Conjectures.Goldbach.Ogp12FactorWeighted_aux
open Conjectures.Goldbach.Ogp12FiPrimes_aux
open Finset Filter ArithmeticFunction
noncomputable section

def fpHighSum (X α β : ℝ) (q c : ℕ) : ℝ :=
  ∑ d ∈ labels (fwSmallCut X β) (fwLargeCut X α) q, ∑ z ∈ fwPrimitivePairs X q c,
    divisorWeight (fwSmallCut X β) (fwLargeCut X α) (normSq z) d * modes d z

def fpAxisSum (X : ℝ) (q c : ℕ) : ℝ := ∑ _z ∈ fwPrimitivePairs X q c, (1 : ℝ)

def fpAxisLogSum (X : ℝ) (q c : ℕ) : ℝ := ∑ z ∈ fwPrimitivePairs X q c, Real.log (normSq z)

theorem fp_modes {X α β : ℝ} (hx : 1 ≤ X) (hb : 0 < β) {q c : ℕ} (hc : c.Coprime q) :
    fpFirstSum X α β q c = fpHighSum X α β q c +
      (fpAxisLogSum X q c * logCoeff (fwSmallCut X β) (fwLargeCut X α) q +
       fpAxisSum X q c * mainCoeff (fwSmallCut X β) (fwLargeCut X α) q) := by
  have hu : 1 ≤ fwSmallCut X β := Nat.le_floor (by simpa using Real.one_le_rpow hx hb.le)
  rw [fpFirstSum, fpHighSum, fpAxisLogSum, fpAxisSum, sum_comm (s := labels _ _ q), sum_mul, sum_mul,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  rw [typeI_modes hu hc (fwPrimitive_subset hx q c hz), nonzeroModes, one_mul]

lemma fp_axis_bounds {X : ℝ} (hx : 1 ≤ X) (hl : 1 ≤ Real.log X) (q c : ℕ) :
    |fpAxisSum X q c| ≤ ((fwPrimitivePairs X q c).card : ℝ) * Real.log X ^ 2 ∧
    |fpAxisLogSum X q c| ≤ ((fwPrimitivePairs X q c).card : ℝ) * Real.log X ^ 2 := by
  have hcast (n : ℕ) (hn : n ∈ Icc 1 ⌊X⌋₊) : |Real.log n| ≤ Real.log X := by
    obtain ⟨hn, hm⟩ := mem_Icc.mp hn
    rw [abs_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn))]
    exact Real.log_le_log (Nat.cast_pos.mpr hn) ((Nat.cast_le.mpr hm).trans (Nat.floor_le (by linarith)))
  have hpair {z : ℕ × ℤ} (hz : z ∈ fwPrimitivePairs X q c) : z ∈ pairs X q c :=
    (mem_filter.mp (mem_filter.mp hz).1).1
  rw [← nsmul_eq_mul, ← sum_const]
  constructor
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => ?_)
    rw [abs_one]
    exact one_le_pow₀ hl
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => ?_)
    exact (hcast _ (norm_mem (hpair hz))).trans (le_self_pow₀ hl (by decide : 2 ≠ 0))

def fpScalarError (X α β : ℝ) (q c : ℕ) : ℝ :=
  fpAxisLogSum X q c * logCoeff (fwSmallCut X β) (fwLargeCut X α) q +
    fpAxisSum X q c * (mainCoeff (fwSmallCut X β) (fwLargeCut X α) q - normalizer q)

theorem fp_scalar_estimate {θ α β : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 3 / 22) (h : fwCoefficientSaving θ α β) :
    UnitEstimate θ fun X => fpScalarError X α β := by
  intro j
  filter_upwards [eventually_gt_atTop 1, log_large (12 * 2 ^ 64), h (67 + j)] with X hx hl he
  intro c
  have hl' : 1 ≤ Real.log X := by linarith
  have hlog := Real.log_pos hx
  have hx' : 0 < X := by linarith
  calc
    _ ≤ ∑ q ∈ unitModuli X θ c, ((fwPrimitivePairs X q (c q)).card : ℝ) *
        Real.log X ^ 2 * (1 / Real.log X ^ (67 + j)) := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨ha, hb⟩ := fp_axis_bounds hx.le hl' q (c q)
      refine (abs_add_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
        (he q (mem_filter.mp hq).1) (by positivity)))
      rw [abs_mul, abs_mul, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
        (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
    _ ≤ 12 * X * (2 * Real.log X) ^ 64 * Real.log X ^ 2 * (1 / Real.log X ^ (67 + j)) := by
      rw [← sum_mul, ← sum_mul]
      have hh := fw_count_primitive hx.le hθ hθ' c
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hh.trans (by gcongr; linarith)) (sq_nonneg _)) (by positivity)
    _ = 12 * 2 ^ 64 * (X / Real.log X ^ (1 + j)) := by
      rw [mul_pow, pow_add, pow_add]; field_simp
    _ ≤ Real.log X * (X / Real.log X ^ (1 + j)) := by gcongr
    _ = _ := by rw [pow_add, pow_one]; field_simp

theorem fp_excluded_bound {X : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X) {U V : ℕ} (hd : U * V ≤ ⌊X⌋₊)
    (q c : ℕ) : |∑ d ∈ labels U V q, ∑ z ∈ fwExcludedDisk X q c, diskTerm1 U V d z| ≤ excludedCost X := by
  have h0 : 0 < X := by linarith
  have hL : 0 < Real.log X := by linarith
  have hsub : labels U V q ⊆ Icc 1 ⌊X⌋₊ := Subset.trans (filter_subset _ _) (Icc_subset_Icc_right hd)
  have hlog (n : ℕ) (hn : n ∈ Icc 1 ⌊X⌋₊) : Real.log n ≤ Real.log X :=
    Real.log_le_log (Nat.cast_pos.mpr (mem_Icc.mp hn).1)
      ((Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le h0.le))
  rw [sum_comm]
  calc
    _ ≤ ∑ z ∈ fwExcludedDisk X q c, 30 * Real.log X ^ 4 * tau (normSq z) ^ 2 := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => ?_)
      have hp := excluded_subset X q c (fwExcluded_subset (by linarith : 1 ≤ X) q c hz)
      have hn := norm_mem hp
      have hm := mode_total_log (by linarith : 1 ≤ X) hl hsub (mem_Icc.mp hn).1
      refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
        ((mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ Real.log X * (3 * Real.log X))).trans_eq (by ring)))
      rw [mul_sum]
      refine sum_le_sum fun d hh => ?_
      rw [diskTerm1, abs_mul]
      have hw := weight_bound (U := U) (V := V) (mem_Icc.mp (hsub hh)).1 (hlog _ (hsub hh))
        (mem_Icc.mp hn).1 (hlog _ hn)
      have hw' : |divisorWeight U V (normSq z) d| ≤ Real.log X * (3 * Real.log X) :=
        hw.trans (le_mul_of_one_le_left (by positivity) hl)
      exact mul_le_mul_of_nonneg_right hw' (abs_nonneg _)
    _ ≤ 30 * Real.log X ^ 4 * (4 * X ^ (13 / 16 : ℝ) * (2 * Real.log X) ^ 16) := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ((fwExcluded_moment hx q c).trans ?_) (by positivity)
      gcongr; linarith
    _ = _ := by rw [excludedCost, mul_pow]; ring

theorem fpHighSum_reduce {X α β : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X)
    (hd : fwSmallCut X β * fwLargeCut X α ≤ ⌊X⌋₊) (q c : ℕ) :
    |fpHighSum X α β q c| ≤ |∑ d ∈ labels (fwSmallCut X β) (fwLargeCut X α) q, ∑ z ∈ fwOddDisk X q c,
      diskTerm1 (fwSmallCut X β) (fwLargeCut X α) d z| + excludedCost X := by
  have hs : fwPrimitivePairs X q c ⊆ fwOddDisk X q c := fun _ hz =>
    mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.2⟩
  have he (d : ℕ) : ∑ z ∈ fwPrimitivePairs X q c, diskTerm1 (fwSmallCut X β) (fwLargeCut X α) d z =
      (∑ z ∈ fwOddDisk X q c, diskTerm1 (fwSmallCut X β) (fwLargeCut X α) d z) -
        ∑ z ∈ fwExcludedDisk X q c, diskTerm1 (fwSmallCut X β) (fwLargeCut X α) d z := by
    rw [fwExcludedDisk, sum_sdiff_eq_sub hs]; ring
  change |∑ d ∈ labels (fwSmallCut X β) (fwLargeCut X α) q, ∑ z ∈ fwPrimitivePairs X q c,
    diskTerm1 (fwSmallCut X β) (fwLargeCut X α) d z| ≤ _
  simp_rw [he, sum_sub_distrib]
  exact (abs_sub _ _).trans (add_le_add_right (fp_excluded_bound hx hl hd q c) _)

set_option maxHeartbeats 600000 in
theorem fp_high_bound {X θ α β : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X)
    (hθ : 1/8 ≤ θ) (hθ' : θ < 3/22)
    (hα : 9/16 < α) (hβ : 0 < β) (hab : α + β + 3*θ < 1) (ha : 32 ≤ X ^ fwGain θ α β)
    {q c : ℕ} (hq : q ∈ moduli X θ) (hc : c.Coprime q) :
    |fpHighSum X α β q c| ≤
      400000000 * Real.log X ^ 4 * X ^ (1 - fwGain θ α β) * (tau q / q) + excludedCost X := by
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hl0 : 0 < Real.log X := by linarith
  have ha1 : 1 ≤ X ^ fwGain θ α β := by linarith
  let D := fwSmallCut X β * fwLargeCut X α
  let Q := oddModulus q
  let Y := ⌊Real.sqrt X⌋₊
  have hY2 : 2 ≤ Y := Nat.le_floor (by simpa using (sqrt_bounds hx).1)
  obtain ⟨hd, hd', hdx⟩ := fw_cut_bounds hx1 hα hβ (by linarith)
  obtain ⟨hq, hq'⟩ := (mem_moduli hx1).mp hq
  have hQ : 0 < Q := lt_of_lt_of_le hq (oddModulus_bounds hq).1
  have hqx : (Q : ℝ) ≤ 2 * X ^ θ := by
    refine (Nat.cast_le.mpr (oddModulus_bounds hq).2.1).trans ?_
    push_cast; gcongr
  obtain ⟨hqa, hqn, hpow, hcut⟩ := fw_block_range hx hθ hθ' hα hβ hab ha hqx hd'
  have hy : Q ≤ Y := Nat.cast_le (α := ℝ) |>.mp ((le_mul_of_one_le_right (by positivity) ha1).trans hqa)
  have hY := hQ.trans_le hy
  obtain ⟨b, hb, he⟩ := oddModulus_lift hc
  refine (fpHighSum_reduce hx hl hdx q c).trans (add_le_add_left ?_ _)
  rw [fwOddDisk_eq hx he]
  have hb₀ := typeI_disk_budget (θ := 1/8 - 4*fwGain θ α β) hx hl hd hdx hq
  rw [show typeIGain (1/8 - 4*fwGain θ α β) = fwGain θ α β by unfold typeIGain; ring] at hb₀
  have hbudget := hb₀ hqa
  have hN : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hx1)
  have hlog : Real.log ⌊X⌋₊ ≤ Real.log X := Real.log_le_log (Nat.cast_pos.mpr hN) (Nat.floor_le hx0.le)
  have hlabel : ∀ d ∈ labels (fwSmallCut X β) (fwLargeCut X α) q, d ∈ Icc 1 D ∧ d.Coprime Q := by
    intro d hh
    obtain ⟨hm, ho, hcop⟩ := mem_filter.mp hh
    exact ⟨hm, label_oddModulus ho hcop⟩
  have hB : 0 ≤ 2 * diskCost Q D Y (X ^ fwGain θ α β) (Real.log X) := by
    have hld : 0 ≤ Real.log D := Real.log_nonneg (Nat.one_le_cast.mpr hd)
    unfold diskCost rangeCost tau; positivity
  refine le_trans ?_ (by linarith only [hbudget] :
      4 * Real.log X * (2 * diskCost Q D Y (X ^ fwGain θ α β) (Real.log X)) ≤ _)
  refine weighted_disk1 hN hlog hl0.le hB ?_ ?_
  · intro d hh
    obtain ⟨h1, h2⟩ := mem_Icc.mp (hlabel d hh).1
    exact ⟨h1, (Real.log_le_log (Nat.cast_pos.mpr h1) (Nat.cast_le.mpr (h2.trans hdx))).trans hlog⟩
  · intro j hj
    refine fullDisk_bound1 hQ hd hY2 ((Nat.sqrt_le_sqrt hj).trans (typeI_floor_sqrt hx).2.2) hlabel
      hy hb ha1 hl0.le hpow ?_ ?_ ?_
    · intro n hn
      obtain ⟨hn, hp, hh⟩ := mem_filter.mp hn
      exact ⟨hp, hcut.trans_lt (mul_lt_mul_of_pos_right hh (Nat.cast_pos.mpr hY)), (mem_Icc.mp hn).2⟩
    · intro n hn
      obtain ⟨_, hp, hh⟩ := mem_filter.mp hn
      exact hp.coprime_iff_not_dvd.mpr fun h => (Nat.cast_lt.mp (hqn.trans_lt hh)).not_ge (Nat.le_of_dvd hQ h)
    · intro n hn
      obtain ⟨hn, hp, _⟩ := mem_filter.mp hn
      rw [abs_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hp.pos))]
      exact Real.log_le_log (Nat.cast_pos.mpr hp.pos) ((Nat.cast_le.mpr (mem_Icc.mp hn).2).trans
        ((typeI_floor_sqrt hx).1.trans (sqrt_bounds hx).2))

theorem fp_high_saving {θ α β : ℝ} (hθ : 1/8 ≤ θ) (hθ' : θ < 3/22)
    (hα : 9/16 < α) (hβ : 0 < β) (hab : α + β + 3*θ < 1) :
    UnitEstimate θ fun X => fpHighSum X α β := by
  have hδ : 0 < fwGain θ α β := by unfold fwGain; linarith
  intro j
  filter_upwards [eventually_ge_atTop 4, log_large 2,
    (tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop 32),
    power_saving (by linarith : 1 - fwGain θ α β < 1) 1600000000 6 (j + 1),
    power_saving (by linarith : 13 / 16 + θ < 1) (120 * 2 ^ 16) 20 (j + 1)] with X hx hl ha h1 h2
  intro c
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hl0 : 0 < Real.log X := by linarith
  obtain ⟨hn, hnX⟩ := modulus_range hx1 (show 0 ≤ θ by linarith) (by linarith)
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
  refine (sum_le_sum fun q hq => fp_high_bound hx (by linarith) hθ hθ' hα hβ hab ha (mem_filter.mp hq).1
    (mem_filter.mp hq).2).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  refine le_trans ?_ ((add_le_add h1 h2).trans ?_)
  · rw [Real.rpow_add hx0 (13 / 16) θ]
    exact add_le_add ((mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 400000000 * Real.log X ^ 4 *
      X ^ (1 - fwGain θ α β))).trans_eq (by ring))
      ((mul_le_mul_of_nonneg_right hcard (by unfold excludedCost; positivity : 0 ≤ excludedCost X)).trans_eq
        (by unfold excludedCost; ring))
  · rw [pow_succ]; field_simp; linarith

end
end Conjectures.Goldbach.Ogp12FactorPrimes_aux

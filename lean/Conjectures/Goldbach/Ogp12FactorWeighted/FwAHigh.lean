import Conjectures.Goldbach.Ogp12FactorWeighted.FwBase
import Conjectures.Goldbach.Ogp12FiWeighted.TypeIRange

/- Adapted from TypeIPrimitive and TypeIRange in Conjectures.Goldbach.Ogp12FiWeighted,
   based on OurGoldbachProofs/fouvry-iwaniec-bv-and-artin, Apache-2.0. -/
namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter
noncomputable section

def fwDiskPrimes (X : ℝ) := (Icc 1 ⌊Real.sqrt X⌋₊).filter fun n : ℕ =>
  n.Prime ∧ X ^ (7 / 16 : ℝ) < (n : ℝ)

def fwOddDisk (X : ℝ) (q c : ℕ) := (fwRetained X q c).filter fun z => Odd (normSq z)

lemma fwOddDisk_eq {X : ℝ} (hx : 4 ≤ X) {q c b : ℕ}
    (hb : ∀ n, Nat.ModEq (oddModulus q) n b ↔ Nat.ModEq q n c ∧ Odd n) :
    fwOddDisk X q c = fullDisk (fwDiskPrimes X) ⌊X⌋₊ (oddModulus q) b := by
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

def fwExcludedDisk (X : ℝ) (q c : ℕ) := fwOddDisk X q c \ fwPrimitivePairs X q c

lemma fwPrimitive_subset {X : ℝ} (hx : 1 ≤ X) (q c : ℕ) :
    fwPrimitivePairs X q c ⊆ primitivePairs X q c := by
  intro z hz
  obtain ⟨hz, ho⟩ := mem_filter.mp hz
  obtain ⟨hz, hp, hℓ⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hz, hp, (Real.rpow_le_rpow_of_exponent_le hx
    (by norm_num : (3 / 8 : ℝ) ≤ 7 / 16)).trans_lt hℓ⟩, ho⟩

lemma fwExcluded_subset {X : ℝ} (hx : 1 ≤ X) (q c : ℕ) :
    fwExcludedDisk X q c ⊆ excludedDisk X q c := by
  intro z hz
  obtain ⟨hz, hnot⟩ := mem_sdiff.mp hz
  obtain ⟨hr, ho⟩ := mem_filter.mp hz
  obtain ⟨hz, hp, hℓ⟩ := mem_filter.mp hr
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hz, hp, ?_⟩, ho⟩, ?_⟩
  · exact (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (3 / 8 : ℝ) ≤ 7 / 16)).trans_lt hℓ
  · exact fun h => hnot (mem_filter.mpr ⟨hr, (mem_filter.mp h).2⟩)

lemma fwExcluded_moment {X : ℝ} (hx : 4 ≤ X) (q c : ℕ) :
    ∑ z ∈ fwExcludedDisk X q c, tau (normSq z) ^ 2 ≤
      4 * X ^ (13 / 16 : ℝ) * (1 + Real.log X) ^ 16 :=
  (sum_le_sum_of_subset_of_nonneg (fwExcluded_subset (by linarith : 1 ≤ X) q c)
    (fun _ _ _ => sq_nonneg _)).trans (excluded_moment hx q c)

def fwHighSum (X α β : ℝ) (q c : ℕ) :=
  ∑ d ∈ labels (fwSmallCut X β) (fwLargeCut X α) q, ∑ z ∈ fwPrimitivePairs X q c,
    Real.log z.1 * divisorWeight (fwSmallCut X β) (fwLargeCut X α) (normSq z) d * modes d z

theorem fw_excluded_bound {X : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X) {U V : ℕ} (hd : U * V ≤ ⌊X⌋₊)
    (q c : ℕ) : |∑ d ∈ labels U V q, ∑ z ∈ fwExcludedDisk X q c, diskTerm U V d z| ≤ excludedCost X := by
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
      refine mul_le_mul_of_nonneg_left ((fwExcluded_moment hx q c).trans ?_) (by positivity)
      gcongr; linarith
    _ = _ := by rw [excludedCost, mul_pow]; ring

theorem fwHighSum_reduce {X α β : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X)
    (hd : fwSmallCut X β * fwLargeCut X α ≤ ⌊X⌋₊) (q c : ℕ) :
    |fwHighSum X α β q c| ≤ |∑ d ∈ labels (fwSmallCut X β) (fwLargeCut X α) q, ∑ z ∈ fwOddDisk X q c,
      diskTerm (fwSmallCut X β) (fwLargeCut X α) d z| + excludedCost X := by
  have hs : fwPrimitivePairs X q c ⊆ fwOddDisk X q c := fun _ hz =>
    mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.2⟩
  have he (d : ℕ) : ∑ z ∈ fwPrimitivePairs X q c, diskTerm (fwSmallCut X β) (fwLargeCut X α) d z =
      (∑ z ∈ fwOddDisk X q c, diskTerm (fwSmallCut X β) (fwLargeCut X α) d z) -
        ∑ z ∈ fwExcludedDisk X q c, diskTerm (fwSmallCut X β) (fwLargeCut X α) d z := by
    rw [fwExcludedDisk, sum_sdiff_eq_sub hs]; ring
  change |∑ d ∈ labels (fwSmallCut X β) (fwLargeCut X α) q, ∑ z ∈ fwPrimitivePairs X q c,
    diskTerm (fwSmallCut X β) (fwLargeCut X α) d z| ≤ _
  simp_rw [he, sum_sub_distrib]
  exact (abs_sub _ _).trans (add_le_add_right (fw_excluded_bound hx hl hd q c) _)

lemma fw_cut_bounds {X α β : ℝ} (hx : 1 ≤ X) (ha : 9/16 < α) (hb : 0 < β) (hab : α + β ≤ 1) :
    1 ≤ fwSmallCut X β * fwLargeCut X α ∧
    ((fwSmallCut X β * fwLargeCut X α : ℕ) : ℝ) ≤ X ^ (α + β) ∧ fwSmallCut X β * fwLargeCut X α ≤ ⌊X⌋₊ := by
  have hx0 : 0 < X := by linarith
  have hu : 1 ≤ fwSmallCut X β := Nat.le_floor (by simpa using Real.one_le_rpow hx (hb.le))
  have hv : 1 ≤ fwLargeCut X α := Nat.le_floor (by simpa using Real.one_le_rpow hx (by linarith : 0 ≤ α))
  have he : ((fwSmallCut X β * fwLargeCut X α : ℕ) : ℝ) ≤ X ^ (α + β) := by
    rw [Nat.cast_mul, show α + β = β + α by ring, Real.rpow_add hx0]
    exact mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity)) (by positivity) (by positivity)
  exact ⟨Nat.mul_pos hu hv, he, Nat.le_floor (he.trans ((Real.rpow_le_rpow_of_exponent_le hx
    (by linarith : α + β ≤ 1)).trans_eq (Real.rpow_one X)))⟩

def fwGain (θ α β : ℝ) := (1 - α - β - 3 * θ) / 8

set_option maxHeartbeats 600000 in
lemma fw_block_range {X θ α β : ℝ} (hx : 4 ≤ X) (hθ : 1/8 ≤ θ) (_hθ' : θ < 3/22)
    (hα : 9/16 < α) (hβ : 0 < β) (hab : α + β + 3*θ < 1)
    (ha : 32 ≤ X ^ fwGain θ α β) {q D : ℕ} (hq : (q : ℝ) ≤ 2 * X ^ θ)
    (hd : (D : ℝ) ≤ X ^ (α + β)) :
    (q : ℝ) * X ^ fwGain θ α β ≤ ⌊Real.sqrt X⌋₊ ∧ (q : ℝ) ≤ X ^ (7 / 16 : ℝ) ∧
    (q : ℝ) ^ 3 * D * (X ^ fwGain θ α β) ^ 4 ≤ (⌊Real.sqrt X⌋₊ : ℝ) ^ 2 ∧
    4 * X ^ fwGain θ α β * q * D ≤ X ^ (7 / 16 : ℝ) * (⌊Real.sqrt X⌋₊ : ℝ) := by
  have hx0 : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have hY := (typeI_floor_sqrt hx).2.1
  have he : X ^ (1 / 2 : ℝ) ≤ 2 * (⌊Real.sqrt X⌋₊ : ℝ) := by rwa [← Real.sqrt_eq_rpow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hb : 2 * ((q : ℝ) * X ^ fwGain θ α β) ≤ X ^ (1 / 2 : ℝ) := by
      calc
        _ ≤ 2 * (2 * X ^ θ * X ^ fwGain θ α β) := by gcongr
        _ ≤ X ^ fwGain θ α β * X ^ θ * X ^ fwGain θ α β := by
          linarith only [mul_le_mul_of_nonneg_right (by linarith : 4 ≤ X ^ fwGain θ α β)
            (by positivity : 0 ≤ X ^ θ * X ^ fwGain θ α β)]
        _ ≤ _ := by
          rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
          apply Real.rpow_le_rpow_of_exponent_le hx1; unfold fwGain; linarith
    linarith only [hb, he]
  · refine hq.trans ((mul_le_mul_of_nonneg_right (by linarith : 2 ≤ X ^ fwGain θ α β)
      (by positivity : 0 ≤ X ^ θ)).trans ?_)
    rw [← Real.rpow_add hx0]
    apply Real.rpow_le_rpow_of_exponent_le hx1; unfold fwGain; linarith
  · have hb : 4 * ((q : ℝ) ^ 3 * D * (X ^ fwGain θ α β) ^ 4) ≤ X := by
      calc
        _ ≤ 4 * ((2 * X ^ θ) ^ 3 * X ^ (α + β) * (X ^ fwGain θ α β) ^ 4) := by gcongr
        _ = 32 * X ^ (θ * 3 + (α + β) + fwGain θ α β * 4) := by
          simp only [Real.rpow_add hx0]
          norm_num [Real.rpow_mul hx0.le]; ring
        _ ≤ X ^ fwGain θ α β * X ^ (θ * 3 + (α + β) + fwGain θ α β * 4) := by gcongr
        _ ≤ _ := by
          rw [← Real.rpow_add hx0]
          exact (Real.rpow_le_rpow_of_exponent_le hx1 (by unfold fwGain; linarith :
            fwGain θ α β + (θ * 3 + (α + β) + fwGain θ α β * 4) ≤ 1)).trans_eq (Real.rpow_one _)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg X) hY 2
    rw [Real.sq_sqrt hx0.le] at hsq
    linarith only [hb, hsq]
  · have hb : 2 * (4 * X ^ fwGain θ α β * q * D) ≤ X ^ (7 / 16 : ℝ) * X ^ (1 / 2 : ℝ) := by
      calc
        _ ≤ 2 * (4 * X ^ fwGain θ α β * (2 * X ^ θ) * X ^ (α + β)) := by gcongr
        _ = 16 * (X ^ fwGain θ α β * X ^ θ * X ^ (α + β)) := by ring
        _ ≤ X ^ fwGain θ α β * (X ^ fwGain θ α β * X ^ θ * X ^ (α + β)) := by gcongr; linarith
        _ ≤ _ := by
          simp only [← Real.rpow_add hx0]
          apply Real.rpow_le_rpow_of_exponent_le hx1; unfold fwGain; linarith
    linarith only [hb, mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ X ^ (7 / 16 : ℝ))]

set_option maxHeartbeats 600000 in
theorem fw_high_bound {X θ α β : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X)
    (hθ : 1/8 ≤ θ) (hθ' : θ < 3/22)
    (hα : 9/16 < α) (hβ : 0 < β) (hab : α + β + 3*θ < 1) (ha : 32 ≤ X ^ fwGain θ α β)
    {q c : ℕ} (hq : q ∈ moduli X θ) (hc : c.Coprime q) :
    |fwHighSum X α β q c| ≤
      200000000 * Real.log X ^ 4 * X ^ (1 - fwGain θ α β) * (tau q / q) + excludedCost X := by
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hl0 : 0 < Real.log X := by linarith
  have ha1 : 1 ≤ X ^ fwGain θ α β := by linarith
  let D := fwSmallCut X β * fwLargeCut X α
  let Q := oddModulus q
  let Y := ⌊Real.sqrt X⌋₊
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
  refine (fwHighSum_reduce hx hl hdx q c).trans (add_le_add_left ?_ _)
  rw [fwOddDisk_eq hx he]
  have hBudget := typeI_disk_budget (θ := 1/8 - 4*fwGain θ α β) hx hl hd hdx hq
  rw [show typeIGain (1/8 - 4*fwGain θ α β) = fwGain θ α β by unfold typeIGain; ring] at hBudget
  refine le_trans ?_ (hBudget hqa)
  have hN : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hx1)
  have hlog : Real.log ⌊X⌋₊ ≤ Real.log X := Real.log_le_log (Nat.cast_pos.mpr hN) (Nat.floor_le hx0.le)
  have hlabel : ∀ d ∈ labels (fwSmallCut X β) (fwLargeCut X α) q, d ∈ Icc 1 D ∧ d.Coprime Q := by
    intro d hh
    obtain ⟨hm, ho, hcop⟩ := mem_filter.mp hh
    exact ⟨hm, label_oddModulus ho hcop⟩
  have hB : 0 ≤ diskCost Q D Y (X ^ fwGain θ α β) (Real.log X) := by
    have hld : 0 ≤ Real.log D := Real.log_nonneg (Nat.one_le_cast.mpr hd)
    unfold diskCost rangeCost tau; positivity
  refine weighted_disk hN hlog hl0.le hB ?_ ?_
  · intro d hh
    obtain ⟨h1, h2⟩ := mem_Icc.mp (hlabel d hh).1
    exact ⟨h1, (Real.log_le_log (Nat.cast_pos.mpr h1) (Nat.cast_le.mpr (h2.trans hdx))).trans hlog⟩
  · intro j hj
    refine fullDisk_bound hQ hd ((Nat.sqrt_le_sqrt hj).trans (typeI_floor_sqrt hx).2.2) hlabel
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

theorem fw_high_saving {θ α β : ℝ} (hθ : 1/8 ≤ θ) (hθ' : θ < 3/22)
    (hα : 9/16 < α) (hβ : 0 < β) (hab : α + β + 3*θ < 1) :
    UnitEstimate θ fun X => fwHighSum X α β := by
  have hδ : 0 < fwGain θ α β := by unfold fwGain; linarith
  intro j
  filter_upwards [eventually_ge_atTop 4, log_large 2,
    (tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop 32),
    power_saving (by linarith : 1 - fwGain θ α β < 1) 800000000 6 (j + 1),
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
  refine (sum_le_sum fun q hq => fw_high_bound hx (by linarith) hθ hθ' hα hβ hab ha (mem_filter.mp hq).1
    (mem_filter.mp hq).2).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  refine le_trans ?_ ((add_le_add h1 h2).trans ?_)
  · rw [Real.rpow_add hx0 (13 / 16) θ]
    exact add_le_add ((mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 200000000 * Real.log X ^ 4 *
      X ^ (1 - fwGain θ α β))).trans_eq (by ring))
      ((mul_le_mul_of_nonneg_right hcard (by unfold excludedCost; positivity : 0 ≤ excludedCost X)).trans_eq
        (by unfold excludedCost; ring))
  · rw [pow_succ]; field_simp; linarith

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux

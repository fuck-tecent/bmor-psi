import Conjectures.Goldbach.Ogp12FiWeighted.TypeIPrimitive

namespace Conjectures.Goldbach.Ogp12FiWeighted_aux

open Finset Filter
noncomputable section

def typeIGain (θ : ℝ) := (1 / 8 - θ) / 4

lemma typeIGain_pos {θ : ℝ} (hθ : θ < 1 / 8) : 0 < typeIGain θ := by unfold typeIGain; linarith

lemma typeI_cut_bounds {X θ : ℝ} (hx : 1 ≤ X) (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) :
    1 ≤ smallCut X θ * largeCut X ∧
    ((smallCut X θ * largeCut X : ℕ) : ℝ) ≤ X ^ (3 / 4 - θ) ∧ smallCut X θ * largeCut X ≤ ⌊X⌋₊ := by
  have hx0 : 0 < X := by linarith
  have hu : 1 ≤ smallCut X θ := Nat.le_floor (by simpa using Real.one_le_rpow hx (sub_nonneg.mpr hθ'.le))
  have hv : 1 ≤ largeCut X := Nat.le_floor (by simpa using Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 5 / 8))
  have he : ((smallCut X θ * largeCut X : ℕ) : ℝ) ≤ X ^ (3 / 4 - θ) := by
    rw [Nat.cast_mul, show 3 / 4 - θ = 1 / 8 - θ + 5 / 8 by ring, Real.rpow_add hx0]
    exact mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity)) (by positivity) (by positivity)
  exact ⟨Nat.mul_pos hu hv, he, Nat.le_floor (he.trans ((Real.rpow_le_rpow_of_exponent_le hx
    (by linarith : 3 / 4 - θ ≤ 1)).trans_eq (Real.rpow_one X)))⟩

lemma typeI_floor_sqrt {X : ℝ} (hx : 4 ≤ X) :
    (⌊Real.sqrt X⌋₊ : ℝ) ≤ Real.sqrt X ∧ Real.sqrt X ≤ 2 * (⌊Real.sqrt X⌋₊ : ℝ) ∧
    Nat.sqrt ⌊X⌋₊ ≤ ⌊Real.sqrt X⌋₊ := by
  refine ⟨Nat.floor_le (Real.sqrt_nonneg _), ?_, Nat.le_floor ?_⟩
  · linarith [(sqrt_bounds hx).1, Nat.lt_floor_add_one (Real.sqrt X)]
  · rw [Real.le_sqrt (by positivity) (by linarith), ← Nat.cast_pow]
    exact (Nat.cast_le.mpr (Nat.le_sqrt'.mp le_rfl)).trans (Nat.floor_le (by linarith))

set_option maxHeartbeats 600000 in
lemma typeI_block_range {X θ : ℝ} (hx : 4 ≤ X) (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8)
    (ha : 32 ≤ X ^ typeIGain θ) {q D : ℕ} (hq : (q : ℝ) ≤ 2 * X ^ θ)
    (hd : (D : ℝ) ≤ X ^ (3 / 4 - θ)) :
    (q : ℝ) * X ^ typeIGain θ ≤ ⌊Real.sqrt X⌋₊ ∧ (q : ℝ) ≤ X ^ (3 / 8 : ℝ) ∧
    (q : ℝ) ^ 3 * D * (X ^ typeIGain θ) ^ 4 ≤ (⌊Real.sqrt X⌋₊ : ℝ) ^ 2 ∧
    4 * X ^ typeIGain θ * q * D ≤ X ^ (3 / 8 : ℝ) * (⌊Real.sqrt X⌋₊ : ℝ) := by
  have hx0 : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have hY := (typeI_floor_sqrt hx).2.1
  have hδ := typeIGain_pos hθ'
  have he : X ^ (1 / 2 : ℝ) ≤ 2 * (⌊Real.sqrt X⌋₊ : ℝ) := by rwa [← Real.sqrt_eq_rpow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hb : 2 * ((q : ℝ) * X ^ typeIGain θ) ≤ X ^ (1 / 2 : ℝ) := by
      calc
        _ ≤ 2 * (2 * X ^ θ * X ^ typeIGain θ) := by gcongr
        _ ≤ X ^ typeIGain θ * X ^ θ * X ^ typeIGain θ := by
          linarith only [mul_le_mul_of_nonneg_right (by linarith : 4 ≤ X ^ typeIGain θ)
            (by positivity : 0 ≤ X ^ θ * X ^ typeIGain θ)]
        _ ≤ _ := by
          rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
          apply Real.rpow_le_rpow_of_exponent_le hx1; unfold typeIGain; linarith
    linarith only [hb, he]
  · refine hq.trans ((mul_le_mul_of_nonneg_right (by linarith : 2 ≤ X ^ typeIGain θ)
      (by positivity : 0 ≤ X ^ θ)).trans ?_)
    rw [← Real.rpow_add hx0]
    apply Real.rpow_le_rpow_of_exponent_le hx1; unfold typeIGain; linarith
  · have hb : 4 * ((q : ℝ) ^ 3 * D * (X ^ typeIGain θ) ^ 4) ≤ X := by
      calc
        _ ≤ 4 * ((2 * X ^ θ) ^ 3 * X ^ (3 / 4 - θ) * (X ^ typeIGain θ) ^ 4) := by gcongr
        _ = 32 * X ^ (θ * 3 + (3 / 4 - θ) + typeIGain θ * 4) := by
          rw [Real.rpow_add hx0, Real.rpow_add hx0]
          norm_num [Real.rpow_mul hx0.le]; ring
        _ ≤ X ^ typeIGain θ * X ^ (θ * 3 + (3 / 4 - θ) + typeIGain θ * 4) := by gcongr
        _ ≤ _ := by
          rw [← Real.rpow_add hx0]
          exact (Real.rpow_le_rpow_of_exponent_le hx1 (by unfold typeIGain; linarith :
            typeIGain θ + (θ * 3 + (3 / 4 - θ) + typeIGain θ * 4) ≤ 1)).trans_eq (Real.rpow_one _)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg X) hY 2
    rw [Real.sq_sqrt hx0.le] at hsq
    linarith only [hb, hsq]
  · have hb : 2 * (4 * X ^ typeIGain θ * q * D) ≤ X ^ (3 / 8 : ℝ) * X ^ (1 / 2 : ℝ) := by
      calc
        _ ≤ 2 * (4 * X ^ typeIGain θ * (2 * X ^ θ) * X ^ (3 / 4 - θ)) := by gcongr
        _ = 16 * (X ^ typeIGain θ * X ^ θ * X ^ (3 / 4 - θ)) := by ring
        _ ≤ X ^ typeIGain θ * (X ^ typeIGain θ * X ^ θ * X ^ (3 / 4 - θ)) := by gcongr; linarith
        _ ≤ _ := by
          simp only [← Real.rpow_add hx0]
          apply Real.rpow_le_rpow_of_exponent_le hx1; unfold typeIGain; linarith
    linarith only [hb, mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ X ^ (3 / 8 : ℝ))]

lemma typeI_disk_budget {X θ : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X) {D q : ℕ}
    (hd : 1 ≤ D) (hdx : D ≤ ⌊X⌋₊) (hq : 0 < q)
    (hh : (oddModulus q : ℝ) * X ^ typeIGain θ ≤ ⌊Real.sqrt X⌋₊) :
    4 * Real.log X * diskCost (oddModulus q) D ⌊Real.sqrt X⌋₊ (X ^ typeIGain θ) (Real.log X) ≤
    200000000 * Real.log X ^ 4 * X ^ (1 - typeIGain θ) * (tau q / q) := by
  let Q := oddModulus q
  let Y := ⌊Real.sqrt X⌋₊
  let L := Real.log X
  let A := X ^ typeIGain θ
  have hx0 : 0 < X := by linarith
  have hL : 0 < L := by unfold L; linarith
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨hqQ, _, ht⟩ := oddModulus_bounds hq
  have hQ : 0 < Q := hq.trans_le hqQ
  have htQ : 0 ≤ tau Q := zero_le_one.trans (one_le_tau hQ)
  have htq : 0 ≤ tau q := zero_le_one.trans (one_le_tau hq)
  have hdX := (Nat.cast_le.mpr hdx).trans (Nat.floor_le hx0.le)
  have hlog : Real.log D ≤ L := Real.log_le_log (Nat.cast_pos.mpr hd) hdX
  have hn : (Nat.log 2 D : ℝ) + 1 ≤ 3 * L := by
    have hpow : (2 : ℝ) ^ Nat.log 2 D ≤ X := le_trans (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : D ≠ 0)) hdX
    have he := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at he
    unfold L; nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 D)]
  have hlog' : 0 ≤ Real.log D := Real.log_nonneg (Nat.one_le_cast.mpr hd)
  let R := rangeCost Q Y A L
  have hr : 0 ≤ R := by unfold R rangeCost; positivity
  have hh' : (Y : ℝ) * tau Q * L ≤ R := by
    unfold R rangeCost
    rw [le_div_iff₀ (by positivity)]
    change (Q : ℝ) * A ≤ Y at hh
    linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (Y : ℝ) * tau Q * L)]
  have hR : R ≤ 2 * L * X ^ (1 - typeIGain θ) * (tau q / q) := by
    have hy : (Y : ℝ) ^ 2 ≤ X := (Real.le_sqrt (by positivity) hx0.le).mp (typeI_floor_sqrt hx).1
    refine le_trans (b := X * (2 * tau q) * L / (q * A)) ?_ ?_
    · unfold R rangeCost Q
      gcongr
    · unfold A; rw [Real.rpow_sub hx0, Real.rpow_one]; exact le_of_eq (by ring)
  have hL1 : 1 ≤ L := hl
  have h1 : 1 + Real.log D ≤ 2 * L := by linarith
  have h2 : 2 * Y * tau Q * L ≤ 2 * R := by linarith only [hh']
  change 4 * L * diskCost Q D Y A L ≤ _
  rw [diskCost]
  calc
    _ ≤ 4 * L * (3 * L * (6100000 * R) + 2 * (2 * L) ^ 2 * (2 * R)) := by
      change 4 * L * (((Nat.log 2 D : ℝ) + 1) * (6100000 * R) + _) ≤ _
      gcongr
    _ ≤ 100000000 * L ^ 3 * R := by
      linarith only [mul_le_mul_of_nonneg_right hL1 (by positivity : 0 ≤ L ^ 2 * R),
        show 0 ≤ L ^ 3 * R by positivity]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ 100000000 * L ^ 3)).trans_eq
      (by unfold L; ring)

set_option maxHeartbeats 600000 in
theorem typeI_high_bound {X θ : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X)
    (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) (ha : 32 ≤ X ^ typeIGain θ)
    {q c : ℕ} (hq : q ∈ moduli X θ) (hc : c.Coprime q) :
    |highSum X θ q c| ≤
      200000000 * Real.log X ^ 4 * X ^ (1 - typeIGain θ) * (tau q / q) + excludedCost X := by
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hl0 : 0 < Real.log X := by linarith
  have ha1 : 1 ≤ X ^ typeIGain θ := by linarith
  let D := smallCut X θ * largeCut X
  let Q := oddModulus q
  let Y := ⌊Real.sqrt X⌋₊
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
  refine (highSum_reduce hx hl hdx q c).trans (add_le_add_left ?_ _)
  rw [oddDisk_eq hx he]
  refine le_trans ?_ (typeI_disk_budget hx hl hd hdx hq hqa)
  have hN : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hx1)
  have hlog : Real.log ⌊X⌋₊ ≤ Real.log X := Real.log_le_log (Nat.cast_pos.mpr hN) (Nat.floor_le hx0.le)
  have hlabel : ∀ d ∈ labels (smallCut X θ) (largeCut X) q, d ∈ Icc 1 D ∧ d.Coprime Q := by
    intro d hh
    obtain ⟨hm, ho, hcop⟩ := mem_filter.mp hh
    exact ⟨hm, label_oddModulus ho hcop⟩
  have hB : 0 ≤ diskCost Q D Y (X ^ typeIGain θ) (Real.log X) := by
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

theorem typeI_high_saving {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) :
    UnitEstimate θ fun X => highSum X θ := by
  have hδ := typeIGain_pos hθ'
  intro j
  filter_upwards [eventually_ge_atTop 4, log_large 2,
    (tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop 32),
    power_saving (by linarith : 1 - typeIGain θ < 1) 800000000 6 (j + 1),
    power_saving (by linarith : 13 / 16 + θ < 1) (120 * 2 ^ 16) 20 (j + 1)] with X hx hl ha h1 h2
  intro c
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
  refine (sum_le_sum fun q hq => typeI_high_bound hx (by linarith) hθ hθ' ha (mem_filter.mp hq).1
    (mem_filter.mp hq).2).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  refine le_trans ?_ ((add_le_add h1 h2).trans ?_)
  · rw [Real.rpow_add hx0 (13 / 16) θ]
    exact add_le_add ((mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 200000000 * Real.log X ^ 4 *
      X ^ (1 - typeIGain θ))).trans_eq (by ring))
      ((mul_le_mul_of_nonneg_right hcard (by unfold excludedCost; positivity : 0 ≤ excludedCost X)).trans_eq
        (by unfold excludedCost; ring))
  · rw [pow_succ]; field_simp; linarith

end
end Conjectures.Goldbach.Ogp12FiWeighted_aux

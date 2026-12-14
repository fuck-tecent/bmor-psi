import Conjectures.Goldbach.BandDivisorMomentsThroughTwelve.BandArithmetic
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.PrimeDistributionChebyshev

/-!
The public Mertens estimate is from the AnalyticNumberTheory development by
lixiang90, via PrimeDistributionChebyshev. The upper endpoint is included.
Equality at the lower endpoint would force the prime to divide N.
-/

namespace BandMoments
open Finset Filter AnalyticNumberTheory.PrimeDistribution
open scoped Topology
noncomputable section

def up (N : ℕ) := (N : ℝ) ^ (1/24:ℝ)
def low (N : ℕ) := (N : ℝ) ^ (1/42:ℝ)
def raw (N : ℕ) := Nat.primesLE ⌊up N⌋₊ \ Nat.primesLE ⌊low N⌋₊

theorem raw_mem {N r : ℕ} : r ∈ raw N ↔ r.Prime ∧ N < r^42 ∧ r^24 ≤ N := by
  have hu : (r:ℝ) ≤ up N ↔ r^24 ≤ N := by
    rw [up, one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num),
      Real.rpow_ofNat]
    norm_cast
  have hl : (r:ℝ) ≤ low N ↔ r^42 ≤ N := by
    rw [low, one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num),
      Real.rpow_ofNat]
    norm_cast
  rw [raw, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE, Nat.le_floor_iff (by unfold up; positivity),
    Nat.le_floor_iff (by unfold low; positivity), hu, hl]
  constructor
  · rintro ⟨⟨hi,hp⟩,h⟩
    exact ⟨hp,lt_of_not_ge (fun h' => h ⟨h',hp⟩),hi⟩
  · exact fun h => ⟨⟨h.2.2,h.1⟩, fun h' => h.2.1.not_ge h'.1⟩

theorem band_sub (N : ℕ) : band N ⊆ raw N := by
  intro r hr
  obtain ⟨hp,hnd,hlo,hhi⟩ := mem_band.mp hr
  refine raw_mem.mpr ⟨hp,hlo.lt_of_ne ?_,hhi⟩
  intro he
  exact hnd (he.symm ▸ dvd_pow_self r (by decide : 42 ≠ 0))

private theorem raw_lower {N r : ℕ} (hr : r ∈ raw N) : low N ≤ r := by
  rw [low, one_div, Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by norm_num),
    Real.rpow_ofNat]
  exact_mod_cast (raw_mem.mp hr).2.1.le

theorem low_top : Tendsto low atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/42)).comp tendsto_natCast_atTop_atTop

private theorem prefix_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => (∑ r ∈ Nat.primesLE ⌊(N:ℝ)^a⌋₊, (r:ℝ)⁻¹) -
      (Real.log (Real.log N) + meisselMertensConstant)) atTop (𝓝 (Real.log a)) := by
  have ht := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu := (Real.tendsto_log_atTop.comp ht).const_div_atTop (2*mertensOneBound)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [ht.eventually_ge_atTop 2, eventually_gt_atTop 1] with N hN hn
  have hn' : 1 < (N:ℝ) := by exact_mod_cast hn
  have hpos : 0 < (N:ℝ) := by linarith
  have h := abs_mertens_two_sub_le hN
  simp only [Function.comp_apply, Real.log_rpow hpos, Real.log_mul ha.ne' (Real.log_pos hn').ne'] at h ⊢
  rw [Real.norm_eq_abs, sub_sub, add_comm _ (Real.log a), ← add_assoc]
  exact h

theorem raw_limit :
    Tendsto (fun N : ℕ => ∑ r ∈ raw N, (r:ℝ)⁻¹) atTop (𝓝 (Real.log (7/4))) := by
  have h := (prefix_limit (by norm_num : (0:ℝ)<1/24)).sub
    (prefix_limit (by norm_num : (0:ℝ)<1/42))
  rw [← Real.log_div (by norm_num) (by norm_num),
    show (1/24:ℝ) / (1/42) = 7/4 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hu : low N ≤ up N :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)
  have hs : Nat.primesLE ⌊low N⌋₊ ⊆ Nat.primesLE ⌊up N⌋₊ := by
    intro r hr
    obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp hr
    exact Nat.mem_primesLE.mpr ⟨h₁.trans (Nat.floor_mono hu),h₂⟩
  rw [sub_sub_sub_cancel_right, raw, sum_sdiff_eq_sub hs]
  rfl

private theorem excluded {N : ℕ} (hn : 1 < N) :
    (raw N \ band N).card ≤ 42 := by
  let S := raw N \ band N
  have hS : S ⊆ N.primeFactors := by
    intro r hr
    obtain ⟨h,hnm⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨hp,hlo,hhi⟩ := raw_mem.mp h
    exact Nat.mem_primeFactors.mpr ⟨hp,by_contradiction fun hd =>
      hnm (mem_band.mpr ⟨hp,hd,hlo.le,hhi⟩),by omega⟩
  have hd : ∏ r ∈ S, r ∣ N :=
    (prod_dvd_prod_of_subset S _ id hS).trans (Nat.prod_primeFactors_dvd _)
  apply (Nat.pow_le_pow_iff_right hn).mp
  calc
    _ = ∏ _r ∈ S, N := (prod_const _).symm
    _ ≤ ∏ r ∈ S, r^42 := prod_le_prod fun r hr => (raw_mem.mp (Finset.mem_sdiff.mp hr).1).2.1.le
    _ ≤ _ := by rw [prod_pow]; exact Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hd) _

theorem wt_nonneg (r : ℕ) : 0 ≤ weight r := by unfold weight; positivity

theorem wt_small {N r : ℕ} (hn : 1 < N) (hr : r ∈ band N) : weight r ≤ 2 / low N := by
  have hp := (mem_band.mp hr).1
  have ht : 2 ≤ r := hp.two_le
  have h₀ : 0 < low N := by unfold low; positivity
  rw [weight, Nat.totient_prime hp, Nat.cast_sub (by omega), Nat.cast_one, ← one_div]
  have h := raw_lower (band_sub N hr)
  have ht' : (2:ℝ) ≤ r := by exact_mod_cast ht
  rw [div_le_div_iff₀ (by linarith) h₀]
  linarith

theorem wt_limit :
    Tendsto (fun N : ℕ => ∑ r ∈ band N, weight r) atTop (𝓝 (Real.log (7/4))) := by
  have he : Tendsto (fun N : ℕ => ∑ r ∈ raw N \ band N, (r:ℝ)⁻¹) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (low_top.const_div_atTop 42) (Eventually.of_forall fun _ => sum_nonneg fun _ _ => by positivity) ?_
    filter_upwards [eventually_gt_atTop 1] with N hn
    have h₀ : 0 < low N := by unfold low; positivity
    calc
      _ ≤ ∑ _r ∈ raw N \ band N, (low N)⁻¹ :=
        sum_le_sum fun r hr => inv_anti₀ h₀ (raw_lower (Finset.mem_sdiff.mp hr).1)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast excluded hn) (by positivity)
  have hb : Tendsto (fun N : ℕ => ∑ r ∈ band N, (r:ℝ)⁻¹) atTop (𝓝 (Real.log (7/4))) := by
    have h := raw_limit.sub he
    rw [sub_zero] at h
    refine h.congr fun N => ?_
    exact sub_eq_of_eq_add' (sum_sdiff (band_sub N)).symm
  have ht := (low_top.const_div_atTop 2).mul hb
  rw [zero_mul] at ht
  have hu := hb.add ht
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb hu ?_ ?_
  · filter_upwards with N
    apply sum_le_sum
    intro r hr
    have hp := (mem_band.mp hr).1
    exact (inv_le_inv₀ (by exact_mod_cast hp.pos) (by exact_mod_cast Nat.totient_pos.mpr hp.pos)).mpr
      (by exact_mod_cast Nat.totient_le r)
  · filter_upwards [eventually_gt_atTop 1] with N hn
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro r hr
    have h := wt_small hn hr
    have hp := (mem_band.mp hr).1
    have ht : (2:ℝ) ≤ r := by exact_mod_cast hp.two_le
    calc
      _ = (r:ℝ)⁻¹ + weight r * (r:ℝ)⁻¹ := by
        rw [weight, Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
        have h1 : (r:ℝ) ≠ 0 := by linarith
        have h2 : (r:ℝ) - 1 ≠ 0 := by linarith
        apply mul_right_cancel₀ h1
        rw [add_mul, mul_assoc _ (r:ℝ)⁻¹, inv_mul_cancel₀ h1]
        linear_combination inv_mul_cancel₀ h2
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right h (by positivity))

private theorem elem_recur (S : Finset ℕ) (j : ℕ) :
    ((j:ℝ)+1) * elem S (j+1) =
      ∑ A ∈ S.powersetCard j, (∏ r ∈ A, weight r) * (∑ r ∈ S \ A, weight r) := by
  calc
    _ = ∑ B ∈ S.powersetCard (j+1), ∑ _r ∈ B, ∏ w ∈ B, weight w := by
      rw [elem, mul_sum]
      exact sum_congr rfl fun B hB => by
        rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hB).2, Nat.cast_add, Nat.cast_one]
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_sigma', sum_sigma']
      refine sum_bij' (fun z _ => ⟨z.1.erase z.2, z.2⟩) (fun z _ => ⟨insert z.2 z.1,z.2⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨B,r⟩ hz
        obtain ⟨hh,hr⟩ := mem_sigma.mp hz
        obtain ⟨hs,hc⟩ := mem_powersetCard.mp hh
        rw [mem_sigma,mem_powersetCard,Finset.mem_sdiff]
        exact ⟨⟨(erase_subset _ _).trans hs, (card_erase_of_mem hr).trans
          (by rw [hc,Nat.add_sub_cancel])⟩,hs hr,notMem_erase _ _⟩
      · rintro ⟨A,r⟩ hz
        obtain ⟨hh,hr⟩ := mem_sigma.mp hz
        obtain ⟨hs,hc⟩ := mem_powersetCard.mp hh
        obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hr
        rw [mem_sigma,mem_powersetCard]
        exact ⟨⟨insert_subset hm hs, (card_insert_of_notMem hn).trans (by rw [hc])⟩,
          mem_insert_self ..⟩
      · rintro ⟨B,r⟩ hz
        have hr : r ∈ B := (mem_sigma.mp hz).2
        simp [insert_erase hr]
      · rintro ⟨A,r⟩ hz
        have hr : r ∉ A := (Finset.mem_sdiff.mp (mem_sigma.mp hz).2).2
        simp [hr]
      · rintro ⟨B,r⟩ hz
        have hr : r ∈ B := (mem_sigma.mp hz).2
        exact (prod_erase_mul _ _ hr).symm

theorem elem_limit (j : ℕ) :
    Tendsto (fun N => elem (band N) j) atTop (𝓝 (Real.log (7/4)^j / j.factorial)) := by
  induction j with
  | zero => simp [elem, powersetCard_zero]
  | succ j ih =>
    have h₀ := ih.mul (wt_limit.sub ((low_top.const_div_atTop 2).const_mul (j:ℝ)))
    rw [mul_zero, sub_zero] at h₀
    have h₁ := ih.mul wt_limit
    have hlim : Tendsto (fun N => ((j:ℝ)+1) * elem (band N) (j+1)) atTop
        (𝓝 (Real.log (7/4)^j / j.factorial * Real.log (7/4))) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₀ h₁ ?_ ?_
      · filter_upwards [eventually_gt_atTop 1] with N hn
        rw [elem_recur, elem, sum_mul]
        refine sum_le_sum fun A hA => mul_le_mul_of_nonneg_left ?_
          (prod_nonneg fun _ _ => wt_nonneg _)
        obtain ⟨hs,hc⟩ := mem_powersetCard.mp hA
        have hle : (∑ r ∈ A, weight r) ≤ (j:ℝ) * (2 / low N) := by
          simpa only [sum_const,nsmul_eq_mul,hc] using
            (sum_le_sum (s:=A) fun r hr => wt_small hn (hs hr))
        rw [sum_sdiff_eq_sub hs]
        exact sub_le_sub_left hle _
      · filter_upwards with N
        rw [elem_recur, elem, sum_mul]
        refine sum_le_sum fun A hA => mul_le_mul_of_nonneg_left ?_
          (prod_nonneg fun _ _ => wt_nonneg _)
        exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => wt_nonneg _)
    have hj : (j:ℝ)+1 ≠ 0 := by positivity
    have hh := hlim.div_const ((j:ℝ)+1)
    simp only [mul_div_cancel_left₀ _ hj] at hh
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      show Real.log (7/4)^j * Real.log (7/4) / (((j:ℝ)+1)*j.factorial) =
        Real.log (7/4)^j / j.factorial * Real.log (7/4) / ((j:ℝ)+1) by simp only [div_eq_mul_inv,mul_inv]; ring]
    exact hh

private theorem card_est {N : ℕ} (hn : 1 < N) :
    ((band N).card:ℝ) * Real.log N ≤ 42 * Real.log 4 * up N := by
  calc
    _ = ∑ _r ∈ band N, Real.log N := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ r ∈ band N, 42 * Real.log r := by
      apply sum_le_sum
      intro r hr
      have h := (mem_band.mp hr).2.2.1
      have h' := Real.log_le_log (by positivity : 0 < (N:ℝ))
        (show (N:ℝ) ≤ (r:ℝ)^42 by exact_mod_cast h)
      rw [Real.log_pow] at h'
      norm_num at h'
      exact h'
    _ ≤ 42 * Chebyshev.theta (up N) := by
      rw [← mul_sum, Chebyshev.theta_eq_sum_primesLE]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
        (fun _ h => (Finset.mem_sdiff.mp (band_sub N h)).1)
        (fun r _ _ => Real.log_natCast_nonneg r)) (by norm_num)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x (by unfold up; positivity))
        (by norm_num)

private theorem card_pos : ∀ᶠ N : ℕ in atTop, 1 ≤ (band N).card := by
  filter_upwards [wt_limit.eventually_const_lt (Real.log_pos (by norm_num : (1:ℝ) < 7/4))]
    with N hN
  by_contra! h
  rw [card_eq_zero.mp (by omega : (band N).card = 0),sum_empty] at hN
  exact lt_irrefl _ hN

private theorem up_pow (N : ℕ) : up N ^ 12 = Real.sqrt N := by
  rw [up, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

private theorem error_price {C : ℝ} (hc : 0 < C) {N j : ℕ} (hn : 1 < N) (hj : j ≤ 12)
    (hcard : 1 ≤ (band N).card) :
    ((band N).card : ℝ)^j * (C * Real.sqrt N * (Real.log N)^2) ≤
      (C * (42 * Real.log 4)^12 / (Real.log N)^10) * N := by
  have hl := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  have h₀ : (1:ℝ) ≤ (band N).card := by exact_mod_cast hcard
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc
    _ ≤ ((band N).card : ℝ)^12 * (C * Real.sqrt N * (Real.log N)^2) * (Real.log N)^10 := by
      gcongr
    _ = C * (((band N).card : ℝ) * Real.log N)^12 * Real.sqrt N := by ring
    _ ≤ C * (42 * Real.log 4 * up N)^12 * Real.sqrt N := by
      have h := card_est hn
      gcongr
    _ = _ := by
      rw [mul_pow, up_pow, mul_assoc C, mul_assoc C, mul_assoc _ (Real.sqrt N),
        Real.mul_self_sqrt (by positivity)]

private theorem fixed_moment (ε : ℝ) (he : 0 < ε) (j : ℕ) (hj : j ≤ 12) :
    ∀ᶠ N : ℕ in atTop, |moment N j - (↑(N/4 : ℕ) : ℝ) * Real.log (7/4)^j / j.factorial|
      ≤ ε * (↑(N/4 : ℕ) : ℝ) := by
  obtain ⟨C,hc,h⟩ := moment_error
  have ht : Tendsto (fun N : ℕ => (Real.log N)^10) atTop atTop :=
    (tendsto_pow_atTop (by decide : 10 ≠ 0)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hprice := ht.const_div_atTop (C * (42 * Real.log 4)^12)
  filter_upwards [eventually_ge_atTop 8, card_pos,
    hprice.eventually_le_const (by positivity : 0 < ε/16),
    (Metric.tendsto_nhds.mp (elem_limit j)) (ε/2) (by positivity)] with N hn hcard hpr hlim
  simp only [Real.dist_eq] at hlim
  have hx : (N:ℝ) ≤ 8 * (↑(N/4:ℕ):ℝ) := by exact_mod_cast (show N ≤ 8*(N/4) by omega)
  have h₁ : |moment N j - (↑(N/4:ℕ):ℝ) * elem (band N) j| ≤
      ε/16 * (8 * (↑(N/4:ℕ):ℝ)) := by
    refine (h N j hn hj).trans ((error_price hc (by omega) hj hcard).trans ?_)
    exact mul_le_mul hpr hx (by positivity) (by positivity)
  have h₂ : |(↑(N/4:ℕ):ℝ) * elem (band N) j -
      (↑(N/4:ℕ):ℝ) * Real.log (7/4)^j / j.factorial| ≤ (↑(N/4:ℕ):ℝ) * (ε/2) := by
    rw [mul_div_assoc, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left hlim.le (by positivity)
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans (by right; ring))

theorem moments (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ j : ℕ, j ≤ 12 →
      |moment N j - (↑(N/4 : ℕ) : ℝ) * Real.log (7/4)^j / j.factorial|
        ≤ ε * (↑(N/4 : ℕ) : ℝ) := by
  simp_rw [← Finset.mem_Iic]
  exact (eventually_all_finset _).mpr fun j hj => fixed_moment ε he j (Finset.mem_Iic.mp hj)

end
end BandMoments

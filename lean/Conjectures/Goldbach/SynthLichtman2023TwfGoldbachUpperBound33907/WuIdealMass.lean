import Mathlib
import Conjectures.Goldbach.FareyCubeSqrtDensityRatio
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Density

/-
Apache-2.0. Uniform harmonic averages on half-open prime intervals.
Built on FareyCubeSqrtDensityRatio and the moving bands in
PortWangSieveS1BaseCountLowerPremise from the Goldbach community library.
-/

noncomputable section
namespace WuChen.Ideal
open Finset Filter WangSieve
open scoped Topology

open ErdosStraus.PrimeEstimates.Mertens

private def below (x : ℝ) : Finset ℕ := primesUpTo ⌊x⌋₊
private def primeBlock (N : ℕ) (l u : ℝ) := below ((N : ℝ)^u) \ below ((N : ℝ)^l)

private theorem mem_below {p : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    p ∈ below x ↔ p.Prime ∧ (p : ℝ) ≤ x := by
  rw [below, mem_primesUpTo, Nat.le_floor_iff hx]

private theorem mem_primeBlock {N p : ℕ} {l u : ℝ} :
    p ∈ primeBlock N l u ↔ p.Prime ∧ (N : ℝ)^l < p ∧ (p : ℝ) ≤ (N : ℝ)^u := by
  refine Finset.mem_sdiff.trans ?_
  rw [mem_below (by positivity), mem_below (by positivity)]
  grind

private theorem band_sub (N : ℕ) (l u : ℝ) :
    band l u N ⊆ primeBlock N l u := by
  intro p h
  obtain ⟨hp, _, _, hl, hu⟩ := band_mem.mp h
  exact mem_primeBlock.mpr ⟨hp, hl, hu⟩

private theorem residual :
    Tendsto (fun x : ℝ => primeReciprocalSum ⌊x⌋₊ - Real.log (Real.log x))
      atTop (𝓝 mertensSecondConstant) := by
  obtain ⟨C, _, hC⟩ := mertensSecond
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun x : ℝ => C / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  rw [Real.norm_eq_abs, sub_sub]
  exact hC x hx

theorem block_weight_pos {N p : ℕ} {l u : ℝ} (hp : p ∈ band l u N) :
    0 < (p : ℝ) - 1 := by
  have hp' := (band_mem.mp hp).1.one_lt
  exact sub_pos.mpr (by exact_mod_cast hp')

theorem mass_log_le {η l u : ℝ} (hη : 0 < η) (hl : η ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) :
    Real.log (u / l) ≤ 1/η := by
  have hl' := hη.trans_le hl
  have h₁ := Real.log_le_sub_one_of_pos (div_pos (hl'.trans_le hlu) hl')
  have h₂ := div_le_div₀ zero_le_one hu hη hl
  linarith only [h₁, h₂]

private theorem reciprocal_uniform {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ l u : ℝ, η ≤ l → l ≤ u →
      |(∑ p ∈ primeBlock N l u, 1 / (p : ℝ)) - Real.log (u / l)| ≤ ε := by
  have hh := (Metric.tendsto_nhds.mp residual) (ε / 2) (by positivity)
  obtain ⟨A, hA⟩ := eventually_atTop.1 hh
  have ht : Tendsto (fun N : ℕ => (N : ℝ)^η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop A, eventually_ge_atTop (2 : ℕ)]
    with N hN₀ hn l u hl hlu
  have hN : 1 < (N : ℝ) := by exact_mod_cast hn
  have hn' := zero_lt_one.trans hN
  have hl' := hη.trans_le hl
  have hu' := hl'.trans_le hlu
  have he (a : ℝ) (ha : η ≤ a) :
      |primeReciprocalSum ⌊(N : ℝ)^a⌋₊ - Real.log a - Real.log (Real.log N) -
          mertensSecondConstant| < ε / 2 := by
    have hh' := hA ((N : ℝ)^a) (hN₀.trans (Real.rpow_le_rpow_of_exponent_le hN.le ha))
    rw [Real.dist_eq, Real.log_rpow hn',
      Real.log_mul (hη.trans_le ha).ne' (Real.log_pos hN).ne', ← sub_sub] at hh'
    exact hh'
  have hsub : below ((N : ℝ)^l) ⊆ below ((N : ℝ)^u) := by
    intro p hp
    rw [mem_below (by positivity)] at hp
    rw [mem_below (by positivity)]
    exact ⟨hp.1, hp.2.trans (Real.rpow_le_rpow_of_exponent_le hN.le hlu)⟩
  have hsum : (∑ p ∈ primeBlock N l u, 1 / (p : ℝ)) =
      primeReciprocalSum ⌊(N : ℝ)^u⌋₊ - primeReciprocalSum ⌊(N : ℝ)^l⌋₊ :=
    eq_sub_of_add_eq (sum_sdiff (f := fun p : ℕ => 1 / (p : ℝ)) hsub)
  rw [hsum, Real.log_div hu'.ne' hl'.ne']
  have h₁ := abs_lt.mp (he l hl)
  have h₂ := abs_lt.mp (he u (hl.trans hlu))
  exact abs_le.mpr ⟨by linarith only [h₁.2, h₂.1], by linarith only [h₁.1, h₂.2]⟩

private theorem omitted {N : ℕ} {η l u : ℝ} (hN : 1 < (N : ℝ)) (hη : 0 < η) (hl : η ≤ l)
    (hbig : 2 ≤ (N : ℝ)^η) :
    (∑ p ∈ primeBlock N l u \ band l u N, 1 / (p : ℝ)) ≤ (1/η)/(N : ℝ)^η := by
  let E := primeBlock N l u \ band l u N
  have hn : N ≠ 0 := by exact_mod_cast (zero_lt_one.trans hN).ne'
  have hp (p) (hx : p ∈ E) : (N : ℝ)^η ≤ (p : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hN.le hl).trans
      (mem_primeBlock.mp (mem_sdiff.mp hx).1).2.1.le
  have hsub : E ⊆ N.primeFactors := by
    intro p hx
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hx
    obtain ⟨hprim, hlo, hhi⟩ := mem_primeBlock.mp h₁
    have htwo : 2 < p := by
      exact_mod_cast (hbig.trans (Real.rpow_le_rpow_of_exponent_le hN.le hl)).trans_lt hlo
    refine (Nat.mem_primeFactors_of_ne_zero hn).mpr ⟨hprim, ?_⟩
    by_contra hd
    exact h₂ (band_mem.mpr ⟨hprim, hprim.odd_of_ne_two htwo.ne', hd, hlo, hhi⟩)
  have hprod : (N : ℝ)^(η * E.card) ≤ (N : ℝ)^(1 : ℝ) := by
    rw [Real.rpow_mul_natCast (by positivity), Real.rpow_one]
    calc
      _ = ∏ _p ∈ E, (N : ℝ)^η := (prod_const _).symm
      _ ≤ ∏ p ∈ E, (p : ℝ) := Finset.prod_le_prod₀ (fun _ _ => by positivity) hp
      _ ≤ _ := by
        have hdiv : (∏ p ∈ E, p) ∣ N :=
          (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hsub).trans N.prod_primeFactors_dvd
        rw [← Nat.cast_prod]
        exact Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv)
  have hcnt : (E.card : ℝ) ≤ 1/η :=
    (le_div_iff₀ hη).mpr ((mul_comm _ _).le.trans ((Real.rpow_le_rpow_left_iff hN).mp hprod))
  calc
    _ ≤ ∑ _p ∈ E, 1 / (N : ℝ)^η :=
      sum_le_sum (fun p h => one_div_le_one_div_of_le (by positivity) (hp p h))
    _ = (E.card : ℝ) / (N : ℝ)^η := by rw [sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ _ := div_le_div_of_nonneg_right hcnt (by positivity)

private theorem inflated {N : ℕ} {η l u : ℝ} (hN : 1 < (N : ℝ)) (hl : η ≤ l) :
    (∑ p ∈ band l u N, 1 / ((p : ℝ) - 1)) ≤
      (1 + 2 / (N : ℝ)^η) * ∑ p ∈ primeBlock N l u, 1 / (p : ℝ) := by
  have hsub : band l u N ⊆ primeBlock N l u := band_sub N l u
  have hN' := zero_lt_one.trans hN
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 1 / (p : ℝ))
      hsub (fun _ _ _ => by positivity)) (by positivity : 0 ≤ 1 + 2 / (N : ℝ)^η))
  rw [mul_sum]
  refine sum_le_sum ?_
  intro p hp
  have h₂ : 2 ≤ (p : ℝ) := by exact_mod_cast (band_mem.mp hp).1.two_le
  have hq : 0 < (p : ℝ) - 1 := by linarith
  have h₃ : (N : ℝ)^η ≤ (p : ℝ) := (Real.rpow_le_rpow_of_exponent_le hN.le hl).trans
    (band_mem.mp hp).2.2.2.1.le
  have h₄ : 1 / ((p : ℝ)-1) ≤ 2 / (N : ℝ)^η := by
    rw [div_le_div_iff₀ hq (by positivity)]
    linarith
  have hp' : 0 < (p : ℝ) := by linarith
  calc
    _ = (1 + 1/((p : ℝ)-1)) * (1/(p : ℝ)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [h₄]) (by positivity)

theorem mass_uniform {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ l u : ℝ, η ≤ l → l ≤ u → u ≤ 1 →
      |(∑ p ∈ band l u N, 1 / ((p : ℝ) - 1)) - Real.log (u / l)| ≤ ε := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ)^η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun N : ℕ => (1/η) / (N : ℝ)^η) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have h₂ : Tendsto (fun N : ℕ => 2 * (1/η + ε/2) / (N : ℝ)^η) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  filter_upwards [h₁.eventually_lt_const (half_pos hε), h₂.eventually_lt_const (half_pos hε),
    reciprocal_uniform hη (half_pos hε), eventually_ge_atTop (2 : ℕ), ht.eventually_ge_atTop 2]
    with N hlow hupp hz hn hbig l u hl hlu hu
  have hN : 1 < (N : ℝ) := by exact_mod_cast hn
  have hsum := abs_le.mp (hz l u hl hlu)
  apply abs_le.mpr
  constructor
  · have hm := (omitted (u := u) hN hη hl hbig).trans hlow.le
    have hsub : band l u N ⊆ primeBlock N l u := band_sub N l u
    have he := sum_sdiff (f := fun p : ℕ => 1/(p : ℝ)) hsub
    have hw : (∑ p ∈ band l u N, 1/(p : ℝ)) ≤ ∑ p ∈ band l u N, 1 / ((p : ℝ) - 1) :=
      sum_le_sum (fun p hp => one_div_le_one_div_of_le (block_weight_pos hp) (by linarith))
    linarith only [hm, he, hw, hsum.1]
  · have hm := mass_log_le hη hl hlu hu
    have hs := inflated (u := u) hN hl
    have hcap := mul_le_mul_of_nonneg_left
      (show (∑ p ∈ primeBlock N l u, 1/(p : ℝ)) ≤ 1/η + ε/2 by linarith only [hm, hsum.2])
      (by positivity : 0 ≤ 2/(N : ℝ)^η)
    rw [← div_mul_eq_mul_div] at hupp
    rw [add_mul, one_mul] at hs
    linarith only [hcap, hupp, hs, hsum.2]

theorem band_tendsto {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u) (hu : u ≤ 1) :
    Tendsto (fun N : ℕ => ∑ p ∈ WangSieve.band l u N, 1 / ((p : ℝ)-1))
      atTop (𝓝 (Real.log u - Real.log l)) := by
  rw [← Real.log_div (hl.trans_le hlu).ne' hl.ne']
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [mass_uniform hl (half_pos hε)] with N h
  rw [Real.dist_eq]
  exact (h l u le_rfl hlu hu).trans_lt (half_lt_self hε)

end WuChen.Ideal
end

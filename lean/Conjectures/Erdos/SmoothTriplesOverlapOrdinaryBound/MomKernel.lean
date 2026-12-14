import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomMomentDefs

namespace OrdinaryPairInput
open Finset Filter Topology Real

private lemma via_error {f g e : ℝ → ℝ} {l : ℝ} (hg : Tendsto g atTop (𝓝 l))
    (he : Tendsto e atTop (𝓝 0)) (h : ∀ᶠ x in atTop, |f x - g x| ≤ e x) :
    Tendsto f atTop (𝓝 l) := by
  have hl := hg.sub he
  have hu := hg.add he
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [h] with x hx
    linarith [(abs_le.mp hx).1]
  · filter_upwards [h] with x hx
    linarith [(abs_le.mp hx).2]

theorem moment_limit (moment_est : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
    |moment k Y - (Real.log Y)^k / k| ≤ C * (1 + Real.log Y)^(k-1)) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun X => moment k X / (Real.log X)^k) atTop (𝓝 (1/(k:ℝ))) := by
  obtain ⟨C,hC,h⟩ := moment_est k hk
  refine via_error tendsto_const_nhds
    ((tendsto_const_nhds (x := C * 2^(k-1))).div_atTop tendsto_log_atTop) ?_
  filter_upwards [eventually_ge_atTop (1:ℝ), tendsto_log_atTop.eventually
    (eventually_ge_atTop (1:ℝ))] with X hx hl
  have hl' : 0 < log X := by linarith
  have hkp : 0 < (k:ℝ) := by positivity
  change |moment k X / log X ^ k - 1/(k:ℝ)| ≤ C * 2^(k-1) / log X
  rw [show moment k X / log X ^ k - 1/(k:ℝ) =
    (moment k X - log X ^ k / k) / log X ^ k by field_simp, abs_div,
    abs_of_pos (by positivity : 0 < log X ^ k)]
  refine (div_le_div_of_nonneg_right (h X hx) (by positivity)).trans ?_
  calc
    _ ≤ C * (2 * log X)^(k-1) / log X ^ k := by gcongr; linarith
    _ = _ := by
      rw [mul_pow, show log X ^ k = log X ^ (k-1) * log X by
        rw [← pow_succ, Nat.sub_add_cancel hk]]
      field_simp

private noncomputable def mainTerm (X : ℝ) : ℝ :=
  (moment 2 X / (log X)^2 - 2 * (moment 3 X / (log X)^3) + moment 4 X / (log X)^4) / 2

private theorem expand_main (X : ℝ) (hx : 0 < X) (hl : 0 < log X) :
    mainTerm X = ∑ p ∈ primes X, ((u X p)^2 / p) *
      ((log (X/p))^2 / 2 / (log X)^2) := by
  unfold mainTerm moment
  simp only [sum_div, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hpr,hp⟩ := mem_filter.mp hp
  have hpp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [log_div hx.ne' hpp.ne', u]
  field_simp
  ring

private lemma kernel_error (C : ℝ) (hC : 0 < C)
    (h : ∀ Y : ℝ, 1 ≤ Y → |moment 2 Y - (log Y)^2 / 2| ≤ C * (1 + log Y))
    (X : ℝ) (hx : 1 ≤ X) (hl : 1 ≤ log X) :
    |kernel X - mainTerm X| ≤ 2*C / log X * (moment 2 X / (log X)^2) := by
  have hl' : 0 < log X := by linarith
  rw [kernel, expand_main X (by linarith) hl', ← sum_sub_distrib, moment, sum_div, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro p hp
  obtain ⟨hpr,hp⟩ := mem_filter.mp hp
  have hpp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  have hpx := (Nat.cast_le.mpr (mem_Icc.mp hpr).2).trans (Nat.floor_le (by linarith : 0 ≤ X))
  have h1 := (one_le_div hpp).mpr hpx
  have h2 := log_le_log (by linarith : 0 < X / p) (div_le_self (by linarith : 0 ≤ X) hp1)
  rw [← mul_sub, ← sub_div, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (u X p)^2 / p), abs_div,
    abs_of_pos (by positivity : 0 < log X ^ 2)]
  have he : |moment 2 (X / p) - log (X / p)^2 / 2| ≤ C*(2*log X) :=
    (h _ h1).trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he (sq_nonneg _))
    (by positivity : 0 ≤ (u X p)^2 / p)).trans ?_
  exact le_of_eq (by unfold u; field_simp)

theorem kernel_limit (moment_est : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
    |moment k Y - (Real.log Y)^k / k| ≤ C * (1 + Real.log Y)^(k-1)) :
    Tendsto kernel atTop (𝓝 (1/24)) := by
  have h2 := moment_limit moment_est 2 (by decide)
  have h3 := moment_limit moment_est 3 (by decide)
  have h4 := moment_limit moment_est 4 (by decide)
  have hm : Tendsto mainTerm atTop (𝓝 (1/24)) := by
    have h := ((h2.sub (h3.const_mul 2)).add h4).div_const 2
    norm_num at h
    exact h
  obtain ⟨C,hC,h⟩ := moment_est 2 (by decide)
  norm_num at h
  have he := ((tendsto_const_nhds (x := 2*C)).div_atTop tendsto_log_atTop).mul h2
  rw [zero_mul] at he
  refine via_error hm he ?_
  filter_upwards [eventually_ge_atTop (1:ℝ), tendsto_log_atTop.eventually
    (eventually_ge_atTop (1:ℝ))] with X hx hl
  exact kernel_error C hC h X hx hl

end OrdinaryPairInput

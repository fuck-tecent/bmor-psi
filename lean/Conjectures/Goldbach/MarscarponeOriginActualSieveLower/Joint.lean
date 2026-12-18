import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.VariableEvaluation
import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.BaseWindow


namespace OriginSieve
open Finset Filter
open BuchstabSwitching ChenCore BjsBridge ChenMertens SieveDirect
open scoped Classical

noncomputable section


def Uniform (P : ℕ → ℕ → Prop) : Prop :=
  ∀ᶠ N : ℕ in atTop, Even N → ∀ T : ℕ, 8 ≤ T → 2*T ≤ N →
    (N : ℝ) ^ (697/800 : ℝ) ≤ (2 : ℝ)*T → P N T

def carrier (N T : ℕ) := (win T).filter fun p => triples N (N-p)
def Switched := Uniform fun N T =>
  count (pool N T) (triples N) ≤ 249/100 * U N T

lemma sift_bound (N T : ℕ) (hn : 2*T ≤ N) (ht : (N : ℝ) ^ VariableSieve.αg ≤ (T : ℝ)) :
    count (pool N T) (triples N) ≤
    sieveCount (carrier N T) (fun _ => 1) (siftPrimes N 1 ((N : ℝ) ^ VariableSieve.αg)) := by
  rw [transfer N T hn,sieveCount,sum_const,nsmul_eq_mul,mul_one]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hw,hprime,htr⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hw,htr⟩,?_⟩
  intro q hq hd
  have hlt := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hq).1)
  have hqT : q < T := by exact_mod_cast hlt.trans_le ht
  have ht' : T < p := (mem_Ioc.mp hw).1
  rcases (Nat.dvd_prime hprime).mp hd with h1 | h1
  · exact (mem_filter.mp hq).2.1.ne_one h1
  · exact (hqT.trans ht').ne h1

def theta (N T : ℕ) := 2129/5000 * Real.log T / Real.log N
def rawMass (N T : ℕ) : ℝ := (carrier N T).card
def remSum (N T : ℕ) := VariableSieve.gRemSum (theta N T) (carrier N T) (rawMass N T) N 1

lemma cutoff_large : ∀ᶠ N : ℕ in atTop,
    2 * (N:ℝ)^(1/2:ℝ) ≤ (N:ℝ)^(697/800:ℝ) := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 297/800)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 2,eventually_ge_atTop 1] with N h hN
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  calc
    _ ≤ (N : ℝ)^(297/800:ℝ) * (N:ℝ)^(1/2:ℝ) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [← Real.rpow_add hp]; norm_num

lemma upper_raw : Uniform fun N T =>
    count (pool N T) (triples N) ≤
    (4 / theta N T + 1/10000) * VariableSieve.scale N (rawMass N T) + remSum N T := by
  obtain ⟨n,hn,h⟩ := VariableSieve.greaves_sieve_eval false (by norm_num : (0:ℝ) < 1/10000)
  unfold Uniform
  filter_upwards [cutoff_large,eventually_ge_atTop n] with N hbig hN
  intro he T ht hnT hT
  have h1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hp := Real.log_pos h1
  have h2 : (N:ℝ)^(1/2:ℝ) ≤ T := by linarith
  have hl := Real.log_le_log (by positivity : (0:ℝ) < (N:ℝ)^(1/2:ℝ)) h2
  rw [Real.log_rpow (by linarith : (0 : ℝ) < N)] at hl
  have hu := Real.log_le_log (by positivity : (0:ℝ) < T)
    (show (T:ℝ) ≤ N by exact_mod_cast (show T ≤ N by omega))
  have hr : 1/5 ≤ theta N T := by unfold theta; rw [le_div_iff₀ hp]; linarith
  have hr' : theta N T ≤ 1/2 := by unfold theta; rw [div_le_iff₀ hp]; linarith
  have hh := h (theta N T) (by linarith) N 1 (carrier N T) (rawMass N T)
    (by unfold rawMass; positivity) (by simp) hN he le_rfl (by simp)
    (fun p hq => (mem_filter.mp hq).2.1.not_dvd_one)
    (by simp [VariableSieve.αg]; linarith) (by simp)
  have hk : VariableSieve.gKernel false (theta N T) = 4 / theta N T := by
    unfold VariableSieve.gKernel
    rw [ite_eq_right (by decide : ¬ false = true),u_F_on_zero_three]
    · ring
    · unfold VariableSieve.αg; linarith
    · unfold VariableSieve.αg; linarith
  refine (sift_bound N T hnT ((Real.rpow_le_rpow_of_exponent_le h1.le
    (by unfold VariableSieve.αg; norm_num : VariableSieve.αg ≤ 1/2)).trans h2)).trans ?_
  simpa [remSum,hk] using hh

def MassBound := Uniform fun N T =>
  rawMass N T ≤ (53/100) * ((5*T/4-T : ℕ) : ℝ) / Real.log N
def Distribution := Uniform fun N T => remSum N T ≤ U N T / 5000

lemma main_upper (N T : ℕ) (ht : 8 ≤ T) (hn : 2*T ≤ N)
    (hm : rawMass N T ≤ (53/100) * ((5*T/4-T : ℕ) : ℝ) / Real.log N) :
    (4 / theta N T + 1/10000) * VariableSieve.scale N (rawMass N T) ≤
    24898/10000 * U N T := by
  have htn : (T : ℝ) ≤ N := by exact_mod_cast (show T ≤ N by omega)
  have ht1 : (1 : ℝ) < T := by exact_mod_cast (show 1 < T by omega)
  have hl := Real.log_pos ht1
  have hn' := Real.log_pos (ht1.trans_le htn)
  have hle := Real.log_le_log (by positivity) htn
  have hc := (singularFactor_pos N 1).le
  have hq : 4 / theta N T + 1/10000 ≤ 9395/1000 * Real.log N / Real.log T := by
    unfold theta
    field_simp
    linarith
  unfold VariableSieve.scale U
  refine (mul_le_mul hq (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm hc)
    hn'.le) (by unfold rawMass; positivity) (by positivity)).trans ?_
  field_simp
  nlinarith [mul_nonneg hc (Nat.cast_nonneg (α := ℝ) (5*T/4-T))]

theorem switched_of_distribution (hm : MassBound) (hd : Distribution) : Switched := by
  unfold MassBound Uniform at hm
  unfold Distribution Uniform at hd
  have hu := upper_raw
  unfold Uniform at hu
  unfold Switched Uniform
  filter_upwards [hm,hd,hu] with N h1 h2 h3
  intro he T ht hn hh
  linarith only [main_upper N T ht hn (h1 he T ht hn hh),h2 he T ht hn hh,h3 he T ht hn hh]
end
end OriginSieve

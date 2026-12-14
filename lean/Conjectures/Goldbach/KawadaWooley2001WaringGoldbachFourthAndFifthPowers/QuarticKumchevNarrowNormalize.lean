import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevPointwise

namespace KawadaWooley.QuarticKumchev
open Filter
noncomputable section

/-- Nat.log factors from dissection are ordinary logarithms of the block
length, even on a truncated endpoint. -/
theorem binary_count_le {B : ℕ} {P : ℝ} (hp : 1≤P) (hb : (B:ℝ)≤2*P) :
    ((Nat.log 2 B+2:ℕ):ℝ)≤2*(1+Real.log (2*P)) := by
  by_cases hz : B=0
  · subst B;simp only [Nat.log_zero_right,zero_add,Nat.cast_ofNat]
    linarith only [Real.log_nonneg (by linarith : 1≤2*P)]
  have hpB := Nat.cast_pos (α:=ℝ).mpr (Nat.pos_of_ne_zero hz)
  have h := Real.natLog_le_logb B 2
  simp only [Nat.cast_ofNat,Real.logb] at h
  have h₁ := (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp h
  have hh := mul_le_mul_of_nonneg_left (show (1/2:ℝ)≤Real.log 2 by linarith only [Real.log_two_gt_d9])
    (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 B))
  push_cast;linarith only [hh,h₁,Real.log_le_log hpB hb]

/-- Preserve all log losses on the rational term, spending just the available
1/24 of slack on the independent P^(11/12) error. -/
theorem normalize_narrow {δ K : ℝ} (hδ : 0≤δ) (hK : 0≤K) (k : ℕ) :
    ∀ᶠ P : ℝ in atTop,∀ q H : ℝ,0≤q → q≤P →
      K*q^δ*(1+Real.log (2*P))^k*(P^(11/12:ℝ)+P/Real.sqrt H) ≤
        (K*3^k)*(P^(23/24+δ)+(q^δ)*P*(Real.log P)^(k:ℝ)/Real.sqrt H) := by
  have he := (isLittleO_log_rpow_rpow_atTop (k:ℝ) (by norm_num : (0:ℝ)<1/24)).bound zero_lt_one
  filter_upwards [he,eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1] with P hE hp hlog
  intro q H hq hqP
  have hp₀ := zero_lt_one.trans hp
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hlog) _),
    abs_of_nonneg (Real.rpow_nonneg hp₀.le _),one_mul,Real.rpow_natCast,abs_of_nonneg (pow_nonneg (zero_le_one.trans hlog) k)] at hE
  have h₀ : 0≤1+Real.log (2*P) := by linarith only [Real.log_nonneg (by linarith : 1≤2*P)]
  have hL : (1+Real.log (2*P))^k≤3^k*(Real.log P)^k := by
    rw [←mul_pow]
    apply pow_le_pow_left₀ h₀
    rw [Real.log_mul (by norm_num) hp₀.ne']
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),hlog]
  have he₁ := mul_le_mul (Real.rpow_le_rpow hq hqP hδ) hE (pow_nonneg (zero_le_one.trans hlog) _) (Real.rpow_nonneg hp₀.le δ)
  have he₂ : q^δ*(Real.log P)^k*P^(11/12:ℝ)≤P^(23/24+δ) := by
    apply (mul_le_mul_of_nonneg_right he₁ (Real.rpow_nonneg hp₀.le _)).trans_eq
    rw [←Real.rpow_add hp₀,←Real.rpow_add hp₀];congr 1;ring
  have hr : 0≤P^(11/12:ℝ)+P/Real.sqrt H := by positivity
  calc _ ≤ K*q^δ*(3^k*(Real.log P)^k)*(P^(11/12:ℝ)+P/Real.sqrt H) := by gcongr
       _ = (K*3^k)*(q^δ*(Real.log P)^k*P^(11/12:ℝ)+q^δ*P*(Real.log P)^k/Real.sqrt H) := by ring
       _ ≤ _ := by rw [Real.rpow_natCast];gcongr

end
end KawadaWooley.QuarticKumchev

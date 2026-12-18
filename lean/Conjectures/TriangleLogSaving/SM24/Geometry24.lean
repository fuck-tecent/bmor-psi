import Conjectures.TriangleLogSaving.SM24.Spec

open Filter Real Finset

namespace Mesh24

def Fits (K : ℕ) (u : ℝ) : Prop := ⌊√(u/(2*Real.pi))⌋₊ = K

private theorem between {K : ℕ} {u : ℝ} (hK : 1000 ≤ K) (hu : 0 < u) (hf : Fits K u) :
    4*(K:ℝ)^2 ≤ u ∧ u ≤ 9*(K:ℝ)^2 := by
  have hk : 1000 ≤ (K:ℝ) := by exact_mod_cast hK
  have h₁ : (K:ℝ) ≤ √(u/(2*Real.pi)) := by
    rw [← show ⌊√(u/(2*Real.pi))⌋₊ = K from hf]
    exact Nat.floor_le (by positivity)
  have h₂ : √(u/(2*Real.pi)) < (K:ℝ)+1 := by
    rw [← show ⌊√(u/(2*Real.pi))⌋₊ = K from hf]
    exact Nat.lt_floor_add_one _
  have hu' := sq_sqrt (show 0 ≤ u/(2*Real.pi) by positivity)
  have low : (K:ℝ)^2 ≤ u/(2*Real.pi) :=
    (sq_le_sq₀ (by positivity) (by positivity)).mpr h₁ |>.trans_eq hu'
  have up : u/(2*Real.pi) ≤ ((K:ℝ)+1)^2 :=
    hu'.symm.trans_le ((sq_le_sq₀ (by positivity) (by positivity)).mpr h₂.le)
  rw [le_div_iff₀ (by positivity)] at low
  rw [div_le_iff₀ (by positivity)] at up
  constructor
  · linarith only [low, mul_le_mul_of_nonneg_right Real.two_le_pi (sq_nonneg (K:ℝ))]
  · have hh := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (sq_nonneg ((K:ℝ)+1))
    nlinarith only [hh,up,hk,mul_nonneg (show 0 ≤ (K:ℝ)-1000 by linarith) (show 0 ≤ (K:ℝ) by positivity)]

theorem coord {K : ℕ} {u q : ℝ} (hK : 1000 ≤ K) (hq : log K = q^16)
    (hu : 0 < u) (hf : Fits K u) :
    100 ≤ u ∧ 2*q^16 ≤ log u ∧ log u ≤ 2*q^16+5 := by
  obtain ⟨h₁,h₂⟩ := between hK hu hf
  have hk : 1000 ≤ (K:ℝ) := by exact_mod_cast hK
  have hp : 0 < (K:ℝ) := by linarith
  have hbig : (100:ℝ) ≤ (K:ℝ)^2 := by nlinarith
  have hl := log_le_log (show 0 < (K:ℝ)^2 by positivity) (show (K:ℝ)^2 ≤ u by linarith)
  have hh := log_le_log hu (show u ≤ (2:ℝ)^5 * (K:ℝ)^2 by linarith)
  rw [log_mul (by norm_num) (by positivity), log_pow, log_pow, hq] at hh
  rw [log_pow,hq] at hl
  norm_num at hl hh
  exact ⟨by linarith, by linarith, by linarith [log_two_lt_d9]⟩

theorem scale_a {K : ℕ} {u : ℝ} (hK : 1000 ≤ K) (hu : 0 < u) (hf : Fits K u) :
    4 ≤ 2*√u / K ∧ 2*√u / K ≤ 6 := by
  obtain ⟨h₁,h₂⟩ := between hK hu hf
  have hp : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  have hs := sq_sqrt hu.le
  have hr := sqrt_nonneg u
  constructor <;> nlinarith

theorem centers {K : ℕ} {t l a : ℝ} (hK : 1000 ≤ K)
    (ha : 4 ≤ a) (hla : a = l/K) (j : ℕ) (hj : j ∈ Icc 1 (K-2)) :
    t+a+2 ≤ t+((j:ℝ)+1/2)*a ∧ t+((j:ℝ)+1/2)*a+a+2 ≤ t+l := by
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  have hjl : 1 ≤ (j:ℝ) := by exact_mod_cast hj₁
  have hjr : (j:ℝ)+2 ≤ (K:ℝ) := by exact_mod_cast (show j+2 ≤ K by omega)
  have he : a*K = l := (eq_div_iff (by exact_mod_cast (show K ≠ 0 by omega))).mp hla
  constructor <;> nlinarith

theorem q_parameter :
    ∀ᶠ K : ℕ in atTop, 1000 ≤ K ∧ 10000 ≤ (log K)^(1/16:ℝ) ∧
      log K = ((log K)^(1/16:ℝ))^16 := by
  have hg := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := (tendsto_rpow_atTop (show (0:ℝ) < 1/16 by norm_num)).comp hg
  filter_upwards [eventually_ge_atTop 1000, hh.eventually (eventually_ge_atTop (10000:ℝ))]
    with K hK hk
  refine ⟨hK,hk,?_⟩
  have hp : 0 ≤ log K := log_nonneg (by exact_mod_cast (show 1 ≤ K by omega))
  rw [← Real.rpow_mul_natCast hp]
  norm_num

end Mesh24

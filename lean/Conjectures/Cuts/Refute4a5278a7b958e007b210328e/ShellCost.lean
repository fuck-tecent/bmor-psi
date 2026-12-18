import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.ShellBounds
open MeasureTheory Set Filter
noncomputable section
namespace Shift18.Shell

private theorem restrict_length {N K : ℕ} {δ : ℝ} (hd : δ ≤ 1) (hNK : N ≤ K)
    {f : ℝ → ℝ} (hf : Continuous f) (hp : ∀ x, 0 ≤ f x) :
    (∫ x in Icc (N:ℝ) (N+δ*N), f x) ≤ ∫ x in Icc (N:ℝ) (N+K), f x := by
  have hsub : δ * N ≤ (K:ℝ) :=
    (mul_le_of_le_one_left (Nat.cast_nonneg N) hd).trans (by exact_mod_cast hNK)
  exact setIntegral_mono_set hf.integrableOn_Icc (.of_forall hp)
    (.of_forall fun _ hx => ⟨hx.1, hx.2.trans (by linarith)⟩)

theorem base_cost : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (δ : ℝ), 100 ≤ N → δ ≤ 1 →
    (∫ x in Icc (N:ℝ) (N+δ*N), pressure N x 0 / (q N)^104) ≤ C*N/q N := by
  obtain ⟨C,hC,h⟩ := pressure_mean
  refine ⟨C,hC,?_⟩
  intro N δ hN hd
  have hQ : 1 ≤ q N := Real.one_le_rpow (mass_log hN) (by norm_num)
  have hp : 0 < q N := by linarith
  have hL := mass_log hN
  have hb := (restrict_length hd (le_refl N)
    (pressure_cont N 0) (fun x => pressure_nonneg N x 0)).trans
    (h N N 0 hN (by simp; positivity))
  rw [integral_div]
  refine (div_le_div_of_nonneg_right hb (by positivity : 0 ≤ (q N)^104)).trans ?_
  rw [← q_power hN, div_le_div_iff₀ (by positivity) hp, mul_assoc, ← pow_succ]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ (by norm_num)) (by positivity)

theorem step_cost : ∃ C : ℝ, 0 < C ∧ ∀ (N K : ℕ) (δ L ω : ℝ), 100 ≤ N →
    0 < δ → δ ≤ 1 → N ≤ K → Real.log K ≤ L → 11/10*Real.log K ≤ ω →
    (∫ s in Icc (N:ℝ) (N+δ*N), (low K L s / (q N)^10 +
       (q N)^160 * block K ω (q N) s)) ≤ C*K/q N := by
  obtain ⟨C,hC,h⟩ := strip_mean
  obtain ⟨D,hD,h'⟩ := high_mean
  refine ⟨C+3*D, by positivity, ?_⟩
  intro N K δ L ω hN hd hd' hNK hL hw
  have hK := hN.trans hNK
  have hQ : 1 ≤ q N := Real.one_le_rpow (mass_log hN) (by norm_num)
  have hp : 0 < q N := by linarith
  have hkl : 0 < Real.log K := by linarith [mass_log hK]
  have hi := low_cont K (hkl.trans_le hL)
  have hj := block_cont hp K ω
  have hs := h K N L hK hL
  rw [neg_div] at hs
  have hb := (restrict_length hd' hNK hi
    (fun x => integral_nonneg (fun v => pressure_nonneg K x v))).trans hs
  have ht := bound_block hd hd' hp hNK (K := K) (ω := ω) (fun u => h' K u ω hK hw)
  have hQ2 : (q N)^200 ≤ (Real.log K)^2 := by
    rw [show (200:ℕ) = 100*2 by norm_num, pow_mul, q_power hN]
    have hn : 0 < (N:ℝ) := by positivity
    gcongr
  have hi' : IntegrableOn (fun x => low K L x / (q N)^10) (Icc (N:ℝ) (N+δ*N)) :=
    (hi.div_const _).integrableOn_Icc
  have hj' : IntegrableOn (fun x => (q N)^160 * block K ω (q N) x) (Icc (N:ℝ) (N+δ*N)) :=
    (continuous_const.mul hj).integrableOn_Icc
  rw [integral_add hi' hj', integral_div, integral_const_mul, add_mul, add_div]
  apply add_le_add
  · exact (div_le_div_of_nonneg_right hb (by positivity : 0 ≤ (q N)^10)).trans
      (div_le_div_of_nonneg_left (by positivity) hp (le_self_pow₀ hQ (by decide)))
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (q N)^160)).trans ?_
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hp]
  calc
    _ ≤ q N^160 * (3*q N * (D*(K:ℝ))) * q N := by
      gcongr
      linarith
    _ = 3*D*K*(q N)^162 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ hQ (show 162 ≤ 200 by decide)).trans hQ2) (by positivity)

end Shift18.Shell

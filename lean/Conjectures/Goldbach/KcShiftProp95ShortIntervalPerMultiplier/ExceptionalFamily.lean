import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Exceptional
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Cells.G3Struct
namespace KcShift95.Exceptional
open Finset MeasureTheory Classical KcSec10.Cells
noncomputable section
theorem lemma1016_family {H k : ℕ} (Nr : ℝ) {lam : ℕ → ℝ} {B θ₂ : ℝ}
    (hF : KcThm26.Family H k lam B θ₂) (hB : 2 ≤ B) (hθ₂ : θ₂ < 1 / 2)
    (hL20 : Real.exp 20 ≤ Real.log (H : ℝ)) (hk : 1 ≤ k) (T : ℕ → ℝ × ℝ) (Y D : ℕ)
    (d₁ γ₀ X ι : ℝ) (hd₁ : 0 ≤ d₁) (hγ₀ : 0 ≤ γ₀) (hι : 0 ≤ ι) (hD : 1 ≤ D) (c : ℕ)
    (hc : IsLabel H k lam ⌊Real.log (H : ℝ) ^ ι⌋₊ c) :
    volume.real (Set.Icc (0 : ℝ) 1 ∩ {ρ | ¬ Born.G3 H Nr k lam T Y D d₁ γ₀ X c ρ}) ≤
      2 ^ (k + 9) * Real.log (H : ℝ) ^ ((k : ℝ) * ι + 10 * K0of d₁ + γ₀ + 3 - B) := by
  set L := Real.log (H : ℝ)
  have hL : 1 ≤ L := by have := Real.add_one_le_exp (20 : ℝ); linarith
  have hL0 : 0 < L := by linarith
  set K := K0of d₁
  have hK : 0 ≤ K := by simp only [K, K0of]; linarith
  have hΔ : 0 ≤ 30 * L ^ (-B) := by positivity
  have hmax : ∀ a ∈ KcThm26.AY H k lam Y, KcThm114.varpi H k lam a ≤ 30 * L ^ (-B) :=
    fun a ha => varpi_le hF hB hθ₂ hL20 hk (Finset.mem_filter.mp ha).2
  have hgen := lemma1016_measure_gen H Nr k lam T Y D d₁ γ₀ X c hD hL _ hΔ hmax
    (sum_varpi_AY_le_one hF hB hθ₂ hL20 Y)
  refine hgen.trans ?_
  have hcard : ((G3divs H k lam Y D c).card : ℝ) ≤ 2 ^ k * L ^ ((k : ℝ) * ι) := by
    have h1 := card_G3divs_le (adm_of_family hF hB hL20) Y D _ c hc
    have h2 : ((G3divs H k lam Y D c).card : ℝ) ≤ (((⌊L ^ ι⌋₊ + 1) ^ k : ℕ) : ℝ) := by
      exact_mod_cast h1
    exact h2.trans (floor_succ_pow_le L ι hL hι k)
  set δ := deltaX H d₁ γ₀
  have hδ : 0 < δ := Real.rpow_pos_of_pos hL0 _
  have hδL : δ * L ^ (4 * K + γ₀ + 3) = 1 := by
    simp only [δ, deltaX]
    rw [← Real.rpow_add hL0]
    have : -4 * K0of d₁ - γ₀ - 3 + (4 * K + γ₀ + 3) = 0 := by simp only [K]; ring
    rw [this, Real.rpow_zero]
  have hδ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith)
  have h8 : 8 / δ + 1 ≤ 9 * L ^ (4 * K + γ₀ + 3) := by
    have hinv : 1 / δ = L ^ (4 * K + γ₀ + 3) := by
      rw [div_eq_iff hδ.ne', mul_comm, hδL]
    have h1 : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
    calc 8 / δ + 1 ≤ 8 / δ + 1 / δ := by linarith
      _ = 9 * (1 / δ) := by ring
      _ = _ := by rw [hinv]
  have hε : (L ^ (-(2 * K))) ^ 2 * L ^ (4 * K) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
    have : -(2 * K) * ((2 : ℕ) : ℝ) + 4 * K = 0 := by push_cast; ring
    rw [this, Real.rpow_zero]
  have hεpos : 0 < (L ^ (-(2 * K))) ^ 2 := by positivity
  have hdiv : 30 * L ^ (-B) / (L ^ (-(2 * K))) ^ 2 = 30 * L ^ (-B) * L ^ (4 * K) := by
    rw [div_eq_iff hεpos.ne']
    calc 30 * L ^ (-B) = 30 * L ^ (-B) * ((L ^ (-(2 * K))) ^ 2 * L ^ (4 * K)) := by
          rw [hε, mul_one]
      _ = _ := by ring
  have hexp : L ^ ((k : ℝ) * ι) * L ^ (2 * K) * L ^ (4 * K + γ₀ + 3) * L ^ (-B) * L ^ (4 * K) =
      L ^ ((k : ℝ) * ι + 10 * K + γ₀ + 3 - B) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    congr 1; ring
  rw [hdiv]
  calc ((G3divs H k lam Y D c).card : ℝ) * L ^ (2 * K) * (8 / δ + 1) *
        (30 * L ^ (-B) * L ^ (4 * K))
      ≤ (2 ^ k * L ^ ((k : ℝ) * ι)) * L ^ (2 * K) * (9 * L ^ (4 * K + γ₀ + 3)) *
          (30 * L ^ (-B) * L ^ (4 * K)) := by
        gcongr
    _ = 270 * 2 ^ k * (L ^ ((k : ℝ) * ι) * L ^ (2 * K) * L ^ (4 * K + γ₀ + 3) * L ^ (-B) *
          L ^ (4 * K)) := by ring
    _ ≤ 2 ^ (k + 9) * L ^ ((k : ℝ) * ι + 10 * K + γ₀ + 3 - B) := by
        rw [hexp, pow_add]
        have : (0 : ℝ) ≤ 2 ^ k * L ^ ((k : ℝ) * ι + 10 * K + γ₀ + 3 - B) := by positivity
        nlinarith

end
end KcShift95.Exceptional

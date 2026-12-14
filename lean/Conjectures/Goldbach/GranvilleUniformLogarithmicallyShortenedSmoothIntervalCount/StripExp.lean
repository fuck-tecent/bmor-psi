import Conjectures.Goldbach.DivisorApSelbergHooleyPointwise.ExpSums

namespace Slim

open Finset

private theorem strip_exp_budget {N Y r k a : ℝ} (hN : 0 < N) (hNY : N ≤ Y)
    (hr : 1 ≤ r) (hk : 1 ≤ k) (ha : 0 < a)
    (hlo : Y ≤ a*r) (hhi : a*r ≤ 2*Y) (hkY : k*N^2 ≤ Y^2) :
    let lam := k * N ^ 2 / r / (4 * a ^ 3)
    8 * a * Real.sqrt lam + (Real.sqrt lam)⁻¹ ≤ 10 * Y * Real.sqrt Y / N := by
  have hY : 0 < Y := hN.trans_le hNY
  have hr0 : 0 < r := by linarith
  have hk0 : 0 < k := by linarith
  intro lam
  have hl : 0 < lam := by unfold lam; positivity
  have hfirst : 8 * a * Real.sqrt lam ≤ 4 * Real.sqrt Y := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hl.le, mul_pow 4, Real.sq_sqrt hY.le]
    calc
      _ = 16 * (k*N^2) / (a*r) := by unfold lam; field_simp; ring
      _ ≤ 16 * Y^2 / Y := by gcongr
      _ = _ := by field_simp; ring
  have hsecond : (Real.sqrt lam)⁻¹ ≤ 6 * Y * Real.sqrt Y / N := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [inv_pow, Real.sq_sqrt hl.le, div_pow, mul_pow, Real.sq_sqrt hY.le]
    have hkr : 1 ≤ k*r^2 := one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ hr)
    calc
      _ = 4 * (a*r)^3 / (N^2 * (k*r^2)) := by unfold lam; field_simp
      _ ≤ 4 * (2*Y)^3 / (N^2 * 1) := by gcongr
      _ ≤ _ := by
        rw [mul_one]
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith [show 0 ≤ Y^3 by positivity]
  have hscale : 4 * Real.sqrt Y ≤ 4 * Y * Real.sqrt Y / N := by
    rw [le_div_iff₀ hN]
    calc
      _ = 4 * N * Real.sqrt Y := by ring
      _ ≤ _ := by gcongr
  exact (add_le_add (hfirst.trans hscale) hsecond).trans_eq (by ring)

/-- The reciprocal phase bound uses the public reciprocal-linear second derivative
estimate of DivisorApSelbergHooley with zero linear coefficient. -/
theorem strip_exp : ∃ C : ℝ, 0 < C ∧ ∀ (N Y : ℝ) (r k : ℕ),
    0 < N → N ≤ Y → 0 < r → (r:ℝ) ≤ Y → 0 < k → (k:ℝ)*N^2 ≤ Y^2 →
    ‖∑ j ∈ Finset.Ioc ⌈Y/(r:ℝ)⌉₊ ⌊2*Y/(r:ℝ)⌋₊,
      Complex.exp (((2*Real.pi*((k:ℝ)*(N^2/((r:ℝ)*(j:ℝ)))):ℝ):ℂ)*Complex.I)‖ ≤
      C * Y * Real.sqrt Y / N := by
  obtain ⟨C,hC,hv⟩ := DivisorApSelbergHooley.vdc_recip_linear_Ioc
  refine ⟨10*C, by positivity, ?_⟩
  intro N Y r k hN hNY hr hrY hk hkY
  have hY := hN.trans_le hNY
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hr
  have hr1 : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  let a := ⌈Y/(r:ℝ)⌉₊
  let b := ⌊2*Y/(r:ℝ)⌋₊
  have hl : Y/(r:ℝ) ≤ a := Nat.le_ceil _
  have hy : 1 ≤ Y/(r:ℝ) := (one_le_div hr0).mpr hrY
  have ha : 1 ≤ a := by exact_mod_cast hy.trans hl
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hhi : (a:ℝ) ≤ 2*Y/(r:ℝ) := by
    have hl' : (a:ℝ) < Y/(r:ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [mul_div_assoc]
    linarith
  have hab : a ≤ b := Nat.le_floor hhi
  have hb : b ≤ 2*a := by
    have hrb : (b:ℝ) ≤ 2*Y/(r:ℝ) := Nat.floor_le (by positivity)
    rw [mul_div_assoc] at hrb
    exact_mod_cast hrb.trans (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2))
  have hvin := hv (A := (k:ℝ)*N^2/(r:ℝ)) (by positivity) 0 ha hab hb
  have heq (j : ℕ) :
      Complex.exp (((2*Real.pi*((k:ℝ)*(N^2/((r:ℝ)*(j:ℝ)))):ℝ):ℂ)*Complex.I) =
      VoronoiDivisorProof.phase ((k:ℝ)*N^2/(r:ℝ)/(j:ℝ) - 0*(j:ℝ)) := by
    unfold VoronoiDivisorProof.phase
    rw [zero_mul, sub_zero, div_div, mul_div_assoc]
    push_cast
    ring_nf
  simp_rw [heq]
  refine hvin.trans ?_
  have hh := strip_exp_budget hN hNY hr1 hk1 ha'
    ((div_le_iff₀ hr0).mp hl) ((le_div_iff₀ hr0).mp hhi) hkY
  exact (mul_le_mul_of_nonneg_left hh hC.le).trans_eq (by ring)

end Slim

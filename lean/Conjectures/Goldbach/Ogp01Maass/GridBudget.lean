import Conjectures.Goldbach.Ogp01Maass.GridIdentity

noncomputable section
namespace MaassReduction.Harcos
open Finset DeltaShift

lemma prime_budget {x q : ℝ} (hx : 4000 ≤ x) (hq : x^254 ≤ q) :
    x^432/q + (2 * Real.sqrt q * x^259 * x^259)/q + 3*x^216 ≤ x^392 := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hs : x^127 ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by positivity) hq0.le, ← pow_mul]
    exact hq
  have h1 : x^432/q ≤ x^391 := by
    rw [div_le_iff₀ hq0]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (by positivity))
    rw [← pow_add]
    exact pow_le_pow_right₀ hx1 (by decide)
  have h2 : (2 * Real.sqrt q * x^259 * x^259)/q ≤ 2*x^391 := by
    rw [div_le_iff₀ hq0]
    calc
      _ = 2*x^391 * (Real.sqrt q * x^127) := by ring
      _ ≤ 2*x^391 * (Real.sqrt q * Real.sqrt q) := by gcongr
      _ = _ := by rw [Real.mul_self_sqrt hq0.le]
  have h3 : x^216 ≤ x^391 := pow_le_pow_right₀ hx1 (by decide)
  rw [show (392:ℕ) = 391+1 from rfl,pow_succ x 391]
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_right (show 6 ≤ x by linarith)
    (show 0 ≤ x^391 by positivity)]

theorem grid_budget {R D : ℕ} {b : ℤ} (hR : 4000 ≤ R) (hb : b ≠ 0)
    (hsize : b.natAbs ≤ D) (hD : D ≤ 6*R^430)
    (c : ℤ → ℂ)
    (h : ∀ q m : ℕ, 0 < q → ‖evaluate D c q m‖ ≤ (R:ℝ)^432)
    (hav : ∀ q : ℕ, q.Prime → R^254 < q → q ≤ R^257 → ¬(q:ℤ) ∣ b →
      ‖average q (evaluate D c q)‖ ≤ (R:ℝ)^392) :
    ‖c 0‖ ≤ (R:ℝ)^394 := by
  have hr : (4000:ℝ) ≤ R := by exact_mod_cast hR
  have hr1 : 1 ≤ (R:ℝ) := by linarith
  have hR0 : 0 < R := by omega
  have hu : D ≤ 4*R^502 := by
    have h1 : 6 ≤ R^72 := le_trans (by omega : 6 ≤ R) (Nat.le_self_pow (by decide) R)
    rw [show (502:ℕ) = 72+430 from rfl,pow_add,← mul_assoc]
    exact hD.trans (Nat.mul_le_mul_right _ (by omega))
  have hn := many_denominators hR hb (hsize.trans hu)
  have hd : (D:ℝ) ≤ 6*(R:ℝ)^430 := by exact_mod_cast hD
  have hc : (R:ℝ)^255 ≤ (denominators R b).card := by exact_mod_cast hn
  apply le_trans (b := (R:ℝ)^392 + 4*(R:ℝ)^392)
  · refine quadrature_bound (hu.trans (freq_le hR)) (P := denominators R b)
      (fun _ hq => ⟨(denom_mem hq).1,(denom_mem hq).2.1⟩)
      ((pow_pos hR0 _).trans_le hn) (by positivity) h ?_
      (S := 4*(R:ℝ)^215) (by positivity) ?_ ?_
    · intro q hq
      obtain ⟨hp,hl,hu',hnd⟩ := denom_mem hq
      exact hav q hp hl hu' hnd
    · rw [mul_pow,← pow_mul,show (215:ℕ)*2 = 430 from rfl]
      linarith [one_le_pow₀ hr1 (n := 430)]
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
      exact le_of_eq (by ring)
  · calc
      _ = 5*(R:ℝ)^392 := by ring
      _ ≤ (R:ℝ)*(R:ℝ)^392 := by gcongr; linarith
      _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ hr1 (by decide)

end MaassReduction.Harcos
end

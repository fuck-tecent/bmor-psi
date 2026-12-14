import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APFoldAbsorb

/-! Explicit uniform costs for a dyadic block after the second completion. -/

noncomputable section
open Finset WeakChenS1.Geo Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped Classical

namespace TDAP.Fold


open Filter

def W (x : ℕ) : ℝ := L x ^ 10000

theorem W_le {x M N : ℕ} (h : Box x M N) : W x ≤ (N:ℝ) := h.le_n

theorem tall : Tendsto W atTop atTop :=
  (tendsto_pow_atTop (by decide : (10000:ℕ) ≠ 0)).comp tendsto_L

theorem tall_aux :
    ∀ᶠ x : ℕ in atTop, 100 ≤ W x ∧
      (∀ t : ℕ, t ≤ x^100 → (t.divisors.card:ℝ) ≤ W x) ∧
      (∀ t : ℕ, 0 < t → t ≤ x^100 → 1+Real.log t ≤ W x) ∧
      (∀ u : ℝ, 0 ≤ u → u ≤ (x:ℝ)^100 → u^(0.0000000001:ℝ) ≤ W x) := by
  filter_upwards [tall.eventually_ge_atTop 100, tendsto_L.eventually_ge_atTop 101,
    tau_at 100, log_small 1, eventually_ge_atTop 2] with x hw hl hτ hlog hx
  have h₁ : 1 ≤ L x := by linarith
  have hb : L x ≤ W x := le_self_pow₀ h₁ (by decide)
  refine ⟨hw, fun t ht => (hτ t ht).trans hb, ?_, ?_⟩
  · intro t ht htx
    have hi : Real.log t ≤ Real.log ((x:ℝ)^100) :=
      Real.log_le_log (by positivity) (by exact_mod_cast htx)
    rw [Real.log_pow] at hi
    rw [pow_one] at hlog
    have h₀ : 1+Real.log t ≤ L x ^ 2 := by
      norm_num at hi
      nlinarith only [hi,hlog,hl, mul_le_mul_of_nonneg_right hl (zero_le_one.trans h₁)]
    exact h₀.trans (pow_le_pow_right₀ h₁ (by decide))
  · intro u hu hu'
    refine (Real.rpow_le_rpow hu hu' (by norm_num : (0:ℝ) ≤ 0.0000000001)).trans ?_
    rw [W,L,← Real.rpow_natCast_mul (by positivity),← Real.rpow_mul_natCast (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ x by omega)) (by norm_num)

private theorem factors {α w β ζ η μ ξ γ ρ z : ℝ}
    (hw : 100 ≤ w)
    (hb : 0 ≤ β) (hz : 0 ≤ ζ) (he : 0 ≤ η) (hl : 0 ≤ μ) (hx : 0 ≤ ξ)
    (hg : 0 ≤ γ) (hr : 0 ≤ ρ) (ht : 0 ≤ z)
    (hα : α ≤ w) (hβ : β ≤ w) (hζ : ζ ≤ w^10) (hη : η ≤ w^100)
    (hμ : μ ≤ w^50) (hξ : ξ ≤ w^20) (hγ : γ ≤ w) (hρ : ρ ≤ w) (hz' : z ≤ w) :
    α * β * (ζ^2 * (w * η) * μ^4 * ξ) * γ * ρ * z ≤ w^1000 := by
  have h₁ : 1 ≤ w := by linarith
  have h₀ : 0 ≤ w := by linarith
  calc
    _ ≤ w * w * ((w^10)^2 * (w * w^100) * (w^50)^4 * w^20) * w * w * w := by gcongr
    _ = w^346 := by ring
    _ ≤ _ := pow_le_pow_right₀ h₁ (by decide)

theorem price {C₀ N Q T E Λ U w : ℝ} {H R l s X : ℕ}
    (hw : 100 ≤ w) (hN : 0 < N) (hQ : 0 < Q) (hx : 0 < X)
    (hc : C₀ ≤ w) (hu : 0 ≤ U) (hu' : U ≤ w)
    (hH : (H:ℝ) ≤ w^10) (he : 0 ≤ E) (he' : E ≤ w^100) (hl : 1 ≤ Λ) (hl' : Λ ≤ w^50)
    (hX : (X:ℝ) ≤ N*w^20) (hτ : (l.divisors.card:ℝ) ≤ w)
    (hτ' : ((l*s).divisors.card:ℝ) ≤ w) (hlog : 1+Real.log X ≤ w) :
    Real.sqrt R / Q * (C₀ * U * cost R s l H T (w*E) Λ ((X:ℝ)^2) *
          l.divisors.card * (l*s).divisors.card * (1+Real.log X)) ≤
    Real.sqrt R / Q * (N*w^1000) *
      (1 + Real.sqrt (Real.sqrt T * Real.sqrt (l.gcd (R*s)) / ((R*s:ℕ):ℝ))) := by
  have hΛ : 0 ≤ Λ := by linarith
  have hX' : (X:ℝ)/N ≤ w^20 := (div_le_iff₀ hN).mpr (hX.trans_eq (mul_comm _ _))
  have hlog' : 0 ≤ 1 + Real.log X := by
    exact add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hx))
  have hf := factors hw hu (Nat.cast_nonneg _) he hΛ (by positivity)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hlog' hc hu' hH he' hl' hX' hτ hτ' hlog
  let Z := 1 + Real.sqrt (Real.sqrt T * Real.sqrt (l.gcd (R*s)) / ((R*s:ℕ):ℝ))
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hi := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hN.le)
      (show 0 ≤ Real.sqrt R / Q by positivity)) hZ
  unfold cost
  rw [Real.sqrt_sq (Nat.cast_nonneg _)]
  refine le_trans (le_of_eq ?_) hi
  unfold Z
  field_simp

end TDAP.Fold
end

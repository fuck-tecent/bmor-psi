import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Distribution
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23Count

/-! A summed, power-saving ray discrepancy, uniform in the chosen generator
residues and the coprime representatives of all ideal classes. -/
open NumberField CMGold Finset Filter
open scoped Classical nonZeroDivisors
noncomputable section
namespace Disc35

def moduli (X : ℕ) (t : ℝ) := idealBall K ⌊(X:ℝ)^t⌋₊

theorem sum_below_level {t σ b C : ℝ} (ht : t ≤ 1) (h : t+σ < b) (hc : 0 ≤ C) :
    ∀ᶠ X : ℕ in atTop, ∀ f : Idl → ℝ, (∀ d : Idl, d ≠ 0 → d.absNorm ≤ X →
      f d ≤ C * (X:ℝ)^σ) → ∑ d ∈ moduli X t, f d ≤ (X:ℝ)^b := by
  obtain ⟨A,hA,hc'⟩ := CMGold.NP.card_idealBall_le K
  filter_upwards [ss_absorb (A*C) 0 h,eventually_ge_atTop 1] with X hx hx1
  rw [pow_zero,mul_one] at hx
  intro f hf
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx1
  have hfl := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) t)
  have hm : ⌊(X:ℝ)^t⌋₊ ≤ X := by
    have h' := hfl.trans ((Real.rpow_le_rpow_of_exponent_le hx' ht).trans_eq (Real.rpow_one _))
    exact_mod_cast h'
  calc
    _ ≤ ∑ _d ∈ moduli X t, C * (X:ℝ)^σ := by
      refine sum_le_sum (fun d hd => ?_)
      obtain ⟨h0,hh⟩ := mem_idealBall.mp hd
      exact hf d h0 (hh.trans hm)
    _ = ((moduli X t).card:ℝ)*(C*(X:ℝ)^σ) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (A*(X:ℝ)^t)*(C*(X:ℝ)^σ) :=
      mul_le_mul_of_nonneg_right ((hc' _).trans
        (mul_le_mul_of_nonneg_left hfl (zero_le_one.trans hA))) (by positivity)
    _ = A*C*(X:ℝ)^(t+σ) := by rw [Real.rpow_add (by positivity : (0:ℝ) < X)];ring
    _ ≤ _ := hx

theorem ray_bv {t b : ℝ} (ht : t < 1/2) (hb : t + 1/2 < b) :
    ∀ᶠ X : ℕ in atTop, ∀ (J : Idl → Idl⁰), (∀ d : Idl, d ≠ 0 → IsCoprime (J d).val d) →
      ∀ a : (d : Idl) → (O ⧸ d)ˣ,
      ∑ d ∈ moduli X t, discrepancy X d (J d) (a d) ≤ (X:ℝ)^b := by
  let ε := (b-(t+1/2))/2
  have hp : 0 < ε := by unfold ε;linarith
  filter_upwards [generator_theta hp,
    sum_below_level (t:=t) (σ:=1/2+ε) (b:=b) (C:=3) (by linarith)
      (by unfold ε;linarith) (by norm_num)] with X hx hs
  exact fun J hc a => hs _ (fun d hd hdx => hx d hd hdx (J d) (hc _ hd) (a d))

theorem ray_bv_4999 :
    ∀ᶠ X : ℕ in atTop, ∀ (J : Idl → Idl⁰), (∀ d : Idl, d ≠ 0 → IsCoprime (J d).val d) →
      ∀ a : (d : Idl) → (O ⧸ d)ˣ,
      ∑ d ∈ moduli X (4999/10000), discrepancy X d (J d) (a d) ≤
        (X:ℝ)^(19999/20000:ℝ) :=
  ray_bv (by norm_num) (by norm_num)

end Disc35
end

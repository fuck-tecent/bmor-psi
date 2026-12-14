import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BTLimit
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Boundary

def b (x n : ℕ) := if ∀ p ∈ Y x, ¬ p ∣ 2*x-n then weight x / series x else 0

lemma b_eq (x n : ℕ) : b x n = raw x n / series x := by
  simp [b,raw,ite_div]

def bill := 3 / (2*constant) + 2

lemma bill_small {x : ℕ} {ε : ℝ} (hε : 0 < ε) (hL : 1 ≤ log x) (hb : 2*bill/ε ≤ log x)
    (r : ℕ) : 3*r/(log x)^4/(2*constant) + 2*r/(log x)^4 ≤ ε*r/(2*log x) := by
  have h : 2*bill ≤ ε * (log x)^3 := by
    have h₀ := (div_le_iff₀ hε).mp hb
    nlinarith [mul_le_mul_of_nonneg_left (le_self_pow₀ hL (by decide : 3 ≠ 0)) hε.le]
  have he : 3*r/(log x)^4/(2*constant) + 2*r/(log x)^4 =
      (2*bill)*r/(2*(log x)^4) := by unfold bill;ring
  rw [he]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg r))
    (by positivity : 0 ≤ 2*(log x)^4)).trans
  exact le_of_eq (by field_simp)

theorem transfer (η : ℝ) (hη : 0 < η) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ d l r : ℕ, 0 < d → (∀ p ∈ Y x, ¬ p ∣ d) →
      (x:ℝ)^η < l → l ≤ r → d*r ≤ x →
      |(∑ q ∈ primes l r, b x (d*q)) - ((primes l r).card:ℝ)| ≤ ε*(r:ℝ)/log r := by
  have htail := (Metric.tendsto_nhds.mp normalization) (ε*η/2) (by positivity)
  filter_upwards [htail,estimate hη,log_inf.eventually_ge_atTop 1,
    log_inf.eventually_ge_atTop (2*bill/ε),eventually_ge_atTop 2]
    with x ht he hL hb hx d l r hd hd' hl hlr hr
  rw [Real.dist_eq] at ht
  have hx' : 0 < (x:ℝ) := by positivity
  have hL' : 0 < log x := by linarith
  have hl' : 2 ≤ l := by
    have hh : (1:ℝ) < (x:ℝ)^η := Real.one_lt_rpow (by exact_mod_cast hx) hη
    exact_mod_cast (hh.trans hl : (1:ℝ)<l)
  have hr' : 0 < log r := log_pos (by exact_mod_cast (show 1 < r by omega))
  have hrl : log r ≤ log x :=
    Real.log_le_log (by exact_mod_cast (show 0 < r by omega)) (Nat.cast_le.mpr ((Nat.le_mul_of_pos_left _ hd).trans hr))
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity) hr' hrl)
  obtain ⟨h₁,h₂⟩ := he d l r hd' hl hlr hr
  have hm := M_bound hl' hlr
  have hl₀ : η*log x ≤ log l := by
    have ha := log_le_log (by positivity) hl.le
    rwa [Real.log_rpow hx'] at ha
  have h₃ : |M l r * adapt x / series x - M l r| ≤ ε*r/(2*log x) := by
    rw [mul_div_assoc,← mul_sub_one,abs_mul,abs_of_nonneg hm.1]
    apply (mul_le_mul_of_nonneg_left ht.le hm.1).trans
    have hu := hm.2.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hl₀)
    apply (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ ε*η/2)).trans
    exact le_of_eq (by field_simp)
  have h₄ : |(∑ q ∈ primes l r, b x (d*q)) - M l r * adapt x / series x| ≤
      3*r/(log x)^4/(2*constant) := by
    simp_rw [b_eq]
    rw [← sum_div,← sub_div,abs_div,abs_of_pos (series_pos x)]
    exact div_le_div₀ (by positivity) h₁ (mul_pos (by norm_num) const_pos) (series_lb x)
  have h₅ := bill_small hε hL hb r
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp h₂
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp h₃
  obtain ⟨hc₁,hc₂⟩ := abs_le.mp h₄
  have hi : ε*r/log x = ε*r/(2*log x) + ε*r/(2*log x) := by ring
  rw [hi,abs_le]
  constructor <;> linarith only [ha₁,ha₂,hb₁,hb₂,hc₁,hc₂,h₅]

end Boundary
end

import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BTGrowth
open Finset Filter Real ChenCore
open scoped Classical Topology
noncomputable section
namespace Boundary
variable {x p l r : ℕ} {S U : Finset ℕ} {η : ℝ}

def cut (x : ℕ) := ⌈4*u x⌉₊

lemma cut_cost (hu : 1 ≤ u x) : y x ≤ (2:ℝ)^cut x := by
  rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  apply exp_le_exp.mpr
  have ht : 4*u x ≤ (cut x : ℝ) := Nat.le_ceil _
  nlinarith [Real.log_two_gt_d9]

lemma cut_level (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, y x < (x:ℝ)^η ∧
      ∀ U ⊆ active x, U.card ≤ cut x → (modulus U:ℝ) ≤ ((x:ℝ)^η)^(1/4:ℝ) := by
  filter_upwards [u_inf.eventually_ge_atTop 2, u_inf.eventually_ge_atTop (20/η),
    eventually_ge_atTop 2] with x hx h hx'
  have hx0 : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hu : 1 ≤ u x := by linarith
  have h₀ : 20 ≤ (u x)^8*η := (div_le_iff₀ hη).mp (h.trans (le_self_pow₀ hu (by norm_num)))
  have ht := mul_le_mul_of_nonneg_left h₀ (sq_nonneg (u x))
  have hv : 5*(u x)^2 ≤ log x * η * (1/4) := by
    rw [L_eq]
    linarith
  constructor
  · rw [Real.rpow_def_of_pos hx0,y]
    exact exp_lt_exp.mpr (by nlinarith)
  intro U hU hcard
  have hc : (U.card:ℝ) ≤ 5*u x := by
    have hcut : (cut x:ℝ) < 4*u x+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [(show (U.card:ℝ) ≤ cut x by exact_mod_cast hcard)]
  rw [modulus,Nat.cast_prod,← Real.rpow_mul hx0.le,Real.rpow_def_of_pos hx0]
  calc
    _ ≤ ∏ _p ∈ U, exp (u x) := prod_le_prod₀ (fun _ _ => by positivity)
      (fun p hp => (mem_active.mp (hU hp)).1.1.le)
    _ = exp ((U.card:ℝ) * u x) := by rw [prod_const,Real.exp_nat_mul]
    _ ≤ _ := exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ u x)])

lemma invoice_small : ∀ᶠ r : ℕ in atTop, invoice r ≤ (r:ℝ) / (log r)^6 := by
  obtain ⟨C,hC,he⟩ := PrimeBV.max_prime_bv_weighted (1/4) (by norm_num) 0 7 (by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C]
    with r h hc
  change C ≤ log r at hc
  have hl : 0 < log r := hC.trans_le hc
  simp only [pow_zero,one_mul,Real.rpow_neg hl.le,
    show (7:ℝ) = ↑(7:ℕ) by norm_num,Real.rpow_natCast] at h
  apply h.trans
  field_simp
  nlinarith

lemma scaled_invoice (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, ∀ r : ℕ, (x:ℝ)^η ≤ r →
      invoice r ≤ (r:ℝ) / (log x)^5 := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp invoice_small
  filter_upwards [((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop R,
   (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1/η^6),
    eventually_ge_atTop 2] with x hx h hx' r hr
  have hp : 0 < (x:ℝ) := by positivity
  have hl : 0 < log x := log_pos (by exact_mod_cast hx')
  have hr' : η * log x ≤ log r := by
    have hlog := log_le_log (by positivity) hr
    rwa [Real.log_rpow hp] at hlog
  have hc : (log x)^5 ≤ (η*log x)^6 := by
    have h₀ : 1 ≤ log x * η^6 := (div_le_iff₀ (by positivity)).mp h
    nlinarith [mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ (log x)^5)]
  apply (hR r (Nat.cast_le.mp (le_trans hx hr))).trans
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (hc.trans (pow_le_pow_left₀ (by positivity) hr' 6))

end Boundary
end

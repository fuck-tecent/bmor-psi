import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BTFee
import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.PrimeDistributionChebyshev
open Finset Filter Real ChenCore AnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology
noncomputable section
namespace Boundary
variable {x p l r : ℕ} {S U : Finset ℕ} {η : ℝ}

def u (x : ℕ) := (log x)^(1/10:ℝ)
def y (x : ℕ) := exp (u x)
def Y (x : ℕ) := (range ⌈y x⌉₊).filter Nat.Prime
def weight (x : ℕ) := ∏ p ∈ Y x, (1-1/(p:ℝ))⁻¹
def active (x : ℕ) := (Y x).filter fun p => ¬p ∣ 2*x

lemma mem_Y : p ∈ Y x ↔ (p:ℝ) < y x ∧ p.Prime := by
  rw [Y,mem_filter,mem_range,Nat.lt_ceil]

lemma mem_active : p ∈ active x ↔ ((p:ℝ) < y x ∧ p.Prime) ∧ ¬p ∣ 2*x := by
  rw [active,mem_filter,mem_Y]

lemma u_inf : Tendsto u atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma L_eq (x : ℕ) : log x = u x ^ 10 := by
  rw [u,← Real.rpow_mul_natCast (Real.log_natCast_nonneg _)]
  norm_num

lemma u_big : ∀ᶠ x : ℕ in atTop, (log x)^10 ≤ y x := by
  have h := (isLittleO_pow_exp_atTop (n:=100)).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [u_inf.eventually h,u_inf.eventually_ge_atTop 1] with x hx hx'
  rw [L_eq,← pow_mul]
  simpa only [y,Real.norm_eq_abs,abs_of_pos (exp_pos _),one_mul,abs_of_nonneg
    (by positivity : 0 ≤ u x ^ 100)] using hx

lemma weight_pos (x : ℕ) : 0 < weight x := by
  apply prod_pos
  intro p hp
  have h : (1:ℝ)<p := by exact_mod_cast (mem_Y.mp hp).2.one_lt
  exact inv_pos.mpr (sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ)<p)).mpr h))

lemma Y_sum : ∀ᶠ x : ℕ in atTop, ∑ p ∈ Y x, (p:ℝ)⁻¹ ≤ 2*log (u x) := by
  filter_upwards [u_inf.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp u_inf).eventually_ge_atTop
      (meisselMertensConstant + |2*mertensOneBound|)] with x hx hx'
  have hy : 2 ≤ y x := by unfold y;linarith [add_one_le_exp (u x)]
  have hsub : Y x ⊆ Nat.primesLE ⌊y x⌋₊ := by
    intro p hp
    obtain ⟨hp',h⟩ := mem_Y.mp hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hp'.le,h⟩
  apply (sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (p:ℝ)⁻¹) hsub (fun _ _ _ => by positivity)).trans
  have h := (abs_le.mp (abs_mertens_two_sub_le hy)).2
  simp only [y,log_exp] at h ⊢
  have hd : 2*mertensOneBound / u x ≤ |2*mertensOneBound| :=
    (div_le_iff₀ (by linarith : 0 < u x)).mpr
      ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith)))
  change meisselMertensConstant + |2*mertensOneBound| ≤ log (u x) at hx'
  linarith

lemma small_cost (h : ∑ p ∈ Y x, (p:ℝ)⁻¹ ≤ 2*log (u x)) (hu : 1 ≤ u x)
    (hS : S ⊆ Y x) (f : ℕ → ℝ)
    (hf : ∀ p ∈ S, 0 ≤ f p ∧ f p ≤ 1 + 4 * (p:ℝ)⁻¹) :
    ∏ p ∈ S, f p ≤ log x := by
  have hsp := (sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (p:ℝ)⁻¹) hS
    (fun _ _ _ => by positivity)).trans h
  calc
    _ ≤ ∏ p ∈ S, exp (4 * (p:ℝ)⁻¹) := by
      apply prod_le_prod₀ (fun p hp => (hf p hp).1)
      intro p hp
      exact (hf p hp).2.trans ((add_comm _ _).le.trans (add_one_le_exp _))
    _ = exp (4 * ∑ p ∈ S, (p:ℝ)⁻¹) := by rw [mul_sum,Real.exp_sum]
    _ ≤ exp ((8:ℕ) * log (u x)) := exp_le_exp.mpr (by push_cast;linarith)
    _ ≤ log x := by
      rw [Real.exp_nat_mul,Real.exp_log (by linarith : 0 < u x),L_eq]
      exact pow_le_pow_right₀ hu (by decide)

lemma costs : ∀ᶠ x : ℕ in atTop, weight x ≤ log x ∧ tilt g (active x) ≤ log x := by
  filter_upwards [Y_sum,u_inf.eventually_ge_atTop 1] with x hs hu
  constructor
  · apply small_cost hs hu (Subset.refl _)
    intro p hp
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast (mem_Y.mp hp).2.two_le
    have h : 0 < 1-1/(p:ℝ) := sub_pos.mpr ((div_lt_one (by positivity : (0:ℝ)<p)).mpr (by linarith))
    refine ⟨(inv_pos.mpr h).le,?_⟩
    rw [inv_le_iff_one_le_mul₀ h]
    field_simp
    nlinarith
  · apply small_cost hs hu (filter_subset _ _)
    intro p hp
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast (mem_active.mp hp).1.2.two_le
    have h : 0 < (p:ℝ)-1 := by linarith
    unfold g
    refine ⟨by positivity,add_le_add_right ?_ _⟩
    field_simp
    linarith

end Boundary
end

import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BTLevel
open Finset Filter Real ChenCore
open scoped Classical Topology
noncomputable section
namespace Boundary
variable {x p d l r : ℕ} {η : ℝ}

def raw (x n : ℕ) := if ∀ p ∈ Y x, ¬ p ∣ 2*x-n then weight x else 0
def adapt (x : ℕ) := survive g (active x) * weight x

lemma layer_actual (hd : ∀ p ∈ Y x, ¬ p ∣ d) (hl : y x ≤ (l:ℝ)) (hr : d*r ≤ x) :
    (∑ q ∈ primes l r, raw x (d*q)) =
    ((layer (primes l r) (hit (2*x) d) ∅ (active x)).card:ℝ) * weight x := by
  have he : (primes l r).filter (fun q => ∀ p ∈ Y x, ¬p ∣ 2*x-d*q) =
      layer (primes l r) (hit (2*x) d) ∅ (active x) := by
    ext q
    simp only [layer,mem_filter,notMem_empty,IsEmpty.forall_iff,forall_const,true_and]
    refine and_congr_right fun hq => ⟨fun h p hp => h p (mem_filter.mp hp).1,?_⟩
    intro h p hp hhit
    have hp' := mem_Y.mp hp
    by_cases hm : p ∣ 2*x
    · obtain ⟨hi,hpr⟩ := mem_filter.mp hq
      have hle := (Nat.mul_le_mul_left d (mem_Ioc.mp hi).2).trans hr
      have hdv : p ∣ d*q := by
        have hu := Nat.dvd_sub hm hhit
        rwa [Nat.sub_sub_self (by omega : d*q ≤ 2*x)] at hu
      have hdiv := (hp'.2.dvd_mul.mp hdv).resolve_left (hd p hp)
      have hpl : p < l := by exact_mod_cast (hp'.1.trans_le hl)
      rcases (Nat.dvd_prime hpr).mp hdiv with h|h
      · exact hp'.2.ne_one h
      · exact ne_of_lt (hpl.trans (mem_Ioc.mp hi).1) h
    · exact h p (mem_filter.mpr ⟨hp,hm⟩) hhit
  unfold raw
  rw [← sum_filter,he,sum_const,nsmul_eq_mul]

lemma estimate (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, ∀ d l r : ℕ, (∀ p ∈ Y x, ¬ p ∣ d) →
      (x:ℝ)^η < l → l ≤ r → d*r ≤ x →
      |(∑ q ∈ primes l r, raw x (d*q)) - M l r * adapt x| ≤ 3 * r / (log x)^4 ∧
      |((primes l r).card:ℝ) - M l r| ≤ 2 * r / (log x)^4 := by
  filter_upwards [costs,cut_level hη,scaled_invoice hη,u_big,u_inf.eventually_ge_atTop 4,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    eventually_ge_atTop 2] with x hc ht he hy hu hL hx d l r hd hl hlr hr
  have h₀ : 1 ≤ log x := hL
  have h₁ : 0 < log x := by linarith
  have hv := ht.1.trans hl
  have hl' : 2 ≤ l := by
    have hye : 2 ≤ y x := by unfold y;linarith [add_one_le_exp (u x)]
    exact_mod_cast hye.trans hv.le
  have h₂ : 1 ≤ log l := by
    have h := log_le_log (exp_pos _) hv.le
    rw [log_exp] at h
    linarith
  have h₃ : d*r < 2*x := by omega
  have har := hl.le.trans (Nat.cast_le.mpr hlr)
  have ha := he r har
  have hir : invoice r ≤ (r:ℝ)/(log x)^4 :=
    ha.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ h₀ (by decide)))
  constructor
  · have hsa := finite_error (k:=cut x) (S:=active x) hl' hlr h₃
      (fun p hp => (mem_active.mp hp).1.2)
      (fun p hp => hd p (mem_filter.mp hp).1)
      (fun p hp => (mem_active.mp hp).2)
      (fun U hU hk => (ht.2 U hU hk).trans (rpow_le_rpow (by positivity) har (by norm_num)))
    rw [layer_actual hd hv.le hr,adapt,← mul_assoc,← sub_mul,abs_mul,abs_of_pos (weight_pos x)]
    apply (mul_le_mul_of_nonneg_right hsa (weight_pos x).le).trans
    rw [add_mul]
    have hfee : 2*invoice r*weight x ≤ 2*r/(log x)^4 := by
      apply (mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)) hc.1
        (weight_pos x).le (by positivity)).trans
      exact le_of_eq (by field_simp)
    have hb := M_bound hl' hlr
    have hM := hb.2.trans (div_le_self (by positivity) h₂)
    have hh : (log x)^6 ≤ (2:ℝ)^cut x :=
      (pow_le_pow_right₀ h₀ (by decide : 6 ≤ 10)).trans (hy.trans (cut_cost (by linarith)))
    have hg : 0 ≤ tilt g (active x) := prod_nonneg fun p hp => add_nonneg zero_le_one (mul_nonneg (by norm_num) (g_ok (mem_active.mp hp).1.2).1)
    have htail : M l r / (2:ℝ)^cut x * tilt g (active x) * weight x ≤ r / (log x)^4 := by
      apply (mul_le_mul (mul_le_mul (div_le_div₀ (show (0:ℝ) ≤ r by positivity) hM (by positivity) hh) hc.2
        hg (by positivity)) hc.1 (weight_pos x).le (by positivity)).trans
      exact le_of_eq (by field_simp)
    exact (add_le_add hfee htail).trans_eq (by ring)
  · have h := class_error (U:=∅) hlr h₃ (by simp) (by simp) (by simp)
    have hv' : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
    have hmem : 1 ∈ Icc 1 ⌊(r:ℝ)^(1/4:ℝ)⌋₊ :=
      mem_Icc.mpr ⟨le_rfl,Nat.le_floor (by simpa using one_le_rpow hv' (by norm_num : (0:ℝ) ≤ 1/4))⟩
    have hb := (single_le_sum (fun i _ => PrimeBV.maxPrimeAPError_nonneg r i) hmem).trans hir
    simp [layer,dep,fee,modulus] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

end Boundary
end

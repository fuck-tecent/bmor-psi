import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SieveEuler
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Boundary
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Repetitions
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.CoprimeLoss
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.RoughSieve

/-! The common normalization uses the actual survival probability, the
fixed ray density and the prime mass in the half annulus. No asymptotic
replacement of the finite Euler product is needed. -/
open Finset Filter Real Topology
open scoped Classical
noncomputable section
namespace Disc35
open Sieve

def normalizer (B : ℝ) (H : Idl) (X : ℕ) :=
  (X:ℝ) / (4 * log X) * density H * survival B X

variable {B ε : ℝ} {H : Idl} {X : ℕ} {z : R}

theorem normalizer_pos (h : Fixed B H) (hx : 1 < X) : 0 < normalizer B H X := by
  have hx' : (1:ℝ) < X := by exact_mod_cast hx
  exact mul_pos (mul_pos (div_pos (zero_lt_one.trans hx')
    (mul_pos (by norm_num) (log_pos hx'))) h.density_pos) (euler_pos ..)

theorem normalizer_cancels (h : Fixed B H) (hx : 1 < X) (m : ℝ) :
    normalizer B H X * (4 * log X / X * m) = m * density H * survival B X := by
  have hx' : (1:ℝ) < X := by exact_mod_cast hx
  have hp := zero_lt_one.trans hx'
  have hl := log_pos hx'
  have hd := h.density_pos
  unfold normalizer
  field_simp

theorem normalizer_bv (h : Fixed B H) (C : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, C * (X / log X^15) ≤ normalizer B H X * ε := by
  have hd := mul_pos h.density_pos he
  filter_upwards [eventually_gt_atTop 1,logScale_top.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop (4*C/(density H * ε)))] with X hx h₁ h₂
  have hl₀ : 1 ≤ cutoff X := by unfold cutoff; linarith
  have hl := hl₀.trans (cutoff_le hx)
  have hp := zero_lt_one.trans_le hl
  have hv : 1 ≤ survival B X * log X^8 := by
    rw [mul_comm,← inv_le_iff_one_le_mul₀ (show 0 < survival B X from euler_pos ..)]
    exact (h.mild _ hl₀).trans (pow_le_pow_left₀ (cutoff_pos hx).le (cutoff_le hx) 8)
  have hc : 4*C ≤ (density H*ε) * log X^6 := by
    rw [mul_comm (density H * ε),← div_le_iff₀ hd]
    exact (show 4*C/(density H * ε) ≤ log X from h₂).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hl (by decide : 1 ≤ 6))
  have hr := hc.trans (le_mul_of_one_le_right (mul_nonneg hd.le (by positivity)) hv)
  calc
    _ = 4*C * (X / (4 * log X^15)) := by ring
    _ ≤ (density H * ε * log X^6 * (survival B X * log X^8)) * (X / (4 * log X^15)) :=
      mul_le_mul_of_nonneg_right hr (by positivity)
    _ = _ := by unfold normalizer;field_simp

/-- Every fixed multiple of each loss is absorbed with arbitrarily small
relative error in the same units, simultaneously in both orientations. -/
theorem normalizer_dominates (h : Fixed B H) (C : ℝ) (hc : 0 ≤ C) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, 0 < normalizer B H X ∧
      C * (X / log X^15) ≤ normalizer B H X * ε ∧
      C * (X:ℝ)^(61/64:ℝ) ≤ normalizer B H X * ε ∧
      C * √X ≤ normalizer B H X * ε := by
  filter_upwards [normalizer_bv h C he,eventually_gt_atTop 1,
    ss_absorb 1 15 (by norm_num : (61/64:ℝ) < 1)] with X hv hx hh
  have hl := log_pos (show (1:ℝ) < X by exact_mod_cast hx)
  rw [one_mul,rpow_one,← le_div_iff₀ (by positivity : 0 < log (X:ℝ)^15)] at hh
  have ht := (mul_le_mul_of_nonneg_left hh hc).trans hv
  refine ⟨normalizer_pos h hx,hv,ht,?_⟩
  rw [Real.sqrt_eq_rpow]
  exact (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hx.le : (1:ℝ) ≤ X) (by norm_num : (1/2:ℝ) ≤ 61/64)) hc).trans ht

theorem normalization_repeats (h : Fixed B H) (z : R) (C : ℝ) (hc : 0 ≤ C) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ s ⊆ annulus X, ∀ f g : R → ℝ,
    (∀ x ∈ s, |f x| ≤ C ∧ |g x| ≤ C) →
    (∀ x ∈ s, ¬ Repeated X x → ¬ Repeated X (z-x) → f x = g x) →
    |(∑ x ∈ s, f x) - ∑ x ∈ s, g x| ≤ normalizer B H X * ε := by
  obtain ⟨A,hA,ha⟩ := repeat_shifted
  filter_upwards [ha z,normalizer_dominates h ((C+C)*A) (by positivity) he]
    with X hx hz s hs f g hb hfg
  let P := fun x : R => Repeated X x ∨ Repeated X (z-x)
  have hf : (∑ x ∈ s, (f x - g x)) = ∑ x ∈ s with P x, (f x - g x) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro x h'
    by_cases hp : P x
    · exact (ite_eq_left hp).symm
    rw [ite_eq_right hp,sub_eq_zero]
    exact hfg x h' (not_or.mp hp).1 (not_or.mp hp).2
  rw [← sum_sub_distrib,hf]
  have hn : ((s.filter P).card:ℝ) ≤ A*(X:ℝ)^(61/64:ℝ) :=
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter P hs))).trans hx
  apply (abs_sum_le_sum_abs ..).trans
  refine le_trans (b:=∑ _ ∈ s.filter P, (C+C)) (sum_le_sum fun x hx' => ?_) ?_
  · obtain ⟨h₁,h₂⟩ := hb x (mem_filter.mp hx').1
    exact (abs_sub ..).trans (add_le_add h₁ h₂)
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_left hn (by positivity)).trans (by rw [← mul_assoc];exact hz.2.2.1)

theorem normalization_reflect (h : Fixed B H) (z : R) (C : ℝ) (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (f : R → ℝ) (P : R → Prop),
      (∀ x ∈ annulus X, |f x| ≤ C ∧ |f (z-x)| ≤ C) →
      |(∑ x ∈ annulus X with P (z-x), f (z-x)) - ∑ x ∈ annulus X with P x, f x|
        ≤ normalizer B H X * ε := by
  have hp : 0 ≤ pathLength z := by unfold pathLength; positivity
  filter_upwards [eventually_ge_atTop 1,
    normalizer_dominates h (36 * pathLength z * C) (by positivity) he] with X hx hz f P hf
  apply (swap_annulus_on hx z f P hc hf).trans
  rw [mul_right_comm]
  exact hz.2.2.2

theorem choose_base (hz : z ≠ 0) :
    ∃ (b : ℕ) (H : Idl) (r s : (O ⧸ H)ˣ), Base (log b) ∧
      Fixed (log b) H ∧ Admissible z b H r s := by
  obtain ⟨b,hb,hz',hb'⟩ := ((eventually_ge_atTop (3:ℕ)).and
    ((eventually_ge_atTop (prin z).absNorm).and
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually base))).exists
  obtain ⟨H,r,s,he,h⟩ := admissible_pair hz b
  change Base (log b) at hb'
  have hp : (0:ℝ) < b := Nat.cast_pos.mpr (by omega)
  refine ⟨b,H,r,s,hb',⟨h.nonzero,h.ram_dvd,hb'.mild,?_,?_⟩,h⟩
  · intro p hq hl
    rw [ell,log_le_log_iff (massN_pos hq.ne_zero) hp] at hl
    exact (h.primes p hq).mpr (Or.inl ((Nat.cast_le.mp hl).trans (le_max_right ..)))
  intro p hq hl
  rw [ell,log_lt_log_iff hp (massN_pos hq.ne_zero)] at hl
  rw [he]
  apply modulus_coprime (fun q hm => ((mem_fixedPrimes hz).mp hm).1) hq
  intro hm
  obtain ⟨_,hd⟩ := (mem_fixedPrimes hz).mp hm
  rw [max_eq_right hb] at hd
  exact (Nat.cast_lt.mp hl).not_ge (hd.elim id (fun hd => (norm_le_of_dvd hd (prin_nz hz)).trans hz'))

end Disc35
end

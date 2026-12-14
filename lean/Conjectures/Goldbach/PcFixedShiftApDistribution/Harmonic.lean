import Conjectures.Goldbach.PcFixedShiftApDistribution.Window

noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

def harm (D : ℕ) := ∑ d ∈ Icc 1 D, (d:ℝ)⁻¹

theorem harm_le (D : ℕ) : harm D ≤ 1 + Real.log D := by
  simpa only [harm,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    using harmonic_le_one_add_log D

theorem harm_nonneg (D : ℕ) : 0 ≤ harm D :=
  sum_nonneg fun _ _ => by positivity

theorem harm_logs {X D : ℕ} (hx : 10 ≤ X) (hd : D ≤ X) : harm D ≤ 2 * logs X := by
  by_cases h : D = 0
  · simp [harm,h]
    linarith [one_le_logs hx]
  have H : Real.log D ≤ logs X := small_log hx (by positivity)
    (by nlinarith [show (10:ℝ) ≤ X by exact_mod_cast hx,show (D:ℝ) ≤ X by exact_mod_cast hd])
  linarith [harm_le D,one_le_logs hx]

theorem divrow {e : ℕ} (he : 0 < e) (D : ℕ) (s : Finset ℕ)
    (hs : s ⊆ Icc 1 D) :
    ∑ d ∈ s, (if e ∣ d then (e:ℝ) * (d:ℝ)⁻¹ else 0) ≤ harm D := by
  rw [← sum_filter]
  let t := s.filter (fun d => e ∣ d)
  have hi : Set.InjOn (fun d => d / e) (↑t) := by
    intro x hx y hy heq
    have h1 := Nat.div_mul_cancel (mem_filter.mp hx).2
    have h2 := Nat.div_mul_cancel (mem_filter.mp hy).2
    exact h1.symm.trans ((congrArg (· * e) heq).trans h2)
  have hsub : t.image (fun d => d / e) ⊆ Icc 1 D := by
    intro i hi
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
    obtain ⟨hs',he'⟩ := mem_filter.mp hd
    obtain ⟨hd1,hd2⟩ := mem_Icc.mp (hs hs')
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd1 he') he,(Nat.div_le_self _ _).trans hd2⟩
  have h := sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => (d:ℝ)⁻¹) hsub
    (fun _ _ _ => by positivity)
  rw [sum_image hi] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun d hd => ?_
  have hx : (↑(d/e : ℕ):ℝ)*e = d := by exact_mod_cast Nat.div_mul_cancel (mem_filter.mp hd).2
  conv => lhs; rw [← hx]
  rw [mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

theorem lcm_row {r : ℕ} (hr : 0 < r) (D : ℕ) (s : Finset ℕ) (hs : s ⊆ Icc 1 D) :
    ∑ d ∈ s, (↑(r.lcm d):ℝ)⁻¹ ≤ r.divisors.card * (r:ℝ)⁻¹ * harm D := by
  have hrow : ∀ d ∈ s, (↑(r.lcm d):ℝ)⁻¹ ≤
      (r:ℝ)⁻¹ * ∑ e ∈ r.divisors, if e ∣ d then (e:ℝ) * (d:ℝ)⁻¹ else 0 := by
    intro d hd
    have hd' : 0 < d := (mem_Icc.mp (hs hd)).1
    have hg := Nat.gcd_pos_of_pos_left d hr
    have hl := Nat.lcm_pos hr hd'
    have he : (↑(r.gcd d):ℝ) * (↑(r.lcm d):ℝ) = r*d := by exact_mod_cast Nat.gcd_mul_lcm r d
    have h : r.gcd d ∈ r.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hr.ne'⟩
    have hn (e : ℕ) (_ : e ∈ r.divisors) :
        0 ≤ (if e ∣ d then (e:ℝ) * (d:ℝ)⁻¹ else 0) := by split <;> positivity
    apply le_trans _ (mul_le_mul_of_nonneg_left (single_le_sum hn h) (by positivity))
    rw [ite_eq_left (Nat.gcd_dvd_right _ _)]
    apply le_of_eq
    field_simp
    linarith
  refine (sum_le_sum hrow).trans ?_
  rw [← mul_sum,sum_comm]
  calc
    _ ≤ (r:ℝ)⁻¹ * ∑ _e ∈ r.divisors, harm D :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun _ he =>
        divrow (Nat.pos_of_mem_divisors he) D s hs) (by positivity)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

theorem tau_sum (D : ℕ) (s : Finset ℕ) (hs : s ⊆ Icc 1 D) :
    ∑ d ∈ s, (d.divisors.card:ℝ) * (d:ℝ)⁻¹ ≤ harm D * harm D := by
  have hrow (d : ℕ) (hd : d ∈ s) :
      (d.divisors.card:ℝ) * (d:ℝ)⁻¹ =
      ∑ e ∈ Icc 1 D, (e:ℝ)⁻¹ * (if e ∣ d then (e:ℝ) * (d:ℝ)⁻¹ else 0) := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp (hs hd)
    have he : (Icc 1 D).filter (fun e => e ∣ d) = d.divisors := by
      ext e
      rw [mem_filter,mem_Icc,Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,by omega⟩,fun h =>
        ⟨⟨Nat.pos_of_dvd_of_pos h.1 h1,(Nat.le_of_dvd h1 h.1).trans h2⟩,h.1⟩⟩
    simp only [mul_ite,mul_zero,← sum_filter,he]
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro e he'
    have := Nat.pos_of_mem_divisors he'
    rw [← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  rw [sum_congr rfl hrow,sum_comm]
  unfold harm
  rw [sum_mul]
  apply sum_le_sum
  intro e he
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (divrow (mem_Icc.mp he).1 D s hs) (by positivity)

theorem lcm_all (D : ℕ) (s : Finset ℕ) (hs : s ⊆ Icc 1 D) :
    ∑ r ∈ s, ∑ d ∈ s, (↑(r.lcm d):ℝ)⁻¹ ≤ harm D * harm D * harm D := by
  refine (sum_le_sum (fun r hr => lcm_row (mem_Icc.mp (hs hr)).1 D s hs)).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (tau_sum D s hs) (harm_nonneg D)

end PCDist

import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.ErrA

open Finset KcShiftP71.TypeI

namespace KcShiftTuple

private noncomputable def invphi (d : ℕ) : ℝ := 1 / d.totient

private theorem invphi_mul {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    invphi (d*e) ≤ invphi d * invphi e := by
  unfold invphi
  rw [one_div_mul_one_div]
  apply one_div_le_one_div_of_le
  · exact mul_pos (by exact_mod_cast Nat.totient_pos.mpr hd) (by exact_mod_cast Nat.totient_pos.mpr he)
  · exact_mod_cast Nat.totient_super_multiplicative d e

private theorem multiples_mass (n p : ℕ) (hp : 0 < p) :
    (∑ d ∈ Icc 1 n, if p ∣ d then invphi d else 0) ≤ invphi p * ∑ d ∈ Icc 1 n, invphi d := by
  let S := Icc 1 n
  have hsub : S.filter (fun d => p ∣ d) ⊆ S.image (fun d => p*d) := by
    intro d hd
    obtain ⟨h, m, rfl⟩ := mem_filter.mp hd
    have hh := mem_Icc.mp h
    exact mem_image.mpr ⟨m,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hh.1,(Nat.le_mul_of_pos_left m hp).trans hh.2⟩,rfl⟩
  rw [← sum_filter]
  calc _ ≤ ∑ d ∈ S.image (fun d => p*d), invphi d :=
             sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [invphi]; positivity)
       _ = ∑ d ∈ S, invphi (p*d) := sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h)
       _ ≤ _ := by rw [mul_sum]; exact sum_le_sum (fun d hd => invphi_mul hp (mem_Icc.mp hd).1)

/-- Uniform reciprocal totient mass of actual Vaughan indices whose modulus is
divisible by a given prime. Each of the two factors in a Type II index can
contribute the prime. -/
theorem vaughan_multiple_mass (U : ℝ) {p : ℕ} (hp : p.Prime) :
    (∑ i ∈ I12 U, if p ∣ hS i then 1 / ((hS i).totient : ℝ) else 0) ≤
      (2/(p : ℝ)) * (let H := (1 + Real.log ⌊U⌋₊)^2; H+2*H^2) := by
  let S := Icc 1 ⌊U⌋₊
  let H := ∑ d ∈ S, invphi d
  let H' := (1+Real.log ⌊U⌋₊)^2
  let f := fun d : ℕ => if p ∣ d then invphi d else 0
  have hM : (∑ d ∈ S, f d) ≤ invphi p * H := multiples_mass _ p hp.pos
  have hH : H ≤ H' := sum_inv_totient_le _
  have hH0 : 0 ≤ H := sum_nonneg (fun _ _ => by dsimp [invphi]; positivity)
  have hpp : 0 ≤ invphi p := by dsimp [invphi]; positivity
  have haux (d e : ℕ) (hd : d ∈ S) (he : e ∈ S) :
      (if p ∣ d*e then invphi (d*e) else 0) ≤ f d * invphi e + invphi d * f e := by
    have hh := invphi_mul (mem_Icc.mp hd).1 (mem_Icc.mp he).1
    have hde : 0 ≤ invphi d * invphi e := by dsimp [invphi]; positivity
    by_cases h₁ : p ∣ d <;> by_cases h₂ : p ∣ e <;> simp [f,hp.dvd_mul,h₁,h₂] <;> linarith
  have hdbl : (∑ d ∈ S, ∑ e ∈ S, if p ∣ d*e then invphi (d*e) else 0) ≤
      (∑ d ∈ S, f d)*H + H*(∑ e ∈ S, f e) := calc
    _ ≤ ∑ d ∈ S, ∑ e ∈ S, (f d * invphi e + invphi d * f e) :=
      sum_le_sum fun d hd => sum_le_sum fun e he => haux d e hd he
    _ = _ := by simp only [sum_add_distrib, ← mul_sum, ← sum_mul, H]
  have hpf : invphi p ≤ 2/(p : ℝ) := by
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    unfold invphi
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one,
      div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  unfold I12
  rw [sum_disjSum,sum_product]
  change (∑ d ∈ S, f d) + (∑ d ∈ S, ∑ e ∈ S, if p ∣ d*e then invphi (d*e) else 0) ≤ _
  calc _ ≤ invphi p * H + ((invphi p*H)*H + H*(invphi p*H)) := by
             exact add_le_add hM (hdbl.trans (add_le_add (mul_le_mul_of_nonneg_right hM hH0)
               (mul_le_mul_of_nonneg_left hM hH0)))
       _ = invphi p * (H+2*H^2) := by ring
       _ ≤ _ := mul_le_mul hpf (add_le_add hH (by gcongr : 2*H^2 ≤ 2*H'^2)) (by positivity) (by positivity)

end KcShiftTuple

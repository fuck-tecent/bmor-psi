import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeanCRT
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeanLift

/-! A full period of the two conditional residue indicators. -/
namespace TDAP.Mean
open Finset
noncomputable section

variable {a : ℤ} {q₁ q₂ n₁ n₂ v w : ℕ}

private theorem pair_factor (a : ℤ) (hn₁ : n₁.Coprime q₁) (hn₂ : n₂.Coprime q₂)
    (v w m : ℕ) :
    atom a q₁ v (m*n₁) * atom a q₂ w (m*n₂) =
      (((v.totient:ℝ)/q₁.totient)*((w.totient:ℝ)/q₂.totient)) *
        (if m.Coprime (q₁.lcm q₂) then hit a v (m*n₁) * hit a w (m*n₂) else 0) := by
  rw [atom, atom]
  by_cases h : m.Coprime (q₁.lcm q₂)
  · obtain ⟨h₁,h₂⟩ := coprime_lcm.mp h
    rw [ite_eq_left (h₁.mul_left hn₁), ite_eq_left (h₂.mul_left hn₂), ite_eq_left h]
    ring
  · rw [ite_eq_right h, mul_zero]
    by_cases h₁ : (m*n₁).Coprime q₁
    · have h₂ : ¬ (m*n₂).Coprime q₂ :=
        fun h₂ => h (coprime_lcm.mpr ⟨h₁.coprime_mul_right,h₂.coprime_mul_right⟩)
      rw [ite_eq_right h₂, mul_zero]
    · rw [ite_eq_right h₁, zero_mul]

private theorem pair_constant (L q₁ q₂ : ℕ) (hv : 0 < v) (hw : 0 < w) :
    ((v.totient:ℝ)/q₁.totient) * ((w.totient:ℝ)/q₂.totient) *
      ((L.totient:ℝ)/(v.lcm w).totient) =
      (L.totient:ℝ) / ((q₁.totient:ℝ)*q₂.totient) * (v.gcd w).totient := by
  have he : ((v.gcd w).totient:ℝ)*(v.lcm w).totient = (v.totient:ℝ)*w.totient := by
    exact_mod_cast (totient_gcd_lcm hv (s:=w))
  have hp : ((v.lcm w).totient:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.lcm_pos hv hw)).ne'
  rw [div_mul_div_comm, ← he]
  simp only [div_eq_mul_inv]
  field_simp

theorem atom_sum (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (ha₁ : q₁.Coprime a.natAbs) (ha₂ : q₂.Coprime a.natAbs)
    (hn₁ : n₁.Coprime q₁) (hn₂ : n₂.Coprime q₂) (hv : v ∣ q₁) (hw : w ∣ q₂) :
    (∑ m ∈ range (q₁.lcm q₂), atom a q₁ v (m*n₁) * atom a q₂ w (m*n₂)) =
      ((q₁.lcm q₂).totient:ℝ) / ((q₁.totient:ℝ)*q₂.totient) * localTerm n₁ n₂ (v.gcd w) := by
  have hvl := dvd_trans hv (Nat.dvd_lcm_left q₁ q₂)
  have hwl := dvd_trans hw (Nat.dvd_lcm_right q₁ q₂)
  simp only [pair_factor a hn₁ hn₂]
  rw [← Finset.mul_sum, localTerm]
  split
  · rename_i hc
    have hc' : Nat.ModEq (v.gcd w) n₁ n₂ := (Nat.modEq_iff_dvd.mpr hc).symm
    obtain ⟨N,h₁,h₂⟩ := Nat.chineseRemainder' hc'
    have hN : N.Coprime (v.lcm w) := by
      rw [coprime_lcm, Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one,
        h₁.gcd_eq, h₂.gcd_eq]
      exact ⟨hn₁.of_dvd_right hv,hn₂.of_dvd_right hw⟩
    have ha : (v.lcm w).Coprime a.natAbs :=
      (coprime_lcm.mpr ⟨ha₁.symm.of_dvd_right hv,ha₂.symm.of_dvd_right hw⟩).symm
    simp only [compatible h₁ h₂]
    rw [single_sum (Nat.lcm_pos hq₁ hq₂) (Nat.lcm_dvd hvl hwl) ha hN]
    exact pair_constant _ _ _ (Nat.pos_of_dvd_of_pos hv hq₁) (Nat.pos_of_dvd_of_pos hw hq₂)
  · rename_i hc
    rw [mul_zero, sum_eq_zero, mul_zero]
    intro m _
    split
    · rename_i hm
      exact incompatible (hm.of_dvd_right (dvd_trans (Nat.gcd_dvd_left _ _) hvl)) hc
    · rfl

end
end TDAP.Mean

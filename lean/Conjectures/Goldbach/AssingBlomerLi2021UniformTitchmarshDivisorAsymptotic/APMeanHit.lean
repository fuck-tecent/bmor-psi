import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeanCRT

/-! For the unprojected congruences it suffices that the signed target is
a unit at the common divisor. This also covers non-unit targets at other primes. -/
namespace TDAP.Mean
open Finset
noncomputable section

variable {a : ℤ} {q n q₁ q₂ n₁ n₂ : ℕ}

theorem hit_residue (a : ℤ) (hn : n.Coprime q) (m : ℕ) :
    (q:ℤ) ∣ ((m*n:ℕ):ℤ) - a ↔ (m:ZMod q) = (a:ZMod q)*(n:ZMod q)⁻¹ := by
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast, Nat.cast_mul]
  constructor
  · intro h
    rw [h, mul_assoc, ZMod.coe_mul_inv_eq_one _ hn, mul_one]
  · intro h
    rw [h, mul_assoc, mul_comm ((n:ZMod q)⁻¹), ZMod.coe_mul_inv_eq_one _ hn, mul_one]

theorem single_hit_sum (a : ℤ) (hq : 0 < q) (hn : n.Coprime q) :
    (∑ m ∈ range q, hit a q (m*n)) = 1 := by
  let : NeZero q := ⟨hq.ne'⟩
  let c : ZMod q := (a:ZMod q)*(n:ZMod q)⁻¹
  rw [sum_eq_single_of_mem c.val (mem_range.mpr c.val_lt)]
  · rw [hit, ite_eq_left ((hit_residue a hn _).mpr (ZMod.natCast_zmod_val c))]
  intro m hm hne
  rw [hit, ite_eq_right]
  intro he
  apply hne
  rw [← ZMod.val_natCast_of_lt (mem_range.mp hm), (hit_residue a hn _).mp he]

theorem hit_incompatible (hq₁ : 0 < q₁) (ha : (q₁.gcd q₂).Coprime a.natAbs)
    (hc : ¬ ((q₁.gcd q₂):ℤ) ∣ (n₁:ℤ) - n₂) (m : ℕ) :
    hit a q₁ (m*n₁) * hit a q₂ (m*n₂) = 0 := by
  by_cases hm : m.Coprime (q₁.gcd q₂)
  · exact incompatible hm hc
  have hm' : ¬ (m*n₁).Coprime (q₁.gcd q₂) := fun h => hm h.coprime_mul_right
  have hg := hit_eq_atom (Nat.gcd_pos_of_pos_left q₂ hq₁) ha (m*n₁)
  rw [atom, ite_eq_right hm', hit] at hg
  have hnot : ¬ (q₁:ℤ) ∣ ((m*n₁:ℕ):ℤ) - a := by
    intro h
    have h' := dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q₁ q₂)) h
    rw [ite_eq_left h'] at hg
    exact one_ne_zero hg
  rw [hit, ite_eq_right hnot, zero_mul]

theorem hit_sum (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (ha : (q₁.gcd q₂).Coprime a.natAbs)
    (hn₁ : n₁.Coprime q₁) (hn₂ : n₂.Coprime q₂) :
    (∑ m ∈ range (q₁.lcm q₂), hit a q₁ (m*n₁) * hit a q₂ (m*n₂)) =
      if ((q₁.gcd q₂):ℤ) ∣ (n₁:ℤ) - n₂ then (1:ℝ) else 0 := by
  split
  · rename_i hc
    have hc' : Nat.ModEq (q₁.gcd q₂) n₁ n₂ := (Nat.modEq_iff_dvd.mpr hc).symm
    obtain ⟨N,h₁,h₂⟩ := Nat.chineseRemainder' hc'
    have hN : N.Coprime (q₁.lcm q₂) := by
      rw [coprime_lcm, Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one,
        h₁.gcd_eq, h₂.gcd_eq]
      exact ⟨hn₁,hn₂⟩
    simp only [compatible h₁ h₂]
    exact single_hit_sum a (Nat.lcm_pos hq₁ hq₂) hN
  · rename_i hc
    exact sum_eq_zero fun m _ => hit_incompatible hq₁ ha hc m

end
end TDAP.Mean

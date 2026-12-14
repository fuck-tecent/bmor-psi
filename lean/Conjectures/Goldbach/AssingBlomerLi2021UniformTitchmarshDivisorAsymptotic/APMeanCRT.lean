import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeanDefs

/-! Compatibility of the two congruences, without any squarefree restriction. -/
namespace TDAP.Mean
noncomputable section

theorem coprime_lcm {m r s : ℕ} : m.Coprime (r.lcm s) ↔ m.Coprime r ∧ m.Coprime s := by
  constructor
  · intro h
    exact ⟨h.of_dvd_right (Nat.dvd_lcm_left _ _), h.of_dvd_right (Nat.dvd_lcm_right _ _)⟩
  · rintro ⟨h₁,h₂⟩
    exact (h₁.mul_right h₂).of_dvd_right
      (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))

theorem totient_gcd_lcm {r s : ℕ} (hr : 0 < r) :
    (r.gcd s).totient * (r.lcm s).totient = r.totient * s.totient := by
  have hp := Nat.gcd_pos_of_pos_left s hr
  have hd : r.gcd s ∣ r.lcm s := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_lcm_left _ _)
  have he : (r*s).totient = (r.lcm s).totient * r.gcd s := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hp)
    simpa only [Nat.gcd_eq_left hd, Nat.gcd_mul_lcm, mul_assoc] using
      Nat.totient_gcd_mul_totient_mul (r.gcd s) (r.lcm s)
  apply Nat.eq_of_mul_eq_mul_right hp
  rw [mul_assoc, ← he, Nat.totient_gcd_mul_totient_mul]

theorem hit_eq_atom {a : ℤ} {q : ℕ} (hq : 0 < q) (ha : q.Coprime a.natAbs) (t : ℕ) :
    hit a q t = atom a q q t := by
  have hp : (q.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  rw [atom, div_self hp, one_mul]
  by_cases ht : t.Coprime q
  · rw [ite_eq_left ht]
  rw [ite_eq_right ht, hit, ite_eq_right]
  intro he
  have he' := (ZMod.intCast_eq_intCast_iff_dvd_sub a t q).mpr he
  rw [Int.cast_natCast] at he'
  apply ht
  rw [← ZMod.isUnit_iff_coprime, ← he', ZMod.isUnit_intCast_iff_isCoprime,
    Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
  exact ha

theorem hit_congr {q u v : ℕ} (a : ℤ) (h : Nat.ModEq q u v) :
    hit a q u = hit a q v := by
  have hc := Int.natCast_modEq_iff.mpr h
  have he : (q:ℤ) ∣ (u:ℤ) - a ↔ (q:ℤ) ∣ (v:ℤ) - a := by
    rw [← Int.modEq_iff_dvd, ← Int.modEq_iff_dvd]
    exact ⟨fun h' => h'.trans hc, fun h' => h'.trans hc.symm⟩
  simp only [hit, he]

theorem hit_lcm (a : ℤ) (v w t : ℕ) :
    hit a v t * hit a w t = hit a (v.lcm w) t := by
  simp only [hit, Int.natCast_dvd, Nat.lcm_dvd_iff]
  split_ifs <;> simp_all

theorem compatible {a : ℤ} {m n₁ n₂ v w N : ℕ}
    (h₁ : Nat.ModEq v N n₁) (h₂ : Nat.ModEq w N n₂) :
    hit a v (m*n₁) * hit a w (m*n₂) = hit a (v.lcm w) (m*N) := by
  rw [← hit_congr a (h₁.mul_left m), ← hit_congr a (h₂.mul_left m), hit_lcm]

theorem incompatible {a : ℤ} {m n₁ n₂ v w : ℕ} (hm : m.Coprime (v.gcd w))
    (h : ¬ ((v.gcd w:ℕ) : ℤ) ∣ (n₁:ℤ) - n₂) :
    hit a v (m*n₁) * hit a w (m*n₂) = 0 := by
  unfold hit
  split
  · rename_i h₁
    split
    · rename_i h₂
      have he₁ := (Int.modEq_iff_dvd.mpr h₁).of_dvd
        (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left v w))
      have he₂ := (Int.modEq_iff_dvd.mpr h₂).of_dvd
        (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right v w))
      have he := Int.natCast_modEq_iff.mp (he₂.symm.trans he₁)
      exact (h (Nat.modEq_iff_dvd.mp (he.cancel_left_of_coprime hm.symm))).elim
    · exact mul_zero _
  · exact zero_mul _

end
end TDAP.Mean

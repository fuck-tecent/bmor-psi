import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Zsqrt2UnityTernaryWitness : (by
    classical
    exact ∃ p q r : Zsqrtd 2, Prime p ∧ Prime q ∧ Prime r ∧
      ¬ Associated p ⟨0, 1⟩ ∧ ¬ Associated q ⟨0, 1⟩ ∧ ¬ Associated r ⟨0, 1⟩ ∧
      p + q + r = 1) := by
  have hdvd_nat : ∀ (p : ℕ), p.Prime →
      (∀ x y : ZMod p, x ^ 2 - 2 * y ^ 2 = 0 → x = 0 ∧ y = 0) →
      Prime ((p : ℤ) : Zsqrtd 2) := by
    intro p hp hmod
    have hp_int : Prime (p : ℤ) := by
      refine ⟨by exact_mod_cast hp.ne_zero, ?_, ?_⟩
      · intro hu
        rcases Int.isUnit_iff.mp hu with h1 | h1 <;> have := hp.two_le <;> omega
      · intro a b hab
        have hnat : p ∣ a.natAbs * b.natAbs := by
          rw [← Int.natAbs_mul]
          exact Int.natCast_dvd.mp hab
        rcases hp.dvd_mul.mp hnat with ha | hb
        · exact Or.inl (Int.natCast_dvd.mpr ha)
        · exact Or.inr (Int.natCast_dvd.mpr hb)
    have hdvd_iff : ∀ z : Zsqrtd 2, ((p : ℤ) : Zsqrtd 2) ∣ z ↔ (p : ℤ) ∣ z.re ∧ (p : ℤ) ∣ z.im := by
      intro ⟨a, b⟩
      constructor
      · rintro ⟨⟨u, v⟩, huv⟩
        have hre : a = (p : ℤ) * u := by
          have h1 := congrArg Zsqrtd.re huv
          simpa using h1
        have him : b = (p : ℤ) * v := by
          have h1 := congrArg Zsqrtd.im huv
          simpa using h1
        exact ⟨⟨u, hre⟩, ⟨v, him⟩⟩
      · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
        dsimp at hu hv
        refine ⟨⟨u, v⟩, ?_⟩
        ext <;> simp [hu, hv]
    have hnorm_p : ∀ a b : ℤ, (p : ℤ) ∣ (a ^ 2 - 2 * b ^ 2) → (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
      intro a b hab
      have : Fact p.Prime := ⟨hp⟩
      have hzmod : ((a : ZMod p) ^ 2 - 2 * (b : ZMod p) ^ 2) = 0 := by
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 - 2 * b ^ 2) p).mpr hab
        push_cast at h
        exact h
      obtain ⟨hx, hy⟩ := hmod (a : ZMod p) (b : ZMod p) hzmod
      exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hx,
        (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hy⟩
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have hre := congrArg Zsqrtd.re h0
      simp at hre
      exact hp.ne_zero (by exact_mod_cast hre)
    · rintro ⟨u, hu⟩
      have h1 : (((p : ℤ) : Zsqrtd 2) * ((u⁻¹ : (Zsqrtd 2)ˣ) : Zsqrtd 2)).norm = 1 := by
        rw [← hu, ← Units.val_mul, mul_inv_cancel]
        rfl
      have hnorm : ((p : ℤ) : Zsqrtd 2).norm * ((u⁻¹ : (Zsqrtd 2)ˣ) : Zsqrtd 2).norm = 1 := by
        rw [← h1]
        dsimp [Zsqrtd.norm]
        ring
      have hpnorm : ((p : ℤ) : Zsqrtd 2).norm = (p : ℤ) ^ 2 := by
        simp [Zsqrtd.norm]
        ring
      rw [hpnorm] at hnorm
      have hd : (p : ℤ) ^ 2 ∣ 1 := ⟨_, hnorm.symm⟩
      have hle : (p : ℤ) ^ 2 ≤ 1 := Int.le_of_dvd (by norm_num) hd
      have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
      nlinarith
    · intro ⟨a, b⟩ ⟨c, d⟩ hab
      rw [hdvd_iff ⟨a, b⟩, hdvd_iff ⟨c, d⟩]
      rw [hdvd_iff] at hab
      obtain ⟨h1, h2⟩ := hab
      have hc0 : (p : ℤ) ∣ (a ^ 2 - 2 * b ^ 2) * c := by
        have hid : (a ^ 2 - 2 * b ^ 2) * c = a * (a * c + 2 * b * d) - 2 * b * (a * d + b * c) := by ring
        rw [hid]
        exact dvd_sub (dvd_mul_of_dvd_right h1 a) (dvd_mul_of_dvd_right h2 (2 * b))
      have hd0 : (p : ℤ) ∣ (a ^ 2 - 2 * b ^ 2) * d := by
        have hid : (a ^ 2 - 2 * b ^ 2) * d = a * (a * d + b * c) - b * (a * c + 2 * b * d) := by ring
        rw [hid]
        exact dvd_sub (dvd_mul_of_dvd_right h2 a) (dvd_mul_of_dvd_right h1 b)
      rcases hp_int.dvd_or_dvd hc0 with hpab | hpc
      · exact Or.inl (hnorm_p a b hpab)
      · rcases hp_int.dvd_or_dvd hd0 with hpab | hpd
        · exact Or.inl (hnorm_p a b hpab)
        · exact Or.inr ⟨hpc, hpd⟩
  have hp3 : Prime ((3 : ℤ) : Zsqrtd 2) :=
    hdvd_nat 3 (by decide) (by decide)
  have hp5 : Prime ((5 : ℤ) : Zsqrtd 2) :=
    hdvd_nat 5 (by decide) (by decide)
  have hneg5 : Prime (-((5 : ℤ) : Zsqrtd 2)) :=
    ⟨neg_ne_zero.mpr hp5.ne_zero,
      fun ⟨u, hu⟩ => hp5.not_isUnit ⟨-u, by simp [hu]⟩,
      fun a b hab => by simpa [neg_dvd] using hp5.dvd_or_dvd (neg_dvd.mp hab)⟩
  have hnot2 : ∀ z : Zsqrtd 2, z.norm = 9 ∨ z.norm = 25 → ¬ Associated z ⟨0, 1⟩ := by
    intro z hz hna
    obtain ⟨u, hu⟩ := hna
    have hn : z.norm * (u : Zsqrtd 2).norm = (⟨0, 1⟩ : Zsqrtd 2).norm := by
      rw [← hu]
      dsimp [Zsqrtd.norm]
      ring
    have h1 : ((u : Zsqrtd 2) * ((u⁻¹ : (Zsqrtd 2)ˣ) : Zsqrtd 2)).norm = 1 := by
      rw [← Units.val_mul, mul_inv_cancel]
      rfl
    have hmul : (u : Zsqrtd 2).norm * ((u⁻¹ : (Zsqrtd 2)ˣ) : Zsqrtd 2).norm = 1 := by
      rw [← h1]
      dsimp [Zsqrtd.norm]
      ring
    have hu_norm : (u : Zsqrtd 2).norm = 1 ∨ (u : Zsqrtd 2).norm = -1 :=
      Int.eq_one_or_neg_one_of_mul_eq_one hmul
    have hs2 : (⟨0, 1⟩ : Zsqrtd 2).norm = -2 := by decide
    rw [hs2] at hn
    rcases hz with hz | hz <;> rcases hu_norm with hu1 | hu1 <;> rw [hz, hu1] at hn <;> norm_num at hn
  refine ⟨3, 3, -5, hp3, hp3, hneg5, ?_, ?_, ?_, ?_⟩
  · exact hnot2 3 (Or.inl (by decide))
  · exact hnot2 3 (Or.inl (by decide))
  · exact hnot2 (-5) (Or.inr (by decide))
  · norm_num

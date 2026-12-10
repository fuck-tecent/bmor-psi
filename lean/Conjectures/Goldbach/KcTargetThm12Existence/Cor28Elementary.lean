import Mathlib
import Conjectures.Goldbach.KcTargetThm12Existence.KcTargetCor28BilinearPerron

/- Elementary parts of Corollary 2.8, from
Goldbach-Proofs/goldbach-work at af0002313, Apache-2.0. -/

namespace KcCor28

open Complex MeasureTheory Filter Finset Classical

theorem sum_Ioc_cut {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a b h K : ℕ) (hab : a ≤ b)
    (hK : b ≤ a + K * h) :
    ∑ m ∈ Finset.Ioc a b, f m =
      ∑ i ∈ Finset.range K, ∑ m ∈ Finset.Ioc (min b (a + i * h)) (min b (a + (i + 1) * h)), f m := by
  have key : ∀ j : ℕ, ∑ i ∈ Finset.range j,
      ∑ m ∈ Finset.Ioc (min b (a + i * h)) (min b (a + (i + 1) * h)), f m =
        ∑ m ∈ Finset.Ioc a (min b (a + j * h)), f m := by
    intro j
    induction j with
    | zero => rw [Finset.sum_range_zero, Nat.zero_mul, Nat.add_zero, min_eq_right hab, Finset.Ioc_self, Finset.sum_empty]
    | succ j ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : a ≤ min b (a + j * h) := le_min hab (Nat.le_add_right _ _)
      have h2 : min b (a + j * h) ≤ min b (a + (j + 1) * h) :=
        min_le_min_left _ (by nlinarith)
      exact Finset.sum_Ioc_consecutive f h1 h2
  rw [key K, min_eq_left hK]

theorem lam_nonneg_mono (lam : ℕ → ℝ) (k : ℕ) (h1 : 0 ≤ lam 1)
    (h7 : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) :
    ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 ≤ lam j ∧ lam 1 ≤ lam j ∧ lam j ≤ lam k := by
  have up : ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 ≤ lam j ∧ lam 1 ≤ lam j := by
    intro j hj hjk
    induction j, hj using Nat.le_induction with
    | base => exact ⟨h1, le_rfl⟩
    | succ j hj ih =>
      obtain ⟨a, b⟩ := ih (by omega)
      have := h7 j hj (by omega)
      constructor <;> linarith
  have down : ∀ d : ℕ, ∀ j : ℕ, 1 ≤ j → j + d = k → lam j ≤ lam k := by
    intro d
    induction d with
    | zero => intro j _ h; simp at h; rw [h]
    | succ d ih =>
      intro j hj h
      have := h7 j hj (by omega)
      have h0 := (up j hj (by omega)).1
      have := ih (j + 1) (by omega) (by omega)
      linarith
  intro j hj hjk
  obtain ⟨a, b⟩ := up j hj hjk
  exact ⟨a, b, down (k - j) j hj (by omega)⟩

theorem rough_iff {z : ℝ} {m : ℕ} (hm : 2 ≤ m) :
    (m = 1 ∨ z < (m.minFac : ℝ)) ↔ ∀ p ∈ m.primeFactors, z < (p : ℝ) := by
  constructor
  · rintro (h | h)
    · omega
    · intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hd := Nat.dvd_of_mem_primeFactors hp
      have : m.minFac ≤ p := Nat.minFac_le_of_dvd hp'.two_le hd
      have : (m.minFac : ℝ) ≤ p := by exact_mod_cast this
      linarith
  · intro h
    right
    apply h
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd m, by omega⟩

theorem norm_cpow_It {m : ℕ} (hm : 0 < m) (t : ℝ) : ‖(m : ℂ) ^ (I * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hm]
  simp

theorem norm_nu_cop_le (p q : Prop) [Decidable p] [Decidable q] (m : ℕ) :
    ‖(if p then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) * (if q then (1 : ℂ) else 0)‖ ≤ 1 := by
  rw [norm_mul]
  have h1 : ‖(if p then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0)‖ ≤ 1 := by
    split_ifs
    · rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    · simp
  have h2 : ‖(if q then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem cpow_It_exp (p : ℕ) (hp : 0 < p) (t : ℝ) :
    Complex.exp ((Real.log (p : ℝ) : ℂ) * (t : ℂ) * Complex.I) = (p : ℂ) ^ (I * (t : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne')]
  congr 1
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg p)]
  ring

theorem block_cond_d (N a' b' : ℕ) (z L δ A₀ A₁ t Cr : ℝ)
    (h25 : ∀ M₁ : ℝ, (N : ℝ) ^ δ ≤ M₁ → M₁ ≤ (N : ℝ) →
      ∀ u₁ v₁ : ℕ, M₁ < (u₁ : ℝ) → (v₁ : ℝ) ≤ 2 * M₁ → u₁ ≤ v₁ →
        ∀ v σ : ℝ, |v| ≤ (N : ℝ) ^ Cr → 0 ≤ σ → σ ≤ 1 →
          ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ L ^ A₀ → ∀ [NeZero q] (ξ : DirichletCharacter ℂ q),
            ∀ t : ℝ, |t| ≤ L ^ A₁ → ∀ u w : ℕ, u ≤ w → M₁ < (u : ℝ) → (w : ℝ) ≤ 2 * M₁ →
              ‖∑ m ∈ (Finset.Icc u w).filter (fun m : ℕ => u₁ ≤ m ∧ m ≤ v₁ ∧ Nat.Coprime m N ∧
                  ∀ p ∈ m.primeFactors, z < (p : ℝ)),
                ((ArithmeticFunction.moebius m : ℤ) : ℂ) * (ξ (m : ZMod q)) *
                  ((m : ℂ) ^ (((-σ : ℝ) : ℂ) + ((v + t : ℝ) : ℂ) * Complex.I))‖ ≤ M₁ * L ^ (-A₁))
    (hL0 : 0 < L) (hδa' : (N : ℝ) ^ δ ≤ a') (ha'N : (a' : ℝ) ≤ N) (hb'2 : b' ≤ 2 * a') (ha1 : 1 ≤ a')
    (ht : |t| ≤ (N : ℝ) ^ Cr) :
    ∀ α : ℕ → ℂ, (α = fun m => if a' < m ∧ m ≤ b' then
        ((if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
          (if Nat.Coprime m N then (1 : ℂ) else 0)) * (m : ℂ) ^ (Complex.I * (t : ℂ)) else 0) →
        ∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q), (q : ℝ) ≤ L ^ A₀ → ∀ t' : ℝ, |t'| ≤ L ^ A₁ →
          ∀ u₂ v₂ : ℕ, a' ≤ u₂ → v₂ ≤ 2 * a' →
            ‖∑ m ∈ Finset.Ioc u₂ v₂, α m * ξ (m : ZMod q) * ((m : ℂ) ^ (Complex.I * (t' : ℂ)))‖ ≤
              (a' : ℝ) * L ^ (-A₁) := by
  intro α hαdef q _ ξ hq t' ht' u₂ v₂ hu₂ hv₂
  have hpos : 0 ≤ (a' : ℝ) * L ^ (-A₁) := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hL0.le _)
  rcases le_or_gt v₂ u₂ with hvu | hvu
  · rw [Finset.Ioc_eq_empty_of_le hvu, Finset.sum_empty, norm_zero]; exact hpos
  rcases le_or_gt b' a' with hba | hba
  · rw [Finset.sum_eq_zero, norm_zero]
    · exact hpos
    intro m _
    rw [hαdef]
    simp only
    rw [if_neg (by omega), zero_mul, zero_mul]
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have ha'r : (a' : ℝ) < ((a' + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hb'r : ((b' : ℕ) : ℝ) ≤ 2 * (a' : ℝ) := by exact_mod_cast hb'2
  have hu₂r : (a' : ℝ) < ((u₂ + 1 : ℕ) : ℝ) := by
    have : (a' : ℝ) ≤ u₂ := by exact_mod_cast hu₂
    push_cast; linarith
  have hv₂r : ((v₂ : ℕ) : ℝ) ≤ 2 * (a' : ℝ) := by exact_mod_cast hv₂
  have key := h25 (a' : ℝ) hδa' ha'N (a' + 1) b' ha'r hb'r (by omega) t 0 ht le_rfl zero_le_one
    q hq1 hq ξ t' ht' (u₂ + 1) v₂ (by omega) hu₂r hv₂r
  refine le_of_eq_of_le (congrArg norm ?_) key
  rw [Finset.Icc_add_one_left_eq_Ioc, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mem_Ioc] at hm
  have hm2 : 2 ≤ m := by omega
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hexp : (((-0 : ℝ) : ℂ) + ((t + t' : ℝ) : ℂ) * Complex.I) = Complex.I * (t : ℂ) + Complex.I * (t' : ℂ) := by
    push_cast; ring
  rw [hαdef]
  simp only
  by_cases h1 : a' < m ∧ m ≤ b'
  · rw [if_pos h1]
    by_cases h2 : (m = 1 ∨ z < (m.minFac : ℝ))
    · by_cases h3 : Nat.Coprime m N
      · have hP : a' + 1 ≤ m ∧ m ≤ b' ∧ Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, z < (p : ℝ) :=
          ⟨by omega, h1.2, h3, (rough_iff hm2).mp h2⟩
        rw [if_pos h2, if_pos h3, if_pos hP, hexp, Complex.cpow_add _ _ hm0]
        ring
      · have hP : ¬ (a' + 1 ≤ m ∧ m ≤ b' ∧ Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, z < (p : ℝ)) :=
          fun h => h3 h.2.2.1
        rw [if_neg h3, if_neg hP]
        ring
    · have hP : ¬ (a' + 1 ≤ m ∧ m ≤ b' ∧ Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, z < (p : ℝ)) :=
        fun h => h2 ((rough_iff hm2).mpr h.2.2.2)
      rw [if_neg h2, if_neg hP]
      ring
  · have hP : ¬ (a' + 1 ≤ m ∧ m ≤ b' ∧ Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, z < (p : ℝ)) :=
      fun h => h1 ⟨by omega, h.2.1⟩
    rw [if_neg h1, if_neg hP]
    ring

end KcCor28

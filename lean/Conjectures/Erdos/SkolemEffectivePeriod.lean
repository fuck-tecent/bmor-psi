import Mathlib
import Conjectures.Erdos.SkolemMergedTail
import Conjectures.Erdos.SkolemCommonIndex
import Conjectures.Erdos.SkolemEffectivePeriod.ActiveIndex

namespace SkolemEffectivePeriodAux

private lemma lcm_Icc_pos (N : ℕ) (_hN : 1 ≤ N) :
    0 < (Finset.Icc 1 N).lcm id := by
  by_contra h0
  have heq : (Finset.Icc 1 N).lcm id = 0 := by omega
  obtain ⟨x, hx, hx0⟩ := Finset.lcm_eq_zero_iff.mp heq
  have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
  dsimp only [id] at hx0
  omega

private lemma nat_le_pow_base (M a : ℕ) (hM : 2 ≤ M) :
    a ≤ (M + 1) ^ a := by
  have h1 : a ≤ 2 ^ a := (Nat.lt_two_pow_self (n := a)).le
  have h2 : 2 ^ a ≤ (M + 1) ^ a := Nat.pow_le_pow_left (by omega) a
  exact h1.trans h2

private lemma active_real_le_pow (M a : ℕ) (hM : 2 ≤ M) :
    (a : ℝ) * (1 + Real.log (M : ℝ)) ≤ ((M + 1) ^ (a + 1) : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hlog : Real.log (M : ℝ) ≤ (M : ℝ) - 1 := Real.log_le_sub_one_of_pos hMpos
  have h1log : 1 + Real.log (M : ℝ) ≤ (M : ℝ) + 1 := by linarith
  have ha_le : (a : ℝ) ≤ ((M + 1) ^ a : ℝ) := by
    exact_mod_cast nat_le_pow_base M a hM
  have h1log_nn : 0 ≤ 1 + Real.log (M : ℝ) := by
    have : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
    linarith
  have hpow_nn : (0 : ℝ) ≤ ((M + 1) ^ a : ℝ) := by positivity
  calc
    (a : ℝ) * (1 + Real.log (M : ℝ))
        ≤ ((M + 1) ^ a : ℝ) * ((M : ℝ) + 1) := mul_le_mul ha_le h1log h1log_nn hpow_nn
    _ = ((M + 1) ^ (a + 1) : ℝ) := by rw [pow_succ]

end SkolemEffectivePeriodAux

theorem Conjectures.Erdos.SkolemEffectivePeriod :
  ∃ C : ℕ → ℕ, Computable C ∧
  ∀ (k : ℕ), 1 ≤ k →
  let L := (Finset.Icc 1 (2 * (Nat.factorial k)^2)).lcm id
  ∀ (c : Fin k → ℤ) (u : ℕ → ℤ),
  (∀ n : ℕ, u (n+k) = ∑ i : Fin k, c i * u (n+i.val)) →
  ∀ M : ℕ, 2 ≤ M → (∀ i, (c i).natAbs ≤ M) → (∀ i < k, (u i).natAbs ≤ M) →
  ∀ j : ℕ, (M+1)^(C k) < j → (u j = 0 ↔ u (j+L) = 0) := by
  classical
  obtain ⟨Ccom, hCcom_comp, hCom⟩ := Conjectures.Erdos.SkolemCommonIndex
  obtain ⟨Cact, hCact_comp, hAct⟩ := SkolemEffPerAI.activeIndex
  let C : ℕ → ℕ := fun k => k + Ccom k + (Cact k + 1)
  have hC_comp : Computable C := by
    have h1 : Computable (fun k : ℕ => k + Ccom k) :=
      Primrec.nat_add.to_comp.comp Computable.id hCcom_comp
    have h2 : Computable (fun k : ℕ => Cact k + 1) :=
      Primrec.nat_add.to_comp.comp hCact_comp (Computable.const 1)
    exact Primrec.nat_add.to_comp.comp h1 h2
  refine ⟨C, hC_comp, ?_⟩
  intro k hk L c u hrec M hM hc hu j hj
  have hM1 : 1 ≤ M + 1 := by omega
  have hk_le_pow : k ≤ (M + 1) ^ (C k) := by
    have h1 : k ≤ (M + 1) ^ k := SkolemEffectivePeriodAux.nat_le_pow_base M k hM
    have h2 : (M + 1) ^ k ≤ (M + 1) ^ (C k) := Nat.pow_le_pow_right hM1 (by dsimp only [C]; omega)
    exact h1.trans h2
  have hkj : k ≤ j := by omega
  have hL_pos : 0 < L := by
    dsimp only [L]
    have hN : 1 ≤ 2 * (Nat.factorial k) ^ 2 := by
      have hf : 1 ≤ Nat.factorial k := Nat.factorial_pos k
      nlinarith
    exact SkolemEffectivePeriodAux.lcm_Icc_pos _ hN
  let r : ℕ := Nat.mod (j - k) L
  let n : ℕ := Nat.div (j - k) L
  have hr : r < L := Nat.mod_lt (j - k) hL_pos
  have hj_eq : j = k + r + L * n := by
    have hdm : L * n + r = j - k := Nat.div_add_mod (j - k) L
    omega
  have hjL_eq : j + L = k + r + L * (n + 1) := by
    rw [hj_eq]
    ring
  obtain ⟨s, hsk, α, P, hα_ne, hα_nt, hP_deg, hrep⟩ :=
    Conjectures.Erdos.SkolemMergedTail k hk c u hrec r hr
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · have hall0 : ∀ m : ℕ, u (k + r + L * m) = 0 := by
      intro m
      have h0 : (u (k + r + L * m) : ℂ) = 0 := by
        simpa using hrep m
      exact Int.cast_eq_zero.mp h0
    rw [hjL_eq, hj_eq, hall0 n, hall0 (n + 1)]
  · have hnozero : ∀ m : ℕ, (M + 1) ^ (C k) < k + r + L * m → u (k + r + L * m) ≠ 0 := by
      intro m hm hzm
      by_cases hex : ∃ i : Fin s, (P i).eval (m : ℂ) ≠ 0
      · have hact := hAct k hk c u hrec M hM hc hu r hr s hs_pos hsk α P
          ⟨hα_ne, hα_nt, hP_deg, hrep⟩ m hzm hex
        have hpow := SkolemEffectivePeriodAux.active_real_le_pow M (Cact k) hM
        have hle_real : ((k + r + L * m : ℕ) : ℝ) ≤ (((M + 1) ^ (Cact k + 1) : ℕ) : ℝ) := by
          have hcast : (((M + 1) ^ (Cact k + 1) : ℕ) : ℝ) = ((M + 1) ^ (Cact k + 1) : ℝ) := by
            push_cast
            rfl
          rw [hcast]
          exact hact.trans hpow
        have hle_nat : k + r + L * m ≤ (M + 1) ^ (Cact k + 1) := by exact_mod_cast hle_real
        have hmono : (M + 1) ^ (Cact k + 1) ≤ (M + 1) ^ (C k) :=
          Nat.pow_le_pow_right hM1 (by dsimp only [C]; omega)
        omega
      · push Not at hex
        have hcom : k + r + L * m ≤ (M + 1) ^ (Ccom k) :=
          hCom k hk c u hrec M hM hc hu r hr s hs_pos hsk α P
            ⟨hα_ne, hα_nt, hP_deg, hrep⟩ m hex
        have hmono : (M + 1) ^ (Ccom k) ≤ (M + 1) ^ (C k) :=
          Nat.pow_le_pow_right hM1 (by dsimp only [C]; omega)
        omega
    have h1 : u j ≠ 0 := by
      rw [hj_eq]
      exact hnozero n (by omega)
    have h2 : u (j + L) ≠ 0 := by
      rw [hjL_eq]
      exact hnozero (n + 1) (by omega)
    exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩

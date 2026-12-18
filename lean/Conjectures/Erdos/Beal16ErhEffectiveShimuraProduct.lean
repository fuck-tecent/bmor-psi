import Mathlib
import Conjectures.Goldbach.OaiDec12B02Abc

lemma EC_card_div_sq (n : ℕ) : n.divisors.card ^ 2 ≤ 4 * n := by
  have hsub : n.divisors ⊆ Finset.Icc 1 (Nat.sqrt n) ∪
      (Finset.Icc 1 (Nat.sqrt n)).image (fun e => n / e) := by
    intro d hd
    have hn : n ≠ 0 := (Nat.mem_divisors.mp hd).2
    have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn)
    rcases le_or_gt d (Nat.sqrt n) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hd0, h⟩)
    · apply Finset.mem_union_right
      obtain ⟨e, he⟩ := hdn
      have he0 : 0 < e := by
        rcases Nat.eq_zero_or_pos e with h0 | h0
        · subst h0; simp at he; exact absurd he hn
        · exact h0
      have hlt : n < d * d := Nat.sqrt_lt.mp h
      have hed : e < d := by
        by_contra hc
        push_neg at hc
        have : d * d ≤ d * e := Nat.mul_le_mul_left _ hc
        omega
      rw [Finset.mem_image]
      refine ⟨e, Finset.mem_Icc.mpr ⟨he0, ?_⟩, ?_⟩
      · rw [Nat.le_sqrt]
        have : e * e ≤ d * e := Nat.mul_le_mul_right _ hed.le
        omega
      · rw [he, Nat.mul_div_cancel _ he0]
  have hcard : n.divisors.card ≤ 2 * Nat.sqrt n := by
    calc n.divisors.card ≤ (Finset.Icc 1 (Nat.sqrt n) ∪
          (Finset.Icc 1 (Nat.sqrt n)).image (fun e => n / e)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 (Nat.sqrt n)).card +
          ((Finset.Icc 1 (Nat.sqrt n)).image (fun e => n / e)).card := by
            exact Finset.card_union_le _ _
      _ ≤ (Finset.Icc 1 (Nat.sqrt n)).card + (Finset.Icc 1 (Nat.sqrt n)).card := by
          exact Nat.add_le_add_left (Finset.card_image_le (s := Finset.Icc 1 (Nat.sqrt n))
            (f := fun e => n / e)) _
      _ = 2 * Nat.sqrt n := by rw [Nat.card_Icc]; omega
  have hs : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  calc n.divisors.card ^ 2 ≤ (2 * Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left hcard 2
    _ = 4 * (Nat.sqrt n * Nat.sqrt n) := by ring
    _ ≤ 4 * n := Nat.mul_le_mul_left _ hs

lemma EC_main (habc : (by
  classical
  exact
    let radical := fun n : ℕ => n.primeFactors.prod id
    ∀ (ε : ℝ) (hε : 0 < ε), {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
        a + b = c ∧ (radical <| a * b * c : ℝ)^(1 + ε) < c}.Finite)) :
    (∃ C_eff : ℝ, 0 < C_eff ∧
  ∀ (a b c : ℕ),
    1 ≤ a → 1 ≤ b → a + b = c → Nat.Coprime a b →
    let R : ℕ := (a * b * c).primeFactors.prod id
    let W : ℝ := Real.log (R : ℝ)
    let s : ℕ := (a * b * c).primeFactors.card
    ((a * b * c).divisors.card : ℝ) ≤
      (R : ℝ) ^ ((8 : ℝ) / 3) *
      Real.exp (C_eff * ((s : ℝ) + Real.sqrt (W * Real.log (2 + W))))) := by
  classical
  have hfin := habc (7 / 9) (by norm_num)
  obtain ⟨N, hN⟩ := (hfin.image (fun t : ℕ × ℕ × ℕ => t.2.2)).bddAbove
  have key : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime →
      a + b = c → ((((a * b * c).primeFactors.prod id : ℕ)) : ℝ) ^ (1 + (7 / 9 : ℝ)) < c →
      c ≤ N := by
    intro a b c ha hb hc hp hadd hlt
    exact hN ⟨(a, b, c), ⟨ha, hb, hc, hp, hadd, hlt⟩, rfl⟩
  set M : ℝ := 2 * ((N : ℝ) + 1) ^ 2 with hM
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hM1 : 1 ≤ M := by nlinarith
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  refine ⟨Real.log M + 1, by linarith, ?_⟩
  intro a b c ha hb hadd hcop R W s
  have hc : 0 < c := by omega
  have hRpos : 0 < R := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hRpos
  have hR0 : (0 : ℝ) ≤ R := by linarith
  set X : ℝ := (R : ℝ) ^ ((8 : ℝ) / 9) with hX
  have hX1 : 1 ≤ X := Real.one_le_rpow hR1 (by norm_num)
  have hX2 : X ^ 2 = (R : ℝ) ^ (1 + (7 / 9 : ℝ)) := by
    rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul hR0]; norm_num
  have hX3 : X ^ 3 = (R : ℝ) ^ ((8 : ℝ) / 3) := by
    rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul hR0]; norm_num
  have hac : Nat.Coprime a c := by rw [← hadd]; exact Nat.coprime_self_add_right.mpr hcop
  have hbc : Nat.Coprime b c := by
    rw [← hadd]; exact Nat.coprime_add_self_right.mpr hcop.symm
  have hpair : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
    intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hxy
        | assumption
        | exact Nat.Coprime.symm ‹_›
  have hcle : (c : ℝ) ≤ ((N : ℝ) + 1) * X ^ 2 := by
    by_cases hlt : (R : ℝ) ^ (1 + (7 / 9 : ℝ)) < c
    · have h1 : c ≤ N := key a b c (by omega) (by omega) hc hpair hadd hlt
      have h2 : (c : ℝ) ≤ N := by exact_mod_cast h1
      have h3 : 1 ≤ X ^ 2 := one_le_pow₀ hX1
      nlinarith
    · push_neg at hlt
      rw [← hX2] at hlt
      have h3 : 0 ≤ X ^ 2 := by positivity
      nlinarith
  have hτ : (a * b * c).divisors.card ^ 2 ≤ 4 * (c * c * c) := by
    have h1 := EC_card_div_sq (a * b * c)
    have h2 : a * b * c ≤ c * c * c := by
      have : a ≤ c := by omega
      have : b ≤ c := by omega
      gcongr
    omega
  have hτR : (((a * b * c).divisors.card : ℕ) : ℝ) ^ 2 ≤ 4 * ((c : ℝ) * c * c) := by
    exact_mod_cast hτ
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hc3 : (c : ℝ) * c * c ≤ (((N : ℝ) + 1) * X ^ 2) ^ 3 := by
    have := pow_le_pow_left₀ hc0 hcle 3
    nlinarith
  have hbig : (((a * b * c).divisors.card : ℕ) : ℝ) ^ 2 ≤ (M * X ^ 3) ^ 2 := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith
    have hpow : ((N : ℝ) + 1) ^ 3 ≤ ((N : ℝ) + 1) ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
    have hX6 : 0 ≤ (X ^ 2) ^ 3 := by positivity
    calc (((a * b * c).divisors.card : ℕ) : ℝ) ^ 2 ≤ 4 * ((c : ℝ) * c * c) := hτR
      _ ≤ 4 * ((((N : ℝ) + 1) * X ^ 2) ^ 3) := by linarith
      _ = 4 * ((N : ℝ) + 1) ^ 3 * (X ^ 2) ^ 3 := by ring
      _ ≤ 4 * ((N : ℝ) + 1) ^ 4 * (X ^ 2) ^ 3 := by gcongr
      _ = (M * X ^ 3) ^ 2 := by rw [hM]; ring
  have hMX : 0 ≤ M * X ^ 3 := by positivity
  have hτle : (((a * b * c).divisors.card : ℕ) : ℝ) ≤ M * X ^ 3 :=
    (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) hMX (by norm_num : (2 : ℕ) ≠ 0)).mp hbig
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by
    have : 1 ≤ s := by
      have hne : (a * b * c).primeFactors.Nonempty := by
        apply Nat.nonempty_primeFactors.mpr
        have : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr (by positivity)
        nlinarith
      exact Finset.card_pos.mpr hne
    exact_mod_cast this
  have hsq : 0 ≤ Real.sqrt (W * Real.log (2 + W)) := Real.sqrt_nonneg _
  have hexp : M ≤ Real.exp ((Real.log M + 1) * ((s : ℝ) + Real.sqrt (W * Real.log (2 + W)))) := by
    have hMpos : 0 < M := by linarith
    calc M = Real.exp (Real.log M) := (Real.exp_log hMpos).symm
      _ ≤ Real.exp ((Real.log M + 1) * ((s : ℝ) + Real.sqrt (W * Real.log (2 + W)))) := by
        apply Real.exp_le_exp.mpr
        nlinarith
  have hX3nn : 0 ≤ X ^ 3 := by positivity
  calc (((a * b * c).divisors.card : ℕ) : ℝ) ≤ M * X ^ 3 := hτle
    _ = X ^ 3 * M := by ring
    _ ≤ X ^ 3 * Real.exp ((Real.log M + 1) * ((s : ℝ) + Real.sqrt (W * Real.log (2 + W)))) :=
        mul_le_mul_of_nonneg_left hexp hX3nn
    _ = (R : ℝ) ^ ((8 : ℝ) / 3) *
        Real.exp ((Real.log M + 1) * ((s : ℝ) + Real.sqrt (W * Real.log (2 + W)))) := by
        rw [hX3]

theorem Conjectures.Erdos.Beal16ErhEffectiveShimuraProduct : (∃ C_eff : ℝ, 0 < C_eff ∧
  ∀ (a b c : ℕ),
    1 ≤ a → 1 ≤ b → a + b = c → Nat.Coprime a b →
    let R : ℕ := (a * b * c).primeFactors.prod id
    let W : ℝ := Real.log (R : ℝ)
    let s : ℕ := (a * b * c).primeFactors.card
    ((a * b * c).divisors.card : ℝ) ≤
      (R : ℝ) ^ ((8 : ℝ) / 3) *
      Real.exp (C_eff * ((s : ℝ) + Real.sqrt (W * Real.log (2 + W))))) := by
  exact EC_main Conjectures.Goldbach.OaiDec12B02Abc


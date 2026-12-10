import Mathlib

namespace AlpogeAbcDyadicPowerRadicalAux

private lemma prod_le_mul_of_subset_union {S A B : Finset ℕ}
    (hsub : S ⊆ A ∪ B) (hA : ∀ p ∈ A, 1 ≤ p) (hB : ∀ p ∈ B, 1 ≤ p) :
    (∏ p ∈ S, p) ≤ (∏ p ∈ A, p) * (∏ p ∈ B, p) := by
  classical
  have hAB : ∀ p ∈ A ∪ B, 1 ≤ p := by
    intro p hp
    rcases Finset.mem_union.mp hp with ha | hb
    · exact hA p ha
    · exact hB p hb
  have h1 : (∏ p ∈ S, p) ≤ ∏ p ∈ A ∪ B, p :=
    Finset.prod_le_prod_of_subset_of_one_le hsub (fun p hp _ => hAB p hp)
  have h2 : (∏ p ∈ A ∪ B, p) * (∏ p ∈ A ∩ B, p) = (∏ p ∈ A, p) * (∏ p ∈ B, p) :=
    Finset.prod_union_inter
  have h3 : 1 ≤ ∏ p ∈ A ∩ B, p :=
    Finset.one_le_prod fun p hp => hA p (Finset.mem_inter.mp hp).1
  have h4 : (∏ p ∈ A ∪ B, p) ≤ (∏ p ∈ A ∪ B, p) * (∏ p ∈ A ∩ B, p) :=
    Nat.le_mul_of_pos_right _ h3
  exact h1.trans (h4.trans h2.le)

end AlpogeAbcDyadicPowerRadicalAux

open AlpogeAbcDyadicPowerRadicalAux

theorem Conjectures.QuadraticPrimes.AlpogeAbcDyadicPowerRadical :
(
  let tower : ℕ → ℕ → ℕ := ( fun h x => Nat.rec (motive := fun _ => ℕ) x (fun _ ih => 2 ^ ih) h); ∀ n : ℕ, ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c → (c : ℝ) ≤ (Nat.cast (tower 3 (12 * n + 90)) : ℝ) * (Nat.cast (∏ p ∈ Nat.primeFactors (a * b * c), p) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1))
) → (
  ∀ δ : ℝ, 0 < δ → ∃ k₀ : ℕ, ∀ k ≥ k₀,
        let n : ℕ := 2^k
        let m : ℕ := n^2+1
        (Nat.cast m : ℝ) ≤ (Nat.cast (∏ p ∈ m.primeFactors, p) : ℝ) * (Nat.cast n : ℝ)^δ
) := by
  intro habc δ hδ
  let tower : ℕ → ℕ → ℕ := fun h x => Nat.rec (motive := fun _ => ℕ) x (fun _ ih => 2 ^ ih) h
  let N : ℕ := ⌈4 / δ⌉₊
  let ε : ℝ := 1 / ((N : ℝ) + 1)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hε_le1 : ε ≤ 1 := by
    dsimp only [ε]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have h2ε_le : 2 * ε ≤ δ / 2 := by
    have hN : 4 / δ ≤ (N : ℝ) := Nat.le_ceil _
    have h4 : 4 ≤ δ * ((N : ℝ) + 1) := by
      have h1 : 4 ≤ (N : ℝ) * δ := (div_le_iff₀ hδ).mp hN
      nlinarith
    dsimp only [ε]
    rw [show 2 * (1 / ((N : ℝ) + 1)) = 2 / ((N : ℝ) + 1) by ring]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let C_abc : ℝ := (Nat.cast (tower 3 (12 * N + 90)) : ℝ)
  have hC_nn : 0 ≤ C_abc := Nat.cast_nonneg _
  let B : ℕ := max 1 ⌈C_abc * 8⌉₊
  let k₀ : ℕ := ⌈(2 / δ) * (B : ℝ)⌉₊ + 1
  refine ⟨k₀, fun k hk => ?_⟩
  dsimp only
  let n : ℕ := 2 ^ k
  let m : ℕ := n ^ 2 + 1
  have hn_pos : 0 < n := pow_pos (by decide) k
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hn_posR : (0 : ℝ) < (n : ℝ) := by linarith
  have hm_pos : 0 < m := by omega
  have habc_app := habc N 1 (n ^ 2) m (by decide) (pow_pos hn_pos 2)
    (Nat.coprime_one_left _) (by dsimp only [m]; omega)
  have hsub : (1 * n ^ 2 * m).primeFactors ⊆ ({2} : Finset ℕ) ∪ m.primeFactors := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ 1 * n ^ 2 * m := Nat.dvd_of_mem_primeFactors hp
    rw [one_mul] at hp_dvd
    rw [Finset.mem_union]
    rcases hp_prime.dvd_mul.mp hp_dvd with hd1 | hd2
    · left
      have hd2' : p ∣ 2 ^ (2 * k) := by
        have : n ^ 2 = 2 ^ (2 * k) := by
          dsimp only [n]
          rw [← pow_mul, mul_comm]
        rwa [← this]
      have hp2 : p ∣ 2 := hp_prime.dvd_of_dvd_pow hd2'
      have hpeq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp hp2
      simp [hpeq]
    · right
      exact Nat.mem_primeFactors.mpr ⟨hp_prime, hd2, hm_pos.ne'⟩
  have hrad_le : (∏ p ∈ (1 * n ^ 2 * m).primeFactors, p) ≤
      2 * (∏ p ∈ m.primeFactors, p) := by
    have h1 := prod_le_mul_of_subset_union hsub
      (fun p hp => by simp at hp; omega)
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    simpa using h1
  have hrad_m_le_m : (∏ p ∈ m.primeFactors, p) ≤ m :=
    Nat.le_of_dvd hm_pos (Nat.prod_primeFactors_dvd m)
  have hm_le_2n2 : m ≤ 2 * n ^ 2 := by
    have : 1 ≤ n ^ 2 := pow_pos hn_pos 2
    dsimp only [m]
    omega
  let R : ℝ := (Nat.cast (∏ p ∈ m.primeFactors, p) : ℝ)
  have hR_nn : 0 ≤ R := Nat.cast_nonneg _
  have hR_le : R ≤ 2 * (n : ℝ) ^ 2 := by
    have : (∏ p ∈ m.primeFactors, p) ≤ 2 * n ^ 2 := hrad_m_le_m.trans hm_le_2n2
    dsimp only [R]
    exact_mod_cast this
  have hrad_R : ((∏ p ∈ (1 * n ^ 2 * m).primeFactors, p : ℕ) : ℝ) ≤ 2 * R := by
    dsimp only [R]
    exact_mod_cast hrad_le
  have hrpow1 : ((∏ p ∈ (1 * n ^ 2 * m).primeFactors, p : ℕ) : ℝ) ^ (1 + ε) ≤
      (2 * R) ^ (1 + ε) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_R (by linarith)
  have h2R_split : (2 * R) ^ (1 + ε) = (2 : ℝ) ^ (1 + ε) * (R * R ^ ε) := by
    rw [Real.mul_rpow (by norm_num) hR_nn, Real.rpow_add' hR_nn (by linarith), Real.rpow_one]
  have h2_1e : (2 : ℝ) ^ (1 + ε) ≤ 4 := by
    calc (2 : ℝ) ^ (1 + ε) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 4 := by norm_num
  have hR_eps : R ^ ε ≤ 2 * (n : ℝ) ^ (2 * ε) := by
    have h1 : R ^ ε ≤ (2 * (n : ℝ) ^ (2 : ℕ)) ^ ε :=
      Real.rpow_le_rpow hR_nn hR_le hε_pos.le
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul hn_posR.le] at h1
    have h2e : (2 : ℝ) ^ ε ≤ 2 := by
      calc (2 : ℝ) ^ ε ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hε_le1
        _ = 2 := Real.rpow_one 2
    have hmul : (2 : ℝ) ^ ε * (n : ℝ) ^ ((2 : ℕ) * ε) ≤ 2 * (n : ℝ) ^ (2 * ε) := by
      push_cast
      exact mul_le_mul_of_nonneg_right h2e (by positivity)
    exact h1.trans hmul
  have hn_2eps : (n : ℝ) ^ (2 * ε) ≤ (n : ℝ) ^ (δ / 2) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 h2ε_le
  have hC8_le : C_abc * 8 ≤ (n : ℝ) ^ (δ / 2) := by
    have hB1 : C_abc * 8 ≤ (B : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have hB_le_pow : (B : ℝ) ≤ (2 : ℝ) ^ (B : ℕ) := by
      have : B ≤ 2 ^ B := Nat.le_of_lt (Nat.lt_two_pow_self)
      exact_mod_cast this
    have hk_ge : (2 / δ) * (B : ℝ) ≤ (k : ℝ) := by
      have h1 : (2 / δ) * (B : ℝ) ≤ (⌈(2 / δ) * (B : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈(2 / δ) * (B : ℝ)⌉₊ : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (show ⌈(2 / δ) * (B : ℝ)⌉₊ ≤ k by omega)
      exact h1.trans h2
    have hB_le_kδ : (B : ℝ) ≤ (k : ℝ) * (δ / 2) := by
      have h1 := mul_le_mul_of_nonneg_left hk_ge (show 0 ≤ δ / 2 by positivity)
      have heq : δ / 2 * ((2 / δ) * (B : ℝ)) = (B : ℝ) := by
        field_simp [hδ.ne']
      linarith
    have hpow_le : (2 : ℝ) ^ (B : ℕ) ≤ (n : ℝ) ^ (δ / 2) := by
      have hn_eq : (n : ℝ) = (2 : ℝ) ^ (k : ℕ) := by
        dsimp only [n]; push_cast; rfl
      rw [hn_eq, ← Real.rpow_natCast (2 : ℝ) B, ← Real.rpow_natCast (2 : ℝ) k,
        ← Real.rpow_mul (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hB_le_kδ
    exact hB1.trans (hB_le_pow.trans hpow_le)
  have hstep1 : (m : ℝ) ≤ C_abc * (2 * R) ^ (1 + ε) := by
    have h1 : (m : ℝ) ≤ C_abc * ((∏ p ∈ (1 * n ^ 2 * m).primeFactors, p : ℕ) : ℝ) ^ (1 + ε) := habc_app
    exact h1.trans (mul_le_mul_of_nonneg_left hrpow1 hC_nn)
  have hstep2 : C_abc * (2 * R) ^ (1 + ε) ≤ R * ((C_abc * 8) * (n : ℝ) ^ (δ / 2)) := by
    rw [h2R_split]
    have h1 : (2 : ℝ) ^ (1 + ε) * (R * R ^ ε) ≤ 4 * (R * (2 * (n : ℝ) ^ (δ / 2))) := by
      have hR_eps' : R ^ ε ≤ 2 * (n : ℝ) ^ (δ / 2) := hR_eps.trans (by gcongr)
      gcongr
    have h2 := mul_le_mul_of_nonneg_left h1 hC_nn
    linarith
  have hstep3 : R * ((C_abc * 8) * (n : ℝ) ^ (δ / 2)) ≤ R * (n : ℝ) ^ δ := by
    have h1 : (C_abc * 8) * (n : ℝ) ^ (δ / 2) ≤ (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2) :=
      mul_le_mul_of_nonneg_right hC8_le (by positivity)
    rw [← Real.rpow_add hn_posR, show δ / 2 + δ / 2 = δ by ring] at h1
    exact mul_le_mul_of_nonneg_left h1 hR_nn
  exact hstep1.trans (hstep2.trans hstep3)

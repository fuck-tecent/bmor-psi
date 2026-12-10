import Mathlib
import Conjectures.Goldbach.Red2SameWitnessLocalTotient

namespace Red2LoglogAux

lemma pp_odd (p n : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) (hn : 0 < n) :
    p ^ n ≤ (Nat.totient (p ^ n)) ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.totient_prime_pow_succ hp]
  have h1 : p ≤ (p - 1) ^ 2 := by
    obtain ⟨s, hs⟩ : ∃ s, p = s + 3 := ⟨p - 3, by omega⟩
    subst hs
    have : s + 3 - 1 = s + 2 := by omega
    rw [this]
    nlinarith
  have hk : 1 ≤ p ^ k := Nat.one_le_pow _ _ (by omega)
  calc p ^ (k + 1) = p ^ k * p := pow_succ _ _
    _ ≤ p ^ k * (p - 1) ^ 2 := Nat.mul_le_mul_left _ h1
    _ ≤ p ^ k * p ^ k * (p - 1) ^ 2 := by
        apply Nat.mul_le_mul_right
        exact Nat.le_mul_of_pos_right _ hk
    _ = (p ^ k * (p - 1)) ^ 2 := by ring

lemma pp_two (n : ℕ) (hn : 0 < n) : 2 ^ n ≤ 2 * (Nat.totient (2 ^ n)) ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.totient_prime_pow_succ Nat.prime_two]
  have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  calc 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    _ ≤ 2 * (2 ^ k * 2 ^ k) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hk)
    _ = 2 * (2 ^ k * (2 - 1)) ^ 2 := by ring

lemma key : ∀ n : ℕ, (Odd n → n ≤ (Nat.totient n) ^ 2) ∧ n ≤ 2 * (Nat.totient n) ^ 2 := by
  intro n
  refine Nat.recOnPosPrimePosCoprime ?_ ?_ ?_ ?_ n
  · intro p k hp hk
    by_cases h2 : p = 2
    · subst h2
      refine ⟨fun hodd => ?_, pp_two k hk⟩
      exfalso
      have he : Even (2 ^ k) := (Nat.even_pow.2 ⟨even_two, hk.ne'⟩)
      exact (Nat.not_odd_iff_even.2 he) hodd
    · have h3 : 3 ≤ p := by have := hp.two_le; omega
      have h := pp_odd p k hp h3 hk
      exact ⟨fun _ => h, le_trans h (Nat.le_mul_of_pos_left _ (by norm_num))⟩
  · simp
  · simp
  · intro a b ha hb hab iha ihb
    rw [Nat.totient_mul hab]
    constructor
    · intro hodd
      obtain ⟨ha', hb'⟩ := Nat.odd_mul.1 hodd
      calc a * b ≤ (Nat.totient a) ^ 2 * (Nat.totient b) ^ 2 :=
            Nat.mul_le_mul (iha.1 ha') (ihb.1 hb')
        _ = (Nat.totient a * Nat.totient b) ^ 2 := by ring
    · by_cases hao : Odd a
      · calc a * b ≤ (Nat.totient a) ^ 2 * (2 * (Nat.totient b) ^ 2) :=
              Nat.mul_le_mul (iha.1 hao) ihb.2
          _ = 2 * (Nat.totient a * Nat.totient b) ^ 2 := by ring
      · have hae : Even a := Nat.not_odd_iff_even.1 hao
        have hbo : Odd b := by
          have h2a : 2 ∣ a := even_iff_two_dvd.1 hae
          exact Nat.coprime_two_left.1 (Nat.Coprime.coprime_dvd_left h2a hab)
        calc a * b ≤ (2 * (Nat.totient a) ^ 2) * (Nat.totient b) ^ 2 :=
              Nat.mul_le_mul iha.2 (ihb.1 hbo)
          _ = 2 * (Nat.totient a * Nat.totient b) ^ 2 := by ring

end Red2LoglogAux

theorem Conjectures.Goldbach.Red2SameWitnessLoglogModulusBound : (by
  classical
  exact
    let scale := fun X : ℕ => (((Finset.range X).filter Nat.Prime).card : ℝ) / Real.log (Real.log ((X : ℝ) + 16))
    let pass := fun (X : ℕ) (w : ℕ → ℝ) (mu : Bool) (E : ℝ) =>
      ∀ l u : ℕ, l ≤ u → u ≤ X → ∀ q d : ℕ, 0 < q → 0 < d →
        (q : ℝ) ≤ Real.log ((X : ℝ) + 2) → (d : ℝ) ≤ Real.log ((X : ℝ) + 2) →
        ∀ r : ℕ, r < q → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          let value := fun n : ℕ => X - n
          let S := (Finset.Ioc l u).filter (fun n => n.Prime ∧ n < X ∧ n % q = r ∧ d^2 ∣ value n)
          |∑ n ∈ S, w n * (let m := value n / d^2
            if mu then (ArithmeticFunction.moebius m : ℝ) * t ^ ArithmeticFunction.cardFactors m
            else (-t) ^ ArithmeticFunction.cardFactors m)| ≤ E
    ∀ (N : ℕ) (b : Bool) (C : ℝ), 4 ≤ N → Even N → 0 < C →
      1 ≤ scale N →
      (∀ m a : ℕ, 1 ≤ m → (m : ℝ) ≤ (Real.log ((N : ℝ)+2))^3 → Nat.Coprime a m →
        (((Finset.range N).filter (fun p => p.Prime ∧ p % m = a % m)).card : ℝ) ≤
          C * (((Finset.range N).filter Nat.Prime).card : ℝ) / (m.totient : ℝ)) →
      ¬ pass N (fun _ => 1) b (scale N) →
      ∃ l u q d r : ℕ, ∃ t : ℝ,
        l ≤ u ∧ u ≤ N ∧ 0 < q ∧ 0 < d ∧
        (q : ℝ) ≤ Real.log ((N : ℝ) + 2) ∧ (d : ℝ) ≤ Real.log ((N : ℝ) + 2) ∧
        r < q ∧ 0 ≤ t ∧ t ≤ 1 ∧
        let S := (Finset.Ioc l u).filter (fun n => n.Prime ∧ n < N ∧ n % q = r ∧ d^2 ∣ N - n)
        scale N < |∑ n ∈ S, (let m := (N - n) / d^2
          if b then (ArithmeticFunction.moebius m : ℝ) * t ^ ArithmeticFunction.cardFactors m
          else (-t) ^ ArithmeticFunction.cardFactors m)| ∧
        scale N < (S.card : ℝ) ∧
        Odd d ∧
        ((Nat.lcm q (d^2)).totient : ℝ) < C * Real.log (Real.log ((N : ℝ)+16)) ∧
        let B := 2*C^2*(Real.log (Real.log ((N : ℝ)+16)))^2
        (Nat.lcm q (d^2) : ℝ) < B ∧ (q : ℝ) < B ∧ ((d^2 : ℕ) : ℝ) < B)  := by
  intro scale pass N b C h4 hev hC hsc hBT hnp
  obtain ⟨l, u, q, d, r, t, h1, h2, hq, hd, h5, h6, h7, h8, h9, hrest⟩ :=
    Conjectures.Goldbach.Red2SameWitnessLocalTotient N b C h4 hev hC hsc hBT hnp
  refine ⟨l, u, q, d, r, t, h1, h2, hq, hd, h5, h6, h7, h8, h9, ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hrest
  refine ⟨a1, a2, a3, a4, ?_⟩
  have hm0 : 0 < Nat.lcm q (d ^ 2) := Nat.lcm_pos hq (pow_pos hd 2)
  have hkey : ((Nat.lcm q (d ^ 2) : ℕ) : ℝ) ≤
      2 * ((Nat.totient (Nat.lcm q (d ^ 2)) : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast (Red2LoglogAux.key (Nat.lcm q (d ^ 2))).2
  have hφ0 : (0 : ℝ) ≤ ((Nat.totient (Nat.lcm q (d ^ 2)) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm : ((Nat.lcm q (d ^ 2) : ℕ) : ℝ) <
      2 * C ^ 2 * (Real.log (Real.log ((N : ℝ) + 16))) ^ 2 := by
    set L := Real.log (Real.log ((N : ℝ) + 16))
    set φ := ((Nat.totient (Nat.lcm q (d ^ 2)) : ℕ) : ℝ)
    have hsq : φ ^ 2 < (C * L) ^ 2 := by nlinarith
    nlinarith
  have hql : q ≤ Nat.lcm q (d ^ 2) := Nat.le_of_dvd hm0 (Nat.dvd_lcm_left q (d ^ 2))
  have hdl : d ^ 2 ≤ Nat.lcm q (d ^ 2) := Nat.le_of_dvd hm0 (Nat.dvd_lcm_right q (d ^ 2))
  have hql' : (q : ℝ) ≤ ((Nat.lcm q (d ^ 2) : ℕ) : ℝ) := by exact_mod_cast hql
  have hdl' : ((d ^ 2 : ℕ) : ℝ) ≤ ((Nat.lcm q (d ^ 2) : ℕ) : ℝ) := by exact_mod_cast hdl
  exact ⟨hm, lt_of_le_of_lt hql' hm, lt_of_le_of_lt hdl' hm⟩

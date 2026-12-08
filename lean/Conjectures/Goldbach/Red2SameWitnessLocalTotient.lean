import Mathlib

theorem Conjectures.Goldbach.Red2SameWitnessLocalTotient : (by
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
        ((Nat.lcm q (d^2)).totient : ℝ) < C * Real.log (Real.log ((N : ℝ)+16))) := by
  classical
  intro scale pass N b C hN4 hNe hC hscale hdens hnp
  simp only [pass, not_forall, not_le] at hnp
  obtain ⟨l, u, hlu, huN, q, d, hq, hd, hqlog, hdlog, r, hr, t, ht0, ht1, hviol⟩ := hnp
  simp only [one_mul] at hviol
  refine ⟨l, u, q, d, r, t, hlu, huN, hq, hd, hqlog, hdlog, hr, ht0, ht1, ?_⟩
  intro S
  set f : ℕ → ℝ := fun n => (let m := (N - n) / d^2
          if b then (ArithmeticFunction.moebius m : ℝ) * t ^ ArithmeticFunction.cardFactors m
          else (-t) ^ ArithmeticFunction.cardFactors m) with hf
  have hfle : ∀ n, |f n| ≤ 1 := by
    intro n
    simp only [hf]
    split_ifs
    · rw [abs_mul, abs_pow, abs_of_nonneg ht0]
      have h1 : |((ArithmeticFunction.moebius ((N - n) / d ^ 2) : ℤ) : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      have h2 : t ^ ArithmeticFunction.cardFactors ((N - n) / d ^ 2) ≤ 1 := pow_le_one₀ ht0 ht1
      nlinarith [abs_nonneg ((ArithmeticFunction.moebius ((N - n) / d ^ 2) : ℤ) : ℝ),
        pow_nonneg ht0 (ArithmeticFunction.cardFactors ((N - n) / d ^ 2))]
    · rw [abs_pow, abs_neg, abs_of_nonneg ht0]; exact pow_le_one₀ ht0 ht1
  have hSdef : S = (Finset.Ioc l u).filter (fun n => n.Prime ∧ n < N ∧ n % q = r ∧ d^2 ∣ N - n) := rfl
  have hcard : scale N < (S.card : ℝ) := by
    calc scale N < |∑ n ∈ S, f n| := hviol
      _ ≤ ∑ n ∈ S, |f n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ S, (1 : ℝ) := Finset.sum_le_sum (fun n _ => hfle n)
      _ = S.card := by simp
  have hcard1 : 1 < S.card := by
    have : (1 : ℝ) < S.card := lt_of_le_of_lt hscale hcard
    exact_mod_cast this
  have hmemS : ∀ n ∈ S, n.Prime ∧ n < N ∧ n % q = r ∧ d^2 ∣ N - n := by
    intro n hn; rw [hSdef, Finset.mem_filter] at hn; exact hn.2
  have hsub1 : ∀ x : ℕ, (∀ n ∈ S, n = x) → False := by
    intro x hx
    have : S ⊆ {x} := fun n hn => Finset.mem_singleton.mpr (hx n hn)
    have := Finset.card_le_card this
    simp at this; omega
  have hodd : Odd d := by
    by_contra hdo
    rw [Nat.not_odd_iff_even] at hdo
    apply hsub1 2
    intro n hn
    obtain ⟨hp, hnN, _, hdv⟩ := hmemS n hn
    have h2 : 2 ∣ d ^ 2 := dvd_pow (even_iff_two_dvd.mp hdo) two_ne_zero
    have h3 : 2 ∣ N - n := h2.trans hdv
    have h4 : 2 ∣ N := even_iff_two_dvd.mp hNe
    have h5 : 2 ∣ n := by omega
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h5).symm
  obtain ⟨n0, hn0⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨hp0, hn0N, hn0q, hn0d⟩ := hmemS n0 hn0
  set m := Nat.lcm q (d ^ 2) with hm
  have hmod : ∀ n ∈ S, n ≡ n0 [MOD m] := by
    intro n hn
    obtain ⟨_, hnN, hnq, hnd⟩ := hmemS n hn
    have e1 : n ≡ n0 [MOD q] := by unfold Nat.ModEq; rw [hnq, hn0q]
    have e2 : n ≡ N [MOD d ^ 2] := (Nat.modEq_iff_dvd' hnN.le).mpr hnd
    have e3 : n0 ≡ N [MOD d ^ 2] := (Nat.modEq_iff_dvd' hn0N.le).mpr hn0d
    exact (Nat.modEq_and_modEq_iff_modEq_lcm).mp ⟨e1, e2.trans e3.symm⟩
  have hcop : Nat.Coprime n0 m := by
    rw [Nat.Prime.coprime_iff_not_dvd hp0]
    intro hdvd
    apply hsub1 n0
    intro n hn
    have h1 : n ≡ n0 [MOD n0] := (hmod n hn).of_dvd hdvd
    have h2 : n0 ∣ n := (Nat.modEq_zero_iff_dvd).mp (h1.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
    exact ((Nat.prime_dvd_prime_iff_eq hp0 (hmemS n hn).1).mp h2).symm
  have hmpos : 1 ≤ m := Nat.lcm_pos hq (pow_pos hd 2)
  have hmle : (m : ℝ) ≤ (Real.log ((N : ℝ) + 2)) ^ 3 := by
    have h1 : m ≤ q * d ^ 2 := Nat.le_of_dvd (Nat.mul_pos hq (pow_pos hd 2)) (Nat.lcm_dvd_mul _ _)
    have h1' : (m : ℝ) ≤ (q : ℝ) * (d : ℝ) ^ 2 := by exact_mod_cast h1
    have hq0 : (0 : ℝ) ≤ q := by positivity
    have hd0 : (0 : ℝ) ≤ d := by positivity
    calc (m : ℝ) ≤ (q : ℝ) * (d : ℝ) ^ 2 := h1'
      _ ≤ Real.log ((N : ℝ) + 2) * Real.log ((N : ℝ) + 2) ^ 2 := by
        have : (0:ℝ) ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
        gcongr
      _ = _ := by ring
  have hsubD : S ⊆ (Finset.range N).filter (fun p => p.Prime ∧ p % m = n0 % m) := by
    intro n hn
    obtain ⟨hp, hnN, _, _⟩ := hmemS n hn
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hnN, hp, hmod n hn⟩
  have hD := hdens m n0 hmpos hmle hcop
  have hSD : (S.card : ℝ) ≤ C * (((Finset.range N).filter Nat.Prime).card : ℝ) / (m.totient : ℝ) :=
    le_trans (by exact_mod_cast Finset.card_le_card hsubD) hD
  have hLL : 0 < Real.log (Real.log ((N : ℝ) + 16)) := by
    apply Real.log_pos
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9; linarith
    have : (16 : ℝ) ≤ (N : ℝ) + 16 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    linarith
  have hpi : (0 : ℝ) < ((Finset.range N).filter Nat.Prime).card := by
    have h1 : 0 < scale N := lt_of_lt_of_le one_pos hscale
    simp only [scale] at h1
    by_contra hc; push Not at hc
    have : (((Finset.range N).filter Nat.Prime).card : ℝ) = 0 :=
      le_antisymm hc (Nat.cast_nonneg _)
    rw [this, zero_div] at h1; exact lt_irrefl _ h1
  have htot : (0 : ℝ) < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hmpos
  refine ⟨hviol, hcard, hodd, ?_⟩
  have h := lt_of_lt_of_le hcard hSD
  simp only [scale] at h
  rw [div_lt_div_iff₀ hLL htot] at h
  have h' : (m.totient : ℝ) * ((Finset.range N).filter Nat.Prime).card <
      C * Real.log (Real.log ((N : ℝ) + 16)) * ((Finset.range N).filter Nat.Prime).card := by
    linarith
  exact lt_of_mul_lt_mul_right h' hpi.le


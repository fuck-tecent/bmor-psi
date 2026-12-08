import Mathlib

namespace KcRefute146

section
open Finset Nat Real

/-- Helper: for `n ≥ 3`, `centralBinom n ≤ (2n)^sqrt(2n) * 4^(2n/3) * (2n)^(π(2n) - π(n))`. -/
lemma centralBinom_le_mul_prod_bertrand (n : ℕ) (hn : 3 ≤ n) :
    Nat.centralBinom n ≤
      (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
        (2 * n) ^ (Nat.primeCounting (2 * n) - Nat.primeCounting n) := by
  have n_pos : 0 < n := by omega
  have n2_pos : 1 ≤ 2 * n := by omega
  let S_lo := (Finset.range (2 * n / 3 + 1)).filter Nat.Prime
  let S_hi := (Finset.Ioc n (2 * n)).filter Nat.Prime
  have hprod_split : Nat.centralBinom n =
      (∏ p ∈ S_lo, p ^ (Nat.centralBinom n).factorization p) *
      (∏ p ∈ S_hi, p ^ (Nat.centralBinom n).factorization p) := by
    have hdisj : Disjoint S_lo S_hi := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [S_lo, S_hi, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hp1 hp2
      omega
    rw [← Finset.prod_union hdisj]
    refine (Eq.trans ?_ n.prod_pow_factorization_centralBinom).symm
    apply Finset.prod_subset
    · intro p hp
      simp only [Finset.mem_union, S_lo, S_hi, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hp ⊢
      rcases hp with ⟨h1, _⟩ | ⟨⟨_, h1⟩, _⟩ <;> omega
    · intro p hp hp_not
      rw [Finset.mem_range, Nat.lt_succ_iff] at hp
      by_cases hp_prime : p.Prime
      · simp only [Finset.mem_union, S_lo, S_hi, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hp_not
        have hgt : 2 * n / 3 < p := by
          by_contra hle; exact hp_not (Or.inl ⟨by omega, hp_prime⟩)
        have hle : p ≤ n := by
          by_contra hgt_n; exact hp_not (Or.inr ⟨⟨by omega, hp⟩, hp_prime⟩)
        have h3 : 2 * n < 3 * p := by omega
        rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega) hle h3, pow_zero]
      · rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom hp_prime, pow_zero]
  rw [hprod_split]
  apply Nat.mul_le_mul
  · rw [← Finset.prod_filter_mul_prod_filter_not S_lo (· ≤ Nat.sqrt (2 * n))]
    apply Nat.mul_le_mul
    · refine (Finset.prod_le_prod fun p _ =>
        Nat.pow_factorization_choose_le (mul_pos two_pos n_pos)).trans ?_
      rw [Finset.prod_const]
      refine Nat.pow_le_pow_right n2_pos ?_
      have hsub : S_lo.filter (· ≤ Nat.sqrt (2 * n)) ⊆ Finset.Icc 1 (Nat.sqrt (2 * n)) := by
        intro p hp
        simp only [Finset.mem_filter, S_lo, Finset.mem_Icc] at hp ⊢
        exact ⟨hp.1.2.one_lt.le, hp.2⟩
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod (g := id) fun p hp => ?_).trans ?_
      · simp only [Finset.mem_filter, S_lo] at hp
        have hle1 : (Nat.centralBinom n).factorization p ≤ 1 :=
          Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp <| not_le.1 hp.2)
        exact (Nat.pow_le_pow_right hp.1.2.one_lt.le hle1).trans (by simp)
      · unfold primorial
        apply Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
        intro p hp _
        exact (Finset.mem_filter.mp hp).2.one_lt.le
  · have hcard : S_hi.card = Nat.primeCounting (2 * n) - Nat.primeCounting n := by
      unfold Nat.primeCounting Nat.primeCounting'
      rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      have hsub : (Finset.range (n + 1)).filter Nat.Prime ⊆ (Finset.range (2 * n + 1)).filter Nat.Prime := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
        exact ⟨by omega, hp.2⟩
      rw [← Finset.card_sdiff_of_subset hsub]
      congr 1
      ext p
      simp only [S_hi, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        exact ⟨⟨by omega, hp⟩, fun h => by omega⟩
      · rintro ⟨⟨h1, hp⟩, h2⟩
        have hgt : n < p := by by_contra hle; exact h2 ⟨by omega, hp⟩
        exact ⟨⟨hgt, by omega⟩, hp⟩
    calc ∏ p ∈ S_hi, p ^ (Nat.centralBinom n).factorization p
        ≤ ∏ _p ∈ S_hi, (2 * n) := by
          apply Finset.prod_le_prod
          intro p hp
          simp only [S_hi, Finset.mem_filter, Finset.mem_Ioc] at hp
          have hle1 : (Nat.centralBinom n).factorization p ≤ 1 := by
            apply Nat.factorization_choose_le_one
            nlinarith
          exact (Nat.pow_le_pow_right hp.2.one_lt.le hle1).trans (by simpa using hp.1.2)
      _ = (2 * n) ^ S_hi.card := by rw [Finset.prod_const]
      _ = (2 * n) ^ (Nat.primeCounting (2 * n) - Nat.primeCounting n) := by rw [hcard]


theorem bertrand_quant (n : ℕ) (hn : 20000000 ≤ n) :
    Real.log 2 / 6 * (n : ℝ) / Real.log (n : ℝ) ≤ ((Nat.primeCounting (2 * n) - Nat.primeCounting n : ℕ) : ℝ) := by
  set D : ℕ := Nat.primeCounting (2 * n) - Nat.primeCounting n
  have h4_lt : 4 ^ n < n * Nat.centralBinom n :=
    Nat.four_pow_lt_mul_centralBinom n (by omega)
  have hcb_le := centralBinom_le_mul_prod_bertrand n (by omega)
  have hcomb : 4 ^ n < n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ D) :=
    lt_of_lt_of_le h4_lt (Nat.mul_le_mul_left n hcb_le)
  have hcomb_r : (4 : ℝ) ^ n < (n : ℝ) * ((2 * (n : ℝ)) ^ Nat.sqrt (2 * n) * (4 : ℝ) ^ (2 * n / 3) * (2 * (n : ℝ)) ^ D) := by
    exact_mod_cast hcomb
  have h4n_pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have hlog_ineq : Real.log ((4 : ℝ) ^ n) <
      Real.log ((n : ℝ) * ((2 * (n : ℝ)) ^ Nat.sqrt (2 * n) * (4 : ℝ) ^ (2 * n / 3) * (2 * (n : ℝ)) ^ D)) :=
    Real.log_lt_log h4n_pos hcomb_r
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by linarith
  rw [Real.log_pow, Real.log_mul hn_pos.ne' (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow] at hlog_ineq
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have h2n3_le : ((2 * n / 3 : ℕ) : ℝ) ≤ 2 * (n : ℝ) / 3 := by
    have : 3 * (2 * n / 3) ≤ 2 * n := Nat.mul_div_le (2 * n) 3
    have hcast : (3 : ℝ) * ((2 * n / 3 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast this
    linarith
  have hsqrt_le : (Nat.sqrt (2 * n) : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
    have : Nat.sqrt (2 * n) * Nat.sqrt (2 * n) ≤ 2 * n := Nat.sqrt_le (2 * n)
    have hcast : (Nat.sqrt (2 * n) : ℝ) * (Nat.sqrt (2 * n) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast this
    nlinarith
  set r : ℝ := Real.sqrt (Real.sqrt (2 * (n : ℝ)))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h2n_pos)
  have hr2 : r ^ 2 = Real.sqrt (2 * (n : ℝ)) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hr4 : r ^ 4 = 2 * (n : ℝ) := by
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (2 * (n : ℝ))) ^ 2 := by rw [hr2]
      _ = 2 * (n : ℝ) := Real.sq_sqrt h2n_pos.le
  have hr_ge72 : (72 : ℝ) ≤ r := by
    by_contra hlt
    push Not at hlt
    have h1 : r ^ 2 < 72 ^ 2 := by nlinarith
    have h2 : r ^ 4 < 72 ^ 4 := by nlinarith
    have h3 : (40000000 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : 40000000 ≤ 2 * n)
    linarith
  have hlog2n_le : Real.log (2 * (n : ℝ)) ≤ 4 * r := by
    have h1 : Real.log (2 * (n : ℝ)) = 4 * Real.log r := by
      rw [← hr4, Real.log_pow]; ring
    have h2 : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr_pos
    linarith
  have hlogn_le : Real.log (n : ℝ) ≤ Real.log (2 * (n : ℝ)) :=
    Real.log_le_log hn_pos (by linarith)
  have hlog2n_nonneg : 0 ≤ Real.log (2 * (n : ℝ)) :=
    Real.log_nonneg (by linarith [show (1 : ℝ) ≤ n from by exact_mod_cast (by omega : 1 ≤ n)])
  have herr_bound : Real.log (n : ℝ) + (Nat.sqrt (2 * n) : ℝ) * Real.log (2 * (n : ℝ)) ≤ 8 * r ^ 3 := by
    have h1 : (Nat.sqrt (2 * n) : ℝ) * Real.log (2 * (n : ℝ)) ≤ r ^ 2 * (4 * r) := by
      rw [hr2]
      exact mul_le_mul hsqrt_le hlog2n_le hlog2n_nonneg (Real.sqrt_nonneg _)
    have h2 : 4 * r ≤ 4 * r ^ 3 := by nlinarith
    nlinarith
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have herr_small : 8 * r ^ 3 ≤ (n : ℝ) * Real.log 2 / 3 := by
    have : 0 < r ^ 3 := by positivity
    nlinarith
  have hD_mul : (n : ℝ) * Real.log 2 / 3 ≤ (D : ℝ) * Real.log (2 * (n : ℝ)) := by
    have hlog4_pos : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
    have h2n3_mul : ((2 * n / 3 : ℕ) : ℝ) * Real.log 4 ≤ (2 * (n : ℝ) / 3) * Real.log 4 :=
      mul_le_mul_of_nonneg_right h2n3_le hlog4_pos.le
    rw [hlog4] at hlog_ineq h2n3_mul
    linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog2_le_logn : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n))
  have hlog2n_le_2logn : Real.log (2 * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
    rw [Real.log_mul (by norm_num) hn_pos.ne']
    linarith
  rw [div_le_iff₀ hlogn_pos]
  have hD_nonneg : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  nlinarith

end

lemma card_filter_prime_Ioc (n : ℕ) :
    ((Finset.Ioc n (2 * n)).filter Nat.Prime).card = Nat.primeCounting (2 * n) - Nat.primeCounting n := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  have hsub : (Finset.range (n + 1)).filter Nat.Prime ⊆ (Finset.range (2 * n + 1)).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  rw [← Finset.card_sdiff_of_subset hsub]
  congr 1
  ext p
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩
    exact ⟨⟨by omega, hp⟩, fun h => by omega⟩
  · rintro ⟨⟨h1, hp⟩, h2⟩
    have hgt : n < p := by by_contra hle; exact h2 ⟨by omega, hp⟩
    exact ⟨⟨hgt, by omega⟩, hp⟩

lemma triv_char_apply (a : ZMod 1) : (1 : DirichletCharacter ℂ 1) a = 1 := by
  rw [Subsingleton.elim a 1, MulChar.map_one]

/-- On `(n, 2n]` the `z = n` roughness filter selects exactly the primes. -/
lemma rough_sum_eq (n : ℕ) (hn : 2 ≤ n) :
    ∑ m ∈ Finset.Ioc n (2 * n),
        (if m = 1 ∨ (n : ℝ) < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0)
      = -(((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℂ) := by
  rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_Ioc] at hm
  have hm1 : m ≠ 1 := by omega
  by_cases hp : m.Prime
  · have hmf : m.minFac = m := hp.minFac_eq
    have hlt : (n : ℝ) < (m.minFac : ℝ) := by rw [hmf]; exact_mod_cast hm.1
    rw [if_pos (Or.inr hlt), ArithmeticFunction.moebius_apply_prime hp, if_pos hp]
    simp
  · have hnot : ¬ (m = 1 ∨ (n : ℝ) < (m.minFac : ℝ)) := by
      rintro (h | h)
      · exact hm1 h
      · have hle : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hp
        have h' : n < m.minFac := by exact_mod_cast h
        have : (n + 1) ^ 2 ≤ m.minFac ^ 2 := Nat.pow_le_pow_left h' 2
        nlinarith
    rw [if_neg hnot, if_neg hp]
    simp

theorem refute : ¬ (let bad := fun (x ζ A₀ : ℝ) (H : ℕ) => ∃ (d : ℕ) (_ : NeZero d) (χ : DirichletCharacter ℂ d), χ.IsPrimitive ∧ 1 < d ∧ (∃ s₀ : ℂ, DirichletCharacter.LFunction χ s₀ = 0 ∧ 1 - 2 * (Real.log x) ^ (-ζ) * (Real.log (Real.log x)) ^ 2 < s₀.re ∧ |s₀.im| ≤ x ^ 4) ∧ ∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ (Real.log x) ^ A₀ ∧ d ∣ H ^ κ; ∀ (ζ A₀ δ A₁ : ℝ), 5 / 6 ≤ ζ → 0 < A₀ → 0 < δ → 0 < A₁ → ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  let L := Real.log x;
  let z := Real.exp (L ^ ζ);
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x → ¬ bad x ζ A₀ N.natAbs →
    ∀ M₁ : ℕ, x ^ δ ≤ (M₁ : ℝ) → (M₁ : ℝ) ≤ x →
      ∀ u v : ℕ, M₁ ≤ u → v ≤ 2 * M₁ →
        ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 → ∀ w : ℝ, |w| ≤ x ^ 3 →
          ∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q), (∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ L ^ A₀ ∧ q = N.natAbs ^ κ) →
            ∀ t : ℝ, |t| ≤ x ^ 3 →
              ‖∑ m ∈ Finset.Ioc u v, (if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) * (if Nat.Coprime m N.natAbs then (1 : ℂ) else 0) * ξ (m : ZMod q) * ((m : ℂ) ^ (-(σ : ℂ) + Complex.I * ((w + t : ℝ) : ℂ))) * (((M₁ : ℝ) ^ σ : ℝ) : ℂ)‖ ≤ (M₁ : ℝ) * L ^ (-A₁)) := by
  intro h
  obtain ⟨x₀, -, H⟩ := h 1 1 (1 / 2) 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, x₀ ≤ n ∧ 20000000 ≤ n :=
    ⟨max ⌈x₀⌉₊ 20000000, le_trans (Nat.le_ceil x₀) (by exact_mod_cast le_max_left _ _), le_max_right _ _⟩
  have hnR : (20000000 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnpos : (0 : ℝ) < n := by linarith
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlogn : 24 * Real.log 2 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by positivity) (by norm_num; linarith)
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith
  have hlogpos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  have key := H n hn1 1 one_ne_zero (by simp; linarith)
    (by
      rintro ⟨d, _, χ, -, hd, -, κ, -, -, hdvd⟩
      simp at hdvd
      omega)
    n (by
      calc (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = n := Real.rpow_one _)
    le_rfl n (2 * n) le_rfl le_rfl 0 le_rfl zero_le_one 0 (by simp only [abs_zero]; positivity)
    1 (1 : DirichletCharacter ℂ 1) ⟨1, le_rfl, by simpa [Real.rpow_one] using hlog1, by simp⟩
    0 (by simp only [abs_zero]; positivity)
  simp only [Real.rpow_one, Real.exp_log hnpos, Int.natAbs_one, Nat.coprime_one_right_eq_true,
    if_true, mul_one, triv_char_apply, Complex.ofReal_zero, neg_zero, add_zero, mul_zero, zero_add,
    Complex.cpow_zero, Real.rpow_zero, Complex.ofReal_one] at key
  rw [rough_sum_eq n (by omega), norm_neg, Complex.norm_natCast, card_filter_prime_Ioc] at key
  have hb := bertrand_quant n hn2
  have hrpow : Real.log (n : ℝ) ^ (-(2 : ℝ)) = (Real.log (n : ℝ) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hlogpos.le, Real.rpow_two]
  rw [hrpow] at key
  have h1 : Real.log 2 / 6 * (n : ℝ) / Real.log (n : ℝ) ≤ (n : ℝ) * (Real.log (n : ℝ) ^ 2)⁻¹ := hb.trans key
  rw [div_le_iff₀ hlogpos] at h1
  have h2 : (n : ℝ) * (Real.log (n : ℝ) ^ 2)⁻¹ * Real.log (n : ℝ) = (n : ℝ) / Real.log (n : ℝ) := by
    field_simp
  rw [h2, le_div_iff₀ hlogpos] at h1
  have h3 : 6 < Real.log 2 * Real.log (n : ℝ) := by nlinarith
  have h4 : Real.log 2 / 6 * (n : ℝ) * Real.log (n : ℝ) = (Real.log 2 * Real.log (n : ℝ)) / 6 * n := by ring
  rw [h4] at h1
  nlinarith

end KcRefute146

theorem Conjectures.Cuts.Refute1d45f0c8686d66938bef3815 : ¬ (let bad := fun (x ζ A₀ : ℝ) (H : ℕ) => ∃ (d : ℕ) (_ : NeZero d) (χ : DirichletCharacter ℂ d), χ.IsPrimitive ∧ 1 < d ∧ (∃ s₀ : ℂ, DirichletCharacter.LFunction χ s₀ = 0 ∧ 1 - 2 * (Real.log x) ^ (-ζ) * (Real.log (Real.log x)) ^ 2 < s₀.re ∧ |s₀.im| ≤ x ^ 4) ∧ ∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ (Real.log x) ^ A₀ ∧ d ∣ H ^ κ; ∀ (ζ A₀ δ A₁ : ℝ), 5 / 6 ≤ ζ → 0 < A₀ → 0 < δ → 0 < A₁ → ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  let L := Real.log x;
  let z := Real.exp (L ^ ζ);
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x → ¬ bad x ζ A₀ N.natAbs →
    ∀ M₁ : ℕ, x ^ δ ≤ (M₁ : ℝ) → (M₁ : ℝ) ≤ x →
      ∀ u v : ℕ, M₁ ≤ u → v ≤ 2 * M₁ →
        ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 → ∀ w : ℝ, |w| ≤ x ^ 3 →
          ∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q), (∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ L ^ A₀ ∧ q = N.natAbs ^ κ) →
            ∀ t : ℝ, |t| ≤ x ^ 3 →
              ‖∑ m ∈ Finset.Ioc u v, (if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) * (if Nat.Coprime m N.natAbs then (1 : ℂ) else 0) * ξ (m : ZMod q) * ((m : ℂ) ^ (-(σ : ℂ) + Complex.I * ((w + t : ℝ) : ℂ))) * (((M₁ : ℝ) ^ σ : ℝ) : ℂ)‖ ≤ (M₁ : ℝ) * L ^ (-A₁)) := by
  exact KcRefute146.refute

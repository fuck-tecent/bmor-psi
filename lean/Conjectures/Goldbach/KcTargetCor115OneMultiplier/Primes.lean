import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

/-! Primes in a residue class in a short multiplicative interval `(Z, (1 + 1/(2k)) Z]`, from the
progression bound `Conjectures.Goldbach.GrhProgressionError` (on main) and the GRH of `Main`.
Owner KPC (block cor115). -/

namespace KcCor115.C115

open Finset

/-- The non-prime prime powers up to `X` number at most `√X log₂ X`. -/
lemma card_ppow_le (X : ℕ) :
    ((Finset.range (X + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card ≤
      Nat.sqrt X * Nat.log 2 X := by
  classical
  set S := (Finset.range (X + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime) with hS
  have key : ∀ n ∈ S, ∃ p j : ℕ, p.Prime ∧ 2 ≤ j ∧ p ^ j = n ∧ n ≤ X := by
    intro n hn
    obtain ⟨hr, hpp, hnp⟩ := by simpa only [hS, Finset.mem_filter, Finset.mem_range] using hn
    obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    refine ⟨p, j, hp, ?_, rfl, by omega⟩
    by_contra h
    have : j = 1 := by omega
    subst this
    exact hnp (by simpa using hp)
  let f : ℕ → ℕ × ℕ := fun n => (n.minFac, n.factorization n.minFac)
  have hmaps : ∀ n ∈ S, f n ∈ Finset.Icc 1 (Nat.sqrt X) ×ˢ Finset.Icc 1 (Nat.log 2 X) := by
    intro n hn
    obtain ⟨p, j, hp, hj, rfl, hX⟩ := key n hn
    have hmf : (p ^ j).minFac = p := Nat.Prime.pow_minFac hp (by omega)
    have hfac : (p ^ j).factorization p = j := by
      rw [Nat.Prime.factorization_pow hp]; simp
    simp only [f, hmf, hfac, Finset.mem_product, Finset.mem_Icc]
    have hp2 : 2 ≤ p := hp.two_le
    have hpp : p * p ≤ X := by
      have : p ^ 2 ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj
      nlinarith
    refine ⟨⟨hp.one_lt.le, Nat.le_sqrt.mpr hpp⟩, ⟨by omega, ?_⟩⟩
    apply Nat.le_log_of_pow_le (by norm_num)
    exact le_trans (Nat.pow_le_pow_left hp2 j) hX
  have hinj : Set.InjOn f S := by
    intro n hn n' hn' h
    obtain ⟨p, j, hp, hj, rfl, _⟩ := key n hn
    obtain ⟨p', j', hp', hj', rfl, _⟩ := key n' hn'
    have hmf : (p ^ j).minFac = p := Nat.Prime.pow_minFac hp (by omega)
    have hmf' : (p' ^ j').minFac = p' := Nat.Prime.pow_minFac hp' (by omega)
    have hfac : (p ^ j).factorization p = j := by
      rw [Nat.Prime.factorization_pow hp]; simp
    have hfac' : (p' ^ j').factorization p' = j' := by
      rw [Nat.Prime.factorization_pow hp']; simp
    simp only [f, hmf, hmf', hfac, hfac', Prod.mk.injEq] at h
    rw [h.1, h.2]
  have := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc] at this
  simpa using this

/-- The von Mangoldt sum over a set of integers up to `X` is at most
`log X` times (the number of its primes plus the non-prime prime powers up to `X`). -/
lemma vm_sum_le (X : ℕ) (S : Finset ℕ) (hS : ∀ n ∈ S, n ≤ X) :
    ∑ n ∈ S, ArithmeticFunction.vonMangoldt n ≤
      Real.log (X : ℝ) * (((S.filter Nat.Prime).card : ℝ) +
        (((Finset.range (X + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card : ℝ)) := by
  classical
  have hX0 : ∀ n ∈ S, ArithmeticFunction.vonMangoldt n ≤ Real.log (X : ℝ) := by
    intro n hn
    refine le_trans ArithmeticFunction.vonMangoldt_le_log ?_
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp only [Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg X
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hS n hn)
  have hpt : ∀ n ∈ S, ArithmeticFunction.vonMangoldt n ≤
      (if n.Prime then Real.log (X : ℝ) else 0) +
        (if IsPrimePow n ∧ ¬ n.Prime then Real.log (X : ℝ) else 0) := by
    intro n hn
    have hlog : 0 ≤ Real.log (X : ℝ) := Real.log_natCast_nonneg X
    have hX := hX0 n hn
    have hv0 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    by_cases hpp : IsPrimePow n
    · split_ifs <;> first | linarith | (exfalso; tauto)
    · have h0 := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
      split_ifs <;> linarith
  refine le_trans (Finset.sum_le_sum hpt) ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_add]
  have hsub : S.filter (fun n => IsPrimePow n ∧ ¬ n.Prime) ⊆
      (Finset.range (X + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime) := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hS n hn.1)), hn.2⟩
  have hc : ((S.filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card : ℝ) ≤
      (((Finset.range (X + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hlog : 0 ≤ Real.log (X : ℝ) := Real.log_natCast_nonneg X
  nlinarith

/-- The progression bound with the GRH of `Main`. -/
lemma progression_bound : ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
    |(∑ n ∈ (Finset.range (X + 1)).filter (fun n => n % q = a % q),
        ArithmeticFunction.vonMangoldt n) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
      C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 :=
  Conjectures.Goldbach.GrhProgressionError
    (fun Q _ χ s h0 h1 hz => LFunction_eq_zero_re Q χ s h0 h1 hz)

/-- `ψ(X₂) - ψ(X₁)` is the sum over `(X₁, X₂]`. -/
lemma psi_diff (c : ℕ → Prop) [DecidablePred c] (X₁ X₂ : ℕ) (h : X₁ ≤ X₂) :
    ∑ n ∈ (Finset.range (X₂ + 1)).filter c, ArithmeticFunction.vonMangoldt n -
      ∑ n ∈ (Finset.range (X₁ + 1)).filter c, ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ (Finset.Ioc X₁ X₂).filter c, ArithmeticFunction.vonMangoldt n := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_range_add_sum_Ico _ (show X₁ + 1 ≤ X₂ + 1 by omega),
    Finset.Ico_add_one_add_one_eq_Ioc]
  ring

/-- `log₂ X ≤ 2 log X`. -/
lemma natLog_two_le (X : ℕ) (hX : 1 ≤ X) : ((Nat.log 2 X : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
  have h1 : 2 ^ (Nat.log 2 X) ≤ X := Nat.pow_log_le_self 2 (by omega)
  have h2 : ((2 : ℝ) ^ (Nat.log 2 X)) ≤ (X : ℝ) := by exact_mod_cast h1
  have h3 : ((Nat.log 2 X : ℕ) : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
    have := Real.log_le_log (by positivity) h2
    rwa [Real.log_pow] at this
  have h4 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have h5 : (0 : ℝ) ≤ ((Nat.log 2 X : ℕ) : ℝ) := by positivity
  nlinarith

/-- The eventual size condition. -/
lemma ev_primes (k C : ℝ) (hk : 0 < k) (hC : 0 < C) :
    ∀ᶠ Z : ℝ in Filter.atTop, 16 ≤ Z ∧
      1 + (27 * C + 8) * (Real.sqrt Z * Real.log Z ^ 2) ≤ 3 / (16 * k) * Z ^ ((3 : ℝ) / 4) := by
  have ho := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 1 / 4 by norm_num)).bound
    (show (0 : ℝ) < 3 / (64 * k * (27 * C + 8)) by positivity)
  have hp := (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 4 by norm_num)).eventually
    (Filter.eventually_ge_atTop (64 * k / 3))
  filter_upwards [Filter.eventually_ge_atTop (16 : ℝ), ho, hp] with Z hZ hZo hZp
  have hZ0 : 0 < Z := by linarith
  refine ⟨hZ, ?_⟩
  have hl0 : 0 ≤ Real.log Z := Real.log_nonneg (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hl0 _),
    abs_of_nonneg (Real.rpow_nonneg hZ0.le _)] at hZo
  have e2 : Real.log Z ^ (2 : ℝ) = Real.log Z ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e2] at hZo
  have es : Real.sqrt Z * Z ^ ((1 : ℝ) / 4) = Z ^ ((3 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hZ0]; norm_num
  have hs0 : 0 ≤ Real.sqrt Z := Real.sqrt_nonneg _
  have h1 : Real.sqrt Z * Real.log Z ^ 2 ≤ 3 / (64 * k * (27 * C + 8)) * Z ^ ((3 : ℝ) / 4) := by
    calc Real.sqrt Z * Real.log Z ^ 2 ≤ Real.sqrt Z *
          (3 / (64 * k * (27 * C + 8)) * Z ^ ((1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left hZo hs0
      _ = 3 / (64 * k * (27 * C + 8)) * (Real.sqrt Z * Z ^ ((1 : ℝ) / 4)) := by ring
      _ = _ := by rw [es]
  have h2 : (27 * C + 8) * (Real.sqrt Z * Real.log Z ^ 2) ≤ 3 / (64 * k) * Z ^ ((3 : ℝ) / 4) := by
    have hc : 0 < 27 * C + 8 := by linarith
    calc (27 * C + 8) * (Real.sqrt Z * Real.log Z ^ 2)
        ≤ (27 * C + 8) * (3 / (64 * k * (27 * C + 8)) * Z ^ ((3 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left h1 hc.le
      _ = 3 / (64 * k) * Z ^ ((3 : ℝ) / 4) := by field_simp
  have h3 : 1 ≤ 3 / (64 * k) * Z ^ ((3 : ℝ) / 4) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have h4 : 3 / (64 * k) * Z ^ ((3 : ℝ) / 4) + 3 / (64 * k) * Z ^ ((3 : ℝ) / 4) ≤
      3 / (16 * k) * Z ^ ((3 : ℝ) / 4) := by
    have : 0 ≤ Z ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hZ0.le _
    have e : 3 / (16 * k) = 2 * (3 / (64 * k)) + 2 * (3 / (64 * k)) := by field_simp; ring
    rw [e]
    have : 0 ≤ 3 / (64 * k) * Z ^ ((3 : ℝ) / 4) := by positivity
    nlinarith
  linarith

set_option maxHeartbeats 1000000 in
/-- Primes of a reduced class `r` modulo `m ≤ Z^(1/4)` in `(Z, (1 + 1/(2k)) Z]`. -/
theorem primes_in_class (k : ℕ) (hk : 1 ≤ k) : ∃ Z₀ : ℝ, 0 < Z₀ ∧ ∀ Z : ℝ, Z₀ ≤ Z →
    ∀ m r : ℕ, 1 ≤ m → (m : ℝ) ^ 4 ≤ Z → Nat.Coprime r m →
      Z / (4 * (k : ℝ) * (m : ℝ) * Real.log Z) ≤
        (((Finset.Ioc ⌊Z⌋₊ ⌊(1 + 1 / (2 * (k : ℝ))) * Z⌋₊).filter
          (fun p => p.Prime ∧ p % m = r % m)).card : ℝ) := by
  classical
  obtain ⟨C, hC, hG⟩ := progression_bound
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨Z₀, hZ₀⟩ := Filter.eventually_atTop.mp (ev_primes (k : ℝ) C hk0 hC)
  refine ⟨max Z₀ 16, by positivity, ?_⟩
  intro Z hZ m r hm hmZ hcop
  obtain ⟨hZ16, hZev⟩ := hZ₀ Z (le_trans (le_max_left _ _) hZ)
  have hZ0 : 0 < Z := by linarith
  set c : ℝ := 1 + 1 / (2 * (k : ℝ)) with hcdef
  have hc1 : 1 ≤ c := by rw [hcdef]; have : 0 ≤ 1 / (2 * (k : ℝ)) := by positivity
                         linarith
  have hc2 : c ≤ 2 := by
    rw [hcdef]
    have : 1 / (2 * (k : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    linarith
  set X₁ := ⌊Z⌋₊ with hX₁
  set X₂ := ⌊c * Z⌋₊ with hX₂
  have hX₁le : (X₁ : ℝ) ≤ Z := Nat.floor_le hZ0.le
  have hX₁gt : Z - 1 < (X₁ : ℝ) := by have := Nat.lt_floor_add_one Z; linarith
  have hX₂le : (X₂ : ℝ) ≤ c * Z := Nat.floor_le (by positivity)
  have hX₂gt : c * Z - 1 < (X₂ : ℝ) := by have := Nat.lt_floor_add_one (c * Z); linarith
  have hX12 : X₁ ≤ X₂ := Nat.floor_le_floor (by nlinarith)
  have hX₁2 : 2 ≤ X₁ := by
    have : (2 : ℝ) < X₁ := by linarith
    exact_mod_cast this.le
  have hX₂2 : 2 ≤ X₂ := le_trans hX₁2 hX12
  have hm0 : 0 < m := by omega
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  -- m ≤ Z^(1/4) and m ≤ Z
  have hmq : (m : ℝ) ≤ Z ^ ((1 : ℝ) / 4) := by
    have e : (m : ℝ) = ((m : ℝ) ^ 4) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [e]
    exact Real.rpow_le_rpow (by positivity) hmZ (by norm_num)
  have hmZ' : (m : ℝ) ≤ Z := by
    have : (m : ℝ) ≤ (m : ℝ) ^ 4 := by
      calc (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (m : ℝ) ^ 4 := pow_le_pow_right₀ hmR (by norm_num)
    linarith
  -- the progression bounds
  have hG1 := hG m r X₁ hm0 hcop hX₁2
  have hG2 := hG m r X₂ hm0 hcop hX₂2
  set S := (Finset.Ioc X₁ X₂).filter (fun n => n % m = r % m) with hSdef
  have hdiff := psi_diff (fun n => n % m = r % m) X₁ X₂ hX12
  have hφ1 : (1 : ℝ) ≤ (Nat.totient m : ℝ) := by
    have : 1 ≤ Nat.totient m := Nat.totient_pos.mpr hm0
    exact_mod_cast this
  have hφm : (Nat.totient m : ℝ) ≤ m := by exact_mod_cast Nat.totient_le m
  -- size of the errors
  have hlogZ : 0 < Real.log Z := Real.log_pos (by linarith)
  have hsq : ∀ X : ℕ, (X : ℝ) ≤ 2 * Z → 2 ≤ X →
      C * Real.sqrt (X : ℝ) * (Real.log (2 * (m : ℝ) * (X : ℝ))) ^ 2 ≤
        C * (3 / 2 * Real.sqrt Z) * (9 * Real.log Z ^ 2) := by
    intro X hX hX2
    have hX2' : (2 : ℝ) ≤ X := by exact_mod_cast hX2
    have h1 : Real.sqrt (X : ℝ) ≤ 3 / 2 * Real.sqrt Z := by
      have : Real.sqrt (X : ℝ) ≤ Real.sqrt (2 * Z) := Real.sqrt_le_sqrt hX
      rw [Real.sqrt_mul (by norm_num)] at this
      have h2 : Real.sqrt 2 ≤ 3 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg Z)
      linarith
    have h2 : Real.log (2 * (m : ℝ) * (X : ℝ)) ≤ 3 * Real.log Z := by
      rw [← Real.log_rpow hZ0]
      apply Real.log_le_log (by positivity)
      have : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
      rw [this, Real.rpow_natCast]
      have : 2 * (m : ℝ) * (X : ℝ) ≤ 2 * Z * (2 * Z) := by
        have := mul_le_mul hmZ' hX (by positivity) hZ0.le
        nlinarith
      nlinarith
    have h3 : 0 ≤ Real.log (2 * (m : ℝ) * (X : ℝ)) :=
      Real.log_nonneg (by nlinarith)
    have h4 : Real.log (2 * (m : ℝ) * (X : ℝ)) ^ 2 ≤ 9 * Real.log Z ^ 2 := by nlinarith
    have hs : 0 ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
    calc C * Real.sqrt (X : ℝ) * (Real.log (2 * (m : ℝ) * (X : ℝ))) ^ 2
        ≤ C * (3 / 2 * Real.sqrt Z) * (Real.log (2 * (m : ℝ) * (X : ℝ))) ^ 2 := by gcongr
      _ ≤ C * (3 / 2 * Real.sqrt Z) * (9 * Real.log Z ^ 2) := by gcongr
  have hE1 := hsq X₁ (by linarith) hX₁2
  have hE2 := hsq X₂ (by nlinarith) hX₂2
  -- the lower bound for the von Mangoldt sum over the class
  set Psi := ∑ n ∈ S, ArithmeticFunction.vonMangoldt n with hPsi
  have hlow : ((X₂ : ℝ) - X₁) / (m : ℝ) - 27 * C * (Real.sqrt Z * Real.log Z ^ 2) ≤ Psi := by
    rw [← hdiff]
    have a1 := (abs_le.mp hG1).2
    have a2 := (abs_le.mp hG2).1
    have hd0 : 0 ≤ (X₂ : ℝ) - X₁ := by
      have : (X₁ : ℝ) ≤ X₂ := by exact_mod_cast hX12
      linarith
    have hdiv : ((X₂ : ℝ) - X₁) / (m : ℝ) ≤ ((X₂ : ℝ) - X₁) / (Nat.totient m : ℝ) :=
      div_le_div_of_nonneg_left hd0 (by linarith) hφm
    have e : ((X₂ : ℝ) - X₁) / (Nat.totient m : ℝ) =
        (X₂ : ℝ) / (Nat.totient m : ℝ) - (X₁ : ℝ) / (Nat.totient m : ℝ) := by ring
    nlinarith
  -- the upper bound by the primes
  have hup := vm_sum_le X₂ S (fun n hn => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2)
  set Q : ℝ := (((Finset.range (X₂ + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card : ℝ)
    with hQ
  have hQb : Q ≤ 5 * (Real.sqrt Z * Real.log Z) := by
    have h1 := card_ppow_le X₂
    have h1' : Q ≤ ((Nat.sqrt X₂ : ℕ) : ℝ) * ((Nat.log 2 X₂ : ℕ) : ℝ) := by
      rw [hQ]; exact_mod_cast h1
    have h2 : ((Nat.sqrt X₂ : ℕ) : ℝ) ≤ 3 / 2 * Real.sqrt Z := by
      refine le_trans Real.nat_sqrt_le_real_sqrt ?_
      have : Real.sqrt (X₂ : ℝ) ≤ Real.sqrt (2 * Z) := Real.sqrt_le_sqrt (by nlinarith)
      rw [Real.sqrt_mul (by norm_num)] at this
      have h2 : Real.sqrt 2 ≤ 3 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg Z)
      linarith
    have h3 : ((Nat.log 2 X₂ : ℕ) : ℝ) ≤ 2 * (5 / 4 * Real.log Z) := by
      refine le_trans (natLog_two_le X₂ (by omega)) ?_
      have : Real.log (X₂ : ℝ) ≤ Real.log (2 * Z) := Real.log_le_log (by positivity)
        (by nlinarith)
      rw [Real.log_mul (by norm_num) hZ0.ne'] at this
      have h16 : Real.log 16 ≤ Real.log Z := Real.log_le_log (by norm_num) hZ16
      have e16 : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
      linarith
    have h0 : 0 ≤ ((Nat.log 2 X₂ : ℕ) : ℝ) := Nat.cast_nonneg _
    have h0' : 0 ≤ Real.sqrt Z := Real.sqrt_nonneg _
    calc Q ≤ ((Nat.sqrt X₂ : ℕ) : ℝ) * ((Nat.log 2 X₂ : ℕ) : ℝ) := h1'
      _ ≤ (3 / 2 * Real.sqrt Z) * (2 * (5 / 4 * Real.log Z)) :=
          mul_le_mul h2 h3 h0 (by positivity)
      _ ≤ 5 * (Real.sqrt Z * Real.log Z) := by nlinarith
  have hlam : Real.log (X₂ : ℝ) ≤ 5 / 4 * Real.log Z := by
    have : Real.log (X₂ : ℝ) ≤ Real.log (2 * Z) := Real.log_le_log (by positivity)
      (by nlinarith)
    rw [Real.log_mul (by norm_num) hZ0.ne'] at this
    have h16 : Real.log 16 ≤ Real.log Z := Real.log_le_log (by norm_num) hZ16
    have e16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    linarith
  have hlam0 : 0 < Real.log (X₂ : ℝ) := Real.log_pos (by
    have : (2 : ℝ) ≤ X₂ := by exact_mod_cast hX₂2
    linarith)
  -- conclusion
  set G : ℝ := ((S.filter Nat.Prime).card : ℝ) with hGdef
  have hGeq : ((Finset.Ioc X₁ X₂).filter (fun p => p.Prime ∧ p % m = r % m)).card =
      (S.filter Nat.Prime).card := by
    rw [hSdef, Finset.filter_filter]
    congr 1
    ext p
    simp only [Finset.mem_filter]
    tauto
  rw [hGeq]
  set T : ℝ := Z / (4 * (k : ℝ) * (m : ℝ) * Real.log Z) with hT
  have hT0 : 0 ≤ T := by positivity
  have hG0 : 0 ≤ G := Nat.cast_nonneg _
  have hQ0 : 0 ≤ Q := Nat.cast_nonneg _
  -- `Z/m ≥ Z^(3/4)`
  have hZm : Z ^ ((3 : ℝ) / 4) ≤ Z / (m : ℝ) := by
    rw [le_div_iff₀ (by linarith)]
    calc Z ^ ((3 : ℝ) / 4) * (m : ℝ) ≤ Z ^ ((3 : ℝ) / 4) * Z ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left hmq (Real.rpow_nonneg hZ0.le _)
      _ = Z := by rw [← Real.rpow_add hZ0]; norm_num
  -- `λ (T + Q) ≤ (5/16) Z/(k m) + (5/4) log Z Q`
  have hTlog : Real.log Z * T = Z / (4 * (k : ℝ) * (m : ℝ)) := by
    rw [hT]; field_simp
  have hmain : Real.log (X₂ : ℝ) * (T + Q) ≤ Psi := by
    have h1 : Real.log (X₂ : ℝ) * (T + Q) ≤ 5 / 4 * Real.log Z * (T + Q) :=
      mul_le_mul_of_nonneg_right hlam (by positivity)
    have h2 : 5 / 4 * Real.log Z * (T + Q) =
        5 / 16 * (Z / ((k : ℝ) * (m : ℝ))) + 5 / 4 * Real.log Z * Q := by
      have : Z / (4 * (k : ℝ) * (m : ℝ)) = 1 / 4 * (Z / ((k : ℝ) * (m : ℝ))) := by
        field_simp
      rw [mul_add, show 5 / 4 * Real.log Z * T = 5 / 4 * (Real.log Z * T) by ring, hTlog, this]
      ring
    have hX21 : ((X₂ : ℝ) - X₁) ≥ Z / (2 * (k : ℝ)) - 1 := by
      have : c * Z = Z + Z / (2 * (k : ℝ)) := by rw [hcdef]; field_simp
      linarith
    have h3 : (Z / (2 * (k : ℝ)) - 1) / (m : ℝ) ≤ ((X₂ : ℝ) - X₁) / (m : ℝ) :=
      div_le_div_of_nonneg_right hX21 (by linarith)
    have h4 : (Z / (2 * (k : ℝ)) - 1) / (m : ℝ) =
        1 / 2 * (Z / ((k : ℝ) * (m : ℝ))) - 1 / (m : ℝ) := by field_simp
    have h5 : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hmR
    have h6 : 3 / (16 * (k : ℝ)) * Z ^ ((3 : ℝ) / 4) ≤ 3 / 16 * (Z / ((k : ℝ) * (m : ℝ))) := by
      have : Z / ((k : ℝ) * (m : ℝ)) = (Z / (m : ℝ)) / (k : ℝ) := by field_simp
      rw [this]
      have := div_le_div_of_nonneg_right hZm hk0.le
      have e : 3 / (16 * (k : ℝ)) * Z ^ ((3 : ℝ) / 4) = 3 / 16 * (Z ^ ((3 : ℝ) / 4) / (k : ℝ)) := by
        field_simp
      rw [e]
      linarith
    have h7 : 5 / 4 * Real.log Z * Q ≤ 8 * (Real.sqrt Z * Real.log Z ^ 2) := by
      have : 5 / 4 * Real.log Z * Q ≤ 5 / 4 * Real.log Z * (5 * (Real.sqrt Z * Real.log Z)) :=
        mul_le_mul_of_nonneg_left hQb (by positivity)
      have h0 : 0 ≤ Real.sqrt Z * Real.log Z ^ 2 := by positivity
      nlinarith
    nlinarith
  -- divide by `log X₂`
  have hfin : Real.log (X₂ : ℝ) * (T + Q) ≤ Real.log (X₂ : ℝ) * (G + Q) :=
    le_trans hmain hup
  have := le_of_mul_le_mul_left hfin hlam0
  linarith

end KcCor115.C115

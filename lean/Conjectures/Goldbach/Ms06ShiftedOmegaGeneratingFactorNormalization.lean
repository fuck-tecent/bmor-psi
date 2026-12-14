import Mathlib

theorem Conjectures.Goldbach.Ms06ShiftedOmegaGeneratingFactorNormalization : (letI := Classical.propDecidable;
∀ (h w : ℕ) (F : ℕ → ℝ) (c_F : ℝ),
  1 ≤ h → (∀ p ∈ h.primeFactors, p ≤ w) →
  F 1 = 1 →
  (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → F (m * n) = F m * F n) →
  (∀ p j : ℕ, p.Prime → 0 ≤ F (p ^ j) ∧ F (p ^ j) ≤ (((j + 1 : ℕ) : ℝ) ^ 2)) →
  let b : ℕ → ℝ := fun d =>
    (Nat.divisors d).sum (fun k => F k * (ArithmeticFunction.moebius (d / k) : ℝ))
  let D_p : ℕ → ℝ := fun p =>
    (1 - 1 / (p : ℝ)) * (∑' j : ℕ, F (p ^ j) * ((p : ℝ) ^ (- (j : ℤ))))
  let B_p : ℕ → ℝ := fun p => (D_p p - 1) / (1 - 1 / (p : ℝ))
  let C_Fw : ℝ := c_F * ((Nat.primesLE w).prod (fun p => 1 / D_p p))
  let term_h : ℕ → ℝ := fun d0 =>
    if 1 ≤ d0 ∧ (∀ p ∈ d0.primeFactors, p ∣ h) then
      let j : ℕ := Nat.gcd h d0
      let q : ℕ := d0 / j
      (b d0 / (((j * Nat.totient q : ℕ) : ℝ))) *
        (q.primeFactors.prod (fun p => 1 - 1 / (p : ℝ)))
    else 0
  (∀ d0 : ℕ, 1 ≤ d0 →
    let j : ℕ := Nat.gcd h d0
    let q : ℕ := d0 / j
    (q.primeFactors.prod (fun p => 1 - 1 / (p : ℝ))) / (((j * Nat.totient q : ℕ) : ℝ)) =
      1 / (d0 : ℝ)) ∧
  Summable (fun d0 : ℕ => |term_h d0|) ∧
  C_Fw *
    (((Nat.primesLE w).filter (fun p => ¬ (p ∣ h))).prod
      (fun p => 1 + B_p p * (1 - 1 / (p : ℝ)))) *
    (∑' d0 : ℕ, term_h d0) = c_F) := by
  intro h w F c_F hh hw hF1 hFmul hFb b D_p B_p C_Fw term_h
  let Fa : ArithmeticFunction ℝ := ⟨fun n => if n = 0 then 0 else F n, by simp⟩
  have hFa : ∀ n, n ≠ 0 → Fa n = F n := by
    intro n hn
    show (if n = 0 then 0 else F n) = F n
    rw [if_neg hn]
  have hFaM : Fa.IsMultiplicative := by
    refine ⟨by rw [hFa 1 one_ne_zero, hF1], ?_⟩
    intro m n hmn
    by_cases hm : m = 0
    · subst hm
      show (if 0 * n = 0 then 0 else F (0 * n)) = (if 0 = 0 then 0 else F 0) * Fa n
      simp
    by_cases hn : n = 0
    · subst hn
      show (if m * 0 = 0 then 0 else F (m * 0)) = Fa m * (if 0 = 0 then 0 else F 0)
      simp
    rw [hFa _ (mul_ne_zero hm hn), hFa m hm, hFa n hn]
    exact hFmul m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) hmn
  let mu' : ArithmeticFunction ℝ := ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ)
  let bA : ArithmeticFunction ℝ := Fa * mu'
  have hbM : bA.IsMultiplicative := hFaM.mul ArithmeticFunction.isMultiplicative_moebius.intCast
  have hbA : ∀ n, bA n = b n := by
    intro n
    simp only [bA, b]
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => Fa x * mu' y)]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [hFa k (Nat.pos_of_mem_divisors hk).ne']
    simp only [mu', ArithmeticFunction.intCoe_apply]
  have hbpow : ∀ p n : ℕ, p.Prime → bA (p ^ (n + 1)) = F (p ^ (n + 1)) - F (p ^ n) := by
    intro p n hp
    rw [hbA]; simp only [b]
    rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ]
    have hrest : (Finset.range n).sum
        (fun x => F (p ^ x) * ((ArithmeticFunction.moebius (p ^ (n + 1) / p ^ x) : ℤ) : ℝ)) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_range] at hx
      rw [Nat.pow_div (by omega) hp.pos, ArithmeticFunction.moebius_apply_prime_pow hp (by omega),
        if_neg (by omega)]
      simp
    rw [hrest, Nat.pow_div (by omega) hp.pos, Nat.pow_div le_rfl hp.pos]
    simp [ArithmeticFunction.moebius_apply_prime hp]
    ring
  let f : ℕ → ℝ := fun n => bA n / n
  have hf1 : f 1 = 1 := by simp [f, hbM.map_one]
  have hfmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n hmn
    simp only [f]
    rw [hbM.map_mul_of_coprime hmn, Nat.cast_mul, mul_div_mul_comm]
  -- geometric bound
  have hgs : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ j) := by
    have h2 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 (r := 1/2) (by norm_num)
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := 1/2) (by norm_num)
    have h0 := summable_geometric_two
    have := (h2.add (h1.mul_left 2)).add h0
    convert this using 1
    funext j; ring
  let a : ℕ → ℕ → ℝ := fun p j => F (p ^ j) * ((p : ℝ) ^ (- (j : ℤ)))
  have hzp : ∀ p j : ℕ, p.Prime → (p : ℝ) ^ (- (j : ℤ)) = (1 / (p : ℝ)) ^ j := by
    intro p j hp
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  have habound : ∀ p j : ℕ, p.Prime → 0 ≤ a p j ∧ a p j ≤ ((j : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ j := by
    intro p j hp
    have hb := hFb p j hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hx0 : 0 ≤ (1 / (p : ℝ)) := by positivity
    have hx : (1 / (p : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    simp only [a]
    rw [hzp p j hp]
    have hpow : (1 / (p : ℝ)) ^ j ≤ (1 / 2 : ℝ) ^ j := pow_le_pow_left₀ hx0 hx j
    have hpow0 : 0 ≤ (1 / (p : ℝ)) ^ j := pow_nonneg hx0 j
    have hb2 : F (p ^ j) ≤ ((j : ℝ) + 1) ^ 2 := by
      have := hb.2; push_cast at this; exact this
    refine ⟨mul_nonneg hb.1 hpow0, ?_⟩
    exact mul_le_mul hb2 hpow hpow0 (by positivity)
  have hasum : ∀ p : ℕ, p.Prime → Summable (a p) := by
    intro p hp
    exact Summable.of_nonneg_of_le (fun j => (habound p j hp).1) (fun j => (habound p j hp).2) hgs
  -- values of f on prime powers
  have hf0 : ∀ p : ℕ, p.Prime → f (p ^ 0) = a p 0 := by
    intro p hp
    simp only [f, a, pow_zero, hbM.map_one, hF1]; simp
  have hfs : ∀ p n : ℕ, p.Prime → f (p ^ (n + 1)) = a p (n + 1) - (1 / (p : ℝ)) * a p n := by
    intro p n hp
    simp only [f, a]
    rw [hbpow p n hp, hzp p _ hp, hzp p _ hp, Nat.cast_pow, div_eq_mul_one_div, ← one_div_pow]
    ring
  have hfsum : ∀ p : ℕ, p.Prime → HasSum (fun n => f (p ^ n)) (D_p p) ∧
      Summable (fun n => ‖f (p ^ n)‖) := by
    intro p hp
    have ha := (hasum p hp).hasSum
    set S := ∑' j, a p j with hS
    have h1 : HasSum (fun n => a p (n + 1)) (S - (Finset.range 1).sum (fun i => a p i)) :=
      (hasSum_nat_add_iff' 1).2 ha
    have h2 := ha.mul_left (1 / (p : ℝ))
    have h3 := h1.sub h2
    have h4 : HasSum (fun n => f (p ^ (n + 1))) (S - (Finset.range 1).sum (fun i => a p i) - 1 / (p:ℝ) * S) := by
      convert h3 using 1
      funext n; exact hfs p n hp
    have h5 := (hasSum_nat_add_iff (f := fun n => f (p ^ n)) 1).1 h4
    constructor
    · convert h5 using 1
      simp only [Finset.sum_range_one, hf0 p hp, D_p]
      ring
    · have hn1 : Summable (fun n => ‖a p n‖) := by
        refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_) (hasum p hp)
        rw [Real.norm_eq_abs, abs_of_nonneg (habound p j hp).1]
      have hn2 : Summable (fun n => ‖f (p ^ (n + 1))‖) := by
        refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_)
          (((summable_nat_add_iff 1).2 hn1).add (hn1.mul_left (1 / (p : ℝ))))
        rw [hfs p j hp]
        refine (norm_sub_le _ _).trans (le_of_eq ?_)
        rw [norm_mul (1 / (p : ℝ)) (a p j), Real.norm_eq_abs (1 / (p:ℝ)), abs_of_nonneg (by positivity)]
      exact (summable_nat_add_iff 1).1 hn2
  -- D_p positive
  have hDpos : ∀ p : ℕ, p.Prime → 0 < D_p p := by
    intro p hp
    have ha := (hasum p hp).hasSum
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hge : a p 0 ≤ ∑' j, a p j := le_hasSum ha 0 (fun j _ => (habound p j hp).1)
    have ha0 : a p 0 = 1 := by simp [a, hF1]
    have hq : 0 < 1 - 1 / (p : ℝ) := by
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    show 0 < (1 - 1 / (p : ℝ)) * (∑' j : ℕ, F (p ^ j) * ((p : ℝ) ^ (- (j : ℤ))))
    exact mul_pos hq (by linarith)
  -- conjunct 1
  have hc1 : ∀ d0 : ℕ, 1 ≤ d0 →
      ((d0 / Nat.gcd h d0).primeFactors.prod (fun p => 1 - 1 / (p : ℝ))) /
        (((Nat.gcd h d0 * Nat.totient (d0 / Nat.gcd h d0) : ℕ) : ℝ)) = 1 / (d0 : ℝ) := by
    intro d0 hd0
    set j := Nat.gcd h d0
    set q := d0 / j
    have hjq : j * q = d0 := Nat.mul_div_cancel' (Nat.gcd_dvd_right h d0)
    have hj0 : j ≠ 0 := by intro h0; rw [h0] at hjq; omega
    have hq0 : q ≠ 0 := by intro h0; rw [h0] at hjq; omega
    have ht := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors q)
    push_cast at ht
    have hP : 0 < q.primeFactors.prod (fun p => 1 - 1 / (p : ℝ)) := by
      apply Finset.prod_pos
      intro p hp
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast this
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    have ht' : (Nat.totient q : ℝ) = q * q.primeFactors.prod (fun p => 1 - 1 / (p : ℝ)) := by
      rw [ht]; congr 1; exact Finset.prod_congr rfl (fun p _ => by rw [one_div])
    rw [Nat.cast_mul, ht', ← hjq, Nat.cast_mul]
    have : (j : ℝ) ≠ 0 := by exact_mod_cast hj0
    have : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
    field_simp
  -- Euler product
  set s := h.primeFactors with hsdef
  have hEP := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f := f) hf1 hfmul (fun {p} hp => (hfsum p hp).2) s
  have hterm : ∀ d0, term_h d0 = (Nat.factoredNumbers s).indicator f d0 := by
    intro d0
    simp only [term_h]
    by_cases hc : 1 ≤ d0 ∧ ∀ p ∈ d0.primeFactors, p ∣ h
    · rw [if_pos hc]
      have hmem : d0 ∈ Nat.factoredNumbers s := by
        rw [Nat.mem_factoredNumbers']
        intro p hp hpd
        rw [hsdef, Nat.mem_primeFactors]
        exact ⟨hp, hc.2 p (Nat.mem_primeFactors.2 ⟨hp, hpd, by omega⟩), by omega⟩
      rw [Set.indicator_of_mem hmem]
      have := hc1 d0 hc.1
      simp only [f]
      rw [← hbA d0, div_mul_eq_mul_div, mul_div_assoc, this, mul_one_div]
    · rw [if_neg hc]
      have hnot : d0 ∉ Nat.factoredNumbers s := by
        intro hmem
        apply hc
        rw [Nat.mem_factoredNumbers'] at hmem
        have hd0 : d0 ≠ 0 := by
          intro h0
          obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (s.sup id + 1)
          have := hmem p hp2 (h0 ▸ dvd_zero p)
          have := Finset.le_sup (f := id) this
          simp at this; omega
        refine ⟨Nat.pos_of_ne_zero hd0, fun p hp => ?_⟩
        have := hmem p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
        exact Nat.dvd_of_mem_primeFactors this
      rw [Set.indicator_of_notMem hnot]
  have htf : term_h = (Nat.factoredNumbers s).indicator f := funext hterm
  have hHS : HasSum term_h (s.prod (fun p => D_p p)) := by
    have eq : (s.filter (fun p => p.Prime)).prod (fun p => ∑' n : ℕ, f (p ^ n)) = s.prod (fun p => D_p p) := by
      rw [Finset.filter_true_of_mem (fun p hp => Nat.prime_of_mem_primeFactors hp)]
      exact Finset.prod_congr rfl (fun p hp => ((hfsum p (Nat.prime_of_mem_primeFactors hp)).1.tsum_eq))
    rw [htf, ← hasSum_subtype_iff_indicator, ← eq]
    exact hEP.2
  refine ⟨?_, ?_, ?_⟩
  · intro d0 hd0
    exact hc1 d0 hd0
  · have : (fun d0 => |term_h d0|) = (Nat.factoredNumbers s).indicator (fun n => ‖f n‖) := by
      funext d0
      rw [hterm d0]
      by_cases hm : d0 ∈ Nat.factoredNumbers s
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, Real.norm_eq_abs]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, abs_zero]
    rw [this, ← summable_subtype_iff_indicator]
    exact hEP.1
  · have hfinal : ∀ S' : Finset ℕ, (∀ p, p ∈ S' ↔ p ∈ Nat.primesLE w ∧ ¬ p ∣ h) →
        C_Fw * S'.prod (fun p => 1 + B_p p * (1 - 1 / (p : ℝ))) * (∑' d0 : ℕ, term_h d0) = c_F := by
      intro S' hS'
      rw [hHS.tsum_eq]
      have hpr : ∀ p ∈ Nat.primesLE w, p.Prime := fun p hp => (Nat.mem_primesBelow.1 hp).2
      have e1 : S'.prod (fun p => 1 + B_p p * (1 - 1 / (p : ℝ))) = S'.prod (fun p => D_p p) := by
        refine Finset.prod_congr rfl (fun p hp => ?_)
        have hp' := hpr p ((hS' p).1 hp).1
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
        have hq : 1 - 1 / (p : ℝ) ≠ 0 := by
          apply ne_of_gt; rw [sub_pos, div_lt_one (by linarith)]; linarith
        simp only [B_p]
        rw [div_mul_cancel₀ _ hq]
        ring
      have e2 : S' = (Nat.primesLE w).filter (fun p => ¬ p ∣ h) := by
        ext p; rw [hS', Finset.mem_filter]
      have e3 : s = (Nat.primesLE w).filter (fun p => p ∣ h) := by
        ext p
        rw [hsdef, Nat.mem_primeFactors, Finset.mem_filter]
        constructor
        · rintro ⟨hp, hpd, _⟩
          exact ⟨Nat.mem_primesBelow.2 ⟨Nat.lt_succ_of_le (hw p (Nat.mem_primeFactors.2 ⟨hp, hpd, by omega⟩)), hp⟩, hpd⟩
        · rintro ⟨hp, hpd⟩
          exact ⟨hpr p hp, hpd, by omega⟩
      rw [e1, mul_assoc, e2, e3, Finset.prod_filter_not_mul_prod_filter]
      simp only [C_Fw]
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      rw [Finset.prod_eq_one (fun p hp => by
        have := hDpos p (hpr p hp)
        field_simp)]
      ring
    have hmf : ∀ (inst : DecidablePred (fun p : ℕ => ¬ p ∣ h)) (p : ℕ),
        p ∈ @Finset.filter ℕ (fun p => ¬ p ∣ h) inst (Nat.primesLE w) ↔
          p ∈ Nat.primesLE w ∧ ¬ p ∣ h := by
      intro inst p
      exact Finset.mem_filter
    exact hfinal _ (hmf _)

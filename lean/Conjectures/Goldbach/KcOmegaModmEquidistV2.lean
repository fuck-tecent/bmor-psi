import Mathlib
import Conjectures.Goldbach.KcOmegaPoissonTv

namespace KcOmegaModmEquidistV2Proof

private noncomputable def pois (lam : ℝ) (r : ℕ) : ℝ :=
  Real.exp (-lam) * lam ^ r / (Nat.factorial r : ℝ)

private lemma pois_nonneg {lam : ℝ} (hl : 0 ≤ lam) (r : ℕ) : 0 ≤ pois lam r := by
  unfold pois
  positivity

private lemma hasSum_complex_pow_div_fact (z : ℂ) :
    HasSum (fun r : ℕ => z ^ r / (Nat.factorial r : ℂ)) (Complex.exp z) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) z
  rw [← Complex.exp_eq_exp_ℂ] at h
  refine h.congr_fun fun r => ?_
  simp [div_eq_mul_inv]

private lemma pois_summable (lam : ℝ) : Summable (pois lam) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) lam).summable.mul_left (Real.exp (-lam))
  refine h.congr fun r => ?_
  unfold pois
  simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

private lemma exists_pi_ge : ∀ K : ℕ, ∃ X : ℕ, K ≤ ((Finset.range (X + 1)).filter Nat.Prime).card
  | 0 => ⟨0, Nat.zero_le _⟩
  | K + 1 => by
    obtain ⟨X, hX⟩ := exists_pi_ge K
    obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (X + 1)
    refine ⟨p, ?_⟩
    have hsub : (Finset.range (X + 1)).filter Nat.Prime ⊂ (Finset.range (p + 1)).filter Nat.Prime := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢
        exact ⟨by omega, hq.2⟩
      · intro heq
        have hp_in : p ∈ (Finset.range (p + 1)).filter Nat.Prime :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self p), hp_prime⟩
        rw [← heq] at hp_in
        have hp_lt := (Finset.mem_range.mp (Finset.mem_filter.mp hp_in).1)
        omega
    have hlt := Finset.card_lt_card hsub
    omega

private lemma cardFactors_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ ArithmeticFunction.cardFactors n := by
  rw [ArithmeticFunction.cardFactors_apply]
  have hne : n.primeFactorsList ≠ [] := by
    intro hempty
    have hprod := Nat.prod_primeFactorsList (by omega : n ≠ 0)
    rw [hempty, List.prod_nil] at hprod
    omega
  exact List.length_pos_iff.mpr hne

private lemma small_cf_le {b : ℤ} {p : ℕ} (hp : Nat.Prime p)
    (hsmall : ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) < 1 + (if Even b then 0 else 1)) :
    p ≤ b.natAbs + 2 := by
  by_cases hEv : Even b
  · rw [ite_eq_left hEv] at hsmall
    have hcf0 : ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = 0 := by omega
    have hle1 : Int.natAbs ((p : ℤ) - b) ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ Int.natAbs ((p : ℤ) - b) := by omega
      have := cardFactors_pos_of_two_le hge2
      omega
    omega
  · rw [ite_eq_right hEv] at hsmall
    by_cases hp2 : p = 2
    · omega
    · have hp_odd : Odd (p : ℤ) := by
        have := hp.odd_of_ne_two hp2
        exact_mod_cast this
      have hb_odd : Odd b := Int.not_even_iff_odd.mp hEv
      have hdiff_even : Even ((p : ℤ) - b) := hp_odd.sub_odd hb_odd
      have hdvd2 : 2 ∣ Int.natAbs ((p : ℤ) - b) := by
        obtain ⟨k, hk⟩ := hdiff_even
        refine ⟨k.natAbs, ?_⟩
        have : (p : ℤ) - b = 2 * k := by linarith
        rw [this, Int.natAbs_mul]
        norm_num
      obtain ⟨k, hk⟩ := hdvd2
      by_cases hk0 : k = 0
      · rw [hk0, mul_zero] at hk
        omega
      · by_cases hk1 : k = 1
        · rw [hk1, mul_one] at hk
          omega
        · have hk2 : 2 ≤ k := by omega
          have hcf_mul : ArithmeticFunction.cardFactors (2 * k) =
              ArithmeticFunction.cardFactors 2 + ArithmeticFunction.cardFactors k :=
            ArithmeticFunction.cardFactors_mul (by norm_num) (by omega)
          have hcf2 : 1 ≤ ArithmeticFunction.cardFactors 2 := cardFactors_pos_of_two_le (by norm_num)
          have hcfk : 1 ≤ ArithmeticFunction.cardFactors k := cardFactors_pos_of_two_le hk2
          rw [hk, hcf_mul] at hsmall
          omega

private lemma cardFactors_le_self (n : ℕ) : ArithmeticFunction.cardFactors n ≤ n := by
  by_cases hn : n = 0
  · subst hn; simp
  · have h2 : 2 ^ ArithmeticFunction.cardFactors n ≤ n := by
      have hprod := Nat.prod_primeFactorsList hn
      rw [ArithmeticFunction.cardFactors_apply]
      have hrec : ∀ l : List ℕ, (∀ q ∈ l, 2 ≤ q) → 2 ^ l.length ≤ l.prod := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a l ih =>
          intro h
          simp only [List.length_cons, pow_succ', List.prod_cons]
          exact Nat.mul_le_mul (h a (by simp)) (ih fun q hq => h q (by simp [hq]))
      exact le_trans (hrec n.primeFactorsList fun q hq => (Nat.prime_of_mem_primeFactorsList hq).two_le) hprod.le
    exact le_trans Nat.lt_two_pow_self.le h2

private lemma roots_of_unity_filter {m : ℕ} (hm : 2 ≤ m) (a₀ : ℕ) (ha₀ : a₀ < m) (r : ℕ) :
    (1 / (m : ℂ)) * ∑ k ∈ Finset.range m,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((r : ℂ) - (a₀ : ℂ)) / (m : ℂ)) =
    if r % m = a₀ then (1 : ℂ) else 0 := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) - (a₀ : ℂ)) / (m : ℂ))
  have hpow : ∀ k : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((r : ℂ) - (a₀ : ℂ)) / (m : ℂ)) = z ^ k := by
    intro k
    dsimp only [z]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  by_cases hmod : r % m = a₀
  · rw [ite_eq_left hmod]
    have hdiv : r = m * (r / m) + a₀ := by
      have := Nat.div_add_mod r m
      omega
    have hz1 : z = 1 := by
      dsimp only [z]
      rw [Complex.exp_eq_one_iff]
      refine ⟨((r / m : ℕ) : ℤ), ?_⟩
      have hqC : (r : ℂ) - (a₀ : ℂ) = (m : ℂ) * ((r / m : ℕ) : ℂ) := by
        have : (r : ℂ) = (m : ℂ) * ((r / m : ℕ) : ℂ) + (a₀ : ℂ) := by exact_mod_cast hdiv
        rw [this]; ring
      rw [hqC, Int.cast_natCast]
      field_simp [hm0]
    simp [hz1, hm0]
  · rw [ite_eq_right hmod]
    have hz_ne : z ≠ 1 := by
      intro hz1
      dsimp only [z] at hz1
      rw [Complex.exp_eq_one_iff] at hz1
      obtain ⟨q, hq⟩ := hz1
      have hpiI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h1 : (2 * Real.pi * Complex.I) * (((r : ℂ) - (a₀ : ℂ)) / (m : ℂ)) =
          (2 * Real.pi * Complex.I) * (q : ℂ) := by
        calc (2 * Real.pi * Complex.I) * (((r : ℂ) - (a₀ : ℂ)) / (m : ℂ))
            = 2 * Real.pi * Complex.I * ((r : ℂ) - (a₀ : ℂ)) / (m : ℂ) := by ring
          _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
          _ = (2 * Real.pi * Complex.I) * (q : ℂ) := by ring
      have h2 : ((r : ℂ) - (a₀ : ℂ)) / (m : ℂ) = (q : ℂ) := mul_left_cancel₀ hpiI h1
      have h3 : (r : ℂ) - (a₀ : ℂ) = (m : ℂ) * (q : ℂ) := by
        rw [(div_eq_iff hm0).mp h2, mul_comm]
      have h3Z : (r : ℤ) - (a₀ : ℤ) = (m : ℤ) * q := by exact_mod_cast h3
      have h4 : (r : ℤ) % (m : ℤ) = (a₀ : ℤ) := by
        have ha0_lt : (a₀ : ℤ) < (m : ℤ) := by exact_mod_cast ha₀
        have ha0_ge : (0 : ℤ) ≤ (a₀ : ℤ) := Int.natCast_nonneg a₀
        have : (r : ℤ) = (a₀ : ℤ) + (m : ℤ) * q := by linarith
        rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt ha0_ge ha0_lt]
      have h4N : r % m = a₀ := by exact_mod_cast h4
      exact hmod h4N
    have hzm : z ^ m = 1 := by
      dsimp only [z]
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      refine ⟨(r : ℤ) - (a₀ : ℤ), ?_⟩
      push_cast
      field_simp [hm0]
    rw [geom_sum_eq hz_ne, hzm, sub_self, zero_div, mul_zero]

private lemma sin_pi_div_le_sin_mul {m k : ℕ} (hm : 2 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m) :
    Real.sin (Real.pi / (m : ℝ)) ≤ Real.sin (Real.pi * (k : ℝ) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hk_le : (k : ℝ) ≤ (m : ℝ) - 1 := by
    have : k + 1 ≤ m := hkm
    have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast this
    linarith
  have h1 : Real.pi / (m : ℝ) ≤ Real.pi * (k : ℝ) / (m : ℝ) := by
    rw [div_le_div_iff_of_pos_right hm_pos]; nlinarith
  have h2 : Real.pi / (m : ℝ) ≤ Real.pi - Real.pi * (k : ℝ) / (m : ℝ) := by
    have : Real.pi - Real.pi * (k : ℝ) / (m : ℝ) = Real.pi * ((m : ℝ) - (k : ℝ)) / (m : ℝ) := by
      field_simp [hm_pos.ne']
    rw [this, div_le_div_iff_of_pos_right hm_pos]
    nlinarith
  have hhalf : Real.pi / (m : ℝ) ≤ Real.pi / 2 := by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact div_le_div_of_nonneg_left hpi_pos.le (by norm_num) hm2
  by_cases hmid : Real.pi * (k : ℝ) / (m : ℝ) ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [div_pos hpi_pos hm_pos]) hmid h1
  · push Not at hmid
    rw [← Real.sin_pi_sub (Real.pi * (k : ℝ) / (m : ℝ))]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [div_pos hpi_pos hm_pos]) (by linarith) h2

private lemma poisson_mod_bound {m : ℕ} (hm : 2 ≤ m) (a₀ : ℕ) (ha₀ : a₀ < m)
    {lam : ℝ} (hl : 0 ≤ lam) :
    |(∑' r : ℕ, if r % m = a₀ then pois lam r else 0) - 1 / (m : ℝ)| ≤
      Real.exp (-2 * (Real.sin (Real.pi / (m : ℝ))) ^ 2 * lam) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ζ : ℕ → ℂ := fun k => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ))
  let phase : ℕ → ℂ := fun k => Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (a₀ : ℂ) / (m : ℂ))
  have hterm_sum : ∀ k : ℕ,
      HasSum (fun r : ℕ =>
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((r : ℂ) - (a₀ : ℂ)) / (m : ℂ)) * (pois lam r : ℂ))
        (phase k * Complex.exp ((lam : ℂ) * (ζ k - 1))) := by
    intro k
    have hbase := (hasSum_complex_pow_div_fact ((lam : ℂ) * ζ k)).mul_left
      (phase k * Complex.exp (-(lam : ℂ)))
    have hval : phase k * Complex.exp (-(lam : ℂ)) * Complex.exp ((lam : ℂ) * ζ k) =
        phase k * Complex.exp ((lam : ℂ) * (ζ k - 1)) := by
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; ring
    rw [hval] at hbase
    refine hbase.congr_fun fun r => ?_
    unfold pois phase ζ
    push_cast
    rw [mul_pow, ← Complex.exp_nat_mul]
    have hexp_eq :
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((r : ℂ) - (a₀ : ℂ)) / (m : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (a₀ : ℂ) / (m : ℂ)) *
          Complex.exp ((r : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp_eq]
    ring
  have hsum_all :
      HasSum (fun r : ℕ => ((if r % m = a₀ then pois lam r else 0 : ℝ) : ℂ))
        ((1 / (m : ℂ)) * ∑ k ∈ Finset.range m, phase k * Complex.exp ((lam : ℂ) * (ζ k - 1))) := by
    have hfin := (hasSum_sum (s := Finset.range m) fun k _ => hterm_sum k).mul_left (1 / (m : ℂ))
    refine hfin.congr_fun fun r => ?_
    have hfilt := roots_of_unity_filter hm a₀ ha₀ r
    have hlhs :
        (1 / (m : ℂ)) * ∑ k ∈ Finset.range m,
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((r : ℂ) - (a₀ : ℂ)) / (m : ℂ)) *
            (pois lam r : ℂ) =
        ((1 / (m : ℂ)) * ∑ k ∈ Finset.range m,
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((r : ℂ) - (a₀ : ℂ)) / (m : ℂ))) *
            (pois lam r : ℂ) := by
      rw [← Finset.sum_mul, ← mul_assoc]
    rw [hlhs, hfilt]
    split_ifs <;> simp
  have htsum_eq :
      ((∑' r : ℕ, if r % m = a₀ then pois lam r else 0 : ℝ) : ℂ) =
      (1 / (m : ℂ)) * ∑ k ∈ Finset.range m, phase k * Complex.exp ((lam : ℂ) * (ζ k - 1)) := by
    rw [Complex.ofReal_tsum]
    exact hsum_all.tsum_eq
  have h0_mem : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hsplit : ∑ k ∈ Finset.range m, phase k * Complex.exp ((lam : ℂ) * (ζ k - 1)) =
      1 + ∑ k ∈ (Finset.range m).erase 0, phase k * Complex.exp ((lam : ℂ) * (ζ k - 1)) := by
    rw [← Finset.add_sum_erase _ _ h0_mem]
    have hk0 : phase 0 * Complex.exp ((lam : ℂ) * (ζ 0 - 1)) = 1 := by
      simp [phase, ζ]
    rw [hk0]
  have hdiffC :
      (((∑' r : ℕ, if r % m = a₀ then pois lam r else 0) - 1 / (m : ℝ) : ℝ) : ℂ) =
      (1 / (m : ℂ)) * ∑ k ∈ (Finset.range m).erase 0, phase k * Complex.exp ((lam : ℂ) * (ζ k - 1)) := by
    rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, htsum_eq, hsplit]
    ring
  have habs_eq :
      |(∑' r : ℕ, if r % m = a₀ then pois lam r else 0) - 1 / (m : ℝ)| =
      ‖(1 / (m : ℂ)) * ∑ k ∈ (Finset.range m).erase 0, phase k * Complex.exp ((lam : ℂ) * (ζ k - 1))‖ := by
    rw [← hdiffC, Complex.norm_real, Real.norm_eq_abs]
  rw [habs_eq, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have hterm_norm : ∀ k ∈ (Finset.range m).erase 0,
      ‖phase k * Complex.exp ((lam : ℂ) * (ζ k - 1))‖ ≤
        Real.exp (-2 * (Real.sin (Real.pi / (m : ℝ))) ^ 2 * lam) := by
    intro k hk
    have hk_ne : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have hkm : k < m := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
    have hph : ‖phase k‖ = 1 := by
      dsimp only [phase]
      have : -2 * Real.pi * Complex.I * (k : ℂ) * (a₀ : ℂ) / (m : ℂ) =
          ((-2 * Real.pi * (k : ℝ) * (a₀ : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hph, one_mul, Complex.norm_exp]
    have hre : ((lam : ℂ) * (ζ k - 1)).re = lam * (Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ)) - 1) := by
      dsimp only [ζ]
      have : 2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ) =
          ((2 * Real.pi * (k : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
    rw [hre]
    apply Real.exp_le_exp.mpr
    have hcos : Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ)) - 1 =
        -2 * (Real.sin (Real.pi * (k : ℝ) / (m : ℝ))) ^ 2 := by
      have harg : 2 * Real.pi * (k : ℝ) / (m : ℝ) = 2 * (Real.pi * (k : ℝ) / (m : ℝ)) := by ring
      rw [harg, Real.cos_two_mul']
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * (k : ℝ) / (m : ℝ))
      linarith
    rw [hcos]
    have hsin_le := sin_pi_div_le_sin_mul hm (by omega) hkm
    have hsin_pos : 0 ≤ Real.sin (Real.pi / (m : ℝ)) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · positivity
      · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
        exact div_le_self Real.pi_pos.le this
    have hsq : (Real.sin (Real.pi / (m : ℝ))) ^ 2 ≤ (Real.sin (Real.pi * (k : ℝ) / (m : ℝ))) ^ 2 := by
      nlinarith
    nlinarith
  have hsum_le :
      ‖∑ k ∈ (Finset.range m).erase 0, phase k * Complex.exp ((lam : ℂ) * (ζ k - 1))‖ ≤
        ((m : ℝ) - 1) * Real.exp (-2 * (Real.sin (Real.pi / (m : ℝ))) ^ 2 * lam) := by
    calc ‖∑ k ∈ (Finset.range m).erase 0, phase k * Complex.exp ((lam : ℂ) * (ζ k - 1))‖
        ≤ ∑ k ∈ (Finset.range m).erase 0, ‖phase k * Complex.exp ((lam : ℂ) * (ζ k - 1))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ (Finset.range m).erase 0, Real.exp (-2 * (Real.sin (Real.pi / (m : ℝ))) ^ 2 * lam) :=
          Finset.sum_le_sum hterm_norm
      _ = (((Finset.range m).erase 0).card : ℝ) * Real.exp (-2 * (Real.sin (Real.pi / (m : ℝ))) ^ 2 * lam) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((m : ℝ) - 1) * Real.exp (-2 * (Real.sin (Real.pi / (m : ℝ))) ^ 2 * lam) := by
          rw [Finset.card_erase_of_mem h0_mem, Finset.card_range, Nat.cast_sub (by omega), Nat.cast_one]
  calc 1 / (m : ℝ) * ‖∑ k ∈ (Finset.range m).erase 0, phase k * Complex.exp ((lam : ℂ) * (ζ k - 1))‖
      ≤ 1 / (m : ℝ) * (((m : ℝ) - 1) * Real.exp (-2 * (Real.sin (Real.pi / (m : ℝ))) ^ 2 * lam)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ 1 * Real.exp (-2 * (Real.sin (Real.pi / (m : ℝ))) ^ 2 * lam) := by
        have hfrac : 1 / (m : ℝ) * ((m : ℝ) - 1) ≤ 1 := by
          rw [one_div_mul_eq_div, div_le_one hm_pos]; linarith
        have hexp_pos : 0 ≤ Real.exp (-2 * (Real.sin (Real.pi / (m : ℝ))) ^ 2 * lam) :=
          (Real.exp_pos _).le
        nlinarith
    _ = Real.exp (-2 * (Real.sin (Real.pi / (m : ℝ))) ^ 2 * lam) := one_mul _

private lemma mod_tsum_diff_le (pib P : ℕ → ℝ) (m a₀ : ℕ) (pi_x : ℝ)
    (hpi : 0 ≤ pi_x) (hpib_nn : ∀ r, 0 ≤ pib r) (hpib_sum : Summable pib)
    (hP_nn : ∀ r, 0 ≤ P r) (hP_sum : Summable P) :
    |(∑' r : ℕ, if r % m = a₀ then pib r else 0) -
        pi_x * (∑' r : ℕ, if r % m = a₀ then P r else 0)| ≤
      ∑' r : ℕ, |pib r - pi_x * P r| := by
  have hpib_mod : Summable (fun r => if r % m = a₀ then pib r else 0) :=
    Summable.of_nonneg_of_le (fun r => by by_cases h : r % m = a₀ <;> simp [h, hpib_nn r])
      (fun r => by by_cases h : r % m = a₀ <;> simp [h, hpib_nn r]) hpib_sum
  have hP_mod : Summable (fun r => if r % m = a₀ then P r else 0) :=
    Summable.of_nonneg_of_le (fun r => by by_cases h : r % m = a₀ <;> simp [h, hP_nn r])
      (fun r => by by_cases h : r % m = a₀ <;> simp [h, hP_nn r]) hP_sum
  have hdiff_sum : Summable (fun r => (if r % m = a₀ then pib r else 0) - pi_x * (if r % m = a₀ then P r else 0)) :=
    hpib_mod.sub (hP_mod.mul_left pi_x)
  have hF_sum : Summable (fun r => |pib r - pi_x * P r|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun r => ?_)
      (hpib_sum.add (hP_sum.mul_left pi_x))
    calc |pib r - pi_x * P r|
        ≤ |pib r| + |pi_x * P r| := abs_sub _ _
      _ = pib r + pi_x * P r := by
          rw [abs_of_nonneg (hpib_nn r), abs_of_nonneg (mul_nonneg hpi (hP_nn r))]
  rw [← tsum_mul_left, ← hpib_mod.tsum_sub (hP_mod.mul_left pi_x)]
  have habs_le : |∑' r, ((if r % m = a₀ then pib r else 0) - pi_x * (if r % m = a₀ then P r else 0))| ≤
      ∑' r, |(if r % m = a₀ then pib r else 0) - pi_x * (if r % m = a₀ then P r else 0)| := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hdiff_sum.norm
  have hdom_le : (∑' r, |(if r % m = a₀ then pib r else 0) - pi_x * (if r % m = a₀ then P r else 0)|) ≤
      ∑' r, |pib r - pi_x * P r| := by
    refine Summable.tsum_le_tsum (fun r => ?_) hdiff_sum.abs hF_sum
    by_cases h : r % m = a₀
    · simp [h]
    · simp [h, abs_nonneg]
  exact le_trans habs_le hdom_le

private lemma tsum_shift_ge (v : ℕ) (g : ℕ → ℝ) (hsum : Summable (fun r => g (r + v))) :
    (∑' j : ℕ, if v ≤ j then g j else 0) = ∑' r : ℕ, g (r + v) := by
  have hhas : HasSum (fun j : ℕ => if v ≤ j then g j else 0) (∑' r : ℕ, g (r + v)) := by
    rw [← hasSum_nat_add_iff' v]
    have hzero : ∑ j ∈ Finset.range v, (if v ≤ j then g j else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hlt := Finset.mem_range.mp hj
      rw [ite_eq_right (by omega)]
    rw [hzero, sub_zero]
    refine hsum.hasSum.congr_fun fun r => ?_
    rw [ite_eq_left (by omega : v ≤ r + v)]
  exact hhas.tsum_eq

private lemma tri3_bound {A B C D E b1 b2 b3 : ℝ}
    (hA : A = B + C) (h1 : |B| ≤ b1) (h2 : |C - D| ≤ b2) (h3 : |D - E| ≤ b3) :
    |A - E| ≤ b1 + b2 + b3 := by
  rw [hA]
  have heq : B + C - E = B + ((C - D) + (D - E)) := by ring
  rw [heq]
  have htri1 := abs_add_le B ((C - D) + (D - E))
  have htri2 := abs_add_le (C - D) (D - E)
  linarith

private lemma S_ge_card_eq_tsum (b : ℤ) (m v a₀ x : ℕ) (a : ℤ)
    (hmod_iff : ∀ r : ℕ, Int.ModEq (m : ℤ) ((r + v : ℕ) : ℤ) a ↔ r % m = a₀) :
    ((((Finset.range (x + 1)).filter
        (fun p : ℕ => Nat.Prime p ∧
          Int.ModEq (m : ℤ) (ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) : ℤ) a)).filter
        (fun p : ℕ => v ≤ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)))).card : ℝ) =
      ∑' r : ℕ, if r % m = a₀ then
        (((Finset.range (x + 1)).filter
          (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = r + v)).card : ℝ)
      else 0 := by
  let M := x + b.natAbs + 2
  let pib_r : ℕ → ℝ := fun r =>
    (((Finset.range (x + 1)).filter
      (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = r + v)).card : ℝ)
  have hpib_zero : ∀ r : ℕ, M ≤ r → pib_r r = 0 := by
    intro r hr
    simp only [pib_r, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp ⟨_, hcf⟩
    have hpx : p ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hle1 := cardFactors_le_self (Int.natAbs ((p : ℤ) - b))
    have hle2 : Int.natAbs ((p : ℤ) - b) ≤ p + b.natAbs := by
      have := Int.natAbs_sub_le (p : ℤ) b; simpa using this
    omega
  have hts : (∑' r : ℕ, if r % m = a₀ then pib_r r else 0) =
      ∑ r ∈ Finset.range M, if r % m = a₀ then pib_r r else 0 := by
    apply tsum_eq_sum
    intro r hr
    have hge : M ≤ r := by simpa [Finset.mem_range] using hr
    rw [hpib_zero r hge]; split_ifs <;> rfl
  change _ = ∑' r : ℕ, if r % m = a₀ then pib_r r else 0
  rw [hts, ← Finset.sum_filter]
  let f : ℕ → Finset ℕ := fun r =>
    (Finset.range (x + 1)).filter
      (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = r + v)
  have hdisj : Set.PairwiseDisjoint (↑((Finset.range M).filter (fun r => r % m = a₀)) : Set ℕ) f := by
    intro i _ j _ hij
    change Disjoint (f i) (f j)
    rw [Finset.disjoint_left]
    intro p hpi hpj
    simp only [f, Finset.mem_filter] at hpi hpj
    omega
  have hcard_eq :
      (((Finset.range (x + 1)).filter
        (fun p : ℕ => Nat.Prime p ∧
          Int.ModEq (m : ℤ) (ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) : ℤ) a)).filter
        (fun p : ℕ => v ≤ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)))).card =
      ∑ r ∈ (Finset.range M).filter (fun r => r % m = a₀), (f r).card := by
    rw [← Finset.card_biUnion hdisj]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, f]
    constructor
    · rintro ⟨⟨hpx, hpr, hmod⟩, hge⟩
      refine ⟨ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) - v, ⟨?_, ?_⟩, hpx, hpr, by omega⟩
      · have hle1 := cardFactors_le_self (Int.natAbs ((p : ℤ) - b))
        have hle2 : Int.natAbs ((p : ℤ) - b) ≤ p + b.natAbs := by
          have := Int.natAbs_sub_le (p : ℤ) b; simpa using this
        omega
      · rw [← hmod_iff]
        have hadd : ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) - v + v =
            ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) := by omega
        rw [hadd]; exact hmod
    · rintro ⟨r, ⟨_, hrmod⟩, hpx, hpr, hcf⟩
      refine ⟨⟨hpx, hpr, ?_⟩, by omega⟩
      rw [hcf]
      exact (hmod_iff r).mpr hrmod
  rw [hcard_eq, Nat.cast_sum]

private lemma poisson_tv_shifted (b : ℤ) (x : ℕ) (η : ℝ)
    (htv : (∑' j : ℕ, if 1 + (if Even b then 0 else 1) ≤ j then
      |(((Finset.range (x + 1)).filter (fun p => Nat.Prime p ∧
          ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = j)).card : ℝ) -
        (((Finset.range (x + 1)).filter Nat.Prime).card : ℝ) *
          Real.exp (-Real.log (Real.log (x : ℝ))) *
          (Real.log (Real.log (x : ℝ))) ^ (j - 1 - (if Even b then 0 else 1)) /
          ((Nat.factorial (j - 1 - (if Even b then 0 else 1)) : ℝ))| else 0) ≤
      η * (((Finset.range (x + 1)).filter Nat.Prime).card : ℝ))
    (hL2_pos : 0 ≤ Real.log (Real.log (x : ℝ))) :
    (∑' r : ℕ,
      |(((Finset.range (x + 1)).filter (fun p => Nat.Prime p ∧
          ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = r + (1 + (if Even b then 0 else 1)))).card : ℝ) -
        (((Finset.range (x + 1)).filter Nat.Prime).card : ℝ) *
          pois (Real.log (Real.log (x : ℝ))) r|) ≤
      η * (((Finset.range (x + 1)).filter Nat.Prime).card : ℝ) := by
  let varpi : ℕ := if Even b then 0 else 1
  let v : ℕ := 1 + varpi
  let L2 : ℝ := Real.log (Real.log (x : ℝ))
  let pi_x : ℝ := (((Finset.range (x + 1)).filter Nat.Prime).card : ℝ)
  let M := x + b.natAbs + 2
  let pib_r : ℕ → ℝ := fun r =>
    (((Finset.range (x + 1)).filter
      (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = r + v)).card : ℝ)
  have hpib_sum : Summable pib_r := by
    refine summable_of_ne_finset_zero (s := Finset.range M) fun r hr => ?_
    have hge : M ≤ r := by simpa [Finset.mem_range] using hr
    simp only [pib_r, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp ⟨_, hcf⟩
    have hpx : p ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hle1 := cardFactors_le_self (Int.natAbs ((p : ℤ) - b))
    have hle2 : Int.natAbs ((p : ℤ) - b) ≤ p + b.natAbs := by
      have := Int.natAbs_sub_le (p : ℤ) b; simpa using this
    omega
  let g : ℕ → ℝ := fun j =>
    |(((Finset.range (x + 1)).filter
      (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = j)).card : ℝ) -
      pi_x * Real.exp (-L2) * L2 ^ (j - 1 - varpi) / ((Nat.factorial (j - 1 - varpi) : ℝ))|
  have hg_eq : ∀ r : ℕ, g (r + v) = |pib_r r - pi_x * pois L2 r| := by
    intro r
    have hsub : r + v - 1 - varpi = r := by omega
    simp only [g, hsub, pib_r, pois]
    congr 2; ring
  have hF_sum : Summable (fun r : ℕ => g (r + v)) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun r => ?_)
      (hpib_sum.add ((pois_summable L2).mul_left pi_x))
    rw [hg_eq r]
    calc |pib_r r - pi_x * pois L2 r|
        ≤ |pib_r r| + |pi_x * pois L2 r| := abs_sub _ _
      _ = pib_r r + pi_x * pois L2 r := by
          rw [abs_of_nonneg (Nat.cast_nonneg _),
            abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pois_nonneg hL2_pos r))]
  have hshift := tsum_shift_ge v g hF_sum
  have hsum_congr : (∑' r : ℕ, g (r + v)) = ∑' r : ℕ, |pib_r r - pi_x * pois L2 r| :=
    tsum_congr hg_eq
  change (∑' r : ℕ, |pib_r r - pi_x * pois L2 r|) ≤ η * pi_x
  rw [← hsum_congr, ← hshift]
  exact htv

private lemma poisson_tv_apply (b : ℤ) (hb : b ≠ 0) (η : ℝ) (hη : 0 < η) :
    ∃ x₁ : ℕ, ∀ x : ℕ, x₁ ≤ x →
      (∑' j : ℕ, if 1 + (if Even b then 0 else 1) ≤ j then
        |(((Finset.range (x + 1)).filter (fun p => Nat.Prime p ∧
            ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = j)).card : ℝ) -
          (((Finset.range (x + 1)).filter Nat.Prime).card : ℝ) *
            Real.exp (-Real.log (Real.log (x : ℝ))) *
            (Real.log (Real.log (x : ℝ))) ^ (j - 1 - (if Even b then 0 else 1)) /
            ((Nat.factorial (j - 1 - (if Even b then 0 else 1)) : ℝ))| else 0) ≤
        η * (((Finset.range (x + 1)).filter Nat.Prime).card : ℝ) := by
  classical
  exact Conjectures.Goldbach.KcOmegaPoissonTv b hb η hη

private lemma exists_x_small_bound (b : ℤ) (m : ℕ) (hm : 2 ≤ m) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₂ : ℕ, ∀ x : ℕ, x₂ ≤ x →
      ((b.natAbs + 3 : ℕ) : ℝ) ≤
        (ε / (3 * (m : ℝ))) * (((Finset.range (x + 1)).filter Nat.Prime).card : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hε3m : 0 < ε / (3 * (m : ℝ)) := by positivity
  let Kpi : ℕ := ⌈((b.natAbs + 3 : ℕ) : ℝ) * (3 * (m : ℝ) / ε)⌉₊ + 1
  obtain ⟨x₂, hx₂⟩ := exists_pi_ge Kpi
  refine ⟨x₂, fun x hx => ?_⟩
  have hmono : ((Finset.range (x₂ + 1)).filter Nat.Prime).card ≤
      ((Finset.range (x + 1)).filter Nat.Prime).card := by
    apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have hpi_ge : (Kpi : ℝ) ≤ (((Finset.range (x + 1)).filter Nat.Prime).card : ℝ) := by
    exact_mod_cast le_trans hx₂ hmono
  have hceil : ((b.natAbs + 3 : ℕ) : ℝ) * (3 * (m : ℝ) / ε) ≤ (Kpi : ℝ) :=
    le_trans (Nat.le_ceil _) (by dsimp only [Kpi]; exact_mod_cast Nat.le_succ _)
  have hmul := mul_le_mul_of_nonneg_left (le_trans hceil hpi_ge) hε3m.le
  have hsimp : (ε / (3 * (m : ℝ))) * (((b.natAbs + 3 : ℕ) : ℝ) * (3 * (m : ℝ) / ε)) =
      ((b.natAbs + 3 : ℕ) : ℝ) := by field_simp [hε.ne', hm_pos.ne']
  linarith

private lemma exists_x_exp_bound (m : ℕ) (hm : 2 ≤ m) (ε : ℝ) (hε : 0 < ε) :
    ∃ x₃ : ℕ, ∀ x : ℕ, x₃ ≤ x →
      0 ≤ Real.log (Real.log (x : ℝ)) ∧
      Real.exp (-2 * (Real.sin (Real.pi / (m : ℝ))) ^ 2 * Real.log (Real.log (x : ℝ))) ≤
        ε / (3 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hε3m : 0 < ε / (3 * (m : ℝ)) := by positivity
  let δ : ℝ := 2 * (Real.sin (Real.pi / (m : ℝ))) ^ 2
  have hδ : 0 < δ := by
    have hsin_pos : 0 < Real.sin (Real.pi / (m : ℝ)) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · positivity
      · have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
        exact div_lt_self Real.pi_pos hm1
    dsimp only [δ]; positivity
  let Lneed : ℝ := max 1 (Real.log (3 * (m : ℝ) / ε) / δ + 1)
  refine ⟨⌈Real.exp (Real.exp Lneed)⌉₊ + 16, fun x hx => ?_⟩
  have hx_gt : Real.exp (Real.exp Lneed) < (x : ℝ) := by
    have hceil := Nat.le_ceil (Real.exp (Real.exp Lneed))
    have hxR : ((⌈Real.exp (Real.exp Lneed)⌉₊ + 16 : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    push_cast at hxR; linarith
  have hlogx : Real.exp Lneed < Real.log (x : ℝ) :=
    (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) hx_gt)).mpr hx_gt
  have hL2_ge : Lneed ≤ Real.log (Real.log (x : ℝ)) :=
    ((Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) hlogx)).mpr hlogx).le
  refine ⟨le_trans (le_trans zero_le_one (le_max_left _ _)) hL2_ge, ?_⟩
  have h1 : Real.log (3 * (m : ℝ) / ε) / δ ≤ Lneed := by
    have := le_max_right (1 : ℝ) (Real.log (3 * (m : ℝ) / ε) / δ + 1)
    linarith
  have h2 : Real.log (3 * (m : ℝ) / ε) ≤ δ * Real.log (Real.log (x : ℝ)) := by
    have := (div_le_iff₀ hδ).mp (le_trans h1 hL2_ge)
    linarith
  have h3 : -δ * Real.log (Real.log (x : ℝ)) ≤ Real.log (ε / (3 * (m : ℝ))) := by
    have hlog_inv : Real.log (ε / (3 * (m : ℝ))) = -Real.log (3 * (m : ℝ) / ε) := by
      rw [← Real.log_inv, inv_div]
    linarith
  have h4 : -2 * (Real.sin (Real.pi / (m : ℝ))) ^ 2 * Real.log (Real.log (x : ℝ)) =
      -δ * Real.log (Real.log (x : ℝ)) := by dsimp only [δ]; ring
  rw [h4]
  calc Real.exp (-δ * Real.log (Real.log (x : ℝ)))
      ≤ Real.exp (Real.log (ε / (3 * (m : ℝ)))) := Real.exp_le_exp.mpr h3
    _ = ε / (3 * (m : ℝ)) := Real.exp_log hε3m

private lemma mod_iff_shifted (m v : ℕ) (hm : 2 ≤ m) (a : ℤ) :
    let a₀ : ℕ := ((a - (v : ℤ)) % (m : ℤ)).toNat
    a₀ < m ∧ ∀ r : ℕ, Int.ModEq (m : ℤ) ((r + v : ℕ) : ℤ) a ↔ r % m = a₀ := by
  intro a₀
  have hmod_nonneg : 0 ≤ (a - (v : ℤ)) % (m : ℤ) := Int.emod_nonneg _ (by omega)
  have hmod_lt : (a - (v : ℤ)) % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
  have ha₀_lt : a₀ < m := by dsimp only [a₀]; omega
  have ha₀Z : (a₀ : ℤ) = (a - (v : ℤ)) % (m : ℤ) := Int.toNat_of_nonneg hmod_nonneg
  refine ⟨ha₀_lt, fun r => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h1 : ((r : ℤ) + (v : ℤ)) % (m : ℤ) = a % (m : ℤ) := by simpa [Int.ModEq] using h
    have h2 : (r : ℤ) % (m : ℤ) = (a - (v : ℤ)) % (m : ℤ) := by
      have hsub : ((r : ℤ) - (a - (v : ℤ))) % (m : ℤ) = 0 := by
        have : (r : ℤ) - (a - (v : ℤ)) = ((r : ℤ) + (v : ℤ)) - a := by ring
        rw [this, Int.sub_emod, h1, sub_self, Int.zero_emod]
      obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hsub
      have : (r : ℤ) = (a - (v : ℤ)) + (m : ℤ) * q := by linarith
      rw [this, Int.add_mul_emod_self_left]
    rw [← ha₀Z] at h2
    exact_mod_cast h2
  · have hZ : (r : ℤ) % (m : ℤ) = (a - (v : ℤ)) % (m : ℤ) := by
      rw [← ha₀Z]; exact_mod_cast h
    change ((r + v : ℕ) : ℤ) % (m : ℤ) = a % (m : ℤ)
    push_cast
    rw [Int.add_emod, hZ, ← Int.add_emod]
    congr 1; ring

theorem main_proof :
    ∀ b : ℤ, b ≠ 0 → ∀ m : ℕ, 2 ≤ m → ∀ a : ℤ, ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      |(((Finset.range (x + 1)).filter (fun p => Nat.Prime p ∧
          Int.ModEq (m : ℤ) (ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) : ℤ) a)).card : ℝ) -
        (((Finset.range (x + 1)).filter Nat.Prime).card : ℝ) / (m : ℝ)| ≤
      ε * (((Finset.range (x + 1)).filter Nat.Prime).card : ℝ) / (m : ℝ) := by
  classical
  intro b hb m hm a ε hε
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hε3m : 0 < ε / (3 * (m : ℝ)) := by positivity
  obtain ⟨x₁, hx₁⟩ := poisson_tv_apply b hb (ε / (3 * (m : ℝ))) hε3m
  obtain ⟨x₂, hx₂⟩ := exists_x_small_bound b m hm ε hε
  obtain ⟨x₃, hx₃⟩ := exists_x_exp_bound m hm ε hε
  refine ⟨max x₁ (max x₂ x₃), fun x hx => ?_⟩
  have hx1 : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : x₂ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3 : x₃ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  let v : ℕ := 1 + (if Even b then 0 else 1)
  let pi_x : ℝ := (((Finset.range (x + 1)).filter Nat.Prime).card : ℝ)
  have hpi_nonneg : 0 ≤ pi_x := Nat.cast_nonneg _
  have hsmall_bound : ((b.natAbs + 3 : ℕ) : ℝ) ≤ (ε / (3 * (m : ℝ))) * pi_x := hx₂ x hx2
  obtain ⟨hL2_pos, hexp_bound⟩ := hx₃ x hx3
  obtain ⟨ha₀_lt, hmod_iff⟩ := mod_iff_shifted m v hm a
  let a₀ : ℕ := ((a - (v : ℤ)) % (m : ℤ)).toNat
  let S_all : Finset ℕ := (Finset.range (x + 1)).filter
    (fun p : ℕ => Nat.Prime p ∧ Int.ModEq (m : ℤ) (ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) : ℤ) a)
  let S_small : Finset ℕ := S_all.filter (fun p : ℕ => ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) < v)
  let S_ge : Finset ℕ := S_all.filter (fun p : ℕ => v ≤ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)))
  have hS_card : (S_all.card : ℝ) = (S_small.card : ℝ) + (S_ge.card : ℝ) := by
    have hnat : S_all.card = S_small.card + S_ge.card := by
      have hdisj : Disjoint S_small S_ge := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have h1 := (Finset.mem_filter.mp hp1).2
        have h2 := (Finset.mem_filter.mp hp2).2
        omega
      have hunion : S_all = S_small ∪ S_ge := by
        ext p
        simp only [S_small, S_ge, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hp
          by_cases hlt : ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) < v
          · exact Or.inl ⟨hp, hlt⟩
          · exact Or.inr ⟨hp, by omega⟩
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    exact_mod_cast hnat
  have hS_small_le : (S_small.card : ℝ) ≤ ((b.natAbs + 3 : ℕ) : ℝ) := by
    have hnat : S_small.card ≤ b.natAbs + 3 := by
      have hsub : S_small ⊆ Finset.range (b.natAbs + 3) := by
        intro p hp
        have h1 := Finset.mem_filter.mp hp
        have h2 := Finset.mem_filter.mp h1.1
        have hle := small_cf_le h2.2.1 h1.2
        exact Finset.mem_range.mpr (by omega)
      exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_range])
    exact_mod_cast hnat
  let pib_r : ℕ → ℝ := fun r =>
    (((Finset.range (x + 1)).filter
      (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = r + v)).card : ℝ)
  have hpib_sum : Summable pib_r := by
    refine summable_of_ne_finset_zero (s := Finset.range (x + b.natAbs + 2)) fun r hr => ?_
    have hge : x + b.natAbs + 2 ≤ r := by simpa [Finset.mem_range] using hr
    simp only [pib_r, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp ⟨_, hcf⟩
    have hpx : p ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hle1 := cardFactors_le_self (Int.natAbs ((p : ℤ) - b))
    have hle2 : Int.natAbs ((p : ℤ) - b) ≤ p + b.natAbs := by
      have := Int.natAbs_sub_le (p : ℤ) b; simpa using this
    omega
  have hS_ge_eq : (S_ge.card : ℝ) = ∑' r : ℕ, if r % m = a₀ then pib_r r else 0 :=
    S_ge_card_eq_tsum b m v a₀ x a hmod_iff
  let P : ℕ → ℝ := pois (Real.log (Real.log (x : ℝ)))
  have htv_shift : (∑' r : ℕ, |pib_r r - pi_x * P r|) ≤ (ε / (3 * (m : ℝ))) * pi_x :=
    poisson_tv_shifted b x (ε / (3 * (m : ℝ))) (hx₁ x hx1) hL2_pos
  have hge_diff : |(S_ge.card : ℝ) - pi_x * (∑' r : ℕ, if r % m = a₀ then P r else 0)| ≤
      (ε / (3 * (m : ℝ))) * pi_x := by
    rw [hS_ge_eq]
    exact le_trans (mod_tsum_diff_le pib_r P m a₀ pi_x hpi_nonneg
      (fun _ => Nat.cast_nonneg _) hpib_sum (pois_nonneg hL2_pos) (pois_summable _)) htv_shift
  have hpois_diff : |(∑' r : ℕ, if r % m = a₀ then P r else 0) - 1 / (m : ℝ)| ≤ ε / (3 * (m : ℝ)) :=
    le_trans (poisson_mod_bound hm a₀ ha₀_lt hL2_pos) hexp_bound
  have hpois_scaled : |pi_x * (∑' r : ℕ, if r % m = a₀ then P r else 0) - pi_x / (m : ℝ)| ≤
      (ε / (3 * (m : ℝ))) * pi_x := by
    have heq : pi_x * (∑' r : ℕ, if r % m = a₀ then P r else 0) - pi_x / (m : ℝ) =
        pi_x * ((∑' r : ℕ, if r % m = a₀ then P r else 0) - 1 / (m : ℝ)) := by ring
    rw [heq, abs_mul, abs_of_nonneg hpi_nonneg]
    have := mul_le_mul_of_nonneg_left hpois_diff hpi_nonneg
    linarith
  have hsmall_le' : |(S_small.card : ℝ)| ≤ (ε / (3 * (m : ℝ))) * pi_x := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact le_trans hS_small_le hsmall_bound
  have htri := tri3_bound hS_card hsmall_le' hge_diff hpois_scaled
  have hsum3 : (ε / (3 * (m : ℝ))) * pi_x + (ε / (3 * (m : ℝ))) * pi_x + (ε / (3 * (m : ℝ))) * pi_x =
      ε * pi_x / (m : ℝ) := by ring
  rw [hsum3] at htri
  exact htri

end KcOmegaModmEquidistV2Proof

theorem Conjectures.Goldbach.KcOmegaModmEquidistV2 : (by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let Sb : ℤ → ℝ := fun b => 2 * C₂ * ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let varpi : ℤ → ℕ := fun b => if Even b then 0 else 1
    let pib : ℤ → ℕ → ℕ → ℕ := fun b j x => ((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p:ℤ)-b)) = j)).card
    let pibb : ℤ → ℕ → ℕ → ℕ := fun b j x => ((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ Squarefree (Int.natAbs ((p:ℤ)-b)) ∧ (Int.natAbs ((p:ℤ)-b)).primeFactors.card = j)).card
    let pi : ℕ → ℕ := fun x => ((Finset.range (x+1)).filter Nat.Prime).card
    ∀ b : ℤ, b ≠ 0 → ∀ m : ℕ, 2 ≤ m → ∀ a : ℤ, ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      |(((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ Int.ModEq (m : ℤ) (ArithmeticFunction.cardFactors (Int.natAbs ((p:ℤ)-b)) : ℤ) a)).card : ℝ) - (pi x : ℝ) / (m:ℝ)| ≤ ε * (pi x : ℝ) / (m:ℝ)) := by
  classical
  exact KcOmegaModmEquidistV2Proof.main_proof

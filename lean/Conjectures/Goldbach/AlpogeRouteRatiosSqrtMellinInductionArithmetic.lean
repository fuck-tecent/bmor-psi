import Mathlib

open Finset

namespace Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinInductionArithmeticAux

lemma tsum_le_of_range (f : ℕ → ℝ) (c : ℝ) (hf : ∀ n, 0 ≤ f n)
    (h : ∀ K, ∑ i ∈ range K, f i ≤ c) : Summable f ∧ ∑' n, f n ≤ c :=
  ⟨summable_of_sum_range_le hf h, Real.tsum_le_of_sum_range_le hf h⟩

lemma pair_bound (f : ℕ × ℕ → ℝ) (g : ℕ → ℝ) (h : ℕ → ℕ → ℝ) (S T : ℝ) (hT0 : 0 ≤ T)
    (hf0 : ∀ p, 0 ≤ f p) (hg0 : ∀ m, 0 ≤ g m) (hh0 : ∀ m n, 0 ≤ h m n)
    (hg : Summable g) (hgS : ∑' m, g m ≤ S)
    (hh : ∀ m, Summable (h m)) (hhT : ∀ m, g m ≠ 0 → ∑' n, h m n ≤ T)
    (hle : ∀ m n, f (m, n) ≤ g m * h m n) :
    Summable f ∧ ∑' p, f p ≤ S * T := by
  have hF0 : (0 : ℕ × ℕ → ℝ) ≤ fun p => g p.1 * h p.1 p.2 :=
    fun p => mul_nonneg (hg0 _) (hh0 _ _)
  have hinner : ∀ m : ℕ, ∑' n : ℕ, g m * h m n = g m * ∑' n : ℕ, h m n := fun m => tsum_mul_left
  have hinle : ∀ m : ℕ, ∑' n : ℕ, g m * h m n ≤ g m * T := by
    intro m
    rw [hinner m]
    by_cases hm : g m = 0
    · rw [hm, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hhT m hm) (hg0 m)
  have hgT : Summable (fun m : ℕ => g m * T) := hg.mul_right T
  have hsm : Summable (fun m : ℕ => ∑' n : ℕ, g m * h m n) :=
    Summable.of_nonneg_of_le (fun m => tsum_nonneg (fun n => mul_nonneg (hg0 m) (hh0 m n)))
      hinle hgT
  have hFs : Summable (fun p : ℕ × ℕ => g p.1 * h p.1 p.2) :=
    (summable_prod_of_nonneg hF0).mpr ⟨fun m => (hh m).mul_left (g m), hsm⟩
  have hfs : Summable f := Summable.of_nonneg_of_le hf0 (fun p => hle p.1 p.2) hFs
  refine ⟨hfs, ?_⟩
  have e1 : ∑' p, f p ≤ ∑' p : ℕ × ℕ, g p.1 * h p.1 p.2 :=
    Summable.tsum_le_tsum (fun p => hle p.1 p.2) hfs hFs
  have e2 : ∑' p : ℕ × ℕ, g p.1 * h p.1 p.2 = ∑' m : ℕ, ∑' n : ℕ, g m * h m n :=
    hFs.tsum_prod
  have e3 : ∑' m : ℕ, ∑' n : ℕ, g m * h m n ≤ ∑' m : ℕ, g m * T :=
    Summable.tsum_le_tsum hinle hsm hgT
  have e4 : ∑' m : ℕ, g m * T = (∑' m : ℕ, g m) * T := tsum_mul_right
  have e5 : (∑' m : ℕ, g m) * T ≤ S * T := mul_le_mul_of_nonneg_right hgS hT0
  linarith

lemma cong_sum (d m K : ℕ) (hd : 0 < d) (c : ℝ) (hc : 0 < c) :
    ∑ n ∈ (range K).filter (fun n => d ∣ m + n), Real.exp (-(c * (n : ℝ))) ≤
      1 + 1 / (c * d) := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have ht : 0 < c * d := mul_pos hc hdR
  set r : ℝ := Real.exp (-(c * d)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    calc r = Real.exp (-(c * d)) := hr
      _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have hstep : ∀ n ∈ (range K).filter (fun n => d ∣ m + n),
      Real.exp (-(c * (n : ℝ))) ≤ r ^ (n / d) := by
    intro n _
    rw [hr, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h1 : ((n / d : ℕ) : ℝ) * d ≤ n := by exact_mod_cast Nat.div_mul_le_self n d
    nlinarith
  have hinj : Set.InjOn (fun n : ℕ => n / d) ((range K).filter (fun n => d ∣ m + n)) := by
    intro a ha b hb hab
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ha hb
    have hab' : a / d = b / d := hab
    have h1 : a % d = b % d := by
      have h2 : (m + a) % d = (m + b) % d := by
        rw [Nat.mod_eq_zero_of_dvd ha.2, Nat.mod_eq_zero_of_dvd hb.2]
      exact Nat.ModEq.add_left_cancel' m h2
    calc a = d * (a / d) + a % d := (Nat.div_add_mod a d).symm
      _ = d * (b / d) + b % d := by rw [hab', h1]
      _ = b := Nat.div_add_mod b d
  calc ∑ n ∈ (range K).filter (fun n => d ∣ m + n), Real.exp (-(c * (n : ℝ)))
      ≤ ∑ n ∈ (range K).filter (fun n => d ∣ m + n), r ^ (n / d) := Finset.sum_le_sum hstep
    _ = ∑ k ∈ ((range K).filter (fun n => d ∣ m + n)).image (fun n => n / d), r ^ k :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑' k : ℕ, r ^ k :=
        (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun _ _ => pow_nonneg hr0 _)
    _ = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr0 hr1
    _ ≤ 1 + 1 / (c * d) := by
        have h1 : (c * d + 1) * r ≤ 1 := by
          have h3 := Real.add_one_le_exp (c * d)
          have hrr : r * Real.exp (c * d) = 1 := by
            rw [hr, ← Real.exp_add]
            simp
          nlinarith
        have h2 : 0 < 1 - r := by linarith
        rw [show 1 + 1 / (c * d) = (c * d + 1) / (c * d) by field_simp, inv_eq_one_div,
          div_le_div_iff₀ h2 ht]
        nlinarith

lemma prod_pf (N : ℕ) (hN : N ≠ 0) : ∏ p ∈ N.primeFactors, p ^ N.factorization p = N := by
  exact (Nat.prod_primeFactors_pow_factorization hN).symm

def dN (N h : ℕ) : ℕ := ∏ p ∈ N.primeFactors.filter (fun p => ¬ p ∣ h), p ^ N.factorization p

lemma dN_dvd (N h : ℕ) (hN : N ≠ 0) : dN N h ∣ N := by
  have h1 : dN N h ∣ ∏ p ∈ N.primeFactors, p ^ N.factorization p :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  rwa [prod_pf N hN] at h1

lemma dN_pos (N h : ℕ) (hN : N ≠ 0) : 0 < dN N h :=
  Nat.pos_of_dvd_of_pos (dN_dvd N h hN) (Nat.pos_of_ne_zero hN)

lemma dN_mul_coprime (N m n : ℕ) (hn : Nat.Coprime n N) : dN N (m * n) = dN N m := by
  unfold dN
  congr 1
  apply Finset.filter_congr
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpN := Nat.dvd_of_mem_primeFactors hp
  have hpn : ¬ p ∣ n := fun h =>
    (Nat.Prime.coprime_iff_not_dvd hpp).mp (Nat.Coprime.coprime_dvd_left h hn) hpN
  rw [hpp.dvd_mul]
  tauto

lemma dN_prime_pow (N p j : ℕ) (hN : N ≠ 0) (hp : p ∈ N.primeFactors) :
    p ^ N.factorization p * dN N (p ^ (j + 1)) = N ∧
    Nat.Coprime (p ^ N.factorization p) (dN N (p ^ (j + 1))) := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hfil : N.primeFactors.filter (fun q => ¬ q ∣ p ^ (j + 1)) = N.primeFactors.erase p := by
    ext q
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨hq, hnd⟩
      refine ⟨?_, hq⟩
      intro hqp
      rw [hqp] at hnd
      exact hnd (dvd_pow_self _ (Nat.succ_ne_zero j))
    · rintro ⟨hne, hq⟩
      refine ⟨hq, ?_⟩
      intro hd
      have hqp := Nat.prime_of_mem_primeFactors hq
      exact hne ((Nat.prime_dvd_prime_iff_eq hqp hpp).mp (hqp.dvd_of_dvd_pow hd))
  unfold dN
  rw [hfil]
  constructor
  · rw [Finset.mul_prod_erase N.primeFactors (fun q => q ^ N.factorization q) hp, prod_pf N hN]
  · apply Nat.Coprime.prod_right
    intro q hq
    have hq' := Finset.mem_erase.mp hq
    have hqp := Nat.prime_of_mem_primeFactors hq'.2
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hpp hqp).mpr (Ne.symm hq'.1))

lemma ratio_bound (N p j K : ℕ) (hN : 0 < N) (hp : p ∈ N.primeFactors) :
    ((dN N (p ^ (j + 1))).totient : ℝ) / (N.totient : ℝ) *
      ∑ n ∈ (range K).filter (fun n => dN N (p ^ (j + 1)) ∣ p ^ (j + 1) + n),
        Real.exp (-((18 / (N : ℝ)) * (n : ℝ))) ≤ 10 / 9 := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  obtain ⟨hmul, hcop⟩ := dN_prime_pow N p j hN.ne' hp
  have hDpos : 0 < dN N (p ^ (j + 1)) := dN_pos N _ hN.ne'
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have hsum := cong_sum (dN N (p ^ (j + 1))) (p ^ (j + 1)) K hDpos (18 / (N : ℝ)) (by positivity)
  set D := dN N (p ^ (j + 1)) with hD
  set a := N.factorization p with ha
  have ha1 : 0 < a := Nat.Prime.factorization_pos_of_dvd hpp hN.ne' (Nat.dvd_of_mem_primeFactors hp)
  have hM2 : 2 ≤ p ^ a := le_trans hpp.two_le (Nat.le_self_pow (by omega) p)
  have htot : N.totient = (p ^ a).totient * D.totient := by rw [← hmul, Nat.totient_mul hcop]
  have hφM : p ^ a ≤ 2 * (p ^ a).totient := by
    obtain ⟨b, hb⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rw [hb, Nat.totient_prime_pow_succ hpp, pow_succ]
    have h2 : p ≤ 2 * (p - 1) := by
      have := hpp.two_le
      omega
    calc p ^ b * p ≤ p ^ b * (2 * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = 2 * (p ^ b * (p - 1)) := by ring
  have hNeq : (N : ℝ) = ((p ^ a : ℕ) : ℝ) * (D : ℝ) := by
    rw [← Nat.cast_mul, hmul]
  have hMR : (2:ℝ) ≤ ((p ^ a : ℕ) : ℝ) := by exact_mod_cast hM2
  have hφMR : ((p ^ a : ℕ) : ℝ) ≤ 2 * (((p ^ a).totient : ℕ) : ℝ) := by exact_mod_cast hφM
  have hDR : (0:ℝ) < D := by exact_mod_cast hDpos
  have hφD : (0:ℝ) < (D.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hDpos
  have htotR : (N.totient : ℝ) = (((p ^ a).totient : ℕ) : ℝ) * (D.totient : ℝ) := by
    rw [htot, Nat.cast_mul]
  have h1 : 1 / (18 / (N:ℝ) * D) = ((p ^ a : ℕ) : ℝ) / 18 := by
    rw [hNeq]
    field_simp
  rw [h1] at hsum
  have hφMpos : (0:ℝ) < (((p ^ a).totient : ℕ) : ℝ) := by linarith
  calc _ ≤ (D.totient : ℝ) / (N.totient : ℝ) * (1 + ((p ^ a : ℕ) : ℝ) / 18) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1 + ((p ^ a : ℕ) : ℝ) / 18) / (((p ^ a).totient : ℕ) : ℝ) := by
        rw [htotR]
        field_simp
    _ ≤ 10 / 9 := by
        rw [div_le_iff₀ hφMpos]
        linarith

lemma prime_pow_sum (N p K : ℕ) (hN : 0 < N) (hp : p.Prime) :
    ∑ j ∈ range K, Real.exp (-((19 / (N : ℝ)) * ((p ^ (j + 1) : ℕ) : ℝ))) ≤
      (Nat.log p N : ℝ) + 2 := by
  set J := Nat.log p N with hJ
  set t : ℕ → ℝ := fun j => Real.exp (-((19 / (N : ℝ)) * ((p ^ (j + 1) : ℕ) : ℝ))) with ht
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have ht0 : ∀ j, 0 ≤ t j := fun j => (Real.exp_pos _).le
  have ht1 : ∀ j, t j ≤ 1 := by
    intro j
    apply Real.exp_le_one_iff.mpr
    have : (0:ℝ) ≤ 19 / (N:ℝ) * ((p ^ (j + 1) : ℕ) : ℝ) := by positivity
    linarith
  have htail : ∀ i, t (J + i) ≤ (1 / 2 : ℝ) ^ i := by
    intro i
    have h1 : N < p ^ (J + 1) := Nat.lt_pow_succ_log_self hp.one_lt N
    have h2 : N * 2 ^ i ≤ p ^ (J + i + 1) := by
      calc N * 2 ^ i ≤ p ^ (J + 1) * p ^ i :=
            Nat.mul_le_mul h1.le (Nat.pow_le_pow_left hp.two_le i)
        _ = p ^ (J + i + 1) := by ring
    have h3 : (N : ℝ) * 2 ^ i ≤ ((p ^ (J + i + 1) : ℕ) : ℝ) := by exact_mod_cast h2
    have h5 : (0:ℝ) < 2 ^ i := by positivity
    have h4 : (2:ℝ) ^ i ≤ 19 / (N:ℝ) * ((p ^ (J + i + 1) : ℕ) : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hNR]
      nlinarith
    show Real.exp (-((19 / (N : ℝ)) * ((p ^ (J + i + 1) : ℕ) : ℝ))) ≤ (1 / 2 : ℝ) ^ i
    rw [Real.exp_neg, one_div, inv_pow]
    apply inv_anti₀ h5
    have := Real.add_one_le_exp (19 / (N:ℝ) * ((p ^ (J + i + 1) : ℕ) : ℝ))
    linarith
  calc ∑ j ∈ range K, t j ≤ ∑ j ∈ range (J + K), t j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_left _ _))
          (fun j _ _ => ht0 j)
    _ = ∑ j ∈ range J, t j + ∑ i ∈ range K, t (J + i) := Finset.sum_range_add _ _ _
    _ ≤ ∑ j ∈ range J, (1:ℝ) + ∑ i ∈ range K, (1 / 2 : ℝ) ^ i :=
        (add_le_add (Finset.sum_le_sum (fun j _ => ht1 j))
          (Finset.sum_le_sum (fun i _ => htail i)))
    _ ≤ (J : ℝ) + 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        exact add_le_add le_rfl (sum_geometric_two_le K)

noncomputable def ee (c : ℝ) (N m : ℕ) : ℝ := Real.exp (-((c / (N : ℝ)) * (m : ℝ)))

lemma ee_pos (c : ℝ) (N m : ℕ) : 0 < ee c N m := Real.exp_pos _

noncomputable def gB (N m : ℕ) : ℝ :=
  if Nat.Coprime m N then 0 else ArithmeticFunction.vonMangoldt m * ee 19 N m

lemma gB_nonneg (N m : ℕ) : 0 ≤ gB N m := by
  unfold gB
  split_ifs
  · exact le_rfl
  · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (ee_pos _ _ _).le

noncomputable def hB (N m n : ℕ) : ℝ :=
  if dN N m ∣ m + n then
    ((dN N m).totient : ℝ) / (N.totient : ℝ) * ((Real.log N + 1) * ee 18 N n) else 0

lemma hB_nonneg (N m n : ℕ) (hN : 1 ≤ N) : 0 ≤ hB N m n := by
  unfold hB
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  split_ifs
  · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (mul_nonneg (by linarith) (ee_pos _ _ _).le)
  · exact le_rfl

lemma bad_structure (N m : ℕ) (hbad : ¬ Nat.Coprime m N)
    (hΛ : ArithmeticFunction.vonMangoldt m ≠ 0) (hN : N ≠ 0) :
    ∃ p ∈ N.primeFactors, ∃ j : ℕ, m = p ^ (j + 1) ∧
      ArithmeticFunction.vonMangoldt m = Real.log p := by
  rw [ArithmeticFunction.vonMangoldt_ne_zero_iff] at hΛ
  obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff m).mp hΛ
  obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  subst hj
  subst hpk
  refine ⟨p, ?_, j, rfl, ?_⟩
  · rw [Nat.mem_primeFactors]
    refine ⟨hp, ?_, hN⟩
    by_contra hnd
    exact hbad (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd))
  · rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero j),
      ArithmeticFunction.vonMangoldt_apply_prime hp]

lemma gB_sum (N K : ℕ) (hN : 0 < N) :
    ∑ m ∈ range K, gB N m ≤
      ∑ p ∈ N.primeFactors, Real.log p * ((Nat.log p N : ℝ) + 2) := by
  have hlog : ∀ p ∈ N.primeFactors, (0:ℝ) ≤ Real.log p := fun p hp =>
    Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
  have hnn : ∀ m : ℕ, ∀ p ∈ N.primeFactors, ∀ j ∈ range K,
      (0:ℝ) ≤ (if m = p ^ (j + 1) then Real.log p * ee 19 N (p ^ (j + 1)) else 0) := by
    intro m p hp j _
    split_ifs
    · exact mul_nonneg (hlog p hp) (ee_pos _ _ _).le
    · exact le_rfl
  have hpt : ∀ m ∈ range K, gB N m ≤ ∑ p ∈ N.primeFactors, ∑ j ∈ range K,
      (if m = p ^ (j + 1) then Real.log p * ee 19 N (p ^ (j + 1)) else 0) := by
    intro m hm
    have hRHS : (0:ℝ) ≤ ∑ p ∈ N.primeFactors, ∑ j ∈ range K,
        (if m = p ^ (j + 1) then Real.log p * ee 19 N (p ^ (j + 1)) else 0) :=
      Finset.sum_nonneg (fun p hp => Finset.sum_nonneg (hnn m p hp))
    unfold gB
    split_ifs with hbad
    · exact hRHS
    · by_cases hΛ : ArithmeticFunction.vonMangoldt m = 0
      · rw [hΛ, zero_mul]
        exact hRHS
      · obtain ⟨p, hp, j, hmj, hlg⟩ := bad_structure N m hbad hΛ hN.ne'
        have hjK : j ∈ range K := by
          rw [mem_range] at hm ⊢
          have h1 : j + 1 < p ^ (j + 1) :=
            Nat.lt_pow_self (Nat.prime_of_mem_primeFactors hp).one_lt
          omega
        have hterm : ArithmeticFunction.vonMangoldt m * ee 19 N m =
            (if m = p ^ (j + 1) then Real.log p * ee 19 N (p ^ (j + 1)) else 0) := by
          rw [ite_eq_left_of_eq_true _ _ (eq_true hmj), hlg, ← hmj]
        rw [hterm]
        exact le_trans (Finset.single_le_sum (hnn m p hp) hjK)
          (Finset.single_le_sum
            (f := fun p => ∑ j ∈ range K,
              (if m = p ^ (j + 1) then Real.log p * ee 19 N (p ^ (j + 1)) else 0))
            (fun p hp => Finset.sum_nonneg (hnn m p hp)) hp)
  have hswap : ∑ m ∈ range K, ∑ p ∈ N.primeFactors, ∑ j ∈ range K,
      (if m = p ^ (j + 1) then Real.log p * ee 19 N (p ^ (j + 1)) else 0) =
      ∑ p ∈ N.primeFactors, ∑ j ∈ range K, ∑ m ∈ range K,
      (if m = p ^ (j + 1) then Real.log p * ee 19 N (p ^ (j + 1)) else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_comm]
  have hin : ∀ p ∈ N.primeFactors, ∀ j ∈ range K, ∑ m ∈ range K,
      (if m = p ^ (j + 1) then Real.log p * ee 19 N (p ^ (j + 1)) else 0) ≤
      Real.log p * ee 19 N (p ^ (j + 1)) := by
    intro p hp j _
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hlog p hp) (ee_pos _ _ _).le
  calc ∑ m ∈ range K, gB N m ≤ ∑ m ∈ range K, ∑ p ∈ N.primeFactors, ∑ j ∈ range K,
        (if m = p ^ (j + 1) then Real.log p * ee 19 N (p ^ (j + 1)) else 0) :=
        Finset.sum_le_sum hpt
    _ = ∑ p ∈ N.primeFactors, ∑ j ∈ range K, ∑ m ∈ range K,
        (if m = p ^ (j + 1) then Real.log p * ee 19 N (p ^ (j + 1)) else 0) := hswap
    _ ≤ ∑ p ∈ N.primeFactors, ∑ j ∈ range K, Real.log p * ee 19 N (p ^ (j + 1)) :=
        Finset.sum_le_sum (fun p hp => Finset.sum_le_sum (hin p hp))
    _ = ∑ p ∈ N.primeFactors, Real.log p * ∑ j ∈ range K, ee 19 N (p ^ (j + 1)) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.mul_sum]
    _ ≤ ∑ p ∈ N.primeFactors, Real.log p * ((Nat.log p N : ℝ) + 2) := by
        apply Finset.sum_le_sum
        intro p hp
        exact mul_le_mul_of_nonneg_left
          (prime_pow_sum N p K hN (Nat.prime_of_mem_primeFactors hp)) (hlog p hp)

lemma S0_le (N : ℕ) (hN : 0 < N) :
    ∑ p ∈ N.primeFactors, Real.log p * ((Nat.log p N : ℝ) + 2) ≤
      ((N.primeFactors.card : ℝ) + 2) * Real.log N ∧
    (N.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log N := by
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have hsumlog : ∑ p ∈ N.primeFactors, Real.log p ≤ Real.log N := by
    rw [← Real.log_prod]
    · apply Real.log_le_log
      · exact Finset.prod_pos (fun p hp => by
          exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
      · have h1 : ∏ p ∈ N.primeFactors, p ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
        have h2 : ((∏ p ∈ N.primeFactors, p : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_prod] at h2
        exact h2
    · intro p hp
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  constructor
  · have hterm : ∀ p ∈ N.primeFactors, Real.log p * ((Nat.log p N : ℝ) + 2) ≤
        Real.log N + 2 * Real.log p := by
      intro p hp
      have h1 : p ^ Nat.log p N ≤ N := Nat.pow_log_le_self p hN.ne'
      have h2 : ((p ^ Nat.log p N : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
      have hpos : (0:ℝ) < ((p ^ Nat.log p N : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_pos (Nat.prime_of_mem_primeFactors hp).pos
      have h3 : Real.log ((p ^ Nat.log p N : ℕ) : ℝ) ≤ Real.log N := Real.log_le_log hpos h2
      rw [Nat.cast_pow, Real.log_pow] at h3
      linarith
    calc ∑ p ∈ N.primeFactors, Real.log p * ((Nat.log p N : ℝ) + 2)
        ≤ ∑ p ∈ N.primeFactors, (Real.log N + 2 * Real.log p) := Finset.sum_le_sum hterm
      _ = (N.primeFactors.card : ℝ) * Real.log N + 2 * ∑ p ∈ N.primeFactors, Real.log p := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      _ ≤ ((N.primeFactors.card : ℝ) + 2) * Real.log N := by linarith
  · calc (N.primeFactors.card : ℝ) * Real.log 2 = ∑ p ∈ N.primeFactors, Real.log 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ N.primeFactors, Real.log p := by
          apply Finset.sum_le_sum
          intro p hp
          exact Real.log_le_log (by norm_num)
            (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ Real.log N := hsumlog

lemma hB_sum_general (N m K : ℕ) :
    ∑ n ∈ range K, hB N m n = ((dN N m).totient : ℝ) / (N.totient : ℝ) * (Real.log N + 1) *
      ∑ n ∈ (range K).filter (fun n => dN N m ∣ m + n),
        Real.exp (-((18 / (N : ℝ)) * (n : ℝ))) := by
  unfold hB ee
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  split_ifs <;> ring

lemma vonMangoldt_ee (N n : ℕ) (hN : 1 ≤ N) :
    ArithmeticFunction.vonMangoldt n * ee 19 N n ≤ (Real.log N + 1) * ee 18 N n := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have hl : 0 ≤ Real.log N := Real.log_nonneg hNR
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    rw [ArithmeticFunction.map_zero, zero_mul]
    exact mul_nonneg (by linarith) (ee_pos _ _ _).le
  · have hnR : (0:ℝ) < n := by exact_mod_cast hn
    set y : ℝ := (n : ℝ) / N with hy
    have hy0 : 0 ≤ y := by positivity
    have h1 : ArithmeticFunction.vonMangoldt n ≤ Real.log N + y := by
      have h2 : Real.log ((n : ℝ) / N) ≤ (n : ℝ) / N - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hnR.ne' hN0.ne'] at h2
      have h3 := ArithmeticFunction.vonMangoldt_le_log (n := n)
      linarith
    have hsplit : ee 19 N n = ee 18 N n * Real.exp (-y) := by
      unfold ee
      rw [← Real.exp_add]
      congr 1
      rw [hy]
      ring
    have h4 : (Real.log N + y) * Real.exp (-y) ≤ Real.log N + 1 := by
      have h5 := Real.add_one_le_exp y
      have h6 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
      have h7 : 0 < Real.exp (-y) := Real.exp_pos _
      have h8 : Real.log N + y ≤ (Real.log N + 1) * Real.exp y := by nlinarith
      calc (Real.log N + y) * Real.exp (-y) ≤ (Real.log N + 1) * Real.exp y * Real.exp (-y) :=
            mul_le_mul_of_nonneg_right h8 h7.le
        _ = Real.log N + 1 := by rw [mul_assoc, mul_comm (Real.exp y), h6, mul_one]
    rw [hsplit]
    have h9 : 0 < ee 18 N n := ee_pos _ _ _
    calc ArithmeticFunction.vonMangoldt n * (ee 18 N n * Real.exp (-y))
        ≤ (Real.log N + y) * (ee 18 N n * Real.exp (-y)) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg h9.le (Real.exp_pos _).le)
      _ = ((Real.log N + y) * Real.exp (-y)) * ee 18 N n := by ring
      _ ≤ (Real.log N + 1) * ee 18 N n := mul_le_mul_of_nonneg_right h4 h9.le

lemma weight_le (N m n : ℕ) (hN : 0 < N) (s : ℝ) (hs : s ^ 2 ≤ 1) :
    Real.sqrt ((m : ℝ) / N * ((n : ℝ) / N)) *
      (Real.exp (20 * (1 - ((m : ℝ) + n) / N)) * s ^ 2) ≤
      Real.exp 20 * (ee 19 N m * ee 19 N n) := by
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  set a : ℝ := (m : ℝ) / N with ha
  set b : ℝ := (n : ℝ) / N with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hx : ((m : ℝ) + n) / N = a + b := by rw [ha, hb]; ring
  rw [hx]
  have h1 : Real.sqrt (a * b) ≤ (a + b) / 2 := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [sq_nonneg (a - b)]
  have h2 : (a + b) / 2 ≤ Real.exp (a + b) := by
    have := Real.add_one_le_exp (a + b)
    linarith
  have h3 : Real.exp (20 * (1 - (a + b))) * s ^ 2 ≤ Real.exp (20 * (1 - (a + b))) := by
    have := Real.exp_pos (20 * (1 - (a + b)))
    nlinarith
  have h4 : Real.exp 20 * (ee 19 N m * ee 19 N n) =
      Real.exp (a + b) * Real.exp (20 * (1 - (a + b))) := by
    unfold ee
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [ha, hb]
    field_simp
    ring
  rw [h4]
  have h5 : 0 ≤ Real.sqrt (a * b) := Real.sqrt_nonneg _
  have h6 : 0 ≤ Real.exp (20 * (1 - (a + b))) * s ^ 2 :=
    mul_nonneg (Real.exp_pos _).le (sq_nonneg s)
  calc Real.sqrt (a * b) * (Real.exp (20 * (1 - (a + b))) * s ^ 2)
      ≤ Real.exp (a + b) * (Real.exp (20 * (1 - (a + b))) * s ^ 2) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) h6
    _ ≤ Real.exp (a + b) * Real.exp (20 * (1 - (a + b))) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le

lemma excess_le (N m n : ℕ) (hN : 1 ≤ N) (s : ℝ) (hs : s ^ 2 ≤ 1)
    (hbad : ¬ Nat.Coprime (m * n) N) (hdvd : dN N (m * n) ∣ m + n) :
    ((dN N (m * n)).totient : ℝ) / (N.totient : ℝ) *
      Real.sqrt ((m : ℝ) / N * ((n : ℝ) / N)) *
      (Real.exp (20 * (1 - ((m : ℝ) + n) / N)) * s ^ 2) *
      ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n ≤
    Real.exp 20 * (gB N m * gB N n + gB N m * hB N m n + gB N n * hB N n m) := by
  have hW := weight_le N m n hN s hs
  have hΛm : 0 ≤ ArithmeticFunction.vonMangoldt m := ArithmeticFunction.vonMangoldt_nonneg
  have hΛn : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  have hφN : (0:ℝ) < (N.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hN
  set ρ : ℝ := ((dN N (m * n)).totient : ℝ) / (N.totient : ℝ) with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg (Nat.cast_nonneg _) hφN.le
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, div_le_one hφN]
    exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr hN)
      (Nat.totient_dvd_of_dvd (dN_dvd N (m * n) (by omega)))
  have hem := ee_pos 19 N m
  have hen := ee_pos 19 N n
  have he20 := Real.exp_pos 20
  have hgm := gB_nonneg N m
  have hgn := gB_nonneg N n
  have hhm := hB_nonneg N m n hN
  have hhn := hB_nonneg N n m hN
  set A : ℝ := ArithmeticFunction.vonMangoldt m * ee 19 N m with hA
  set B : ℝ := ArithmeticFunction.vonMangoldt n * ee 19 N n with hB'
  have hA0 : 0 ≤ A := mul_nonneg hΛm hem.le
  have hB0 : 0 ≤ B := mul_nonneg hΛn hen.le
  have hstep : ρ * Real.sqrt ((m : ℝ) / N * ((n : ℝ) / N)) *
      (Real.exp (20 * (1 - ((m : ℝ) + n) / N)) * s ^ 2) *
      ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n ≤
      Real.exp 20 * (ρ * (A * B)) := by
    have h1 : ρ * (Real.sqrt ((m : ℝ) / N * ((n : ℝ) / N)) *
        (Real.exp (20 * (1 - ((m : ℝ) + n) / N)) * s ^ 2)) *
        (ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n) ≤
        ρ * (Real.exp 20 * (ee 19 N m * ee 19 N n)) *
        (ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW hρ0) (mul_nonneg hΛm hΛn)
    calc _ = ρ * (Real.sqrt ((m : ℝ) / N * ((n : ℝ) / N)) *
        (Real.exp (20 * (1 - ((m : ℝ) + n) / N)) * s ^ 2)) *
        (ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n) := by ring
      _ ≤ _ := h1
      _ = Real.exp 20 * (ρ * (A * B)) := by rw [hA, hB']; ring
  refine hstep.trans (mul_le_mul_of_nonneg_left ?_ he20.le)
  by_cases hm : Nat.Coprime m N
  · by_cases hn : Nat.Coprime n N
    · exact absurd (Nat.Coprime.mul_left hm hn) hbad
    · have hD : dN N (m * n) = dN N n := by rw [mul_comm]; exact dN_mul_coprime N n m hm
      have hgBn : gB N n = B := by unfold gB; exact ite_eq_right_of_eq_false _ _ (eq_false hn)
      have hdvd' : dN N n ∣ n + m := by rw [← hD, add_comm]; exact hdvd
      have hhBn : hB N n m = ρ * ((Real.log N + 1) * ee 18 N m) := by
        unfold hB
        rw [ite_eq_left_of_eq_true _ _ (eq_true hdvd'), hρ, hD]
      have hAle := vonMangoldt_ee N m hN
      rw [hgBn, hhBn]
      have h1 : ρ * (A * B) ≤ B * (ρ * ((Real.log N + 1) * ee 18 N m)) := by
        have := mul_le_mul_of_nonneg_left hAle (mul_nonneg hB0 hρ0)
        linarith
      have h2 : 0 ≤ gB N m * B := mul_nonneg hgm hB0
      have h3 : 0 ≤ gB N m * hB N m n := mul_nonneg hgm hhm
      linarith
  · by_cases hn : Nat.Coprime n N
    · have hD : dN N (m * n) = dN N m := dN_mul_coprime N m n hn
      have hgBm : gB N m = A := by unfold gB; exact ite_eq_right_of_eq_false _ _ (eq_false hm)
      have hdvd' : dN N m ∣ m + n := by rw [← hD]; exact hdvd
      have hhBm : hB N m n = ρ * ((Real.log N + 1) * ee 18 N n) := by
        unfold hB
        rw [ite_eq_left_of_eq_true _ _ (eq_true hdvd'), hρ, hD]
      have hBle := vonMangoldt_ee N n hN
      rw [hgBm, hhBm]
      have h1 : ρ * (A * B) ≤ A * (ρ * ((Real.log N + 1) * ee 18 N n)) := by
        have := mul_le_mul_of_nonneg_left hBle (mul_nonneg hA0 hρ0)
        linarith
      have h2 : 0 ≤ A * gB N n := mul_nonneg hA0 hgn
      have h3 : 0 ≤ gB N n * hB N n m := mul_nonneg hgn hhn
      linarith
    · have hgBm : gB N m = A := by unfold gB; exact ite_eq_right_of_eq_false _ _ (eq_false hm)
      have hgBn : gB N n = B := by unfold gB; exact ite_eq_right_of_eq_false _ _ (eq_false hn)
      rw [hgBm, hgBn]
      have h1 : ρ * (A * B) ≤ A * B := by
        have := mul_le_mul_of_nonneg_right hρ1 (mul_nonneg hA0 hB0)
        linarith
      have h2 : 0 ≤ A * hB N m n := mul_nonneg hA0 hhm
      have h3 : 0 ≤ B * hB N n m := mul_nonneg hB0 hhn
      linarith

lemma numeric (N : ℕ) (hN : 4000000000000000000 ≤ N) (S ω : ℝ) (hω0 : 0 ≤ ω)
    (hω : ω * Real.log 2 ≤ Real.log N) (hS0 : 0 ≤ S) (hS : S ≤ (ω + 2) * Real.log N) :
    Real.exp 20 * (S * S + S * (10 / 9 * (Real.log N + 1)) +
      S * (10 / 9 * (Real.log N + 1))) / N ≤ 1 / 32 := by
  have hNR : (4000000000000000000:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  set X : ℝ := Real.log N with hX
  have hl2 := Real.log_two_gt_d9
  have hX6 : 6 ≤ X := by
    have h1 : Real.log ((2:ℝ) ^ 10) ≤ Real.log N :=
      Real.log_le_log (by norm_num) (by norm_num; linarith)
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hX0 : 0 ≤ X := by linarith
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have h43 : (4000000000000000000:ℝ) ≤ Real.exp 43 := by
    have h1 : Real.exp 1 ^ 43 = Real.exp ((43 : ℕ) : ℝ) := Real.exp_one_pow 43
    have h2 : (2.7182818283:ℝ) ^ 43 ≤ Real.exp 1 ^ 43 :=
      pow_le_pow_left₀ (by norm_num) he1.le 43
    have h3 : (4000000000000000000:ℝ) ≤ (2.7182818283:ℝ) ^ 43 := by norm_num
    have h4 : Real.exp ((43 : ℕ) : ℝ) = Real.exp 43 := by norm_num
    linarith
  have h20 : Real.exp 20 ≤ 500000000 := by
    have h1 : Real.exp 1 ^ 20 = Real.exp ((20 : ℕ) : ℝ) := Real.exp_one_pow 20
    have h2 : Real.exp 1 ^ 20 ≤ (2.7182818286:ℝ) ^ 20 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le he2.le 20
    have h3 : (2.7182818286:ℝ) ^ 20 ≤ 500000000 := by norm_num
    have h4 : Real.exp ((20 : ℕ) : ℝ) = Real.exp 20 := by norm_num
    linarith
  set s : ℝ := Real.log ((N:ℝ) / 4000000000000000000) with hs
  have ht1 : 1 ≤ (N:ℝ) / 4000000000000000000 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hs0 : 0 ≤ s := Real.log_nonneg ht1
  have hexps : Real.exp s = (N:ℝ) / 4000000000000000000 := Real.exp_log (by positivity)
  have hXle : X ≤ 43 + s := by
    have h1 : X = Real.log 4000000000000000000 + s := by
      rw [hs, Real.log_div hN0.ne' (by norm_num)]
      ring
    have h2 : Real.log 4000000000000000000 ≤ 43 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      exact h43
    linarith
  have hX4 : X ^ 4 ≤ 43 ^ 4 * ((N:ℝ) / 4000000000000000000) := by
    have h1 : 43 + s ≤ 43 * Real.exp (s / 43) := by
      have := Real.add_one_le_exp (s / 43)
      linarith
    have h2 : X ^ 4 ≤ (43 * Real.exp (s / 43)) ^ 4 :=
      pow_le_pow_left₀ hX0 (hXle.trans h1) 4
    have h3 : (Real.exp (s / 43)) ^ 4 = Real.exp (4 * (s / 43)) := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h4 : Real.exp (4 * (s / 43)) ≤ Real.exp s := Real.exp_le_exp.mpr (by linarith)
    rw [mul_pow, h3] at h2
    rw [← hexps]
    have h5 : (43:ℝ) ^ 4 * Real.exp (4 * (s / 43)) ≤ 43 ^ 4 * Real.exp s :=
      mul_le_mul_of_nonneg_left h4 (by norm_num)
    linarith
  have hω' : ω ≤ 1.45 * X := by
    have h1 : ω * 0.6931471803 ≤ ω * Real.log 2 := mul_le_mul_of_nonneg_left hl2.le hω0
    linarith
  have hS2 : S ≤ 2 * X ^ 2 := by
    have h1 : (ω + 2) * X ≤ (2 * X) * X := mul_le_mul_of_nonneg_right (by linarith) hX0
    have h2 : (2 * X) * X = 2 * X ^ 2 := by ring
    linarith
  have hT : 10 / 9 * (X + 1) ≤ 13 / 10 * X := by linarith
  have hSS : S * S ≤ 4 * X ^ 4 := by
    have h1 : S * S ≤ (2 * X ^ 2) * (2 * X ^ 2) := mul_le_mul hS2 hS2 hS0 (by positivity)
    have h2 : (2 * X ^ 2) * (2 * X ^ 2) = 4 * X ^ 4 := by ring
    linarith
  have hST : S * (10 / 9 * (X + 1)) ≤ 1 / 2 * X ^ 4 := by
    have h1 : S * (10 / 9 * (X + 1)) ≤ (2 * X ^ 2) * (13 / 10 * X) :=
      mul_le_mul hS2 hT (by linarith) (by positivity)
    have h2 : X ^ 3 * 6 ≤ X ^ 3 * X := mul_le_mul_of_nonneg_left hX6 (by positivity)
    have h3 : (2 * X ^ 2) * (13 / 10 * X) = 13 / 5 * X ^ 3 := by ring
    have h4 : X ^ 3 * X = X ^ 4 := by ring
    have h5 : 0 ≤ X ^ 4 := by positivity
    linarith
  have hQ0 : 0 ≤ S * S + S * (10 / 9 * (X + 1)) + S * (10 / 9 * (X + 1)) := by
    have h1 : 0 ≤ S * S := mul_nonneg hS0 hS0
    have h2 : 0 ≤ S * (10 / 9 * (X + 1)) := mul_nonneg hS0 (by linarith)
    linarith
  rw [div_le_iff₀ hN0]
  calc Real.exp 20 * (S * S + S * (10 / 9 * (X + 1)) + S * (10 / 9 * (X + 1)))
      ≤ 500000000 * (5 * X ^ 4) := mul_le_mul h20 (by linarith) hQ0 (by norm_num)
    _ ≤ 500000000 * (5 * (43 ^ 4 * ((N:ℝ) / 4000000000000000000))) := by linarith
    _ = (500000000 * 5 * 43 ^ 4 / 4000000000000000000) * (N:ℝ) := by ring
    _ ≤ 1 / 32 * (N:ℝ) := mul_le_mul_of_nonneg_right (by norm_num) hN0.le

theorem main (N : ℕ) (hN : 4000000000000000000 ≤ N) (f : ℕ × ℕ → ℝ) (hf0 : ∀ p, 0 ≤ f p)
    (hf : ∀ m n, f (m, n) ≤
      Real.exp 20 * (gB N m * gB N n + gB N m * hB N m n + gB N n * hB N n m)) :
    Summable f ∧ (∑' p, f p) / (N : ℝ) ≤ 1 / 32 := by
  have hN1 : 0 < N := by omega
  have hN1' : 1 ≤ N := hN1
  have hNR : (0:ℝ) < N := by exact_mod_cast hN1
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1')
  have hT0 : 0 ≤ 10 / 9 * (Real.log N + 1) := by linarith
  obtain ⟨hgs, hgS⟩ := tsum_le_of_range (gB N)
    (∑ p ∈ N.primeFactors, Real.log p * ((Nat.log p N : ℝ) + 2)) (gB_nonneg N)
    (fun K => gB_sum N K hN1)
  set S₀ : ℝ := ∑ p ∈ N.primeFactors, Real.log p * ((Nat.log p N : ℝ) + 2) with hS₀
  have hS₀0 : 0 ≤ S₀ := le_trans (tsum_nonneg (gB_nonneg N)) hgS
  have hρ0 : ∀ m : ℕ, (0:ℝ) ≤ ((dN N m).totient : ℝ) / (N.totient : ℝ) * (Real.log N + 1) :=
    fun m => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith)
  have hhs : ∀ m, Summable (hB N m) := by
    intro m
    refine (tsum_le_of_range (hB N m)
      (((dN N m).totient : ℝ) / (N.totient : ℝ) * (Real.log N + 1) *
        (1 + 1 / (18 / (N:ℝ) * (dN N m : ℝ))))
      (fun n => hB_nonneg N m n hN1') (fun K => ?_)).1
    rw [hB_sum_general]
    exact mul_le_mul_of_nonneg_left
      (cong_sum (dN N m) m K (dN_pos N m hN1.ne') (18 / (N:ℝ)) (by positivity)) (hρ0 m)
  have hhT : ∀ m, gB N m ≠ 0 → ∑' n, hB N m n ≤ 10 / 9 * (Real.log N + 1) := by
    intro m hm
    have hbad : ¬ Nat.Coprime m N := fun hc => hm (by simp [gB, hc])
    have hΛ : ArithmeticFunction.vonMangoldt m ≠ 0 := fun h0 => hm (by simp [gB, h0])
    obtain ⟨p, hp, j, hmj, -⟩ := bad_structure N m hbad hΛ hN1.ne'
    subst hmj
    apply Real.tsum_le_of_sum_range_le (fun n => hB_nonneg N _ n hN1')
    intro K
    rw [hB_sum_general]
    have hr := ratio_bound N p j K hN1 hp
    have h1 := mul_le_mul_of_nonneg_right hr (show (0:ℝ) ≤ Real.log N + 1 by linarith)
    linarith [h1]
  obtain ⟨hs1, ht1⟩ := pair_bound (fun p => gB N p.1 * gB N p.2) (gB N) (fun _ n => gB N n)
    S₀ S₀ hS₀0 (fun p => mul_nonneg (gB_nonneg N _) (gB_nonneg N _)) (gB_nonneg N)
    (fun _ n => gB_nonneg N n) hgs hgS (fun _ => hgs) (fun _ _ => hgS) (fun m n => le_rfl)
  obtain ⟨hs2, ht2⟩ := pair_bound (fun p => gB N p.1 * hB N p.1 p.2) (gB N) (hB N)
    S₀ (10 / 9 * (Real.log N + 1)) hT0
    (fun p => mul_nonneg (gB_nonneg N _) (hB_nonneg N _ _ hN1')) (gB_nonneg N)
    (fun m n => hB_nonneg N m n hN1') hgs hgS hhs hhT (fun m n => le_rfl)
  have hs3 : Summable (fun p : ℕ × ℕ => gB N p.2 * hB N p.2 p.1) := hs2.prod_symm
  have ht3 : ∑' p : ℕ × ℕ, gB N p.2 * hB N p.2 p.1 =
      ∑' p : ℕ × ℕ, gB N p.1 * hB N p.1 p.2 :=
    (Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ => gB N p.1 * hB N p.1 p.2)
  have hs12 : Summable (fun p : ℕ × ℕ => gB N p.1 * gB N p.2 + gB N p.1 * hB N p.1 p.2) :=
    hs1.add hs2
  have hs123 : Summable (fun p : ℕ × ℕ =>
      gB N p.1 * gB N p.2 + gB N p.1 * hB N p.1 p.2 + gB N p.2 * hB N p.2 p.1) := hs12.add hs3
  have hGs : Summable (fun p : ℕ × ℕ => Real.exp 20 *
      (gB N p.1 * gB N p.2 + gB N p.1 * hB N p.1 p.2 + gB N p.2 * hB N p.2 p.1)) :=
    hs123.mul_left _
  have hG1 : ∑' p : ℕ × ℕ, Real.exp 20 *
      (gB N p.1 * gB N p.2 + gB N p.1 * hB N p.1 p.2 + gB N p.2 * hB N p.2 p.1) =
      Real.exp 20 * ∑' p : ℕ × ℕ,
      (gB N p.1 * gB N p.2 + gB N p.1 * hB N p.1 p.2 + gB N p.2 * hB N p.2 p.1) :=
    tsum_mul_left
  have hG2 : ∑' p : ℕ × ℕ,
      (gB N p.1 * gB N p.2 + gB N p.1 * hB N p.1 p.2 + gB N p.2 * hB N p.2 p.1) =
      (∑' p : ℕ × ℕ, (gB N p.1 * gB N p.2 + gB N p.1 * hB N p.1 p.2)) +
        ∑' p : ℕ × ℕ, gB N p.2 * hB N p.2 p.1 := hs12.tsum_add hs3
  have hG3 : ∑' p : ℕ × ℕ, (gB N p.1 * gB N p.2 + gB N p.1 * hB N p.1 p.2) =
      (∑' p : ℕ × ℕ, gB N p.1 * gB N p.2) + ∑' p : ℕ × ℕ, gB N p.1 * hB N p.1 p.2 :=
    hs1.tsum_add hs2
  have hfs : Summable f := Summable.of_nonneg_of_le hf0 (fun p => hf p.1 p.2) hGs
  refine ⟨hfs, ?_⟩
  have hle : ∑' p, f p ≤ ∑' p : ℕ × ℕ, Real.exp 20 *
      (gB N p.1 * gB N p.2 + gB N p.1 * hB N p.1 p.2 + gB N p.2 * hB N p.2 p.1) :=
    Summable.tsum_le_tsum (fun p => hf p.1 p.2) hfs hGs
  obtain ⟨hS0le, hω⟩ := S0_le N hN1
  have hnum := numeric N hN S₀ (N.primeFactors.card) (Nat.cast_nonneg _) hω hS₀0 hS0le
  refine le_trans (div_le_div_of_nonneg_right ?_ hNR.le) hnum
  rw [hG1, hG2, hG3, ht3] at hle
  refine hle.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 20).le)
  linarith

end Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinInductionArithmeticAux

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinInductionArithmetic : (by
  classical
  exact
    let d := fun (N h : ℕ) =>
      ∏ p ∈ N.primeFactors.filter (fun p => ¬ p ∣ h), p^(N.factorization p)
    let sinc := fun x : ℝ =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w := fun x : ℝ => Real.exp (20*(1-x))*(sinc x)^2
    let excess := fun (N : ℕ) (p : ℕ × ℕ) =>
      if (p.1*p.2).Coprime N ∨ ¬ d N (p.1*p.2) ∣ p.1+p.2 then 0 else
        ((d N (p.1*p.2)).totient : ℝ)/(N.totient : ℝ) *
          Real.sqrt ((p.1 : ℝ)/N * ((p.2 : ℝ)/N)) *
          w (((p.1 : ℝ)+(p.2 : ℝ))/N) *
          ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2
    ∀ N : ℕ, 4000000000000000000 ≤ N →
      Summable (excess N) ∧
      (∑' p : ℕ × ℕ, excess N p)/(N : ℝ) ≤ 1/32) := by
  intro d sinc w excess N hN
  have hsinc : ∀ x : ℝ, (sinc x) ^ 2 ≤ 1 := by
    intro x
    show (if x = 1 then (1:ℝ) else
      Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))) ^ 2 ≤ 1
    split_ifs with hx
    · norm_num
    · have hne : Real.pi * (x - 1) ≠ 0 :=
        mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hx)
      rw [div_pow, div_le_one (by positivity)]
      exact sq_le_sq.mpr Real.abs_sin_le_abs
  have hw0 : ∀ x : ℝ, 0 ≤ w x := fun x => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hval : ∀ m n : ℕ, excess N (m, n) =
      if (m * n).Coprime N ∨ ¬ d N (m * n) ∣ m + n then 0 else
        ((d N (m * n)).totient : ℝ) / (N.totient : ℝ) *
          Real.sqrt ((m : ℝ) / N * ((n : ℝ) / N)) *
          w (((m : ℝ) + (n : ℝ)) / N) *
          ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n :=
    fun m n => rfl
  have hN1 : 1 ≤ N := by omega
  refine Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinInductionArithmeticAux.main N hN
    (excess N) ?_ ?_
  · rintro ⟨m, n⟩
    rw [hval]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)) (hw0 _))
        ArithmeticFunction.vonMangoldt_nonneg) ArithmeticFunction.vonMangoldt_nonneg
  · intro m n
    rw [hval]
    split_ifs with hc
    · exact mul_nonneg (Real.exp_pos 20).le (add_nonneg (add_nonneg
        (mul_nonneg (Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinInductionArithmeticAux.gB_nonneg N m)
          (Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinInductionArithmeticAux.gB_nonneg N n))
        (mul_nonneg (Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinInductionArithmeticAux.gB_nonneg N m)
          (Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinInductionArithmeticAux.hB_nonneg N m n hN1)))
        (mul_nonneg (Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinInductionArithmeticAux.gB_nonneg N n)
          (Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinInductionArithmeticAux.hB_nonneg N n m hN1)))
    · rw [not_or, not_not] at hc
      exact Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinInductionArithmeticAux.excess_le N m n hN1
        (sinc (((m : ℝ) + (n : ℝ)) / N)) (hsinc _) hc.1 hc.2

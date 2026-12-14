import Mathlib

open Finset

namespace MsTOD

noncomputable def bzF (Z0 : ℕ) (z : ℂ) : ℕ → ℂ := fun d =>
  letI := Classical.propDecidable
  if 1 ≤ d ∧ (∀ q ∈ d.primeFactors, q ≤ Z0) then
    (z - 1) ^ d.primeFactors.card * z ^ (d.primeFactorsList.length - d.primeFactors.card)
  else 0

noncomputable def u0F (Z0 : ℕ) : ℕ → ℕ := fun n =>
  letI := Classical.propDecidable
  (n.primeFactorsList.filter (fun q => q ≤ Z0)).length

lemma card_le_len (n : ℕ) : n.primeFactors.card ≤ n.primeFactorsList.length := by
  rw [← Nat.toFinset_factors]
  exact List.toFinset_card_le _

lemma bzF_zero (Z0 : ℕ) (z : ℂ) : bzF Z0 z 0 = 0 := by
  simp [bzF]

lemma bzF_one (Z0 : ℕ) (z : ℂ) : bzF Z0 z 1 = 1 := by
  simp [bzF]

lemma bzF_mul (Z0 : ℕ) (z : ℂ) {m n : ℕ} (hmn : Nat.Coprime m n) :
    bzF Z0 z (m * n) = bzF Z0 z m * bzF Z0 z n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [bzF_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [bzF_zero]
  have hpf : (m * n).primeFactors = m.primeFactors ∪ n.primeFactors :=
    Nat.primeFactors_mul hm.ne' hn.ne'
  have hc : (m * n).primeFactors.card = m.primeFactors.card + n.primeFactors.card := by
    rw [hpf]; exact card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors hmn)
  have hL : (m * n).primeFactorsList.length = m.primeFactorsList.length + n.primeFactorsList.length := by
    rw [(Nat.perm_primeFactorsList_mul hm.ne' hn.ne').length_eq, List.length_append]
  have h1 := card_le_len m
  have h2 := card_le_len n
  have he : (m.primeFactorsList.length + n.primeFactorsList.length) - (m.primeFactors.card + n.primeFactors.card)
      = (m.primeFactorsList.length - m.primeFactors.card) + (n.primeFactorsList.length - n.primeFactors.card) := by
    omega
  have hmn1 : 1 ≤ m * n := Nat.mul_pos hm hn
  unfold bzF
  rw [hc, hL, he]
  simp only [hpf, Finset.forall_mem_union]
  have hm1 : 1 ≤ m := hm
  have hn1 : 1 ≤ n := hn
  split_ifs with H1 H2 H3 H3 H2 H3 H3 <;> (try simp only [zero_mul, mul_zero]) <;> (try ring) <;> (try tauto)

lemma bzF_pp (Z0 : ℕ) (z : ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    bzF Z0 z (p ^ (k + 1)) = if p ≤ Z0 then (z - 1) * z ^ k else 0 := by
  unfold bzF
  rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero k) hp, hp.primeFactorsList_pow]
  have h1 : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
  simp [h1]

lemma u0F_mul (Z0 : ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    u0F Z0 (m * n) = u0F Z0 m + u0F Z0 n := by
  unfold u0F
  rw [((Nat.perm_primeFactorsList_mul hm hn).filter _).length_eq, List.filter_append,
    List.length_append]

lemma u0F_pp (Z0 : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    u0F Z0 (p ^ k) = if p ≤ Z0 then k else 0 := by
  unfold u0F
  rw [hp.primeFactorsList_pow, List.filter_replicate]
  split_ifs <;> simp_all

noncomputable def B (Z0 : ℕ) (z : ℂ) : ArithmeticFunction ℂ := ⟨bzF Z0 z, bzF_zero Z0 z⟩

noncomputable def U (Z0 : ℕ) (z : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else z ^ u0F Z0 n, by simp⟩

lemma B_mult (Z0 : ℕ) (z : ℂ) : (B Z0 z).IsMultiplicative :=
  ⟨bzF_one Z0 z, fun h => bzF_mul Z0 z h⟩

lemma U_mult (Z0 : ℕ) (z : ℂ) : (U Z0 z).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [U, u0F], fun {m n} hm hn _ => ?_⟩
  simp [U, hm, hn, u0F_mul Z0 hm hn, pow_add]

lemma sum_pp (Z0 : ℕ) (z : ℂ) {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ j ∈ range (i + 1), bzF Z0 z (p ^ j) = if p ≤ Z0 then z ^ i else 1 := by
  induction i with
  | zero => simp [bzF_one]
  | succ i ih =>
    rw [sum_range_succ, ih, bzF_pp Z0 z hp]
    split_ifs <;> ring

lemma part1 (Z0 : ℕ) (z : ℂ) (n : ℕ) (hn : 1 ≤ n) :
    (Nat.divisors n).sum (bzF Z0 z) = z ^ (u0F Z0 n) := by
  have key : B Z0 z * (ArithmeticFunction.zeta : ArithmeticFunction ℂ) = U Z0 z := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
      ((B_mult Z0 z).mul ArithmeticFunction.isMultiplicative_zeta.natCast) _ (U_mult Z0 z)]
    intro p i hp
    rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    have : ∀ j, B Z0 z (p ^ j) = bzF Z0 z (p ^ j) := fun j => rfl
    simp only [this]
    rw [sum_pp Z0 z hp]
    show _ = (if p ^ i = 0 then 0 else z ^ u0F Z0 (p ^ i))
    simp only [pow_ne_zero _ hp.ne_zero, u0F_pp Z0 hp, ↓reduceIte]
    split_ifs <;> simp
  have := congrArg (fun F : ArithmeticFunction ℂ => F n) key
  simp only [ArithmeticFunction.coe_mul_zeta_apply] at this
  simpa [U, B, Nat.pos_iff_ne_zero.mp hn] using this


lemma norm_bz_le (Z0 : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) (d : ℕ) :
    ‖bzF Z0 z d‖ ≤ 2 ^ d.primeFactors.card := by
  unfold bzF
  split_ifs
  · rw [norm_mul, norm_pow, norm_pow]
    have h1 : ‖z - 1‖ ≤ 2 := by
      calc ‖z - 1‖ ≤ ‖z‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith
    calc ‖z - 1‖ ^ d.primeFactors.card * ‖z‖ ^ (d.primeFactorsList.length - d.primeFactors.card)
        ≤ 2 ^ d.primeFactors.card * 1 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 _)
            (pow_le_one₀ (norm_nonneg _) hz) (by positivity) (by positivity)
      _ = _ := mul_one _
  · simp

lemma two_pow_le_card (d : ℕ) (hd : d ≠ 0) : 2 ^ d.primeFactors.card ≤ (Nat.divisors d).card := by
  rw [Nat.card_divisors hd, ← Finset.prod_const]
  apply Finset.prod_le_prod 
  intro p hp
  have : 0 < d.factorization p := by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]; exact hp
  omega

lemma part2 (Z0 : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) (d : ℕ) (hd : 1 ≤ d) :
    ‖bzF Z0 z d‖ ≤ ((Nat.divisors d).card : ℝ) := by
  refine (norm_bz_le Z0 z hz d).trans ?_
  exact_mod_cast two_pow_le_card d (by omega)

noncomputable def fF (Z0 h : ℕ) (z : ℂ) (d : ℕ) : ℂ :=
  if Nat.Coprime d h then bzF Z0 z d / (Nat.totient d : ℂ) else 0

lemma fF_one (Z0 h : ℕ) (z : ℂ) : fF Z0 h z 1 = 1 := by
  simp [fF, bzF_one]

lemma fF_zero (Z0 h : ℕ) (z : ℂ) : fF Z0 h z 0 = 0 := by
  simp [fF, bzF_zero]

lemma fF_mul (Z0 h : ℕ) (z : ℂ) {m n : ℕ} (hmn : Nat.Coprime m n) :
    fF Z0 h z (m * n) = fF Z0 h z m * fF Z0 h z n := by
  unfold fF
  rw [Nat.totient_mul hmn, bzF_mul Z0 z hmn, Nat.cast_mul, mul_div_mul_comm]
  by_cases A : m.Coprime h
  · by_cases B : n.Coprime h
    · rw [if_pos (Nat.coprime_mul_iff_left.mpr ⟨A, B⟩), if_pos A, if_pos B]
    · rw [if_neg (fun H => B (Nat.coprime_mul_iff_left.mp H).2), if_neg B, mul_zero]
  · rw [if_neg (fun H => A (Nat.coprime_mul_iff_left.mp H).1), if_neg A, zero_mul]

lemma smooth_of_bz (Z0 : ℕ) (z : ℂ) {d : ℕ} (hd : bzF Z0 z d ≠ 0) : d ∈ Nat.smoothNumbers (Z0 + 1) := by
  unfold bzF at hd
  split_ifs at hd with H
  · refine ⟨by omega, fun p hp => Nat.lt_succ_of_le (H.2 p ?_)⟩
    exact Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp
  · exact absurd rfl hd

lemma smooth_of_fF (Z0 h : ℕ) (z : ℂ) {d : ℕ} (hd : fF Z0 h z d ≠ 0) : d ∈ Nat.smoothNumbers (Z0 + 1) := by
  apply smooth_of_bz Z0 z
  intro h0
  apply hd
  simp [fF, h0]

lemma two_pow_le_totient {p : ℕ} (hp : p.Prime) (n : ℕ) : (2 : ℝ) ^ n ≤ 2 * (Nat.totient (p ^ n) : ℝ) := by
  have : 2 ^ n ≤ 2 * Nat.totient (p ^ n) := by
    cases n with
    | zero => simp
    | succ k =>
      rw [Nat.totient_prime_pow_succ hp, pow_succ]
      have h1 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
      have h2 : 1 ≤ p - 1 := by have := hp.two_le; omega
      calc 2 ^ k * 2 = 2 * (2 ^ k * 1) := by ring
        _ ≤ 2 * (p ^ k * (p - 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
  exact_mod_cast this

lemma norm_fF_pp (Z0 h : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ‖fF Z0 h z (p ^ n)‖ ≤ 4 * (1 / 2 : ℝ) ^ n := by
  cases n with
  | zero => simp [fF_one]
  | succ k =>
    have hb : ‖bzF Z0 z (p ^ (k + 1))‖ ≤ 2 := by
      rw [bzF_pp Z0 z hp]
      split_ifs
      · rw [norm_mul, norm_pow]
        have h1 : ‖z - 1‖ ≤ 2 := by
          calc ‖z - 1‖ ≤ ‖z‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
            _ ≤ 2 := by rw [norm_one]; linarith
        calc ‖z - 1‖ * ‖z‖ ^ k ≤ 2 * 1 :=
              mul_le_mul h1 (pow_le_one₀ (norm_nonneg _) hz) (by positivity) (by positivity)
          _ = 2 := mul_one _
      · simp
    have hφ := two_pow_le_totient hp (k + 1)
    have hφpos : (0 : ℝ) < (Nat.totient (p ^ (k + 1)) : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos _)
    have hf : ‖fF Z0 h z (p ^ (k + 1))‖ ≤ 2 / (Nat.totient (p ^ (k + 1)) : ℝ) := by
      unfold fF
      split_ifs
      · rw [norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right hb hφpos.le
      · simp; positivity
    refine hf.trans ?_
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ hφpos (by positivity)]
    nlinarith

lemma tsum_dvd (Z0 h : ℕ) (z : ℂ) {q : ℕ} (hp : q.Prime) (hq : q ∣ h) :
    ∑' n : ℕ, fF Z0 h z (q ^ n) = 1 := by
  rw [tsum_eq_single 0]
  · simp [fF_one]
  · intro n hn
    unfold fF
    have : ¬ Nat.Coprime (q ^ n) h := by
      intro hc
      exact (Nat.Prime.coprime_iff_not_dvd hp).mp (Nat.Coprime.coprime_dvd_left (dvd_pow_self q hn) hc) hq
    simp [this]

lemma tsum_ndvd (Z0 h : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) {q : ℕ} (hp : q.Prime) (hq : ¬ q ∣ h) (hqZ : q ≤ Z0) :
    ∑' n : ℕ, fF Z0 h z (q ^ n) = 1 + (z - 1) / ((((q - 1 : ℕ) : ℂ)) * (1 - z / (q : ℂ))) := by
  have hs : Summable (fun n => fF Z0 h z (q ^ n)) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_fF_pp Z0 h z hz hp)
      ((summable_geometric_two).mul_left 4))
  rw [hs.tsum_eq_zero_add]
  simp only [pow_zero, fF_one]
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq1 : (((q - 1 : ℕ)) : ℂ) ≠ 0 := by
    have := hp.two_le
    exact_mod_cast (show q - 1 ≠ 0 by omega)
  have key : ∀ n : ℕ, fF Z0 h z (q ^ (n + 1)) = (z - 1) / (((q - 1 : ℕ)) : ℂ) * (z / q) ^ n := by
    intro n
    unfold fF
    have hc : Nat.Coprime (q ^ (n + 1)) h :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hq)
    rw [if_pos hc]
    simp only [↓reduceIte, bzF_pp Z0 z hp, hqZ, Nat.totient_prime_pow_succ hp, Nat.cast_mul,
      Nat.cast_pow]
    rw [div_pow]
    field_simp
  simp only [key]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one]
  · rw [← div_eq_mul_inv, div_div]
  · rw [norm_div, Complex.norm_natCast, div_lt_one (by exact_mod_cast hp.pos)]
    have := hp.two_le
    have : (2 : ℝ) ≤ q := by exact_mod_cast this
    linarith

end MsTOD

theorem Conjectures.Goldbach.Ms01TruncatedOmegaDirichletDiffAndTotientEuler : (letI := Classical.propDecidable;
∀ (Z0 h : ℕ) (z : ℂ),
  1 ≤ h → ‖z‖ ≤ 1 →
  let u0 : ℕ → ℕ := fun n => (n.primeFactorsList.filter (fun q => q ≤ Z0)).length
  let bz : ℕ → ℂ := fun d =>
    if 1 ≤ d ∧ (∀ q ∈ d.primeFactors, q ≤ Z0) then
      (z - 1) ^ d.primeFactors.card * z ^ (d.primeFactorsList.length - d.primeFactors.card)
    else 0
  (∀ n : ℕ, 1 ≤ n → (Nat.divisors n).sum bz = z ^ (u0 n)) ∧
  (∀ d : ℕ, 1 ≤ d → ‖bz d‖ ≤ ((Nat.divisors d).card : ℝ)) ∧
  Summable (fun d : ℕ => if 1 ≤ d ∧ Nat.Coprime d h then ‖bz d‖ / (Nat.totient d : ℝ) else 0) ∧
  (∑' d : ℕ, (if 1 ≤ d ∧ Nat.Coprime d h then bz d / (Nat.totient d : ℂ) else 0)) =
    ((Nat.primesLE Z0).filter (fun q => ¬ (q ∣ h))).prod
      (fun q => 1 + (z - 1) / ((((q - 1 : ℕ) : ℂ)) * (1 - z / (q : ℂ))))) := by
  intro Z0 h z hh hz u0 bz
  have hb : ∀ d, bz d = MsTOD.bzF Z0 z d := fun d => rfl
  have hu : ∀ n, u0 n = MsTOD.u0F Z0 n := fun n => rfl
  have hsum : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ => ‖MsTOD.fF Z0 h z (p ^ n)‖) :=
    fun hp => Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (MsTOD.norm_fF_pp Z0 h z hz hp)
      ((summable_geometric_two).mul_left 4)
  obtain ⟨hS, hH⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := MsTOD.fF Z0 h z) (MsTOD.fF_one Z0 h z) (fun hmn => MsTOD.fF_mul Z0 h z hmn) hsum (Z0 + 1)
  have hsupp : Function.support (MsTOD.fF Z0 h z) ⊆ Nat.smoothNumbers (Z0 + 1) :=
    fun d hd => MsTOD.smooth_of_fF Z0 h z hd
  have hsupp' : Function.support (fun d => ‖MsTOD.fF Z0 h z d‖) ⊆ Nat.smoothNumbers (Z0 + 1) := by
    intro d hd
    apply MsTOD.smooth_of_fF Z0 h z
    intro h0
    apply hd
    simp [h0]
  have hHas : HasSum (MsTOD.fF Z0 h z) (∏ p ∈ (Z0 + 1).primesBelow, ∑' n : ℕ, MsTOD.fF Z0 h z (p ^ n)) :=
    (hasSum_subtype_iff_of_support_subset hsupp).mp hH
  have hNS : Summable (fun d => ‖MsTOD.fF Z0 h z d‖) :=
    ((hasSum_subtype_iff_of_support_subset hsupp').mp hS.hasSum).summable
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [hu]
    exact MsTOD.part1 Z0 z n hn
  · intro d hd
    rw [hb]
    exact MsTOD.part2 Z0 z hz d hd
  · convert hNS using 1
    funext d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [MsTOD.fF_zero]
    · unfold MsTOD.fF
      rw [hb]
      by_cases hc : Nat.Coprime d h
      · rw [if_pos ⟨hd, hc⟩, if_pos hc, norm_div, Complex.norm_natCast]
      · rw [if_neg (fun H => hc H.2), if_neg hc, norm_zero]
  · trans (∑' d : ℕ, MsTOD.fF Z0 h z d)
    · congr 1
      funext d
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · rw [MsTOD.fF_zero, if_neg (fun H => absurd H.1 (by norm_num))]
      · unfold MsTOD.fF
        rw [hb]
        by_cases hc : Nat.Coprime d h
        · rw [if_pos ⟨hd, hc⟩, if_pos hc]
        · rw [if_neg (fun H => hc H.2), if_neg hc]
    rw [hHas.tsum_eq, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primesBelow hq
    have hqZ : q ≤ Z0 := Nat.lt_succ_iff.mp (Nat.lt_of_mem_primesBelow hq)
    by_cases hd : q ∣ h
    · rw [MsTOD.tsum_dvd Z0 h z hqp hd]
      simp [hd]
    · rw [MsTOD.tsum_ndvd Z0 h z hz hqp hd hqZ]
      simp [hd]

import Mathlib
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.Basic
import Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.MertensModFour

namespace Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares

open Finset Filter
open scoped BigOperators Classical
open Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares

noncomputable section

/-! ## Elementary Multiplicative Weight Bounds for `2^ω(d) / φ(d)` -/

lemma totient_eq_mul_prod_real {n : ℕ} :
    (Nat.totient n : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
  have h := Nat.totient_eq_mul_prod_factors n
  have hQ : ((Nat.totient n : ℚ) : ℝ) =
      ((n : ℚ) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) := by exact_mod_cast h
  push_cast at hQ
  simpa [one_div] using hQ

lemma totient_mul_ge {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (Nat.totient a : ℝ) * (Nat.totient b : ℝ) ≤ (Nat.totient (a * b) : ℝ) := by
  rw [totient_eq_mul_prod_real, totient_eq_mul_prod_real, totient_eq_mul_prod_real, Nat.cast_mul]
  have hpf : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
    Nat.primeFactors_mul (by omega) (by omega)
  rw [hpf]
  have hfac : (∏ p ∈ a.primeFactors, (1 - 1 / (p : ℝ))) *
      (∏ p ∈ b.primeFactors, (1 - 1 / (p : ℝ))) =
      (∏ p ∈ a.primeFactors ∪ b.primeFactors, (1 - 1 / (p : ℝ))) *
      (∏ p ∈ a.primeFactors ∩ b.primeFactors, (1 - 1 / (p : ℝ))) :=
    (Finset.prod_union_inter (s₁ := a.primeFactors) (s₂ := b.primeFactors)
      (f := fun p => 1 - 1 / (p : ℝ))).symm
  have hinter_le1 : (∏ p ∈ a.primeFactors ∩ b.primeFactors, (1 - 1 / (p : ℝ))) ≤ 1 := by
    calc (∏ p ∈ a.primeFactors ∩ b.primeFactors, (1 - 1 / (p : ℝ)))
        ≤ ∏ _p ∈ a.primeFactors ∩ b.primeFactors, (1 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
          · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).two_le
            have : 1 / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            linarith
          · have hp_pos : (0 : ℝ) < (p : ℝ) := by
              exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos
            have : 0 ≤ 1 / (p : ℝ) := by positivity
            linarith
      _ = 1 := Finset.prod_const_one
  have hunion_nn : 0 ≤ ∏ p ∈ a.primeFactors ∪ b.primeFactors, (1 - 1 / (p : ℝ)) := by
    refine Finset.prod_nonneg (fun p hp => ?_)
    have hpr : p.Prime := by
      rcases Finset.mem_union.mp hp with h | h <;> exact Nat.prime_of_mem_primeFactors h
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    have : 1 / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  have hprod_le : (∏ p ∈ a.primeFactors, (1 - 1 / (p : ℝ))) *
      (∏ p ∈ b.primeFactors, (1 - 1 / (p : ℝ))) ≤
      ∏ p ∈ a.primeFactors ∪ b.primeFactors, (1 - 1 / (p : ℝ)) := by
    rw [hfac]
    calc (∏ p ∈ a.primeFactors ∪ b.primeFactors, (1 - 1 / (p : ℝ))) *
          (∏ p ∈ a.primeFactors ∩ b.primeFactors, (1 - 1 / (p : ℝ)))
        ≤ (∏ p ∈ a.primeFactors ∪ b.primeFactors, (1 - 1 / (p : ℝ))) * 1 :=
          mul_le_mul_of_nonneg_left hinter_le1 hunion_nn
      _ = ∏ p ∈ a.primeFactors ∪ b.primeFactors, (1 - 1 / (p : ℝ)) := mul_one _
  calc ((a : ℝ) * ∏ p ∈ a.primeFactors, (1 - 1 / (p : ℝ))) *
        ((b : ℝ) * ∏ p ∈ b.primeFactors, (1 - 1 / (p : ℝ)))
      = ((a : ℝ) * (b : ℝ)) *
          ((∏ p ∈ a.primeFactors, (1 - 1 / (p : ℝ))) *
           (∏ p ∈ b.primeFactors, (1 - 1 / (p : ℝ)))) := by ring
    _ ≤ ((a : ℝ) * (b : ℝ)) * ∏ p ∈ a.primeFactors ∪ b.primeFactors, (1 - 1 / (p : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)

lemma two_pow_primeFactors_mul_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (2 : ℝ) ^ (a * b).primeFactors.card ≤
      (2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ b.primeFactors.card := by
  rw [← pow_add, Nat.primeFactors_mul (by omega) (by omega)]
  exact pow_le_pow_right₀ (by norm_num) (Finset.card_union_le _ _)

lemma two_pow_primeFactors_le_divisors {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ n.primeFactors.card ≤ (n.divisors.card : ℝ) := by
  have hcd : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
    have h := Nat.card_divisors (by omega : n ≠ 0)
    unfold Finsupp.prod at h
    simpa [Nat.support_factorization] using h
  have hnat : 2 ^ n.primeFactors.card ≤ n.divisors.card := by
    rw [hcd, ← Finset.prod_const]
    refine Finset.prod_le_prod' (fun p hp => ?_)
    have h1 : 1 ≤ n.factorization p :=
      Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) (by omega)
        (Nat.dvd_of_mem_primeFactors hp)
    omega
  exact_mod_cast hnat

lemma div_totient_le_two_pow_primeFactors {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / (Nat.totient n : ℝ) ≤ (2 : ℝ) ^ n.primeFactors.card := by
  have htot_pos : (0 : ℝ) < (Nat.totient n : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hprod_ge : (1 / 2 : ℝ) ^ n.primeFactors.card ≤
      ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  rw [div_le_iff₀ htot_pos, totient_eq_mul_prod_real]
  have h2half : (2 : ℝ) ^ n.primeFactors.card * (1 / 2 : ℝ) ^ n.primeFactors.card = 1 := by
    rw [← mul_pow]; norm_num
  have hmul := mul_le_mul_of_nonneg_left hprod_ge
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n.primeFactors.card * (n : ℝ))
  nlinarith

lemma gcd_sum_weight_rpow_le :
    ∃ C_w : ℝ, 0 < C_w ∧ ∀ (q' : ℕ), 1 ≤ q' → ∀ (η : ℝ), 0 ≤ η → η ≤ 1 / 4 →
      (∑ d₁ ∈ q'.divisors,
        ((2 : ℝ) ^ d₁.primeFactors.card / (Nat.totient d₁ : ℝ)) *
          (d₁ : ℝ) ^ ((3 : ℝ) / 4 + η)) ≤
        C_w * (q' : ℝ) ^ ((1 : ℝ) / 4) := by
  obtain ⟨C12, hC12_pos, hC12⟩ := card_divisors_le_rpow ((1 : ℝ) / 12) (by norm_num)
  refine ⟨C12 ^ 3, pow_pos hC12_pos 3, fun q' hq' η hη0 hη4 => ?_⟩
  have hq'_pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'
  have hterm : ∀ d₁ ∈ q'.divisors,
      ((2 : ℝ) ^ d₁.primeFactors.card / (Nat.totient d₁ : ℝ)) *
        (d₁ : ℝ) ^ ((3 : ℝ) / 4 + η) ≤ (q'.divisors.card : ℝ) ^ 2 := by
    intro d₁ hd₁
    have hd₁_dvd : d₁ ∣ q' := Nat.dvd_of_mem_divisors hd₁
    have hd₁_pos : 1 ≤ d₁ := Nat.pos_of_dvd_of_pos hd₁_dvd (by omega)
    have hd₁_posR : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast hd₁_pos
    have hd₁_ge1 : (1 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd₁_pos
    have hpow_le : (d₁ : ℝ) ^ ((3 : ℝ) / 4 + η) ≤ (d₁ : ℝ) := by
      calc (d₁ : ℝ) ^ ((3 : ℝ) / 4 + η) ≤ (d₁ : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hd₁_ge1 (by linarith)
        _ = (d₁ : ℝ) := Real.rpow_one _
    have hdiv_sub : d₁.divisors ⊆ q'.divisors := Nat.divisors_subset_of_dvd (by omega) hd₁_dvd
    have hd₁_card_le : (d₁.divisors.card : ℝ) ≤ (q'.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hdiv_sub
    have h1 := two_pow_primeFactors_le_divisors hd₁_pos
    have h2 := div_totient_le_two_pow_primeFactors hd₁_pos
    have htot_pos : (0 : ℝ) < (Nat.totient d₁ : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd₁_pos
    calc ((2 : ℝ) ^ d₁.primeFactors.card / (Nat.totient d₁ : ℝ)) * (d₁ : ℝ) ^ ((3 : ℝ) / 4 + η)
        ≤ ((2 : ℝ) ^ d₁.primeFactors.card / (Nat.totient d₁ : ℝ)) * (d₁ : ℝ) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (2 : ℝ) ^ d₁.primeFactors.card * ((d₁ : ℝ) / (Nat.totient d₁ : ℝ)) := by ring
      _ ≤ (d₁.divisors.card : ℝ) * (2 : ℝ) ^ d₁.primeFactors.card :=
          mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg _)
      _ ≤ (d₁.divisors.card : ℝ) * (d₁.divisors.card : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = (d₁.divisors.card : ℝ) ^ 2 := (sq _).symm
      _ ≤ (q'.divisors.card : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hd₁_card_le 2
  calc (∑ d₁ ∈ q'.divisors,
          ((2 : ℝ) ^ d₁.primeFactors.card / (Nat.totient d₁ : ℝ)) * (d₁ : ℝ) ^ ((3 : ℝ) / 4 + η))
      ≤ ∑ _d₁ ∈ q'.divisors, (q'.divisors.card : ℝ) ^ 2 := Finset.sum_le_sum hterm
    _ = (q'.divisors.card : ℝ) ^ 3 := by simp [pow_succ, sq]; ring
    _ ≤ (C12 * (q' : ℝ) ^ ((1 : ℝ) / 12)) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (hC12 q' hq') 3
    _ = C12 ^ 3 * (q' : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [mul_pow, ← Real.rpow_natCast ((q' : ℝ) ^ ((1 : ℝ) / 12)) 3, ← Real.rpow_mul hq'_pos.le]; norm_num

/-! ## Finite Euler-Product Upper Bound on Smooth Numbers -/

private def smoothSet (K : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 (∏ p ∈ P, p ^ K)).filter (fun m =>
    m.primeFactors ⊆ P ∧ ∀ p ∈ P, m.factorization p ≤ K)

private lemma smoothSet_empty (K : ℕ) : smoothSet K ∅ = {1} := by
  ext m
  simp only [smoothSet, Finset.prod_empty, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, _, _⟩; omega
  · rintro rfl; simp

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    (∑ b ∈ s.biUnion t, f b) ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : (∑ b ∈ t a ∪ s.biUnion t, f b) ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg (fun _ _ => hf _)
      linarith
    linarith

private lemma smoothSet_insert_subset (K : ℕ) {p : ℕ} {P : Finset ℕ} (hp : p ∉ P)
    (hP : ∀ q ∈ insert p P, q.Prime) :
    smoothSet K (insert p P) ⊆
      (Finset.range (K + 1)).biUnion (fun a => (smoothSet K P).image (fun m => p ^ a * m)) := by
  have hp_pr : p.Prime := hP p (Finset.mem_insert_self p P)
  intro m hm
  obtain ⟨hmI, hsub, hfac⟩ := Finset.mem_filter.mp hm
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
  set a := m.factorization p
  set m0 := m / p ^ a
  have ha_le : a ≤ K := hfac p (Finset.mem_insert_self p P)
  have hdvd : p ^ a ∣ m := Nat.ordProj_dvd m p
  have hm_eq : m = p ^ a * m0 := (Nat.mul_div_cancel' hdvd).symm
  have hm0_pos : 1 ≤ m0 := by
    rcases Nat.eq_zero_or_pos m0 with h0 | hpos
    · rw [h0, mul_zero] at hm_eq; omega
    · exact hpos
  have hp_ndvd_m0 : ¬ p ∣ m0 := by
    intro hd
    obtain ⟨t, ht⟩ := hd
    have hpa1 : p ^ (a + 1) ∣ m := ⟨t, by rw [hm_eq, ht, pow_succ]; ring⟩
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp_pr (by omega)).mp hpa1
    omega
  have hm0_sub : m0.primeFactors ⊆ P := by
    intro q hq
    have hq_pr := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ m := (Nat.dvd_of_mem_primeFactors hq).trans ⟨p ^ a, by rw [hm_eq, mul_comm]⟩
    have hq_mem : q ∈ insert p P := hsub (Nat.mem_primeFactors.mpr ⟨hq_pr, hq_dvd, by omega⟩)
    rcases Finset.mem_insert.mp hq_mem with rfl | hqP
    · exact absurd (Nat.dvd_of_mem_primeFactors hq) hp_ndvd_m0
    · exact hqP
  have hm0_fac : ∀ q ∈ P, m0.factorization q ≤ K := by
    intro q hq
    have hle : m0.factorization q ≤ m.factorization q :=
      (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr ⟨p ^ a, by rw [hm_eq, mul_comm]⟩ q
    exact hle.trans (hfac q (Finset.mem_insert_of_mem hq))
  have hm0_le : m0 ≤ ∏ q ∈ P, q ^ K := by
    have hprod_self : m0 = ∏ q ∈ m0.primeFactors, q ^ (m0.factorization q) := by
      have h := Nat.prod_factorization_pow_eq_self (by omega : m0 ≠ 0)
      unfold Finsupp.prod at h
      simpa [Nat.support_factorization] using h.symm
    have h1 : m0 ≤ ∏ q ∈ m0.primeFactors, q ^ K := by
      conv_lhs => rw [hprod_self]
      refine Finset.prod_le_prod' (fun q hq => Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hq).pos (hm0_fac q (hm0_sub hq)))
    have h2 : (∏ q ∈ m0.primeFactors, q ^ K) ∣ ∏ q ∈ P, q ^ K :=
      Finset.prod_dvd_prod_of_subset _ _ _ hm0_sub
    have hP_pos : 0 < ∏ q ∈ P, q ^ K :=
      Finset.prod_pos (fun q hq => pow_pos (hP q (Finset.mem_insert_of_mem hq)).pos K)
    exact h1.trans (Nat.le_of_dvd hP_pos h2)
  have hm0_mem : m0 ∈ smoothSet K P :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm0_pos, hm0_le⟩, hm0_sub, hm0_fac⟩
  rw [hm_eq]
  exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_range.mpr (by omega),
    Finset.mem_image.mpr ⟨m0, hm0_mem, rfl⟩⟩

private lemma sum_smoothSet_mult_le {K : ℕ} {f : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n) (hf1 : f 1 = 1)
    (hf_mul : ∀ a b, Nat.Coprime a b → f (a * b) = f a * f b) :
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
      (∑ m ∈ smoothSet K P, f m) ≤ ∏ p ∈ P, (∑ a ∈ Finset.range (K + 1), f (p ^ a)) := by
  intro P
  induction P using Finset.induction_on with
  | empty =>
    intro _
    rw [smoothSet_empty, Finset.sum_singleton, Finset.prod_empty, hf1]
  | insert p P hp ih =>
    intro hP
    have hp_pr : p.Prime := hP p (Finset.mem_insert_self p P)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp]
    have hsub := smoothSet_insert_subset K hp hP
    have hbi : (∑ m ∈ (Finset.range (K + 1)).biUnion (fun a => (smoothSet K P).image (fun m => p ^ a * m)), f m) ≤
        ∑ a ∈ Finset.range (K + 1), ∑ m ∈ (smoothSet K P).image (fun m => p ^ a * m), f m :=
      sum_biUnion_le_of_nonneg hf_nn
    have himg : ∀ a ∈ Finset.range (K + 1),
        (∑ m ∈ (smoothSet K P).image (fun m => p ^ a * m), f m) ≤
          f (p ^ a) * ∑ m ∈ smoothSet K P, f m := by
      intro a _
      calc (∑ m ∈ (smoothSet K P).image (fun m => p ^ a * m), f m)
          ≤ ∑ m ∈ smoothSet K P, f (p ^ a * m) :=
            Finset.sum_image_le_of_nonneg (fun _ _ => hf_nn _)
        _ = ∑ m ∈ smoothSet K P, f (p ^ a) * f m := by
            refine Finset.sum_congr rfl (fun m hm => ?_)
            obtain ⟨hmI, hm_sub, _⟩ := Finset.mem_filter.mp hm
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
            have hp_ndvd : ¬ p ∣ m := by
              intro hd
              exact hp (hm_sub (Nat.mem_primeFactors.mpr ⟨hp_pr, hd, by omega⟩))
            have hcop : Nat.Coprime (p ^ a) m :=
              (hp_pr.coprime_iff_not_dvd.mpr hp_ndvd).pow_left a
            exact hf_mul _ _ hcop
        _ = f (p ^ a) * ∑ m ∈ smoothSet K P, f m := (Finset.mul_sum _ _ _).symm
    calc (∑ m ∈ smoothSet K (insert p P), f m)
        ≤ ∑ m ∈ (Finset.range (K + 1)).biUnion (fun a => (smoothSet K P).image (fun m => p ^ a * m)), f m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hf_nn _)
      _ ≤ ∑ a ∈ Finset.range (K + 1), f (p ^ a) * ∑ m ∈ smoothSet K P, f m :=
          hbi.trans (Finset.sum_le_sum himg)
      _ = (∑ a ∈ Finset.range (K + 1), f (p ^ a)) * ∑ m ∈ smoothSet K P, f m :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ a ∈ Finset.range (K + 1), f (p ^ a)) *
            ∏ q ∈ P, (∑ a ∈ Finset.range (K + 1), f (q ^ a)) :=
          mul_le_mul_of_nonneg_left (ih hP') (Finset.sum_nonneg (fun _ _ => hf_nn _))

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    (∑ a ∈ Finset.range K, r ^ a) ≤ 1 / (1 - r) := by
  have h1 : (1 - r) * (∑ a ∈ Finset.range K, r ^ a) = 1 - r ^ K := by
    have := mul_geom_sum r K
    linarith
  have hsub_pos : 0 < 1 - r := by linarith
  rw [le_div_iff₀ hsub_pos, mul_comm, h1]
  have : 0 ≤ r ^ K := pow_nonneg hr0 K
  linarith

lemma sum_smooth_mod4_rpow_le_exp {D : ℕ} (hD : 1 ≤ D) {z η : ℝ} (hz : 1 ≤ z)
    (hη0 : 0 ≤ η) (hη4 : η ≤ 1 / 4) :
    let Pz := (Finset.Icc 1 (Nat.floor z)).filter (fun p => p.Prime ∧ p % 4 = 1)
    let Mz := (Finset.Icc 1 D).filter (fun m => Odd m ∧ ∀ (p : ℕ), p ∈ m.primeFactors → (p : ℝ) ≤ z ∧ p % 4 = 1)
    (∑ m ∈ Mz, ((2 : ℝ) ^ m.primeFactors.card / (Nat.totient m : ℝ)) * (m : ℝ) ^ η) ≤
      Real.exp (∑ p ∈ Pz, 3 * (p : ℝ) ^ η / ((p : ℝ) - 1)) := by
  dsimp only
  set Pz := (Finset.Icc 1 (Nat.floor z)).filter (fun p => p.Prime ∧ p % 4 = 1)
  set Mz := (Finset.Icc 1 D).filter (fun m => Odd m ∧ ∀ (p : ℕ), p ∈ m.primeFactors → (p : ℝ) ≤ z ∧ p % 4 = 1)
  set K := Nat.log 2 D + 1
  let f : ℕ → ℝ := fun m => ((2 : ℝ) ^ m.primeFactors.card / (Nat.totient m : ℝ)) * (m : ℝ) ^ η
  have hf_nn : ∀ n, 0 ≤ f n := fun _ => by dsimp only [f]; positivity
  have hf1 : f 1 = 1 := by simp [f]
  have hf_mul : ∀ a b, Nat.Coprime a b → f (a * b) = f a * f b := by
    intro a b hcop
    dsimp only [f]
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by simpa using hcop
      subst hb1
      simp
    by_cases hb0 : b = 0
    · subst hb0
      have ha1 : a = 1 := by simpa using hcop
      subst ha1
      simp
    have hdisj : Disjoint a.primeFactors b.primeFactors := by
      rw [Finset.disjoint_left]
      intro p hpa hpb
      have hpr := Nat.prime_of_mem_primeFactors hpa
      have h1 := Nat.dvd_of_mem_primeFactors hpa
      have h2 := Nat.dvd_of_mem_primeFactors hpb
      have hg : p ∣ Nat.gcd a b := Nat.dvd_gcd h1 h2
      rw [hcop.gcd_eq_one] at hg
      exact hpr.not_dvd_one hg
    rw [Nat.primeFactors_mul ha0 hb0, Finset.card_union_of_disjoint hdisj, pow_add,
      Nat.totient_mul hcop, Nat.cast_mul, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
    ring
  have hPz_pr : ∀ p ∈ Pz, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hsub : Mz ⊆ smoothSet K Pz := by
    intro m hm
    obtain ⟨hmI, _, hm_pf⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmD⟩ := Finset.mem_Icc.mp hmI
    have hm_sub : m.primeFactors ⊆ Pz := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      obtain ⟨hpz, hp4⟩ := hm_pf p hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, (Nat.le_floor_iff (by linarith)).mpr hpz⟩, hpr, hp4⟩
    have hm_fac : ∀ p ∈ Pz, m.factorization p ≤ K := by
      intro p hp
      have hpr := hPz_pr p hp
      have h2a : 2 ^ (m.factorization p) ≤ D := by
        calc 2 ^ (m.factorization p) ≤ p ^ (m.factorization p) := Nat.pow_le_pow_left hpr.two_le _
          _ ≤ m := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p)
          _ ≤ D := hmD
      have hlog := Nat.le_log_of_pow_le (by norm_num) h2a
      omega
    have hm_le : m ≤ ∏ p ∈ Pz, p ^ K := by
      have hprod_self : m = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := by
        have h := Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)
        unfold Finsupp.prod at h
        simpa [Nat.support_factorization] using h.symm
      have h1 : m ≤ ∏ p ∈ m.primeFactors, p ^ K := by
        conv_lhs => rw [hprod_self]
        refine Finset.prod_le_prod' (fun p hp =>
          Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (hm_fac p (hm_sub hp)))
      have h2 : (∏ p ∈ m.primeFactors, p ^ K) ∣ ∏ p ∈ Pz, p ^ K :=
        Finset.prod_dvd_prod_of_subset _ _ _ hm_sub
      have hPz_pos : 0 < ∏ p ∈ Pz, p ^ K := Finset.prod_pos (fun p hp => pow_pos (hPz_pr p hp).pos K)
      exact h1.trans (Nat.le_of_dvd hPz_pos h2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hm_le⟩, hm_sub, hm_fac⟩
  have h1 : (∑ m ∈ Mz, f m) ≤ ∏ p ∈ Pz, (∑ a ∈ Finset.range (K + 1), f (p ^ a)) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hf_nn _)).trans
      (sum_smoothSet_mult_le hf_nn hf1 hf_mul Pz hPz_pr)
  -- Bound each prime factor ∑_{a=0}^K f(p^a) ≤ 1 + 3 p^η / (p - 1) ≤ exp(3 p^η / (p - 1))
  have hfactor : ∀ p ∈ Pz, (∑ a ∈ Finset.range (K + 1), f (p ^ a)) ≤
      Real.exp (3 * (p : ℝ) ^ η / ((p : ℝ) - 1)) := by
    intro p hp
    obtain ⟨_, hpr, hp4⟩ := Finset.mem_filter.mp hp
    have hp5 : 5 ≤ p := by have := hpr.two_le; omega
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hp5R : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hsplit : (∑ a ∈ Finset.range (K + 1), f (p ^ a)) =
        1 + ∑ b ∈ Finset.range K, f (p ^ (b + 1)) := by
      rw [Finset.sum_range_succ', pow_zero, hf1, add_comm]
    rw [hsplit]
    have hterm : ∀ b ∈ Finset.range K,
        f (p ^ (b + 1)) = (2 * (p : ℝ) ^ η / ((p : ℝ) - 1)) * ((p : ℝ) ^ (η - 1)) ^ b := by
      intro b _
      dsimp only [f]
      have hpf : (p ^ (b + 1)).primeFactors = {p} := by
        rw [Nat.primeFactors_pow p (Nat.succ_ne_zero b), hpr.primeFactors]
      have htot : (Nat.totient (p ^ (b + 1)) : ℝ) = (p : ℝ) ^ b * ((p : ℝ) - 1) := by
        rw [Nat.totient_prime_pow hpr (Nat.succ_pos b), Nat.succ_sub_one, Nat.cast_mul,
          Nat.cast_pow, Nat.cast_sub hpr.pos, Nat.cast_one]
      rw [hpf, Finset.card_singleton, pow_one, htot, Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) (b + 1),
        ← Real.rpow_mul hp_pos.le, ← Real.rpow_natCast ((p : ℝ) ^ (η - 1)) b, ← Real.rpow_mul hp_pos.le]
      have hpb_eq : (p : ℝ) ^ b = (p : ℝ) ^ (b : ℝ) := (Real.rpow_natCast (p : ℝ) b).symm
      rw [hpb_eq]
      have hpow_div : (p : ℝ) ^ (((b + 1 : ℕ) : ℝ) * η) / (p : ℝ) ^ (b : ℝ) =
          (p : ℝ) ^ η * (p : ℝ) ^ ((η - 1) * (b : ℝ)) := by
        rw [← Real.rpow_sub hp_pos, ← Real.rpow_add hp_pos]
        congr 1; push_cast; ring
      have hpb_ne : (p : ℝ) ^ (b : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp_pos _).ne'
      calc (2 / ((p : ℝ) ^ (b : ℝ) * ((p : ℝ) - 1))) * (p : ℝ) ^ (((b + 1 : ℕ) : ℝ) * η)
          = (2 / ((p : ℝ) - 1)) * ((p : ℝ) ^ (((b + 1 : ℕ) : ℝ) * η) / (p : ℝ) ^ (b : ℝ)) := by
            field_simp [hpb_ne, hp1_pos.ne']
        _ = (2 / ((p : ℝ) - 1)) * ((p : ℝ) ^ η * (p : ℝ) ^ ((η - 1) * (b : ℝ))) := by rw [hpow_div]
        _ = (2 * (p : ℝ) ^ η / ((p : ℝ) - 1)) * (p : ℝ) ^ ((η - 1) * (b : ℝ)) := by ring
    have hr_le : (p : ℝ) ^ (η - 1) ≤ 1 / 3 := by
      have h1 : (p : ℝ) ^ (η - 1) ≤ (5 : ℝ) ^ (-(3 : ℝ) / 4) := by
        calc (p : ℝ) ^ (η - 1) ≤ (p : ℝ) ^ (-(3 : ℝ) / 4) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ ≤ (5 : ℝ) ^ (-(3 : ℝ) / 4) := by
              rw [show -(3 : ℝ) / 4 = -((3 : ℝ) / 4) by ring, Real.rpow_neg hp_pos.le,
                Real.rpow_neg (by norm_num)]
              exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp5R (by norm_num))
      have h2 : (5 : ℝ) ^ (-(3 : ℝ) / 4) ≤ 1 / 3 := by
        rw [show -(3 : ℝ) / 4 = -((3 : ℝ) / 4) by ring, Real.rpow_neg (by norm_num),
          one_div, inv_le_inv₀ (by positivity) (by norm_num)]
        have hpow4 : (3 : ℝ) ^ (4 : ℕ) ≤ ((5 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) := by
          rw [← Real.rpow_natCast ((5 : ℝ) ^ ((3 : ℝ) / 4)) 4, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) hpow4
      exact h1.trans h2
    have hgeom : (∑ b ∈ Finset.range K, ((p : ℝ) ^ (η - 1)) ^ b) ≤ 3 / 2 := by
      have h1 := geom_sum_le_inv_one_sub (by positivity : 0 ≤ (p : ℝ) ^ (η - 1)) (by linarith) K
      have h2 : 1 / (1 - (p : ℝ) ^ (η - 1)) ≤ 3 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      exact h1.trans h2
    have hsum_le : 1 + ∑ b ∈ Finset.range K, f (p ^ (b + 1)) ≤ 1 + 3 * (p : ℝ) ^ η / ((p : ℝ) - 1) := by
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hcoeff_nn : 0 ≤ 2 * (p : ℝ) ^ η / ((p : ℝ) - 1) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hgeom hcoeff_nn
      linarith [show 2 * (p : ℝ) ^ η / ((p : ℝ) - 1) * (3 / 2) = 3 * (p : ℝ) ^ η / ((p : ℝ) - 1) by ring]
    exact hsum_le.trans (by linarith [Real.add_one_le_exp (3 * (p : ℝ) ^ η / ((p : ℝ) - 1))])
  calc (∑ m ∈ Mz, f m)
      ≤ ∏ p ∈ Pz, (∑ a ∈ Finset.range (K + 1), f (p ^ a)) := h1
    _ ≤ ∏ p ∈ Pz, Real.exp (3 * (p : ℝ) ^ η / ((p : ℝ) - 1)) :=
        Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg (fun _ _ => hf_nn _)) hfactor
    _ = Real.exp (∑ p ∈ Pz, 3 * (p : ℝ) ^ η / ((p : ℝ) - 1)) := (Real.exp_sum _ _).symm

/-- Tighter `η = 0` Euler product: `∑_{m ≤ D, Odd, p∣m ⇒ p ≡ 1 (4)} 2^ω(m) / φ(m) ≤ exp(∑ 2p / (p-1)^2)`. -/
lemma sum_mod4_weight_le_exp {D : ℕ} (hD : 1 ≤ D) :
    let PD := (Finset.Icc 1 D).filter (fun p => p.Prime ∧ p % 4 = 1)
    let MD := (Finset.Icc 1 D).filter (fun m => Odd m ∧ ∀ (p : ℕ), p ∈ m.primeFactors → p % 4 = 1)
    (∑ m ∈ MD, (2 : ℝ) ^ m.primeFactors.card / (Nat.totient m : ℝ)) ≤
      Real.exp (∑ p ∈ PD, 2 * (p : ℝ) / ((p : ℝ) - 1) ^ 2) := by
  dsimp only
  set PD := (Finset.Icc 1 D).filter (fun p => p.Prime ∧ p % 4 = 1)
  set MD := (Finset.Icc 1 D).filter (fun m => Odd m ∧ ∀ (p : ℕ), p ∈ m.primeFactors → p % 4 = 1)
  set K := Nat.log 2 D + 1
  let f : ℕ → ℝ := fun m => (2 : ℝ) ^ m.primeFactors.card / (Nat.totient m : ℝ)
  have hf_nn : ∀ n, 0 ≤ f n := fun _ => by dsimp only [f]; positivity
  have hf1 : f 1 = 1 := by simp [f]
  have hf_mul : ∀ a b, Nat.Coprime a b → f (a * b) = f a * f b := by
    intro a b hcop
    dsimp only [f]
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by simpa using hcop
      subst hb1
      simp
    by_cases hb0 : b = 0
    · subst hb0
      have ha1 : a = 1 := by simpa using hcop
      subst ha1
      simp
    have hdisj : Disjoint a.primeFactors b.primeFactors := by
      rw [Finset.disjoint_left]; intro p hpa hpb
      have hpr := Nat.prime_of_mem_primeFactors hpa
      have hg : p ∣ Nat.gcd a b := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)
      rw [hcop.gcd_eq_one] at hg; exact hpr.not_dvd_one hg
    rw [Nat.primeFactors_mul ha0 hb0, Finset.card_union_of_disjoint hdisj, pow_add,
      Nat.totient_mul hcop, Nat.cast_mul]; ring
  have hPD_pr : ∀ p ∈ PD, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hsub : MD ⊆ smoothSet K PD := by
    intro m hm
    obtain ⟨hmI, _, hm_pf⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmD⟩ := Finset.mem_Icc.mp hmI
    have hm_sub : m.primeFactors ⊆ PD := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpD : p ≤ D := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hmD
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, hpD⟩, hpr, hm_pf p hp⟩
    have hm_fac : ∀ p ∈ PD, m.factorization p ≤ K := by
      intro p hp
      have hpr := hPD_pr p hp
      have h2a : 2 ^ (m.factorization p) ≤ D :=
        (Nat.pow_le_pow_left hpr.two_le _).trans ((Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p)).trans hmD)
      have hlog := Nat.le_log_of_pow_le (by norm_num) h2a; omega
    have hm_le : m ≤ ∏ p ∈ PD, p ^ K := by
      have hprod_self : m = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := by
        have h := Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)
        unfold Finsupp.prod at h
        simpa [Nat.support_factorization] using h.symm
      have h1 : m ≤ ∏ p ∈ m.primeFactors, p ^ K := by
        conv_lhs => rw [hprod_self]
        refine Finset.prod_le_prod' (fun p hp =>
          Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (hm_fac p (hm_sub hp)))
      have h2 : (∏ p ∈ m.primeFactors, p ^ K) ∣ ∏ p ∈ PD, p ^ K :=
        Finset.prod_dvd_prod_of_subset _ _ _ hm_sub
      have hPD_pos : 0 < ∏ p ∈ PD, p ^ K := Finset.prod_pos (fun p hp => pow_pos (hPD_pr p hp).pos K)
      exact h1.trans (Nat.le_of_dvd hPD_pos h2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hm_le⟩, hm_sub, hm_fac⟩
  have h1 : (∑ m ∈ MD, f m) ≤ ∏ p ∈ PD, (∑ a ∈ Finset.range (K + 1), f (p ^ a)) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hf_nn _)).trans
      (sum_smoothSet_mult_le hf_nn hf1 hf_mul PD hPD_pr)
  have hfactor : ∀ p ∈ PD, (∑ a ∈ Finset.range (K + 1), f (p ^ a)) ≤
      Real.exp (2 * (p : ℝ) / ((p : ℝ) - 1) ^ 2) := by
    intro p hp
    obtain ⟨_, hpr, hp4⟩ := Finset.mem_filter.mp hp
    have hp5 : 5 ≤ p := by have := hpr.two_le; omega
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hp5R : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    rw [Finset.sum_range_succ', pow_zero, hf1, add_comm]
    have hterm : ∀ b ∈ Finset.range K,
        f (p ^ (b + 1)) = (2 / ((p : ℝ) - 1)) * ((1 / (p : ℝ)) ^ b) := by
      intro b _
      dsimp only [f]
      have hpf : (p ^ (b + 1)).primeFactors = {p} := by
        rw [Nat.primeFactors_pow p (Nat.succ_ne_zero b), hpr.primeFactors]
      have htot : (Nat.totient (p ^ (b + 1)) : ℝ) = (p : ℝ) ^ b * ((p : ℝ) - 1) := by
        rw [Nat.totient_prime_pow hpr (Nat.succ_pos b), Nat.succ_sub_one, Nat.cast_mul,
          Nat.cast_pow, Nat.cast_sub hpr.pos, Nat.cast_one]
      rw [hpf, Finset.card_singleton, pow_one, htot, one_div_pow]
      field_simp [hp_pos.ne', hp1_pos.ne']
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hgeom : (∑ b ∈ Finset.range K, (1 / (p : ℝ)) ^ b) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
      have hlt : 1 / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr (by linarith)
      have h1 := geom_sum_le_inv_one_sub (by positivity : 0 ≤ 1 / (p : ℝ)) hlt K
      have heq : 1 / (1 - 1 / (p : ℝ)) = (p : ℝ) / ((p : ℝ) - 1) := by
        field_simp [hp_pos.ne', hp1_pos.ne']
      rwa [heq] at h1
    have hmul := mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ 2 / ((p : ℝ) - 1))
    have hstep : 1 + (2 / ((p : ℝ) - 1)) * ∑ b ∈ Finset.range K, (1 / (p : ℝ)) ^ b ≤
        1 + 2 * (p : ℝ) / ((p : ℝ) - 1) ^ 2 := by
      have heq : (2 / ((p : ℝ) - 1)) * ((p : ℝ) / ((p : ℝ) - 1)) = 2 * (p : ℝ) / ((p : ℝ) - 1) ^ 2 := by
        field_simp [hp1_pos.ne']
      linarith
    exact hstep.trans (by linarith [Real.add_one_le_exp (2 * (p : ℝ) / ((p : ℝ) - 1) ^ 2)])
  calc (∑ m ∈ MD, f m)
      ≤ ∏ p ∈ PD, (∑ a ∈ Finset.range (K + 1), f (p ^ a)) := h1
    _ ≤ ∏ p ∈ PD, Real.exp (2 * (p : ℝ) / ((p : ℝ) - 1) ^ 2) :=
        Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg (fun _ _ => hf_nn _)) hfactor
    _ = Real.exp (∑ p ∈ PD, 2 * (p : ℝ) / ((p : ℝ) - 1) ^ 2) := (Real.exp_sum _ _).symm

/-! ## Elementary Symmetric Polynomial Bound for `powersetCard` -/

lemma sum_powersetCard_prod_le {S : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ p ∈ S, 0 ≤ f p) :
    ∀ L : ℕ,
      (∑ A ∈ S.powersetCard L, ∏ p ∈ A, f p) ≤ (∑ p ∈ S, f p) ^ L / (L.factorial : ℝ) := by
  intro L
  induction L with
  | zero =>
    simp
  | succ L ih =>
    have hL1_pos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
    have hfac_pos : (0 : ℝ) < (L.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos L
    -- Double count pairs (B, q) with B ∈ powersetCard L, q ∈ S \ B, A = insert q B ∈ powersetCard (L+1)
    have hdouble : ((L + 1 : ℕ) : ℝ) * (∑ A ∈ S.powersetCard (L + 1), ∏ p ∈ A, f p) =
        ∑ B ∈ S.powersetCard L, (∑ q ∈ S \ B, f q) * (∏ p ∈ B, f p) := by
      have hlhs : ((L + 1 : ℕ) : ℝ) * (∑ A ∈ S.powersetCard (L + 1), ∏ p ∈ A, f p) =
          ∑ A ∈ S.powersetCard (L + 1), ∑ q ∈ A, f q * (∏ p ∈ A.erase q, f p) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun A hA => ?_)
        have hcard : A.card = L + 1 := (Finset.mem_powersetCard.mp hA).2
        have hinner : (∑ q ∈ A, f q * (∏ p ∈ A.erase q, f p)) = ∑ _q ∈ A, (∏ p ∈ A, f p) :=
          Finset.sum_congr rfl (fun q hq => Finset.mul_prod_erase A f hq)
        rw [hinner, Finset.sum_const, hcard, nsmul_eq_mul]
      rw [hlhs]
      -- Bijection between {(A, q) : A ∈ powersetCard (L+1), q ∈ A} and {(B, q) : B ∈ powersetCard L, q ∈ S \ B}
      let LHS := (S.powersetCard (L + 1)).sigma (fun A => A)
      let RHS := (S.powersetCard L).sigma (fun B => S \ B)
      have hL_eq : (∑ A ∈ S.powersetCard (L + 1), ∑ q ∈ A, f q * (∏ p ∈ A.erase q, f p)) =
          ∑ x ∈ LHS, f x.2 * (∏ p ∈ x.1.erase x.2, f p) :=
        (Finset.sum_sigma (S.powersetCard (L + 1)) (fun A => A)
          (fun x => f x.2 * (∏ p ∈ x.1.erase x.2, f p))).symm
      have hR_eq : (∑ B ∈ S.powersetCard L, (∑ q ∈ S \ B, f q) * (∏ p ∈ B, f p)) =
          ∑ y ∈ RHS, f y.2 * (∏ p ∈ y.1, f p) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl (fun B _ => (Finset.sum_mul _ _ _))
      rw [hL_eq, hR_eq]
      refine Finset.sum_nbij' (fun x => ⟨x.1.erase x.2, x.2⟩) (fun y => ⟨insert y.2 y.1, y.2⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hA, hqA⟩ := Finset.mem_sigma.mp hx
        obtain ⟨hAS, hAc⟩ := Finset.mem_powersetCard.mp hA
        refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans hAS, ?_⟩,
          Finset.mem_sdiff.mpr ⟨hAS hqA, Finset.notMem_erase _ _⟩⟩
        rw [Finset.card_erase_of_mem hqA, hAc]; omega
      · intro y hy
        obtain ⟨hB, hqSB⟩ := Finset.mem_sigma.mp hy
        obtain ⟨hBS, hBc⟩ := Finset.mem_powersetCard.mp hB
        obtain ⟨hqS, hqB⟩ := Finset.mem_sdiff.mp hqSB
        refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨hqS, hBS⟩, ?_⟩,
          Finset.mem_insert_self _ _⟩
        rw [Finset.card_insert_of_notMem hqB, hBc]
      · intro x hx
        obtain ⟨_, hqA⟩ := Finset.mem_sigma.mp hx
        ext1
        · exact Finset.insert_erase hqA
        · rfl
      · intro y hy
        obtain ⟨_, hqSB⟩ := Finset.mem_sigma.mp hy
        have hqB : y.2 ∉ y.1 := (Finset.mem_sdiff.mp hqSB).2
        ext1
        · exact Finset.erase_insert hqB
        · rfl
      · intro _ _; rfl
    have hstep : (∑ B ∈ S.powersetCard L, (∑ q ∈ S \ B, f q) * (∏ p ∈ B, f p)) ≤
        (∑ q ∈ S, f q) * (∑ B ∈ S.powersetCard L, ∏ p ∈ B, f p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun B hB => ?_)
      have hBS : B ⊆ S := (Finset.mem_powersetCard.mp hB).1
      have hprod_nn : 0 ≤ ∏ p ∈ B, f p := Finset.prod_nonneg (fun p hp => hf p (hBS hp))
      have hsdiff_le : (∑ q ∈ S \ B, f q) ≤ ∑ q ∈ S, f q :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun p hp _ => hf p hp)
      exact mul_le_mul_of_nonneg_right hsdiff_le hprod_nn
    have hcomb : ((L + 1 : ℕ) : ℝ) * (∑ A ∈ S.powersetCard (L + 1), ∏ p ∈ A, f p) ≤
        (∑ p ∈ S, f p) ^ (L + 1) / (L.factorial : ℝ) := by
      calc ((L + 1 : ℕ) : ℝ) * (∑ A ∈ S.powersetCard (L + 1), ∏ p ∈ A, f p)
          ≤ (∑ p ∈ S, f p) * (∑ B ∈ S.powersetCard L, ∏ p ∈ B, f p) := hdouble.le.trans hstep
        _ ≤ (∑ p ∈ S, f p) * ((∑ p ∈ S, f p) ^ L / (L.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg hf)
        _ = (∑ p ∈ S, f p) ^ (L + 1) / (L.factorial : ℝ) := by rw [pow_succ']; ring
    have hfac_eq : ((L + 1).factorial : ℝ) = ((L + 1 : ℕ) : ℝ) * (L.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac_eq, le_div_iff₀ (mul_pos hL1_pos hfac_pos)]
    have h2 := (le_div_iff₀ hfac_pos).mp hcomb
    linarith

lemma pow_div_factorial_le_exp_pow {S : ℝ} (hS : 0 ≤ S) {L : ℕ} (hL : 1 ≤ L) :
    S ^ L / (L.factorial : ℝ) ≤ (Real.exp 1 * S / (L : ℝ)) ^ L := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hfac_pos : (0 : ℝ) < (L.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos L
  have hexp_ge : (L : ℝ) ^ L / (L.factorial : ℝ) ≤ Real.exp (L : ℝ) := by
    have h1 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (L : ℝ) by positivity) (L + 1)
    have h2 : (L : ℝ) ^ L / (L.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (L + 1), (L : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => (L : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (by omega))
    exact h2.trans h1
  have hexp_eq : Real.exp (L : ℝ) = (Real.exp 1) ^ L := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_eq] at hexp_ge
  have hinv_le : (1 : ℝ) / (L.factorial : ℝ) ≤ (Real.exp 1 / (L : ℝ)) ^ L := by
    rw [div_pow, div_le_div_iff₀ hfac_pos (pow_pos hLpos L), one_mul]
    exact (div_le_iff₀ hfac_pos).mp hexp_ge
  calc S ^ L / (L.factorial : ℝ)
      = S ^ L * (1 / (L.factorial : ℝ)) := by ring
    _ ≤ S ^ L * (Real.exp 1 / (L : ℝ)) ^ L := mul_le_mul_of_nonneg_left hinv_le (pow_nonneg hS L)
    _ = (Real.exp 1 * S / (L : ℝ)) ^ L := by rw [← mul_pow]; congr 1; ring

/-! ## Interval Prime-Reciprocal Bounds from `MertensModFour` -/

lemma sum_two_p_div_sub_one_sq_le (hGRH : GRH) :
    ∃ C_4s : ℝ, 0 < C_4s ∧ ∀ D : ℕ, 4 ≤ D →
      (∑ p ∈ (Finset.Icc 1 D).filter (fun p => p.Prime ∧ p % 4 = 1),
        2 * (p : ℝ) / ((p : ℝ) - 1) ^ 2) ≤
        Real.log (Real.log (D : ℝ)) + C_4s := by
  obtain ⟨C_m, hCm_pos, hCm⟩ := sum_inv_prime_mod4_one_asymptotic hGRH
  refine ⟨2 * C_m + 4, by positivity, fun D hD => ?_⟩
  have hD4 : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hmert := hCm (D : ℝ) hD4
  rw [Nat.floor_natCast] at hmert
  have hsum_inv : (∑ p ∈ (Finset.Icc 1 D).filter (fun p => p.Prime ∧ p % 4 = 1), (1 : ℝ) / (p : ℝ)) ≤
      (1 / 2 : ℝ) * Real.log (Real.log (D : ℝ)) + C_m := by
    linarith [(abs_le.mp hmert).2]
  -- Pointwise: for p ≥ 5, 2p/(p-1)^2 = 2/p + (4p-2)/(p(p-1)^2) ≤ 2/p + 4/((p-1)*(p-2))
  have hpt : ∀ p ∈ (Finset.Icc 1 D).filter (fun p => p.Prime ∧ p % 4 = 1),
      2 * (p : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 2 * (1 / (p : ℝ)) + 4 / (((p : ℝ) - 1) * ((p : ℝ) - 2)) := by
    intro p hp
    obtain ⟨_, hpr, hp4⟩ := Finset.mem_filter.mp hp
    have hp5 : 5 ≤ p := by have := hpr.two_le; omega
    have hp5R : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have hdiff : 2 * (p : ℝ) / ((p : ℝ) - 1) ^ 2 - 2 * (1 / (p : ℝ)) =
        (4 * (p : ℝ) - 2) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2) := by
      field_simp [(show (p : ℝ) ≠ 0 by linarith), (show (p : ℝ) - 1 ≠ 0 by linarith)]
      ring
    have hle : (4 * (p : ℝ) - 2) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2) ≤
        4 / (((p : ℝ) - 1) * ((p : ℝ) - 2)) := by
      have hd1 : 0 < (p : ℝ) * ((p : ℝ) - 1) ^ 2 := by
        have : 0 < (p : ℝ) - 1 := by linarith
        positivity
      rw [div_le_div_iff₀ hd1 (by nlinarith)]
      nlinarith
    linarith
  have htel : (∑ p ∈ (Finset.Icc 1 D).filter (fun p => p.Prime ∧ p % 4 = 1),
      4 / (((p : ℝ) - 1) * ((p : ℝ) - 2))) ≤ 4 := by
    have hsub : (Finset.Icc 1 D).filter (fun p => p.Prime ∧ p % 4 = 1) ⊆ Finset.Icc 5 D := by
      intro p hp
      obtain ⟨hI, hpr, hp4⟩ := Finset.mem_filter.mp hp
      have := hpr.two_le
      exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hI).2⟩
    have hnn : ∀ n ∈ Finset.Icc 5 D, 0 ≤ 4 / (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
      intro n hn
      have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have : 0 < ((n : ℝ) - 1) * ((n : ℝ) - 2) := by nlinarith
      positivity
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ => hnn n hn)
    have htel_eq : ∀ K : ℕ, 4 ≤ K →
        (∑ n ∈ Finset.Icc 5 K, (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1))) ≤ 1 := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hsp : Finset.Icc 5 (k + 1) = insert (k + 1) (Finset.Icc 5 k) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnt : k + 1 ∉ Finset.Icc 5 k := by simp only [Finset.mem_Icc]; omega
        have hclosed : ∀ m : ℕ, 4 ≤ m →
            (∑ n ∈ Finset.Icc 5 m, (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1))) =
              1 / 3 - 1 / ((m : ℝ) - 1) := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => norm_num
          | succ j hj ihj =>
            have hs : Finset.Icc 5 (j + 1) = insert (j + 1) (Finset.Icc 5 j) := by
              ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hn : j + 1 ∉ Finset.Icc 5 j := by simp only [Finset.mem_Icc]; omega
            rw [hs, Finset.sum_insert hn, ihj]
            push_cast; ring
        rw [hclosed (k + 1) (by omega)]
        have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hden : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
        have : 0 ≤ 1 / (((k + 1 : ℕ) : ℝ) - 1) := by positivity
        linarith
    have hpf_eq : ∀ n ∈ Finset.Icc 5 D,
        4 / (((n : ℝ) - 1) * ((n : ℝ) - 2)) = 4 * (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1)) := by
      intro n hn
      have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      field_simp [(show (n : ℝ) - 1 ≠ 0 by linarith), (show (n : ℝ) - 2 ≠ 0 by linarith)]
      ring
    calc (∑ p ∈ (Finset.Icc 1 D).filter (fun p => p.Prime ∧ p % 4 = 1),
            4 / (((p : ℝ) - 1) * ((p : ℝ) - 2)))
        ≤ ∑ n ∈ Finset.Icc 5 D, 4 / (((n : ℝ) - 1) * ((n : ℝ) - 2)) := h1
      _ = 4 * ∑ n ∈ Finset.Icc 5 D, (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1)) := by
          rw [Finset.sum_congr rfl hpf_eq, ← Finset.mul_sum]
      _ ≤ 4 * 1 := mul_le_mul_of_nonneg_left (htel_eq D hD) (by norm_num)
      _ = 4 := mul_one 4
  calc (∑ p ∈ (Finset.Icc 1 D).filter (fun p => p.Prime ∧ p % 4 = 1),
          2 * (p : ℝ) / ((p : ℝ) - 1) ^ 2)
      ≤ ∑ p ∈ (Finset.Icc 1 D).filter (fun p => p.Prime ∧ p % 4 = 1),
          (2 * (1 / (p : ℝ)) + 4 / (((p : ℝ) - 1) * ((p : ℝ) - 2))) := Finset.sum_le_sum hpt
    _ = 2 * (∑ p ∈ (Finset.Icc 1 D).filter (fun p => p.Prime ∧ p % 4 = 1), (1 : ℝ) / (p : ℝ)) +
          ∑ p ∈ (Finset.Icc 1 D).filter (fun p => p.Prime ∧ p % 4 = 1),
            4 / (((p : ℝ) - 1) * ((p : ℝ) - 2)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2 * ((1 / 2 : ℝ) * Real.log (Real.log (D : ℝ)) + C_m) + 4 := by linarith
    _ = Real.log (Real.log (D : ℝ)) + (2 * C_m + 4) := by ring

end

end Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares

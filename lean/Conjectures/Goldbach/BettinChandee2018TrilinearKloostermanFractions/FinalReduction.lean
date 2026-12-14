import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.OffDiagDefs
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Section5Opt
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.LargeM

open Finset BigOperators

namespace BettinChandee

private lemma squarefullPart_mul_unique {b n' : ℕ} (hb : IsSquarefull b) (hn' : Squarefree n')
    (hcop : Nat.Coprime b n') :
    squarefullPart (b * n') = b ∧ squarefreePart (b * n') = n' := by
  have hb0 : b ≠ 0 := by have := hb.1; omega
  have hn'0 : n' ≠ 0 := hn'.ne_zero
  have hmul1 : 1 ≤ b * n' := Nat.succ_le_of_lt (Nat.mul_pos hb.1 (Nat.pos_of_ne_zero hn'0))
  have hfac_b : ∀ p, (squarefullPart (b * n')).factorization p = b.factorization p := by
    intro p
    have hsf := squarefullPart_mul_squarefreePart hmul1
    have hcop_sf := squarefullPart_coprime_squarefreePart hmul1
    have hsf0 : squarefullPart (b * n') ≠ 0 := by
      have := (squarefullPart_isSquarefull hmul1).1; omega
    have hsq0 : squarefreePart (b * n') ≠ 0 := (squarefreePart_squarefree hmul1).ne_zero
    have hprod_sf : (b * n').factorization p =
        (squarefullPart (b * n')).factorization p + (squarefreePart (b * n')).factorization p := by
      conv_lhs => rw [← hsf]
      rw [Nat.factorization_mul hsf0 hsq0, Finsupp.add_apply]
    have hprod_bn : (b * n').factorization p = b.factorization p + n'.factorization p := by
      rw [Nat.factorization_mul hb0 hn'0, Finsupp.add_apply]
    by_cases hp : p.Prime
    · have hbn_disj : b.factorization p = 0 ∨ n'.factorization p = 0 := by
        by_contra hboth; push Not at hboth
        have h1 : p ∣ b := (hp.dvd_iff_one_le_factorization hb0).mpr (by omega)
        have h2 : p ∣ n' := (hp.dvd_iff_one_le_factorization hn'0).mpr (by omega)
        exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)
      have hsf_disj : (squarefullPart (b * n')).factorization p = 0 ∨
          (squarefreePart (b * n')).factorization p = 0 := by
        by_contra hboth; push Not at hboth
        have h1 : p ∣ squarefullPart (b * n') := (hp.dvd_iff_one_le_factorization hsf0).mpr (by omega)
        have h2 : p ∣ squarefreePart (b * n') := (hp.dvd_iff_one_le_factorization hsq0).mpr (by omega)
        exact hp.not_dvd_one (hcop_sf.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)
      have hb_ge2_or_0 : b.factorization p = 0 ∨ 2 ≤ b.factorization p := by
        by_cases hd : p ∣ b
        · right
          have hmem : p ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hb0⟩
          have hp2 : p ^ 2 ∣ b := hb.2 p hmem
          have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero) hb0).mpr hp2 p
          rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
            hp.factorization_self, mul_one] at hle
          exact hle
        · left; exact Nat.factorization_eq_zero_of_not_dvd hd
      have hn'_le1 : n'.factorization p ≤ 1 := by
        by_contra hgt; push Not at hgt
        have h2 : p ^ 2 ∣ n' := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero) hn'0).mp (fun q => by
          rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hp.factorization]
          by_cases hqp : q = p
          · subst hqp; simp; omega
          · simp [hqp])
        exact (Nat.squarefree_iff_prime_squarefree.mp hn') p hp (by simpa [sq] using h2)
      have hsf_ge2_or_0 : (squarefullPart (b * n')).factorization p = 0 ∨
          2 ≤ (squarefullPart (b * n')).factorization p := by
        have his := squarefullPart_isSquarefull hmul1
        by_cases hd : p ∣ squarefullPart (b * n')
        · right
          have hmem : p ∈ (squarefullPart (b * n')).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hsf0⟩
          have hp2 : p ^ 2 ∣ squarefullPart (b * n') := his.2 p hmem
          have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero) hsf0).mpr hp2 p
          rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
            hp.factorization_self, mul_one] at hle
          exact hle
        · left; exact Nat.factorization_eq_zero_of_not_dvd hd
      have hsq_le1 : (squarefreePart (b * n')).factorization p ≤ 1 := by
        have hsq := squarefreePart_squarefree hmul1
        by_contra hgt; push Not at hgt
        have h2 : p ^ 2 ∣ squarefreePart (b * n') :=
          (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero) hsq0).mp (fun q => by
            rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hp.factorization]
            by_cases hqp : q = p
            · subst hqp; simp; omega
            · simp [hqp])
        exact (Nat.squarefree_iff_prime_squarefree.mp hsq) p hp (by simpa [sq] using h2)
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
  have hsf0 : squarefullPart (b * n') ≠ 0 := by
    have := (squarefullPart_isSquarefull hmul1).1; omega
  have hb_eq : squarefullPart (b * n') = b := Nat.eq_of_factorization_eq hsf0 hb0 hfac_b
  have hn'_eq : squarefreePart (b * n') = n' := by
    have hmul := squarefullPart_mul_squarefreePart hmul1
    rw [hb_eq] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) hmul
  exact ⟨hb_eq, hn'_eq⟩

private lemma trivial_sumCb_bound {b : ℕ} {M N A : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (hA : 0 ≤ A)
    (ϑ : ℤ) (lam : ℝ) (β ν : ℕ → ℂ) :
    sumCb b M N A ϑ lam β ν ≤
      M * A * N * (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 := by
  unfold sumCb
  have hinner : ∀ m ∈ (dyadic M).filter (fun m => Nat.Coprime m b),
      ‖∑ a ∈ dyadic A, ∑ n ∈ (dyadic N).filter (fun n => Nat.Coprime m n),
        β n * ν a *
          eC ((((ϑ * (a : ℤ) * (invVal m (b * n) : ℤ) : ℤ) : ℝ) / ((b * n : ℕ) : ℝ)) +
            lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * ((b * n : ℕ) : ℝ)))‖ ^ 2 ≤
      A * N * (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 := by
    intro m _
    have h1 : ‖∑ a ∈ dyadic A, ∑ n ∈ (dyadic N).filter (fun n => Nat.Coprime m n),
          β n * ν a *
            eC ((((ϑ * (a : ℤ) * (invVal m (b * n) : ℤ) : ℤ) : ℝ) / ((b * n : ℕ) : ℝ)) +
              lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * ((b * n : ℕ) : ℝ)))‖ ≤
        (∑ a ∈ dyadic A, ‖ν a‖) * (∑ n ∈ dyadic N, ‖β n‖) := by
      calc
        _ ≤ ∑ a ∈ dyadic A, ‖∑ n ∈ (dyadic N).filter (fun n => Nat.Coprime m n),
              β n * ν a *
                eC ((((ϑ * (a : ℤ) * (invVal m (b * n) : ℤ) : ℤ) : ℝ) / ((b * n : ℕ) : ℝ)) +
                  lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * ((b * n : ℕ) : ℝ)))‖ := norm_sum_le _ _
        _ ≤ ∑ a ∈ dyadic A, ∑ n ∈ (dyadic N).filter (fun n => Nat.Coprime m n), ‖ν a‖ * ‖β n‖ := by
            refine Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
            rw [norm_mul, norm_mul, norm_eC, mul_one, mul_comm]
        _ ≤ ∑ a ∈ dyadic A, ∑ n ∈ dyadic N, ‖ν a‖ * ‖β n‖ := by
            refine Finset.sum_le_sum fun a _ =>
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        _ = (∑ a ∈ dyadic A, ‖ν a‖) * (∑ n ∈ dyadic N, ‖β n‖) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hA' := sum_norm_le_sqrt_X_mul_l2Norm hA ν
    have hN' := sum_norm_le_sqrt_X_mul_l2Norm hN β
    have hprod : (∑ a ∈ dyadic A, ‖ν a‖) * (∑ n ∈ dyadic N, ‖β n‖) ≤
        (Real.sqrt A * l2Norm (dyadic A) ν) * (Real.sqrt N * l2Norm (dyadic N) β) :=
      mul_le_mul hA' hN' (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg _ _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (h1.trans hprod) 2
    have hrhs : ((Real.sqrt A * l2Norm (dyadic A) ν) * (Real.sqrt N * l2Norm (dyadic N) β)) ^ 2 =
        A * N * (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hN]; ring
    linarith only [hsq, hrhs]
  have hcard : (((dyadic M).filter (fun m => Nat.Coprime m b)).card : ℝ) ≤ M := by
    have h1 : (((dyadic M).filter (fun m => Nat.Coprime m b)).card : ℝ) ≤ ((dyadic M).card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    exact h1.trans (dyadic_card_le hM)
  calc
    sumCb b M N A ϑ lam β ν
      ≤ ∑ _m ∈ (dyadic M).filter (fun m => Nat.Coprime m b),
          A * N * (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 :=
        Finset.sum_le_sum hinner
    _ = (((dyadic M).filter (fun m => Nat.Coprime m b)).card : ℝ) *
          (A * N * (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ M * (A * N * (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = M * A * N * (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 := by ring

private lemma sum_squarefull_bij_gen {α : Type*} [AddCommMonoid α] {N : ℝ} (hN : 1 ≤ N) (ϑ : ℤ)
    (P : ℕ → Prop) (hP_mul : ∀ b n', P (b * n') ↔ P b ∧ P n')
    (β : ℕ → ℂ) (hcop_β : ∀ n ∈ dyadic N, β n ≠ 0 → Nat.Coprime n ϑ.natAbs)
    (F : ℕ → α) (hF0 : ∀ n, β n = 0 → F n = 0) :
    let Bset := (Finset.Icc 1 ⌊N⌋₊).filter (fun b => IsSquarefull b ∧ Nat.Coprime b ϑ.natAbs)
    by
      classical
      exact ∑ b ∈ Bset.filter P,
        ∑ n' ∈ (dyadic (N / (b : ℝ))).filter (fun n' =>
          P n' ∧ Squarefree n' ∧ Nat.Coprime n' b ∧ Nat.Coprime n' ϑ.natAbs),
          F (b * n') =
        ∑ n ∈ (dyadic N).filter P, F n := by
  classical
  intro Bset
  have hN_pos : 0 < N := by linarith only [hN]
  let S_l := ((Bset.filter P).sigma fun b =>
    (dyadic (N / (b : ℝ))).filter (fun n' =>
      P n' ∧ Squarefree n' ∧ Nat.Coprime n' b ∧ Nat.Coprime n' ϑ.natAbs))
  have hsigma :
      ∑ b ∈ Bset.filter P,
        ∑ n' ∈ (dyadic (N / (b : ℝ))).filter (fun n' =>
          P n' ∧ Squarefree n' ∧ Nat.Coprime n' b ∧ Nat.Coprime n' ϑ.natAbs),
          F (b * n') =
      ∑ x ∈ S_l, F (x.1 * x.2) :=
    Finset.sum_sigma' (Bset.filter P)
      (fun b => (dyadic (N / (b : ℝ))).filter (fun n' =>
        P n' ∧ Squarefree n' ∧ Nat.Coprime n' b ∧ Nat.Coprime n' ϑ.natAbs))
      (fun b n' => F (b * n'))
  rw [hsigma]
  let S_l0 := S_l.filter (fun x => β (x.1 * x.2) ≠ 0)
  let S_r0 := ((dyadic N).filter P).filter (fun n => β n ≠ 0)
  have hl_eq : ∑ x ∈ S_l, F (x.1 * x.2) = ∑ x ∈ S_l0, F (x.1 * x.2) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
    have h0 : β (x.1 * x.2) = 0 := by
      by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hx, hne⟩)
    exact hF0 _ h0
  have hr_eq : ∑ n ∈ (dyadic N).filter P, F n = ∑ n ∈ S_r0, F n := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
    have h0 : β n = 0 := by
      by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hn, hne⟩)
    exact hF0 _ h0
  rw [hl_eq, hr_eq]
  refine Finset.sum_nbij' (fun x => x.1 * x.2) (fun n => ⟨squarefullPart n, squarefreePart n⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxl, hne⟩ := Finset.mem_filter.mp hx
    obtain ⟨hbP, hn'⟩ := Finset.mem_sigma.mp hxl
    obtain ⟨hbB, hPb⟩ := Finset.mem_filter.mp hbP
    obtain ⟨_, hsqf, _⟩ := Finset.mem_filter.mp hbB
    obtain ⟨hn'd, hPn', _, _, _⟩ := Finset.mem_filter.mp hn'
    have hmul_dy : x.1 * x.2 ∈ dyadic N := (mul_mem_dyadic_iff hN_pos.le hsqf.1).mpr hn'd
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmul_dy, (hP_mul x.1 x.2).mpr ⟨hPb, hPn'⟩⟩, hne⟩
  · intro n hn
    obtain ⟨hnP, hne⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnd, hPn⟩ := Finset.mem_filter.mp hnP
    have hn1 : 1 ≤ n := dyadic_pos hnd
    have hmul := squarefullPart_mul_squarefreePart hn1
    have hsqf := squarefullPart_isSquarefull hn1
    have hsf := squarefreePart_squarefree hn1
    have hcop_part := squarefullPart_coprime_squarefreePart hn1
    have hcop_nϑ := hcop_β n hnd hne
    have hcop_bϑ : Nat.Coprime (squarefullPart n) ϑ.natAbs :=
      hcop_nϑ.coprime_dvd_left ⟨squarefreePart n, hmul.symm⟩
    have hcop_sϑ : Nat.Coprime (squarefreePart n) ϑ.natAbs :=
      hcop_nϑ.coprime_dvd_left ⟨squarefullPart n, by rw [mul_comm, hmul]⟩
    have hb_le_n : squarefullPart n ≤ n := Nat.le_of_dvd hn1 ⟨squarefreePart n, hmul.symm⟩
    have hn_le_fl : n ≤ ⌊N⌋₊ := Nat.le_floor (dyadic_le hN_pos.le hnd)
    have hP_both : P (squarefullPart n) ∧ P (squarefreePart n) := (hP_mul _ _).mp (hmul.symm ▸ hPn)
    have hb_mem : squarefullPart n ∈ Bset.filter P :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hsqf.1, hb_le_n.trans hn_le_fl⟩, hsqf, hcop_bϑ⟩, hP_both.1⟩
    have hs_dy : squarefreePart n ∈ dyadic (N / (squarefullPart n : ℝ)) := by
      rw [← mul_mem_dyadic_iff hN_pos.le hsqf.1, hmul]; exact hnd
    refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨hb_mem, Finset.mem_filter.mpr
      ⟨hs_dy, hP_both.2, hsf, hcop_part.symm, hcop_sϑ⟩⟩, by rwa [hmul]⟩
  · intro x hx
    obtain ⟨hxl, _⟩ := Finset.mem_filter.mp hx
    obtain ⟨hbP, hn'⟩ := Finset.mem_sigma.mp hxl
    obtain ⟨_, hsqf, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hbP).1
    obtain ⟨_, _, hsf, hcop, _⟩ := Finset.mem_filter.mp hn'
    obtain ⟨h1, h2⟩ := squarefullPart_mul_unique hsqf hsf hcop.symm
    exact Sigma.ext h1 (by simpa [h1] using h2)
  · intro n hn
    exact squarefullPart_mul_squarefreePart (dyadic_pos (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1)
  · intro _ _; rfl

private lemma sumCb_one_split_squarefull {M N A : ℝ} (hN : 1 ≤ N) (ϑ : ℤ) (lam : ℝ)
    (β ν : ℕ → ℂ) (hcop_β : ∀ n ∈ dyadic N, β n ≠ 0 → Nat.Coprime n ϑ.natAbs) :
    let Bset := (Finset.Icc 1 ⌊N⌋₊).filter (fun b => IsSquarefull b ∧ Nat.Coprime b ϑ.natAbs)
    let βb : ℕ → ℕ → ℂ := fun b n' =>
      if Squarefree n' ∧ Nat.Coprime n' b ∧ Nat.Coprime n' ϑ.natAbs then β (b * n') else 0
    sumCb 1 M N A ϑ lam β ν ≤
      6 * (Real.log N + 1) * ∑ b ∈ Bset, Real.sqrt (b : ℝ) * sumCb b M (N / (b : ℝ)) A ϑ lam (βb b) ν ∧
    ∑ b ∈ Bset, (l2Norm (dyadic (N / (b : ℝ))) (βb b)) ^ 2 ≤ (l2Norm (dyadic N) β) ^ 2 := by
  classical
  intro Bset βb
  have hN_pos : 0 < N := by linarith only [hN]
  have hfl_ge1 : 1 ≤ ⌊N⌋₊ := Nat.le_floor (by simpa using hN)
  have hfl_le : (⌊N⌋₊ : ℝ) ≤ N := Nat.floor_le hN_pos.le
  constructor
  · have hsum_inv : ∑ b ∈ Bset, (b : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 6 * (Real.log N + 1) := by
      have hsub : Bset ⊆ (Finset.Icc 1 ⌊N⌋₊).filter (fun b => IsSquarefull b) := by
        intro b hb
        obtain ⟨hI, hsq, _⟩ := Finset.mem_filter.mp hb
        exact Finset.mem_filter.mpr ⟨hI, hsq⟩
      calc
        ∑ b ∈ Bset, (b : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ ∑ b ∈ (Finset.Icc 1 ⌊N⌋₊).filter (fun b => IsSquarefull b), (b : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
        _ ≤ 6 * (Real.log (⌊N⌋₊ : ℝ) + 1) := sum_inv_sqrt_squarefull_le ⌊N⌋₊ hfl_ge1
        _ ≤ 6 * (Real.log N + 1) := by
            have hlog := Real.log_le_log (by exact_mod_cast hfl_ge1) hfl_le
            linarith only [hlog]
    have hm_split : ∀ m ∈ dyadic M,
        (∑ a ∈ dyadic A, ∑ n ∈ (dyadic N).filter (fun n => Nat.Coprime m n),
          β n * ν a *
            eC ((((ϑ * (a : ℤ) * (invVal m (1 * n) : ℤ) : ℤ) : ℝ) / ((1 * n : ℕ) : ℝ)) +
              lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * ((1 * n : ℕ) : ℝ)))) =
        ∑ b ∈ Bset, if Nat.Coprime m b then
          ∑ a ∈ dyadic A, ∑ n' ∈ (dyadic (N / (b : ℝ))).filter (fun n' => Nat.Coprime m n'),
            βb b n' * ν a *
              eC ((((ϑ * (a : ℤ) * (invVal m (b * n') : ℤ) : ℤ) : ℝ) / ((b * n' : ℕ) : ℝ)) +
                lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * ((b * n' : ℕ) : ℝ)))
        else 0 := by
      intro m _
      conv_rhs => rw [← Finset.sum_filter, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hbij := sum_squarefull_bij_gen hN ϑ (fun n => Nat.Coprime m n)
        (fun b n' => Nat.coprime_mul_iff_right) β hcop_β
        (fun n => β n * ν a *
          eC ((((ϑ * (a : ℤ) * (invVal m n : ℤ) : ℤ) : ℝ) / (n : ℝ)) +
            lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * (n : ℝ))))
        (fun n hn0 => by rw [hn0, zero_mul, zero_mul])
      symm
      calc
        ∑ b ∈ Bset.filter (fun b => Nat.Coprime m b),
            ∑ n' ∈ (dyadic (N / (b : ℝ))).filter (fun n' => Nat.Coprime m n'),
              βb b n' * ν a *
                eC ((((ϑ * (a : ℤ) * (invVal m (b * n') : ℤ) : ℤ) : ℝ) / ((b * n' : ℕ) : ℝ)) +
                  lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * ((b * n' : ℕ) : ℝ)))
          = ∑ b ∈ Bset.filter (fun b => Nat.Coprime m b),
              ∑ n' ∈ (dyadic (N / (b : ℝ))).filter (fun n' =>
                Nat.Coprime m n' ∧ Squarefree n' ∧ Nat.Coprime n' b ∧ Nat.Coprime n' ϑ.natAbs),
                β (b * n') * ν a *
                  eC ((((ϑ * (a : ℤ) * (invVal m (b * n') : ℤ) : ℤ) : ℝ) / ((b * n' : ℕ) : ℝ)) +
                    lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * ((b * n' : ℕ) : ℝ))) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              have hfilt : (dyadic (N / (b : ℝ))).filter (fun n' =>
                  Nat.Coprime m n' ∧ Squarefree n' ∧ Nat.Coprime n' b ∧ Nat.Coprime n' ϑ.natAbs) =
                  ((dyadic (N / (b : ℝ))).filter (fun n' => Nat.Coprime m n')).filter
                    (fun n' => Squarefree n' ∧ Nat.Coprime n' b ∧ Nat.Coprime n' ϑ.natAbs) := by
                ext n'; simp only [Finset.mem_filter]; tauto
              rw [hfilt, Finset.sum_filter (s := (dyadic (N / (b : ℝ))).filter (fun n' => Nat.Coprime m n'))]
              refine Finset.sum_congr rfl fun n' _ => ?_
              dsimp [βb]; split_ifs <;> simp
        _ = ∑ n ∈ (dyadic N).filter (fun n => Nat.Coprime m n),
              β n * ν a *
                eC ((((ϑ * (a : ℤ) * (invVal m n : ℤ) : ℤ) : ℝ) / (n : ℝ)) +
                  lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * (n : ℝ))) := by
              dsimp only at hbij
              convert hbij using 1
              · refine Finset.sum_congr (by ext; simp [Bset]) fun _ _ =>
                  Finset.sum_congr (by ext; simp) fun _ _ => rfl
              · refine Finset.sum_congr (by ext; simp) fun _ _ => rfl
        _ = ∑ n ∈ (dyadic N).filter (fun n => Nat.Coprime m n),
              β n * ν a *
                eC ((((ϑ * (a : ℤ) * (invVal m (1 * n) : ℤ) : ℤ) : ℝ) / ((1 * n : ℕ) : ℝ)) +
                  lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * ((1 * n : ℕ) : ℝ))) := by
              refine Finset.sum_congr rfl fun n _ => by simp only [one_mul]
    have hcs_m : ∀ m ∈ (dyadic M).filter (fun m => Nat.Coprime m 1),
        ‖∑ a ∈ dyadic A, ∑ n ∈ (dyadic N).filter (fun n => Nat.Coprime m n),
          β n * ν a *
            eC ((((ϑ * (a : ℤ) * (invVal m (1 * n) : ℤ) : ℤ) : ℝ) / ((1 * n : ℕ) : ℝ)) +
              lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * ((1 * n : ℕ) : ℝ)))‖ ^ 2 ≤
        (∑ b ∈ Bset, (b : ℝ) ^ (-(1 / 2 : ℝ))) *
          ∑ b ∈ Bset, if Nat.Coprime m b then
            Real.sqrt (b : ℝ) *
              ‖∑ a ∈ dyadic A, ∑ n' ∈ (dyadic (N / (b : ℝ))).filter (fun n' => Nat.Coprime m n'),
                βb b n' * ν a *
                  eC ((((ϑ * (a : ℤ) * (invVal m (b * n') : ℤ) : ℤ) : ℝ) / ((b * n' : ℕ) : ℝ)) +
                    lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * ((b * n' : ℕ) : ℝ)))‖ ^ 2
          else 0 := by
      intro m hm
      rw [hm_split m (Finset.mem_filter.mp hm).1]
      let g : ℕ → ℂ := fun b =>
        if Nat.Coprime m b then
          ∑ a ∈ dyadic A, ∑ n' ∈ (dyadic (N / (b : ℝ))).filter (fun n' => Nat.Coprime m n'),
            βb b n' * ν a *
              eC ((((ϑ * (a : ℤ) * (invVal m (b * n') : ℤ) : ℤ) : ℝ) / ((b * n' : ℕ) : ℝ)) +
                lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * ((b * n' : ℕ) : ℝ)))
        else 0
      have h1 : ‖∑ b ∈ Bset, g b‖ ≤ ∑ b ∈ Bset, (b : ℝ) ^ (-(1 / 4 : ℝ)) * ((b : ℝ) ^ (1 / 4 : ℝ) * ‖g b‖) := by
        refine (norm_sum_le Bset g).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun b hb => ?_
        have hb_pos : (0 : ℝ) < (b : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
        rw [← mul_assoc, ← Real.rpow_add hb_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Bset (fun b => (b : ℝ) ^ (-(1 / 4 : ℝ)))
        (fun b => (b : ℝ) ^ (1 / 4 : ℝ) * ‖g b‖)
      have hl_sq : ∑ b ∈ Bset, ((b : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = ∑ b ∈ Bset, (b : ℝ) ^ (-(1 / 2 : ℝ)) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        have hb_pos : (0 : ℝ) < (b : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le]; norm_num
      have hr_sq : ∑ b ∈ Bset, ((b : ℝ) ^ (1 / 4 : ℝ) * ‖g b‖) ^ 2 =
          ∑ b ∈ Bset, if Nat.Coprime m b then
            Real.sqrt (b : ℝ) *
              ‖∑ a ∈ dyadic A, ∑ n' ∈ (dyadic (N / (b : ℝ))).filter (fun n' => Nat.Coprime m n'),
                βb b n' * ν a *
                  eC ((((ϑ * (a : ℤ) * (invVal m (b * n') : ℤ) : ℤ) : ℝ) / ((b * n' : ℕ) : ℝ)) +
                    lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * ((b * n' : ℕ) : ℝ)))‖ ^ 2
          else 0 := by
        refine Finset.sum_congr rfl fun b hb => ?_
        have hb_pos : (0 : ℝ) < (b : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
        have hbp : ((b : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (b : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le, Real.sqrt_eq_rpow]; norm_num
        dsimp [g]
        split_ifs
        · rw [mul_pow, hbp]
        · simp
      rw [hl_sq, hr_sq] at hcs
      exact hsq.trans hcs
    have hfilt1 : (dyadic M).filter (fun m => Nat.Coprime m 1) = dyadic M := by ext m; simp
    have hswap :
        ∑ m ∈ dyadic M, ∑ b ∈ Bset,
          (if Nat.Coprime m b then
            Real.sqrt (b : ℝ) *
              ‖∑ a ∈ dyadic A, ∑ n' ∈ (dyadic (N / (b : ℝ))).filter (fun n' => Nat.Coprime m n'),
                βb b n' * ν a *
                  eC ((((ϑ * (a : ℤ) * (invVal m (b * n') : ℤ) : ℤ) : ℝ) / ((b * n' : ℕ) : ℝ)) +
                    lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * ((b * n' : ℕ) : ℝ)))‖ ^ 2
          else 0) =
        ∑ b ∈ Bset, Real.sqrt (b : ℝ) * sumCb b M (N / (b : ℝ)) A ϑ lam (βb b) ν := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_filter, sumCb, Finset.mul_sum]
    have hnn_rhs : 0 ≤ ∑ b ∈ Bset, Real.sqrt (b : ℝ) * sumCb b M (N / (b : ℝ)) A ϑ lam (βb b) ν :=
      Finset.sum_nonneg fun b _ => mul_nonneg (Real.sqrt_nonneg _) (sumCb_nonneg _ _ _ _ _ _ _ _)
    calc
      sumCb 1 M N A ϑ lam β ν
        ≤ ∑ m ∈ (dyadic M).filter (fun m => Nat.Coprime m 1),
            (∑ b ∈ Bset, (b : ℝ) ^ (-(1 / 2 : ℝ))) *
              ∑ b ∈ Bset, if Nat.Coprime m b then
                Real.sqrt (b : ℝ) *
                  ‖∑ a ∈ dyadic A, ∑ n' ∈ (dyadic (N / (b : ℝ))).filter (fun n' => Nat.Coprime m n'),
                    βb b n' * ν a *
                      eC ((((ϑ * (a : ℤ) * (invVal m (b * n') : ℤ) : ℤ) : ℝ) / ((b * n' : ℕ) : ℝ)) +
                        lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * ((b * n' : ℕ) : ℝ)))‖ ^ 2
              else 0 := Finset.sum_le_sum hcs_m
      _ = (∑ b ∈ Bset, (b : ℝ) ^ (-(1 / 2 : ℝ))) *
            ∑ b ∈ Bset, Real.sqrt (b : ℝ) * sumCb b M (N / (b : ℝ)) A ϑ lam (βb b) ν := by
          rw [← Finset.mul_sum, hfilt1, hswap]
      _ ≤ 6 * (Real.log N + 1) *
            ∑ b ∈ Bset, Real.sqrt (b : ℝ) * sumCb b M (N / (b : ℝ)) A ϑ lam (βb b) ν :=
          mul_le_mul_of_nonneg_right hsum_inv hnn_rhs
  · have hbij := sum_squarefull_bij_gen hN ϑ (fun _ => True) (fun _ _ => by simp)
      β hcop_β (fun n => ‖β n‖ ^ 2) (fun n hn0 => by rw [hn0, norm_zero, sq, mul_zero])
    simp only [Finset.filter_true, true_and] at hbij
    have heq : ∑ b ∈ Bset, (l2Norm (dyadic (N / (b : ℝ))) (βb b)) ^ 2 =
        ∑ n ∈ dyadic N, ‖β n‖ ^ 2 := by
      rw [← hbij]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [l2Norm_sq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n' _ => ?_
      dsimp [βb]; split_ifs <;> simp
    rw [heq, l2Norm_sq]

private lemma small_b_terms_bound {b M N A : ℝ} (hb : 1 ≤ b) (hM : 1 ≤ M) (hN : 1 ≤ N) (hA : 1 ≤ A)
    (hb_le : b ≤ Real.sqrt N) (hM_le : M ≤ N ^ 2) :
    Real.sqrt b *
      (A * M * (b * (N / b)) ^ (1 / 2 : ℝ) +
       b ^ (3 / 4 : ℝ) * A * M ^ (1 / 2 : ℝ) * (N / b) ^ (5 / 4 : ℝ) +
       A * M ^ (6 / 5 : ℝ) * (N / b) ^ (1 / 10 : ℝ) / b ^ (2 / 5 : ℝ) +
       b ^ (1 / 5 : ℝ) * A ^ (2 / 5 : ℝ) * M ^ (6 / 5 : ℝ) * (N / b) ^ (7 / 10 : ℝ) +
       A ^ (7 / 10 : ℝ) * b ^ (1 / 2 : ℝ) * M ^ (3 / 5 : ℝ) * (N / b) ^ (13 / 10 : ℝ) +
       b ^ (1 / 2 : ℝ) * A * (N / b) ^ (7 / 4 : ℝ)) ≤
    3 * (A * M * N ^ (3 / 4 : ℝ) + A * N ^ (7 / 4 : ℝ) +
         A ^ (2 / 5 : ℝ) * M ^ (6 / 5 : ℝ) * N ^ (7 / 10 : ℝ) +
         A ^ (7 / 10 : ℝ) * M ^ (3 / 5 : ℝ) * N ^ (13 / 10 : ℝ)) := by
  have hb_pos : 0 < b := by linarith only [hb]
  have hM_pos : 0 < M := by linarith only [hM]
  have hN_pos : 0 < N := by linarith only [hN]
  have hsb : Real.sqrt b = b ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow b
  have hb12_le : b ^ (1 / 2 : ℝ) ≤ N ^ (1 / 4 : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hb_le
    simp_rw [Real.sqrt_eq_rpow] at h1
    rw [← Real.rpow_mul hN_pos.le, show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num] at h1
    exact h1
  have ht1 : b ^ (1 / 2 : ℝ) * (A * M * (b * (N / b)) ^ (1 / 2 : ℝ)) ≤ A * M * N ^ (3 / 4 : ℝ) := by
    rw [mul_div_cancel₀ _ hb_pos.ne']
    calc
      b ^ (1 / 2 : ℝ) * (A * M * N ^ (1 / 2 : ℝ))
        = A * M * (b ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ)) := by ring
      _ ≤ A * M * (N ^ (1 / 4 : ℝ) * N ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb12_le (by positivity)) (by positivity)
      _ = A * M * N ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
  have ht2 : b ^ (1 / 2 : ℝ) * (b ^ (3 / 4 : ℝ) * A * M ^ (1 / 2 : ℝ) * (N / b) ^ (5 / 4 : ℝ)) ≤
      A * M * N ^ (3 / 4 : ℝ) + A * N ^ (7 / 4 : ℝ) := by
    rw [Real.div_rpow hN_pos.le hb_pos.le]
    have hb54 : b ^ (1 / 2 : ℝ) * b ^ (3 / 4 : ℝ) = b ^ (5 / 4 : ℝ) := by
      rw [← Real.rpow_add hb_pos]; norm_num
    have heq : b ^ (1 / 2 : ℝ) * (b ^ (3 / 4 : ℝ) * A * M ^ (1 / 2 : ℝ) * (N ^ (5 / 4 : ℝ) / b ^ (5 / 4 : ℝ))) =
        A * M ^ (1 / 2 : ℝ) * N ^ (5 / 4 : ℝ) := by
      have hne : (b ^ (5 / 4 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hb_pos _).ne'
      calc _ = (b ^ (1 / 2 : ℝ) * b ^ (3 / 4 : ℝ)) / b ^ (5 / 4 : ℝ) * (A * M ^ (1 / 2 : ℝ) * N ^ (5 / 4 : ℝ)) := by ring
        _ = A * M ^ (1 / 2 : ℝ) * N ^ (5 / 4 : ℝ) := by rw [hb54, div_self hne, one_mul]
    rw [heq]
    have hamgm : M ^ (1 / 2 : ℝ) * N ^ (5 / 4 : ℝ) ≤ M * N ^ (3 / 4 : ℝ) + N ^ (7 / 4 : ℝ) := by
      have hsq : (M ^ (1 / 2 : ℝ) * N ^ (3 / 8 : ℝ) - N ^ (7 / 8 : ℝ)) ^ 2 ≥ 0 := sq_nonneg _
      have hm1 : (M ^ (1 / 2 : ℝ)) ^ 2 = M := by rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]; norm_num
      have hn1 : (N ^ (3 / 8 : ℝ)) ^ 2 = N ^ (3 / 4 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
      have hn2 : (N ^ (7 / 8 : ℝ)) ^ 2 = N ^ (7 / 4 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
      have hn3 : N ^ (3 / 8 : ℝ) * N ^ (7 / 8 : ℝ) = N ^ (5 / 4 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
      have hmul : (M ^ (1 / 2 : ℝ) * N ^ (3 / 8 : ℝ) - N ^ (7 / 8 : ℝ)) ^ 2 =
          M * N ^ (3 / 4 : ℝ) + N ^ (7 / 4 : ℝ) - 2 * (M ^ (1 / 2 : ℝ) * N ^ (5 / 4 : ℝ)) := by
        calc (M ^ (1 / 2 : ℝ) * N ^ (3 / 8 : ℝ) - N ^ (7 / 8 : ℝ)) ^ 2
            = (M ^ (1 / 2 : ℝ)) ^ 2 * (N ^ (3 / 8 : ℝ)) ^ 2 + (N ^ (7 / 8 : ℝ)) ^ 2 -
                2 * (M ^ (1 / 2 : ℝ) * (N ^ (3 / 8 : ℝ) * N ^ (7 / 8 : ℝ))) := by ring
          _ = M * N ^ (3 / 4 : ℝ) + N ^ (7 / 4 : ℝ) - 2 * (M ^ (1 / 2 : ℝ) * N ^ (5 / 4 : ℝ)) := by
              rw [hm1, hn1, hn2, hn3]
      have hnn : 0 ≤ M ^ (1 / 2 : ℝ) * N ^ (5 / 4 : ℝ) := by positivity
      linarith only [hsq, hmul, hnn]
    have hA_nn : 0 ≤ A := by linarith only [hA]
    nlinarith only [hamgm, hA_nn]
  have ht3 : b ^ (1 / 2 : ℝ) * (A * M ^ (6 / 5 : ℝ) * (N / b) ^ (1 / 10 : ℝ) / b ^ (2 / 5 : ℝ)) ≤
      A * M * N ^ (3 / 4 : ℝ) := by
    rw [Real.div_rpow hN_pos.le hb_pos.le]
    have hb12 : b ^ (1 / 10 : ℝ) * b ^ (2 / 5 : ℝ) = b ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hb_pos]; norm_num
    have heq : b ^ (1 / 2 : ℝ) * (A * M ^ (6 / 5 : ℝ) * (N ^ (1 / 10 : ℝ) / b ^ (1 / 10 : ℝ)) / b ^ (2 / 5 : ℝ)) =
        A * M ^ (6 / 5 : ℝ) * N ^ (1 / 10 : ℝ) := by
      have hne : (b ^ (1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hb_pos _).ne'
      calc _ = b ^ (1 / 2 : ℝ) / (b ^ (1 / 10 : ℝ) * b ^ (2 / 5 : ℝ)) * (A * M ^ (6 / 5 : ℝ) * N ^ (1 / 10 : ℝ)) := by ring
        _ = A * M ^ (6 / 5 : ℝ) * N ^ (1 / 10 : ℝ) := by rw [hb12, div_self hne, one_mul]
    rw [heq]
    have hM15 : M ^ (1 / 5 : ℝ) ≤ N ^ (2 / 5 : ℝ) := by
      calc M ^ (1 / 5 : ℝ) ≤ (N ^ 2) ^ (1 / 5 : ℝ) := Real.rpow_le_rpow hM_pos.le hM_le (by norm_num)
        _ = N ^ (2 / 5 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
    have hM65 : M ^ (6 / 5 : ℝ) = M * M ^ (1 / 5 : ℝ) := by
      rw [show (6 / 5 : ℝ) = 1 + 1 / 5 by norm_num, Real.rpow_add hM_pos, Real.rpow_one]
    rw [hM65]
    calc
      A * (M * M ^ (1 / 5 : ℝ)) * N ^ (1 / 10 : ℝ)
        = A * M * (M ^ (1 / 5 : ℝ) * N ^ (1 / 10 : ℝ)) := by ring
      _ ≤ A * M * (N ^ (2 / 5 : ℝ) * N ^ (1 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM15 (by positivity)) (by positivity)
      _ = A * M * N ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
      _ ≤ A * M * N ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN (by norm_num)) (by positivity)
  have ht4 : b ^ (1 / 2 : ℝ) * (b ^ (1 / 5 : ℝ) * A ^ (2 / 5 : ℝ) * M ^ (6 / 5 : ℝ) * (N / b) ^ (7 / 10 : ℝ)) =
      A ^ (2 / 5 : ℝ) * M ^ (6 / 5 : ℝ) * N ^ (7 / 10 : ℝ) := by
    rw [Real.div_rpow hN_pos.le hb_pos.le]
    have hb7 : b ^ (1 / 2 : ℝ) * b ^ (1 / 5 : ℝ) = b ^ (7 / 10 : ℝ) := by
      rw [← Real.rpow_add hb_pos]; norm_num
    have hne : (b ^ (7 / 10 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hb_pos _).ne'
    calc _ = (b ^ (1 / 2 : ℝ) * b ^ (1 / 5 : ℝ)) / b ^ (7 / 10 : ℝ) *
              (A ^ (2 / 5 : ℝ) * M ^ (6 / 5 : ℝ) * N ^ (7 / 10 : ℝ)) := by ring
      _ = A ^ (2 / 5 : ℝ) * M ^ (6 / 5 : ℝ) * N ^ (7 / 10 : ℝ) := by rw [hb7, div_self hne, one_mul]
  have ht5 : b ^ (1 / 2 : ℝ) * (A ^ (7 / 10 : ℝ) * b ^ (1 / 2 : ℝ) * M ^ (3 / 5 : ℝ) * (N / b) ^ (13 / 10 : ℝ)) ≤
      A ^ (7 / 10 : ℝ) * M ^ (3 / 5 : ℝ) * N ^ (13 / 10 : ℝ) := by
    rw [Real.div_rpow hN_pos.le hb_pos.le]
    have hb1 : b ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) = b := by rw [← Real.rpow_add hb_pos]; norm_num
    have hb_le13 : b ≤ b ^ (13 / 10 : ℝ) := by
      calc b = b ^ (1 : ℝ) := (Real.rpow_one b).symm
        _ ≤ b ^ (13 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
    have hdiv_le : b / b ^ (13 / 10 : ℝ) ≤ 1 := (div_le_one (Real.rpow_pos_of_pos hb_pos _)).mpr hb_le13
    calc
      b ^ (1 / 2 : ℝ) * (A ^ (7 / 10 : ℝ) * b ^ (1 / 2 : ℝ) * M ^ (3 / 5 : ℝ) * (N ^ (13 / 10 : ℝ) / b ^ (13 / 10 : ℝ)))
        = ((b ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) / b ^ (13 / 10 : ℝ)) *
            (A ^ (7 / 10 : ℝ) * M ^ (3 / 5 : ℝ) * N ^ (13 / 10 : ℝ)) := by ring
      _ = (b / b ^ (13 / 10 : ℝ)) * (A ^ (7 / 10 : ℝ) * M ^ (3 / 5 : ℝ) * N ^ (13 / 10 : ℝ)) := by rw [hb1]
      _ ≤ 1 * (A ^ (7 / 10 : ℝ) * M ^ (3 / 5 : ℝ) * N ^ (13 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_right hdiv_le (by positivity)
      _ = A ^ (7 / 10 : ℝ) * M ^ (3 / 5 : ℝ) * N ^ (13 / 10 : ℝ) := one_mul _
  have ht6 : b ^ (1 / 2 : ℝ) * (b ^ (1 / 2 : ℝ) * A * (N / b) ^ (7 / 4 : ℝ)) ≤ A * N ^ (7 / 4 : ℝ) := by
    rw [Real.div_rpow hN_pos.le hb_pos.le]
    have hb1 : b ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) = b := by rw [← Real.rpow_add hb_pos]; norm_num
    have hb_le74 : b ≤ b ^ (7 / 4 : ℝ) := by
      calc b = b ^ (1 : ℝ) := (Real.rpow_one b).symm
        _ ≤ b ^ (7 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
    have hdiv_le : b / b ^ (7 / 4 : ℝ) ≤ 1 := (div_le_one (Real.rpow_pos_of_pos hb_pos _)).mpr hb_le74
    calc
      b ^ (1 / 2 : ℝ) * (b ^ (1 / 2 : ℝ) * A * (N ^ (7 / 4 : ℝ) / b ^ (7 / 4 : ℝ)))
        = ((b ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) / b ^ (7 / 4 : ℝ)) * (A * N ^ (7 / 4 : ℝ)) := by ring
      _ = (b / b ^ (7 / 4 : ℝ)) * (A * N ^ (7 / 4 : ℝ)) := by rw [hb1]
      _ ≤ 1 * (A * N ^ (7 / 4 : ℝ)) := mul_le_mul_of_nonneg_right hdiv_le (by positivity)
      _ = A * N ^ (7 / 4 : ℝ) := one_mul _
  rw [hsb]
  have hnn1 : 0 ≤ A * N ^ (7 / 4 : ℝ) := by positivity
  have hnn2 : 0 ≤ A ^ (2 / 5 : ℝ) * M ^ (6 / 5 : ℝ) * N ^ (7 / 10 : ℝ) := by positivity
  have hnn3 : 0 ≤ A ^ (7 / 10 : ℝ) * M ^ (3 / 5 : ℝ) * N ^ (13 / 10 : ℝ) := by positivity
  have hdist : b ^ (1 / 2 : ℝ) *
      (A * M * (b * (N / b)) ^ (1 / 2 : ℝ) +
       b ^ (3 / 4 : ℝ) * A * M ^ (1 / 2 : ℝ) * (N / b) ^ (5 / 4 : ℝ) +
       A * M ^ (6 / 5 : ℝ) * (N / b) ^ (1 / 10 : ℝ) / b ^ (2 / 5 : ℝ) +
       b ^ (1 / 5 : ℝ) * A ^ (2 / 5 : ℝ) * M ^ (6 / 5 : ℝ) * (N / b) ^ (7 / 10 : ℝ) +
       A ^ (7 / 10 : ℝ) * b ^ (1 / 2 : ℝ) * M ^ (3 / 5 : ℝ) * (N / b) ^ (13 / 10 : ℝ) +
       b ^ (1 / 2 : ℝ) * A * (N / b) ^ (7 / 4 : ℝ)) =
      b ^ (1 / 2 : ℝ) * (A * M * (b * (N / b)) ^ (1 / 2 : ℝ)) +
      b ^ (1 / 2 : ℝ) * (b ^ (3 / 4 : ℝ) * A * M ^ (1 / 2 : ℝ) * (N / b) ^ (5 / 4 : ℝ)) +
      b ^ (1 / 2 : ℝ) * (A * M ^ (6 / 5 : ℝ) * (N / b) ^ (1 / 10 : ℝ) / b ^ (2 / 5 : ℝ)) +
      b ^ (1 / 2 : ℝ) * (b ^ (1 / 5 : ℝ) * A ^ (2 / 5 : ℝ) * M ^ (6 / 5 : ℝ) * (N / b) ^ (7 / 10 : ℝ)) +
      b ^ (1 / 2 : ℝ) * (A ^ (7 / 10 : ℝ) * b ^ (1 / 2 : ℝ) * M ^ (3 / 5 : ℝ) * (N / b) ^ (13 / 10 : ℝ)) +
      b ^ (1 / 2 : ℝ) * (b ^ (1 / 2 : ℝ) * A * (N / b) ^ (7 / 4 : ℝ)) := by ring
  linarith only [hdist, ht1, ht2, ht3, ht4, ht5, ht6, hnn1, hnn2, hnn3]

theorem sumCb_one_bound (hOb : OffDiagBoundProp) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (M N A : ℝ) (ϑ : ℤ) (lam : ℝ) (β ν : ℕ → ℂ),
      1 ≤ M → 1 ≤ N → 1 ≤ A → ϑ ≠ 0 → |lam| ≤ 1 →
      (∀ n ∈ dyadic N, β n ≠ 0 → Nat.Coprime n ϑ.natAbs) →
      sumCb 1 M N A ϑ lam β ν ≤
        C * ((((Int.natAbs ϑ : ℝ) + A * M * N) * (M + N)) ^ ε) *
          (1 + ((Int.natAbs ϑ : ℝ) * A) / (M * N)) *
          (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 *
          (A * M * N ^ (3 / 4 : ℝ) + A * N ^ (7 / 4 : ℝ) +
           A ^ (2 / 5 : ℝ) * M ^ (6 / 5 : ℝ) * N ^ (7 / 10 : ℝ) +
           A ^ (7 / 10 : ℝ) * M ^ (3 / 5 : ℝ) * N ^ (13 / 10 : ℝ)) := by
  obtain ⟨C_lm, hClm_pos, hLM⟩ := sumCb_one_largeM_bound ε hε
  obtain ⟨C_sq, hCsq_pos, hSq⟩ := sumCb_sqfree_bound hOb (ε / 4) (by positivity)
  set K_log : ℝ := 6 * (2 / ε + 1)
  set C_all : ℝ := max C_lm (K_log * (3 * C_sq + 1))
  refine ⟨C_all, by positivity, ?_⟩
  intro M N A ϑ lam β ν hM hN hA hϑ hlam hcop_β
  have hM_pos : 0 < M := by linarith only [hM]
  have hN_pos : 0 < N := by linarith only [hN]
  have hA_pos : 0 < A := by linarith only [hA]
  have hϑ_R : (1 : ℝ) ≤ (ϑ.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hϑ
  set Base : ℝ := ((Int.natAbs ϑ : ℝ) + A * M * N) * (M + N)
  have hBase_ge4 : 4 ≤ Base := by
    dsimp [Base]
    have h1 : 1 ≤ A * M * N := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA hM) hN
    nlinarith only [hϑ_R, h1, hM, hN]
  have hBase_pos : 0 < Base := by linarith only [hBase_ge4]
  set F_ϑ : ℝ := 1 + ((Int.natAbs ϑ : ℝ) * A) / (M * N)
  have hF_ge1 : 1 ≤ F_ϑ := by
    dsimp [F_ϑ]; linarith [show (0 : ℝ) ≤ ((Int.natAbs ϑ : ℝ) * A) / (M * N) by positivity]
  set Main4 : ℝ := A * M * N ^ (3 / 4 : ℝ) + A * N ^ (7 / 4 : ℝ) +
    A ^ (2 / 5 : ℝ) * M ^ (6 / 5 : ℝ) * N ^ (7 / 10 : ℝ) +
    A ^ (7 / 10 : ℝ) * M ^ (3 / 5 : ℝ) * N ^ (13 / 10 : ℝ)
  have hMain4_nn : 0 ≤ Main4 := by dsimp [Main4]; positivity
  by_cases hbig : N ^ 2 ≤ M
  · have hlm := hLM M N A ϑ lam β ν hM hN hA hϑ hlam hbig hcop_β
    have hMN_le_Base : M * N ≤ Base := by
      dsimp [Base]
      have h1 : M * N ≤ A * M * N := by
        have := mul_le_mul_of_nonneg_right hA (mul_nonneg hM_pos.le hN_pos.le)
        linarith only [this]
      have h2 : M * N ≤ (ϑ.natAbs : ℝ) + A * M * N := by linarith only [h1, hϑ_R]
      have h3 : 2 ≤ M + N := by linarith only [hM, hN]
      calc M * N = (M * N) * 1 := (mul_one _).symm
        _ ≤ ((ϑ.natAbs : ℝ) + A * M * N) * (M + N) :=
            mul_le_mul h2 (by linarith only [h3]) zero_le_one (by positivity)
    have hpow : (M * N) ^ ε ≤ Base ^ ε := Real.rpow_le_rpow (by positivity) hMN_le_Base hε.le
    have hAM_le : A * M ≤ Main4 := by
      have hN34 : 1 ≤ N ^ (3 / 4 : ℝ) := Real.one_le_rpow hN (by norm_num)
      have h1 : A * M ≤ A * M * N ^ (3 / 4 : ℝ) := by
        have hAM_nn : 0 ≤ A * M := mul_nonneg hA_pos.le hM_pos.le
        nlinarith only [hN34, hAM_nn]
      have p2 : 0 ≤ A * N ^ (7 / 4 : ℝ) := by positivity
      have p3 : 0 ≤ A ^ (2 / 5 : ℝ) * M ^ (6 / 5 : ℝ) * N ^ (7 / 10 : ℝ) := by positivity
      have p4 : 0 ≤ A ^ (7 / 10 : ℝ) * M ^ (3 / 5 : ℝ) * N ^ (13 / 10 : ℝ) := by positivity
      dsimp [Main4]; linarith only [h1, p2, p3, p4]
    have hClm_le : C_lm ≤ C_all := le_max_left _ _
    have h1 : C_lm * (M * N) ^ ε * F_ϑ * (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 * A * M =
        (C_lm * (M * N) ^ ε) * (F_ϑ * (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2) * (A * M) := by ring
    have h2 : C_all * Base ^ ε * F_ϑ * (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 * Main4 =
        (C_all * Base ^ ε) * (F_ϑ * (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2) * Main4 := by ring
    rw [h1] at hlm
    rw [h2]
    refine hlm.trans ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul hClm_le hpow (by positivity) (by positivity))
        (by dsimp [F_ϑ]; positivity))
      hAM_le (by positivity) (by dsimp [F_ϑ]; positivity)
  · push Not at hbig
    obtain ⟨hsplit, hl2_sum⟩ := sumCb_one_split_squarefull (M := M) (A := A) hN ϑ lam β ν hcop_β
    set Bset := (Finset.Icc 1 ⌊N⌋₊).filter (fun b => IsSquarefull b ∧ Nat.Coprime b ϑ.natAbs)
    let βb : ℕ → ℕ → ℂ := fun b n' =>
      if Squarefree n' ∧ Nat.Coprime n' b ∧ Nat.Coprime n' ϑ.natAbs then β (b * n') else 0
    have hZ_le_Base2 : 2 * M * N * A * (ϑ.natAbs : ℝ) ≤ Base ^ 2 := by
      dsimp [Base]
      have hAMN_le : A * M * N ≤ (ϑ.natAbs : ℝ) + A * M * N := by linarith only [hϑ_R]
      have hϑ_le : (ϑ.natAbs : ℝ) ≤ (ϑ.natAbs : ℝ) + A * M * N := by
        have hAMN_nn : 0 ≤ A * M * N := by positivity
        linarith only [hAMN_nn]
      have hMN2 : 2 ≤ M + N := by linarith only [hM, hN]
      have h1 : 2 * (A * M * N) * (ϑ.natAbs : ℝ) ≤
          ((ϑ.natAbs : ℝ) + A * M * N) * ((ϑ.natAbs : ℝ) + A * M * N) * ((M + N) * (M + N)) := by
        have hsq : (A * M * N) * (ϑ.natAbs : ℝ) ≤ ((ϑ.natAbs : ℝ) + A * M * N) * ((ϑ.natAbs : ℝ) + A * M * N) :=
          mul_le_mul hAMN_le hϑ_le (by positivity) (by positivity)
        have h4 : (2 : ℝ) ≤ (M + N) * (M + N) := by nlinarith only [hMN2]
        nlinarith only [hsq, h4, show (0 : ℝ) ≤ (A * M * N) * (ϑ.natAbs : ℝ) by positivity]
      linarith only [h1]
    have hZ_pow : (2 * M * N * A * (ϑ.natAbs : ℝ)) ^ (ε / 4) ≤ Base ^ (ε / 2) := by
      calc (2 * M * N * A * (ϑ.natAbs : ℝ)) ^ (ε / 4)
          ≤ (Base ^ 2) ^ (ε / 4) := Real.rpow_le_rpow (by positivity) hZ_le_Base2 (by positivity)
        _ = Base ^ (ε / 2) := by
            rw [← Real.rpow_natCast Base 2, ← Real.rpow_mul hBase_pos.le]
            congr 1; push_cast; ring
    have hlogN_le : 6 * (Real.log N + 1) ≤ K_log * Base ^ (ε / 2) := by
      have hN_le_Base : N ≤ Base := by
        dsimp [Base]
        have h1 : 1 ≤ (ϑ.natAbs : ℝ) + A * M * N := by
          linarith only [hϑ_R, show (0 : ℝ) ≤ A * M * N by positivity]
        nlinarith only [h1, hM, hN]
      have hlog1 : Real.log N ≤ Real.log Base := Real.log_le_log hN_pos hN_le_Base
      have hlog2 := real_log_le_rpow_div (x := Base) (s := ε / 2) (by linarith only [hBase_ge4]) (by positivity)
      have hB_ge1 : 1 ≤ Base ^ (ε / 2) := Real.one_le_rpow (by linarith only [hBase_ge4]) (by positivity)
      have hdiv_eq : Base ^ (ε / 2) / (ε / 2) = (2 / ε) * Base ^ (ε / 2) := by field_simp [hε.ne']
      dsimp [K_log]
      nlinarith only [hlog1, hlog2, hB_ge1, hdiv_eq]
    have hb_term : ∀ b ∈ Bset,
        Real.sqrt (b : ℝ) * sumCb b M (N / (b : ℝ)) A ϑ lam (βb b) ν ≤
        (3 * C_sq + 1) * Base ^ (ε / 2) * F_ϑ *
          (l2Norm (dyadic (N / (b : ℝ))) (βb b)) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 * Main4 := by
      intro b hb_mem
      obtain ⟨hbI, _, hcop_bϑ⟩ := Finset.mem_filter.mp hb_mem
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hbI).1
      have hb_R : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
      have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith only [hb_R]
      by_cases hbsm : (b : ℝ) ≤ Real.sqrt N
      · have hNb_ge1 : 1 ≤ N / (b : ℝ) := by
          rw [one_le_div hb_pos]
          have hsqN : Real.sqrt N ≤ N := by
            rw [Real.sqrt_le_left hN_pos.le]; nlinarith only [hN]
          exact hbsm.trans hsqN
        have hsupp_b : IsSquarefreeSupport b ϑ (βb b) := by
          intro n' hne
          dsimp [βb] at hne
          by_contra hnot
          exact hne (ite_eq_right_iff.mpr (fun h => absurd h hnot))
        have hsq := hSq b M (N / (b : ℝ)) A ϑ lam (βb b) ν hb1 hM hNb_ge1 hA hϑ hlam hcop_bϑ hsupp_b
        have hZ_eq : 2 * (b : ℝ) * M * (N / (b : ℝ)) * A * (ϑ.natAbs : ℝ) =
            2 * M * N * A * (ϑ.natAbs : ℝ) := by field_simp [hb_pos.ne']
        have hF_eq : 1 + ((Int.natAbs ϑ : ℝ) * A) / ((b : ℝ) * M * (N / (b : ℝ))) = F_ϑ := by
          dsimp [F_ϑ]; congr 1; field_simp [hb_pos.ne', hM_pos.ne', hN_pos.ne']
        rw [hZ_eq, hF_eq] at hsq
        have hsm := small_b_terms_bound hb_R hM hN hA hbsm hbig.le
        have hmul := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg (b : ℝ))
        have hCsq_le : 3 * C_sq ≤ 3 * C_sq + 1 := by linarith
        calc
          Real.sqrt (b : ℝ) * sumCb b M (N / (b : ℝ)) A ϑ lam (βb b) ν
            ≤ (C_sq * ((2 * M * N * A * (ϑ.natAbs : ℝ)) ^ (ε / 4)) * F_ϑ *
                (l2Norm (dyadic (N / (b : ℝ))) (βb b)) ^ 2 * (l2Norm (dyadic A) ν) ^ 2) *
                (Real.sqrt (b : ℝ) *
                  (A * M * ((b : ℝ) * (N / (b : ℝ))) ^ (1 / 2 : ℝ) +
                   (b : ℝ) ^ (3 / 4 : ℝ) * A * M ^ (1 / 2 : ℝ) * (N / (b : ℝ)) ^ (5 / 4 : ℝ) +
                   A * M ^ (6 / 5 : ℝ) * (N / (b : ℝ)) ^ (1 / 10 : ℝ) / (b : ℝ) ^ (2 / 5 : ℝ) +
                   (b : ℝ) ^ (1 / 5 : ℝ) * A ^ (2 / 5 : ℝ) * M ^ (6 / 5 : ℝ) * (N / (b : ℝ)) ^ (7 / 10 : ℝ) +
                   A ^ (7 / 10 : ℝ) * (b : ℝ) ^ (1 / 2 : ℝ) * M ^ (3 / 5 : ℝ) * (N / (b : ℝ)) ^ (13 / 10 : ℝ) +
                   (b : ℝ) ^ (1 / 2 : ℝ) * A * (N / (b : ℝ)) ^ (7 / 4 : ℝ))) := by
                linarith only [hmul]
          _ ≤ (C_sq * Base ^ (ε / 2) * F_ϑ *
                (l2Norm (dyadic (N / (b : ℝ))) (βb b)) ^ 2 * (l2Norm (dyadic A) ν) ^ 2) * (3 * Main4) := by
              refine mul_le_mul ?_ hsm (by positivity) (by dsimp [F_ϑ]; positivity)
              have h1 : C_sq * ((2 * M * N * A * (ϑ.natAbs : ℝ)) ^ (ε / 4)) ≤ C_sq * Base ^ (ε / 2) :=
                mul_le_mul_of_nonneg_left hZ_pow hCsq_pos.le
              have h2 : 0 ≤ F_ϑ * (l2Norm (dyadic (N / (b : ℝ))) (βb b)) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 := by
                dsimp [F_ϑ]; positivity
              nlinarith only [h1, h2]
          _ = (3 * C_sq) * (Base ^ (ε / 2) * F_ϑ *
                (l2Norm (dyadic (N / (b : ℝ))) (βb b)) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 * Main4) := by ring
          _ ≤ (3 * C_sq + 1) * (Base ^ (ε / 2) * F_ϑ *
                (l2Norm (dyadic (N / (b : ℝ))) (βb b)) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 * Main4) :=
              mul_le_mul_of_nonneg_right hCsq_le (by dsimp [F_ϑ]; positivity)
          _ = _ := by ring
      · push Not at hbsm
        have htriv := trivial_sumCb_bound (b := b) hM_pos.le (by positivity : 0 ≤ N / (b : ℝ)) hA_pos.le
          ϑ lam (βb b) ν
        have hsb_gt : N ^ (1 / 4 : ℝ) ≤ Real.sqrt (b : ℝ) := by
          have h1 := Real.sqrt_le_sqrt hbsm.le
          rw [Real.sqrt_eq_rpow (Real.sqrt N), Real.sqrt_eq_rpow N, ← Real.rpow_mul hN_pos.le,
            show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num] at h1
          exact h1
        have hN_div : Real.sqrt (b : ℝ) * (M * A * (N / (b : ℝ))) ≤ A * M * N ^ (3 / 4 : ℝ) := by
          have hsqb : Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ) = (b : ℝ) := Real.mul_self_sqrt hb_pos.le
          have hs_pos : 0 < Real.sqrt (b : ℝ) := Real.sqrt_pos.mpr hb_pos
          have heq : Real.sqrt (b : ℝ) * (M * A * (N / (b : ℝ))) = A * M * (N / Real.sqrt (b : ℝ)) := by
            field_simp [hb_pos.ne', hs_pos.ne']
            rw [sq, hsqb]
          rw [heq]
          have hdiv : N / Real.sqrt (b : ℝ) ≤ N / N ^ (1 / 4 : ℝ) :=
            div_le_div_of_nonneg_left hN_pos.le (by positivity) hsb_gt
          have hN34 : N / N ^ (1 / 4 : ℝ) = N ^ (3 / 4 : ℝ) := by
            rw [div_eq_iff (Real.rpow_pos_of_pos hN_pos _).ne', ← Real.rpow_add hN_pos]
            norm_num
          rw [hN34] at hdiv
          exact mul_le_mul_of_nonneg_left hdiv (by positivity)
        have hAMN_le : A * M * N ^ (3 / 4 : ℝ) ≤ Main4 := by
          have p2 : 0 ≤ A * N ^ (7 / 4 : ℝ) := by positivity
          have p3 : 0 ≤ A ^ (2 / 5 : ℝ) * M ^ (6 / 5 : ℝ) * N ^ (7 / 10 : ℝ) := by positivity
          have p4 : 0 ≤ A ^ (7 / 10 : ℝ) * M ^ (3 / 5 : ℝ) * N ^ (13 / 10 : ℝ) := by positivity
          dsimp [Main4]; linarith only [p2, p3, p4]
        have hcoef_ge1 : 1 ≤ (3 * C_sq + 1) * Base ^ (ε / 2) * F_ϑ := by
          have h1 : 1 ≤ 3 * C_sq + 1 := by linarith only [hCsq_pos]
          have h2 : 1 ≤ Base ^ (ε / 2) := Real.one_le_rpow (by linarith only [hBase_ge4]) (by positivity)
          exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) hF_ge1
        have hmul := mul_le_mul_of_nonneg_left htriv (Real.sqrt_nonneg (b : ℝ))
        calc
          Real.sqrt (b : ℝ) * sumCb b M (N / (b : ℝ)) A ϑ lam (βb b) ν
            ≤ (Real.sqrt (b : ℝ) * (M * A * (N / (b : ℝ)))) *
                ((l2Norm (dyadic (N / (b : ℝ))) (βb b)) ^ 2 * (l2Norm (dyadic A) ν) ^ 2) := by
                linarith only [hmul]
          _ ≤ Main4 * ((l2Norm (dyadic (N / (b : ℝ))) (βb b)) ^ 2 * (l2Norm (dyadic A) ν) ^ 2) :=
              mul_le_mul_of_nonneg_right (hN_div.trans hAMN_le) (by positivity)
          _ ≤ ((3 * C_sq + 1) * Base ^ (ε / 2) * F_ϑ) *
                (Main4 * ((l2Norm (dyadic (N / (b : ℝ))) (βb b)) ^ 2 * (l2Norm (dyadic A) ν) ^ 2)) := by
              have hnn : 0 ≤ Main4 * ((l2Norm (dyadic (N / (b : ℝ))) (βb b)) ^ 2 * (l2Norm (dyadic A) ν) ^ 2) := by
                positivity
              nlinarith only [hcoef_ge1, hnn]
          _ = _ := by ring
    have hsum_b :
        ∑ b ∈ Bset, Real.sqrt (b : ℝ) * sumCb b M (N / (b : ℝ)) A ϑ lam (βb b) ν ≤
        (3 * C_sq + 1) * Base ^ (ε / 2) * F_ϑ * (l2Norm (dyadic N) β) ^ 2 *
          (l2Norm (dyadic A) ν) ^ 2 * Main4 := by
      calc
        ∑ b ∈ Bset, Real.sqrt (b : ℝ) * sumCb b M (N / (b : ℝ)) A ϑ lam (βb b) ν
          ≤ ∑ b ∈ Bset, ((3 * C_sq + 1) * Base ^ (ε / 2) * F_ϑ * (l2Norm (dyadic A) ν) ^ 2 * Main4) *
              (l2Norm (dyadic (N / (b : ℝ))) (βb b)) ^ 2 := by
            refine Finset.sum_le_sum fun b hb => ?_
            have := hb_term b hb
            linarith only [this]
        _ = ((3 * C_sq + 1) * Base ^ (ε / 2) * F_ϑ * (l2Norm (dyadic A) ν) ^ 2 * Main4) *
              ∑ b ∈ Bset, (l2Norm (dyadic (N / (b : ℝ))) (βb b)) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ ((3 * C_sq + 1) * Base ^ (ε / 2) * F_ϑ * (l2Norm (dyadic A) ν) ^ 2 * Main4) *
              (l2Norm (dyadic N) β) ^ 2 :=
            mul_le_mul_of_nonneg_left hl2_sum (by dsimp [F_ϑ]; positivity)
        _ = _ := by ring
    have hB_pow : Base ^ (ε / 2) * Base ^ (ε / 2) = Base ^ ε := by
      rw [← Real.rpow_add hBase_pos, add_halves]
    have hC_le : K_log * (3 * C_sq + 1) ≤ C_all := le_max_right _ _
    have hsum_nn : 0 ≤ ∑ b ∈ Bset, Real.sqrt (b : ℝ) * sumCb b M (N / (b : ℝ)) A ϑ lam (βb b) ν :=
      Finset.sum_nonneg fun b _ => mul_nonneg (Real.sqrt_nonneg _) (sumCb_nonneg _ _ _ _ _ _ _ _)
    calc
      sumCb 1 M N A ϑ lam β ν
        ≤ 6 * (Real.log N + 1) *
            ∑ b ∈ Bset, Real.sqrt (b : ℝ) * sumCb b M (N / (b : ℝ)) A ϑ lam (βb b) ν := hsplit
      _ ≤ (K_log * Base ^ (ε / 2)) *
            ((3 * C_sq + 1) * Base ^ (ε / 2) * F_ϑ * (l2Norm (dyadic N) β) ^ 2 *
              (l2Norm (dyadic A) ν) ^ 2 * Main4) :=
          mul_le_mul hlogN_le hsum_b hsum_nn (by positivity)
      _ = (K_log * (3 * C_sq + 1)) * ((Base ^ (ε / 2) * Base ^ (ε / 2)) * F_ϑ *
            (l2Norm (dyadic N) β) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 * Main4) := by ring
      _ ≤ C_all * (Base ^ ε * F_ϑ * (l2Norm (dyadic N) β) ^ 2 *
            (l2Norm (dyadic A) ν) ^ 2 * Main4) := by
          rw [hB_pow]
          exact mul_le_mul_of_nonneg_right hC_le (by dsimp [F_ϑ]; positivity)
      _ = _ := by ring

private lemma invVal_modEq_of_dvd {m n d : ℕ} (hn : 1 ≤ n) (hd : d ∣ n) (hcop : Nat.Coprime m n) :
    invVal m n ≡ invVal m d [MOD d] := by
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd hn
  have h1 : m * invVal m n ≡ 1 [MOD d] := (invVal_mul_modEq hn hcop).of_dvd hd
  have h2 : m * invVal m d ≡ 1 [MOD d] := invVal_mul_modEq hd1 (hcop.coprime_dvd_right hd)
  exact Nat.ModEq.cancel_left_of_coprime (hcop.coprime_dvd_right hd).symm (h1.trans h2.symm)

private lemma eC_gcd_theta_eq {m a g n' : ℕ} {ϑ : ℤ} {lam : ℝ}
    (hg_pos : 1 ≤ g) (hn'_pos : 1 ≤ n') (hg_dvd : g ∣ ϑ.natAbs)
    (hmg : Nat.Coprime m g) (hmn' : Nat.Coprime m n') :
    eC ((((ϑ / (g : ℤ) * (a : ℤ) * (invVal m n' : ℤ) : ℤ) : ℝ) / (n' : ℝ)) +
        lam * (((ϑ / (g : ℤ) : ℤ) : ℝ) * (a : ℝ)) / ((m : ℝ) * (n' : ℝ))) =
    eC ((((ϑ * (a : ℤ) * (invVal m (g * n') : ℤ) : ℤ) : ℝ) / ((g * n' : ℕ) : ℝ)) +
        lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * ((g * n' : ℕ) : ℝ))) := by
  have hg_dvd_ϑZ : (g : ℤ) ∣ ϑ := Int.natCast_dvd.mpr hg_dvd
  have hϑ_eq : (g : ℤ) * (ϑ / (g : ℤ)) = ϑ := Int.mul_ediv_cancel' hg_dvd_ϑZ
  have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
  have hn'0 : (n' : ℝ) ≠ 0 := by exact_mod_cast (by omega : n' ≠ 0)
  have hϑ_R : ((ϑ / (g : ℤ) : ℤ) : ℝ) = (ϑ : ℝ) / (g : ℝ) := by
    have hcast : (g : ℝ) * ((ϑ / (g : ℤ) : ℤ) : ℝ) = (ϑ : ℝ) := by exact_mod_cast hϑ_eq
    exact (eq_div_iff hg0).mpr (by linarith only [hcast])
  have hmod_inv : invVal m (g * n') ≡ invVal m n' [MOD n'] :=
    invVal_modEq_of_dvd (Nat.mul_pos hg_pos hn'_pos) (dvd_mul_left n' g) (hmg.mul_right hmn')
  have h1 : eC ((((ϑ / (g : ℤ) * (a : ℤ) * (invVal m n' : ℤ) : ℤ) : ℝ) / (n' : ℝ))) =
      eC ((((ϑ * (a : ℤ) * (invVal m (g * n') : ℤ) : ℤ) : ℝ) / ((g * n' : ℕ) : ℝ))) := by
    have hdiff_dvd : (n' : ℤ) ∣ ((invVal m n' : ℤ) - (invVal m (g * n') : ℤ)) :=
      Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod_inv)
    rcases hdiff_dvd with ⟨k, hk⟩
    apply eC_eq_of_int_sub (k := (ϑ / (g : ℤ)) * (a : ℤ) * k)
    have hkR : (invVal m n' : ℝ) - (invVal m (g * n') : ℝ) = (n' : ℝ) * (k : ℝ) := by
      exact_mod_cast hk
    push_cast
    rw [hϑ_R]
    field_simp [hg0, hn'0]
    rw [hkR]
    ring
  have h2 : lam * (((ϑ / (g : ℤ) : ℤ) : ℝ) * (a : ℝ)) / ((m : ℝ) * (n' : ℝ)) =
      lam * ((ϑ : ℝ) * (a : ℝ)) / ((m : ℝ) * ((g * n' : ℕ) : ℝ)) := by
    push_cast
    rw [hϑ_R]
    field_simp [hg0]
  rw [eC_add, eC_add, h1, h2]

private lemma sumBC_split_gcd_theta {A M N : ℝ} (hN : 1 ≤ N) (ϑ : ℤ) (hϑ : ϑ ≠ 0) (lam : ℝ)
    (ν α β : ℕ → ℂ) :
    sumBC A M N ϑ lam ν α β =
      ∑ g ∈ ϑ.natAbs.divisors.filter (fun g : ℕ => (g : ℝ) ≤ N),
        sumBC A M (N / (g : ℝ)) (ϑ / (g : ℤ)) lam ν
          (fun m => if Nat.Coprime m g then α m else 0)
          (fun n' => if Nat.Coprime n' (ϑ.natAbs / g) then β (g * n') else 0) := by
  classical
  have hN_pos : 0 < N := by linarith only [hN]
  have hϑ0 : ϑ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hϑ
  unfold sumBC
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hrhs_eq :
      ∑ g ∈ ϑ.natAbs.divisors.filter (fun g : ℕ => (g : ℝ) ≤ N),
        ∑ n' ∈ (dyadic (N / (g : ℝ))).filter (fun n' => Nat.Coprime m n'),
          ν a * (if Nat.Coprime m g then α m else 0) *
            (if Nat.Coprime n' (ϑ.natAbs / g) then β (g * n') else 0) *
            eC ((((ϑ / (g : ℤ) * (a : ℤ) * (invVal m n' : ℤ) : ℤ) : ℝ) / (n' : ℝ)) +
              lam * (((ϑ / (g : ℤ) : ℤ) : ℝ) * (a : ℝ)) / ((m : ℝ) * (n' : ℝ))) =
      ∑ x ∈ (ϑ.natAbs.divisors.filter (fun g : ℕ => (g : ℝ) ≤ N ∧ Nat.Coprime m g)).sigma
          (fun g => (dyadic (N / (g : ℝ))).filter (fun n' =>
            Nat.Coprime m n' ∧ Nat.Coprime n' (ϑ.natAbs / g))),
        ν a * α m * β (x.1 * x.2) *
          eC ((((ϑ / (x.1 : ℤ) * (a : ℤ) * (invVal m x.2 : ℤ) : ℤ) : ℝ) / (x.2 : ℝ)) +
            lam * (((ϑ / (x.1 : ℤ) : ℤ) : ℝ) * (a : ℝ)) / ((m : ℝ) * (x.2 : ℝ))) := by
    have hsig :
        ∑ x ∈ (ϑ.natAbs.divisors.filter (fun g : ℕ => (g : ℝ) ≤ N ∧ Nat.Coprime m g)).sigma
            (fun g => (dyadic (N / (g : ℝ))).filter (fun n' =>
              Nat.Coprime m n' ∧ Nat.Coprime n' (ϑ.natAbs / g))),
          ν a * α m * β (x.1 * x.2) *
            eC ((((ϑ / (x.1 : ℤ) * (a : ℤ) * (invVal m x.2 : ℤ) : ℤ) : ℝ) / (x.2 : ℝ)) +
              lam * (((ϑ / (x.1 : ℤ) : ℤ) : ℝ) * (a : ℝ)) / ((m : ℝ) * (x.2 : ℝ))) =
        ∑ g ∈ ϑ.natAbs.divisors.filter (fun g : ℕ => (g : ℝ) ≤ N ∧ Nat.Coprime m g),
          ∑ n' ∈ (dyadic (N / (g : ℝ))).filter (fun n' =>
              Nat.Coprime m n' ∧ Nat.Coprime n' (ϑ.natAbs / g)),
            ν a * α m * β (g * n') *
              eC ((((ϑ / (g : ℤ) * (a : ℤ) * (invVal m n' : ℤ) : ℤ) : ℝ) / (n' : ℝ)) +
                lam * (((ϑ / (g : ℤ) : ℤ) : ℝ) * (a : ℝ)) / ((m : ℝ) * (n' : ℝ))) :=
      (Finset.sum_sigma' _ _ (fun g n' =>
        ν a * α m * β (g * n') *
          eC ((((ϑ / (g : ℤ) * (a : ℤ) * (invVal m n' : ℤ) : ℤ) : ℝ) / (n' : ℝ)) +
            lam * (((ϑ / (g : ℤ) : ℤ) : ℝ) * (a : ℝ)) / ((m : ℝ) * (n' : ℝ))))).symm
    rw [hsig]
    have hfilt_g : ϑ.natAbs.divisors.filter (fun g : ℕ => (g : ℝ) ≤ N ∧ Nat.Coprime m g) =
        (ϑ.natAbs.divisors.filter (fun g : ℕ => (g : ℝ) ≤ N)).filter (fun g : ℕ => Nat.Coprime m g) := by
      ext g; simp only [Finset.mem_filter]; tauto
    rw [hfilt_g, Finset.sum_filter (s := ϑ.natAbs.divisors.filter (fun g : ℕ => (g : ℝ) ≤ N))]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hmg : Nat.Coprime m g
    · simp only [eq_true hmg, ite_true]
      have hfilt_n : (dyadic (N / (g : ℝ))).filter (fun n' =>
          Nat.Coprime m n' ∧ Nat.Coprime n' (ϑ.natAbs / g)) =
          ((dyadic (N / (g : ℝ))).filter (fun n' => Nat.Coprime m n')).filter
            (fun n' => Nat.Coprime n' (ϑ.natAbs / g)) := by
        ext n'; simp only [Finset.mem_filter]; tauto
      rw [hfilt_n, Finset.sum_filter (s := (dyadic (N / (g : ℝ))).filter (fun n' => Nat.Coprime m n'))]
      refine Finset.sum_congr rfl fun n' _ => ?_
      split_ifs <;> simp
    · simp only [eq_false hmg, ite_false]
      exact Finset.sum_eq_zero fun n' _ => by simp
  rw [hrhs_eq]
  symm
  refine Finset.sum_nbij' (fun x => x.1 * x.2) (fun n => ⟨Nat.gcd n ϑ.natAbs, n / Nat.gcd n ϑ.natAbs⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hg, hn'⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hg_div, _, hmg⟩ := Finset.mem_filter.mp hg
    obtain ⟨hn'_dy, hmn', _⟩ := Finset.mem_filter.mp hn'
    have hg_pos : 1 ≤ x.1 := Nat.succ_le_of_lt (Nat.pos_of_mem_divisors hg_div)
    exact Finset.mem_filter.mpr ⟨(mul_mem_dyadic_iff hN_pos.le hg_pos).mpr hn'_dy, hmg.mul_right hmn'⟩
  · intro n hn
    obtain ⟨hnd, hmn⟩ := Finset.mem_filter.mp hn
    have hn1 : 1 ≤ n := dyadic_pos hnd
    set g := Nat.gcd n ϑ.natAbs
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left _ hn1
    have hg_dvd_n : g ∣ n := Nat.gcd_dvd_left n ϑ.natAbs
    have hg_dvd_ϑ : g ∣ ϑ.natAbs := Nat.gcd_dvd_right n ϑ.natAbs
    have hgn_eq : g * (n / g) = n := Nat.mul_div_cancel' hg_dvd_n
    have hg_le_N : (g : ℝ) ≤ N :=
      le_trans (by exact_mod_cast Nat.le_of_dvd hn1 hg_dvd_n) (dyadic_le hN_pos.le hnd)
    have hmg : Nat.Coprime m g := hmn.coprime_dvd_right hg_dvd_n
    have hmn' : Nat.Coprime m (n / g) := hmn.coprime_dvd_right (Nat.div_dvd_of_dvd hg_dvd_n)
    have hcop_n' : Nat.Coprime (n / g) (ϑ.natAbs / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hn'_dy : n / g ∈ dyadic (N / (g : ℝ)) := by
      rw [← mul_mem_dyadic_iff hN_pos.le hg_pos, hgn_eq]; exact hnd
    exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hg_dvd_ϑ, hϑ0⟩, hg_le_N, hmg⟩,
      Finset.mem_filter.mpr ⟨hn'_dy, hmn', hcop_n'⟩⟩
  · intro x hx
    obtain ⟨hg, hn'⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hg_div, _, _⟩ := Finset.mem_filter.mp hg
    obtain ⟨_, _, hcop_n'⟩ := Finset.mem_filter.mp hn'
    have hg_dvd_ϑ : x.1 ∣ ϑ.natAbs := Nat.dvd_of_mem_divisors hg_div
    have hg_pos : 1 ≤ x.1 := Nat.succ_le_of_lt (Nat.pos_of_mem_divisors hg_div)
    have hgcd_eq : Nat.gcd (x.1 * x.2) ϑ.natAbs = x.1 := by
      conv_lhs => rw [← Nat.mul_div_cancel' hg_dvd_ϑ]
      rw [Nat.gcd_mul_left, hcop_n'.gcd_eq_one, mul_one]
    exact Sigma.ext hgcd_eq (by simpa [hgcd_eq] using Nat.mul_div_cancel_left x.2 hg_pos)
  · intro n _
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left n ϑ.natAbs)
  · intro x hx
    obtain ⟨hg, hn'⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hg_div, _, hmg⟩ := Finset.mem_filter.mp hg
    obtain ⟨hn'_dy, hmn', _⟩ := Finset.mem_filter.mp hn'
    rw [eC_gcd_theta_eq (Nat.succ_le_of_lt (Nat.pos_of_mem_divisors hg_div))
      (dyadic_pos hn'_dy) (Nat.dvd_of_mem_divisors hg_div) hmg hmn']

private lemma sqrt_main4_le_target {A M N : ℝ} (hA : 1 ≤ A) (hM : 1 ≤ M) (hN : 1 ≤ N) (hNM : N ≤ M) :
    Real.sqrt (A * M * N ^ (3 / 4 : ℝ) + A * N ^ (7 / 4 : ℝ) +
      A ^ (2 / 5 : ℝ) * M ^ (6 / 5 : ℝ) * N ^ (7 / 10 : ℝ) +
      A ^ (7 / 10 : ℝ) * M ^ (3 / 5 : ℝ) * N ^ (13 / 10 : ℝ)) ≤
    2 * (((A * M * N) ^ ((7 : ℝ) / 20)) * ((M + N) ^ ((1 : ℝ) / 4)) +
         ((A * M * N) ^ ((3 : ℝ) / 8)) * ((A * N + A * M) ^ ((1 : ℝ) / 8))) := by
  have hA_pos : 0 < A := by linarith only [hA]
  have hM_pos : 0 < M := by linarith only [hM]
  have hN_pos : 0 < N := by linarith only [hN]
  set R₁ : ℝ := (A * M * N) ^ (7 / 20 : ℝ) * (M + N) ^ (1 / 4 : ℝ)
  set R₂ : ℝ := (A * M * N) ^ (3 / 8 : ℝ) * (A * N + A * M) ^ (1 / 8 : ℝ)
  have hR1_nn : 0 ≤ R₁ := by dsimp [R₁]; positivity
  have hR2_nn : 0 ≤ R₂ := by dsimp [R₂]; positivity
  have ht1 : A * M * N ^ (3 / 4 : ℝ) ≤ R₂ ^ 2 := by
    dsimp [R₂]
    rw [mul_pow, ← Real.rpow_natCast ((A * M * N) ^ (3 / 8 : ℝ)) 2, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast ((A * N + A * M) ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul (by positivity)]
    have e1 : (3 / 8 : ℝ) * ((2 : ℕ) : ℝ) = 3 / 4 := by push_cast; norm_num
    have e2 : (1 / 8 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 4 := by push_cast; norm_num
    rw [e1, e2, Real.mul_rpow (by positivity) hN_pos.le, Real.mul_rpow hA_pos.le hM_pos.le]
    have hAM_le : (A * M) ^ (1 / 4 : ℝ) ≤ (A * N + A * M) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by nlinarith only [hA_pos, hN_pos]) (by norm_num)
    have hAM_eq : A ^ (3 / 4 : ℝ) * M ^ (3 / 4 : ℝ) * (A * M) ^ (1 / 4 : ℝ) = A * M := by
      rw [Real.mul_rpow hA_pos.le hM_pos.le]
      calc A ^ (3 / 4 : ℝ) * M ^ (3 / 4 : ℝ) * (A ^ (1 / 4 : ℝ) * M ^ (1 / 4 : ℝ))
          = (A ^ (3 / 4 : ℝ) * A ^ (1 / 4 : ℝ)) * (M ^ (3 / 4 : ℝ) * M ^ (1 / 4 : ℝ)) := by ring
        _ = A * M := by rw [← Real.rpow_add hA_pos, ← Real.rpow_add hM_pos]; norm_num
    have hrew : A * M * N ^ (3 / 4 : ℝ) =
        (A ^ (3 / 4 : ℝ) * M ^ (3 / 4 : ℝ) * N ^ (3 / 4 : ℝ)) * (A * M) ^ (1 / 4 : ℝ) := by
      calc A * M * N ^ (3 / 4 : ℝ)
          = (A ^ (3 / 4 : ℝ) * M ^ (3 / 4 : ℝ) * (A * M) ^ (1 / 4 : ℝ)) * N ^ (3 / 4 : ℝ) := by rw [hAM_eq]
        _ = (A ^ (3 / 4 : ℝ) * M ^ (3 / 4 : ℝ) * N ^ (3 / 4 : ℝ)) * (A * M) ^ (1 / 4 : ℝ) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hAM_le (by positivity)
  have ht2 : A * N ^ (7 / 4 : ℝ) ≤ R₂ ^ 2 := by
    have hNM_le : N ^ (7 / 4 : ℝ) ≤ M * N ^ (3 / 4 : ℝ) := by
      rw [show (7 / 4 : ℝ) = 1 + 3 / 4 by norm_num, Real.rpow_add hN_pos, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right hNM (by positivity)
    exact (mul_le_mul_of_nonneg_left hNM_le hA_pos.le).trans (by linarith only [ht1])
  have ht3 : A ^ (2 / 5 : ℝ) * M ^ (6 / 5 : ℝ) * N ^ (7 / 10 : ℝ) ≤ R₁ ^ 2 := by
    dsimp [R₁]
    rw [mul_pow, ← Real.rpow_natCast ((A * M * N) ^ (7 / 20 : ℝ)) 2, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast ((M + N) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (by positivity)]
    have e1 : (7 / 20 : ℝ) * ((2 : ℕ) : ℝ) = 7 / 10 := by push_cast; norm_num
    have e2 : (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 := by push_cast; norm_num
    rw [e1, e2, Real.mul_rpow (by positivity) hN_pos.le, Real.mul_rpow hA_pos.le hM_pos.le]
    have hA_le : A ^ (2 / 5 : ℝ) ≤ A ^ (7 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
    have hM_le : M ^ (1 / 2 : ℝ) ≤ (M + N) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hM_pos.le (by linarith only [hN_pos]) (by norm_num)
    have hM65 : M ^ (6 / 5 : ℝ) = M ^ (7 / 10 : ℝ) * M ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hM_pos]; norm_num
    rw [hM65]
    calc
      A ^ (2 / 5 : ℝ) * (M ^ (7 / 10 : ℝ) * M ^ (1 / 2 : ℝ)) * N ^ (7 / 10 : ℝ)
        = (A ^ (2 / 5 : ℝ) * M ^ (1 / 2 : ℝ)) * (M ^ (7 / 10 : ℝ) * N ^ (7 / 10 : ℝ)) := by ring
      _ ≤ (A ^ (7 / 10 : ℝ) * (M + N) ^ (1 / 2 : ℝ)) * (M ^ (7 / 10 : ℝ) * N ^ (7 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hA_le hM_le (by positivity) (by positivity)) (by positivity)
      _ = A ^ (7 / 10 : ℝ) * M ^ (7 / 10 : ℝ) * N ^ (7 / 10 : ℝ) * (M + N) ^ (1 / 2 : ℝ) := by ring
  have ht4 : A ^ (7 / 10 : ℝ) * M ^ (3 / 5 : ℝ) * N ^ (13 / 10 : ℝ) ≤ R₁ ^ 2 := by
    dsimp [R₁]
    rw [mul_pow, ← Real.rpow_natCast ((A * M * N) ^ (7 / 20 : ℝ)) 2, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast ((M + N) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (by positivity)]
    have e1 : (7 / 20 : ℝ) * ((2 : ℕ) : ℝ) = 7 / 10 := by push_cast; norm_num
    have e2 : (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 := by push_cast; norm_num
    rw [e1, e2, Real.mul_rpow (by positivity) hN_pos.le, Real.mul_rpow hA_pos.le hM_pos.le]
    have hN6 : N ^ (3 / 5 : ℝ) ≤ M ^ (3 / 5 : ℝ) := Real.rpow_le_rpow hN_pos.le hNM (by norm_num)
    have hM_le : M ^ (1 / 2 : ℝ) ≤ (M + N) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hM_pos.le (by linarith only [hN_pos]) (by norm_num)
    have hN13 : N ^ (13 / 10 : ℝ) = N ^ (3 / 5 : ℝ) * N ^ (7 / 10 : ℝ) := by
      rw [← Real.rpow_add hN_pos]; norm_num
    have hM65 : M ^ (3 / 5 : ℝ) * M ^ (3 / 5 : ℝ) = M ^ (7 / 10 : ℝ) * M ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hM_pos, ← Real.rpow_add hM_pos]; norm_num
    rw [hN13]
    calc
      A ^ (7 / 10 : ℝ) * M ^ (3 / 5 : ℝ) * (N ^ (3 / 5 : ℝ) * N ^ (7 / 10 : ℝ))
        ≤ A ^ (7 / 10 : ℝ) * M ^ (3 / 5 : ℝ) * (M ^ (3 / 5 : ℝ) * N ^ (7 / 10 : ℝ)) := by
            have := mul_le_mul_of_nonneg_right hN6 (by positivity : 0 ≤ N ^ (7 / 10 : ℝ))
            exact mul_le_mul_of_nonneg_left this (by positivity)
      _ = A ^ (7 / 10 : ℝ) * (M ^ (3 / 5 : ℝ) * M ^ (3 / 5 : ℝ)) * N ^ (7 / 10 : ℝ) := by ring
      _ = A ^ (7 / 10 : ℝ) * M ^ (7 / 10 : ℝ) * N ^ (7 / 10 : ℝ) * M ^ (1 / 2 : ℝ) := by
          rw [hM65]; ring
      _ ≤ A ^ (7 / 10 : ℝ) * M ^ (7 / 10 : ℝ) * N ^ (7 / 10 : ℝ) * (M + N) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hM_le (by positivity)
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith only [ht1, ht2, ht3, ht4, hR1_nn, hR2_nn]

private lemma sumBC_bound_le_MN (hOb : OffDiagBoundProp) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (A M N : ℝ) (ϑ : ℤ) (lam : ℝ) (ν α β : ℕ → ℂ),
      1 ≤ A → 1 ≤ M → 1 ≤ N → N ≤ M → ϑ ≠ 0 → |lam| ≤ 1 →
      ‖sumBC A M N ϑ lam ν α β‖ ≤
        C * ((((Int.natAbs ϑ : ℝ) + A * M * N) * (M + N)) ^ ε) *
          l2Norm (dyadic A) ν * l2Norm (dyadic M) α * l2Norm (dyadic N) β *
          Real.sqrt (1 + ((Int.natAbs ϑ : ℝ) * A) / (M * N)) *
          (((A * M * N) ^ ((7 : ℝ) / 20)) * ((M + N) ^ ((1 : ℝ) / 4)) +
           ((A * M * N) ^ ((3 : ℝ) / 8)) * ((A * N + A * M) ^ ((1 : ℝ) / 8))) := by
  obtain ⟨C_cb, hCcb_pos, hCb⟩ := sumCb_one_bound hOb ε hε
  obtain ⟨C_d, hCd_pos, hDiv⟩ := divisor_bound (ε / 2) (by positivity)
  set C_all : ℝ := 2 * C_d * Real.sqrt C_cb
  refine ⟨C_all, by positivity, ?_⟩
  intro A M N ϑ lam ν α β hA hM hN hNM hϑ hlam
  have hA_pos : 0 < A := by linarith only [hA]
  have hM_pos : 0 < M := by linarith only [hM]
  have hN_pos : 0 < N := by linarith only [hN]
  have hϑ_pos : 1 ≤ ϑ.natAbs := Int.natAbs_pos.mpr hϑ
  set Base : ℝ := ((Int.natAbs ϑ : ℝ) + A * M * N) * (M + N)
  set Target : ℝ := ((A * M * N) ^ ((7 : ℝ) / 20)) * ((M + N) ^ ((1 : ℝ) / 4)) +
    ((A * M * N) ^ ((3 : ℝ) / 8)) * ((A * N + A * M) ^ ((1 : ℝ) / 8))
  have hBase_ge4 : 4 ≤ Base := by
    dsimp [Base]
    have h1 : 1 ≤ A * M * N := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA hM) hN
    have h2 : (1 : ℝ) ≤ (ϑ.natAbs : ℝ) := by exact_mod_cast hϑ_pos
    nlinarith only [h1, h2, hM, hN]
  have hBase_pos : 0 < Base := by linarith only [hBase_ge4]
  rw [sumBC_split_gcd_theta hN ϑ hϑ lam ν α β]
  have hg_term : ∀ g ∈ ϑ.natAbs.divisors.filter (fun g : ℕ => (g : ℝ) ≤ N),
      ‖sumBC A M (N / (g : ℝ)) (ϑ / (g : ℤ)) lam ν
          (fun m => if Nat.Coprime m g then α m else 0)
          (fun n' => if Nat.Coprime n' (ϑ.natAbs / g) then β (g * n') else 0)‖ ≤
      2 * Real.sqrt C_cb * Base ^ (ε / 2) *
        l2Norm (dyadic A) ν * l2Norm (dyadic M) α * l2Norm (dyadic N) β *
        Real.sqrt (1 + ((Int.natAbs ϑ : ℝ) * A) / (M * N)) * Target := by
    intro g hg
    obtain ⟨hg_div, hg_le_N⟩ := Finset.mem_filter.mp hg
    have hg_pos : 1 ≤ g := Nat.succ_le_of_lt (Nat.pos_of_mem_divisors hg_div)
    have hg_R : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
    have hg_R_pos : (0 : ℝ) < (g : ℝ) := by linarith only [hg_R]
    have hg_dvd : g ∣ ϑ.natAbs := Nat.dvd_of_mem_divisors hg_div
    set Ng : ℝ := N / (g : ℝ)
    set ϑg : ℤ := ϑ / (g : ℤ)
    have hNg_ge1 : 1 ≤ Ng := (one_le_div hg_R_pos).mpr hg_le_N
    have hNg_le_N : Ng ≤ N := div_le_self hN_pos.le hg_R
    have hNg_le_M : Ng ≤ M := hNg_le_N.trans hNM
    have hϑg_abs : ϑg.natAbs = ϑ.natAbs / g := by
      have hdZ : (g : ℤ) ∣ ϑ := Int.natCast_dvd.mpr hg_dvd
      have hmul : (g : ℤ) * ϑg = ϑ := Int.mul_ediv_cancel' hdZ
      have habs : g * ϑg.natAbs = ϑ.natAbs := by
        have := congrArg Int.natAbs hmul
        simpa [Int.natAbs_mul] using this
      exact Nat.eq_of_mul_eq_mul_left hg_pos (habs.trans (Nat.mul_div_cancel' hg_dvd).symm)
    have hϑg_ne : ϑg ≠ 0 := by
      intro h0
      have h1 : 1 ≤ ϑ.natAbs / g := Nat.div_pos (Nat.le_of_dvd hϑ_pos hg_dvd) hg_pos
      rw [h0] at hϑg_abs; simp at hϑg_abs; omega
    let αg : ℕ → ℂ := fun m => if Nat.Coprime m g then α m else 0
    let βg : ℕ → ℂ := fun n' => if Nat.Coprime n' (ϑ.natAbs / g) then β (g * n') else 0
    have hl2_α : l2Norm (dyadic M) αg ≤ l2Norm (dyadic M) α := by
      unfold l2Norm
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun m _ => ?_)
      dsimp [αg]; split_ifs <;> simp
    have hl2_β : l2Norm (dyadic Ng) βg ≤ l2Norm (dyadic N) β := by
      unfold l2Norm
      refine Real.sqrt_le_sqrt ?_
      have h1 : ∑ n' ∈ dyadic Ng, ‖βg n'‖ ^ 2 ≤ ∑ n' ∈ dyadic Ng, ‖β (g * n')‖ ^ 2 :=
        Finset.sum_le_sum fun n' _ => by dsimp [βg]; split_ifs <;> simp
      have hsub : (dyadic Ng).image (fun n' => g * n') ⊆ dyadic N := by
        intro n hn
        obtain ⟨n', hn', rfl⟩ := Finset.mem_image.mp hn
        exact (mul_mem_dyadic_iff hN_pos.le hg_pos).mpr hn'
      have hinj : Set.InjOn (fun n' => g * n') (dyadic Ng) := fun a _ b _ h =>
        Nat.eq_of_mul_eq_mul_left hg_pos h
      calc
        ∑ n' ∈ dyadic Ng, ‖βg n'‖ ^ 2 ≤ ∑ n' ∈ dyadic Ng, ‖β (g * n')‖ ^ 2 := h1
        _ = ∑ n ∈ (dyadic Ng).image (fun n' => g * n'), ‖β n‖ ^ 2 :=
            (Finset.sum_image (f := fun n => ‖β n‖ ^ 2) (fun a ha b hb h => hinj ha hb h)).symm
        _ ≤ ∑ n ∈ dyadic N, ‖β n‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    have hcop_βg : ∀ n' ∈ dyadic Ng, βg n' ≠ 0 → Nat.Coprime n' ϑg.natAbs := by
      intro n' _ hne
      rw [hϑg_abs]
      dsimp [βg] at hne
      by_contra hnot
      exact hne (ite_eq_right_iff.mpr (fun h => absurd h hnot))
    have hcs := sumBC_le_l2_mul_sqrt_sumCb A M Ng ϑg lam ν αg βg
    have hcb := hCb M Ng A ϑg lam βg ν hM hNg_ge1 hA hϑg_ne hlam hcop_βg
    have hBase_g_le : (((ϑg.natAbs : ℝ) + A * M * Ng) * (M + Ng)) ≤ Base := by
      dsimp [Base]
      have h1 : (ϑg.natAbs : ℝ) ≤ (ϑ.natAbs : ℝ) := by
        rw [hϑg_abs]; exact_mod_cast Nat.div_le_self ϑ.natAbs g
      have h2 : A * M * Ng ≤ A * M * N := mul_le_mul_of_nonneg_left hNg_le_N (by positivity)
      have h3 : M + Ng ≤ M + N := by linarith only [hNg_le_N]
      exact mul_le_mul (by linarith only [h1, h2]) h3 (by positivity) (by positivity)
    have hF_g_eq : 1 + ((ϑg.natAbs : ℝ) * A) / (M * Ng) = 1 + ((ϑ.natAbs : ℝ) * A) / (M * N) := by
      congr 1
      have hϑg_R : (ϑg.natAbs : ℝ) = (ϑ.natAbs : ℝ) / (g : ℝ) := by
        rw [hϑg_abs, Nat.cast_div hg_dvd hg_R_pos.ne']
      rw [hϑg_R]; dsimp [Ng]; field_simp [hg_R_pos.ne', hM_pos.ne', hN_pos.ne']
    have hsqrt_cb := Real.sqrt_le_sqrt hcb
    rw [hF_g_eq] at hsqrt_cb
    have hMain_g := sqrt_main4_le_target hA hM hNg_ge1 hNg_le_M
    have hTarget_g_le :
        (((A * M * Ng) ^ ((7 : ℝ) / 20)) * ((M + Ng) ^ ((1 : ℝ) / 4)) +
         ((A * M * Ng) ^ ((3 : ℝ) / 8)) * ((A * Ng + A * M) ^ ((1 : ℝ) / 8))) ≤ Target := by
      dsimp [Target]
      have ha : (A * M * Ng) ^ (7 / 20 : ℝ) ≤ (A * M * N) ^ (7 / 20 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hNg_le_N (by positivity)) (by norm_num)
      have hb : (M + Ng) ^ (1 / 4 : ℝ) ≤ (M + N) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith only [hNg_le_N]) (by norm_num)
      have hc : (A * M * Ng) ^ (3 / 8 : ℝ) ≤ (A * M * N) ^ (3 / 8 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hNg_le_N (by positivity)) (by norm_num)
      have hd : (A * Ng + A * M) ^ (1 / 8 : ℝ) ≤ (A * N + A * M) ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by nlinarith only [hA_pos, hNg_le_N]) (by norm_num)
      have p1 := mul_le_mul ha hb (by positivity) (by positivity)
      have p2 := mul_le_mul hc hd (by positivity) (by positivity)
      linarith only [p1, p2]
    have hsqrt_prod :
        Real.sqrt (C_cb * ((((ϑg.natAbs : ℝ) + A * M * Ng) * (M + Ng)) ^ ε) *
          (1 + ((ϑ.natAbs : ℝ) * A) / (M * N)) *
          (l2Norm (dyadic Ng) βg) ^ 2 * (l2Norm (dyadic A) ν) ^ 2 *
          (A * M * Ng ^ (3 / 4 : ℝ) + A * Ng ^ (7 / 4 : ℝ) +
           A ^ (2 / 5 : ℝ) * M ^ (6 / 5 : ℝ) * Ng ^ (7 / 10 : ℝ) +
           A ^ (7 / 10 : ℝ) * M ^ (3 / 5 : ℝ) * Ng ^ (13 / 10 : ℝ))) =
        Real.sqrt C_cb * ((((ϑg.natAbs : ℝ) + A * M * Ng) * (M + Ng)) ^ (ε / 2)) *
          Real.sqrt (1 + ((ϑ.natAbs : ℝ) * A) / (M * N)) *
          l2Norm (dyadic Ng) βg * l2Norm (dyadic A) ν *
          Real.sqrt (A * M * Ng ^ (3 / 4 : ℝ) + A * Ng ^ (7 / 4 : ℝ) +
            A ^ (2 / 5 : ℝ) * M ^ (6 / 5 : ℝ) * Ng ^ (7 / 10 : ℝ) +
            A ^ (7 / 10 : ℝ) * M ^ (3 / 5 : ℝ) * Ng ^ (13 / 10 : ℝ)) := by
      have hsq1 : Real.sqrt ((((ϑg.natAbs : ℝ) + A * M * Ng) * (M + Ng)) ^ ε) =
          (((ϑg.natAbs : ℝ) + A * M * Ng) * (M + Ng)) ^ (ε / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        hsq1, Real.sqrt_sq (l2Norm_nonneg _ _), Real.sqrt_sq (l2Norm_nonneg _ _)]
    rw [hsqrt_prod] at hsqrt_cb
    have hBg_pow : (((ϑg.natAbs : ℝ) + A * M * Ng) * (M + Ng)) ^ (ε / 2) ≤ Base ^ (ε / 2) :=
      Real.rpow_le_rpow (by positivity) hBase_g_le (by positivity)
    calc
      ‖sumBC A M Ng ϑg lam ν αg βg‖
        ≤ l2Norm (dyadic M) αg * Real.sqrt (sumCb 1 M Ng A ϑg lam βg ν) := hcs
      _ ≤ l2Norm (dyadic M) α *
            (Real.sqrt C_cb * Base ^ (ε / 2) * Real.sqrt (1 + ((ϑ.natAbs : ℝ) * A) / (M * N)) *
              l2Norm (dyadic N) β * l2Norm (dyadic A) ν * (2 * Target)) := by
          refine mul_le_mul hl2_α (hsqrt_cb.trans ?_) (Real.sqrt_nonneg _) (l2Norm_nonneg _ _)
          have h1 : Real.sqrt C_cb * (((ϑg.natAbs : ℝ) + A * M * Ng) * (M + Ng)) ^ (ε / 2) ≤
              Real.sqrt C_cb * Base ^ (ε / 2) :=
            mul_le_mul_of_nonneg_left hBg_pow (Real.sqrt_nonneg _)
          have h2 : Real.sqrt C_cb * (((ϑg.natAbs : ℝ) + A * M * Ng) * (M + Ng)) ^ (ε / 2) *
              Real.sqrt (1 + ((ϑ.natAbs : ℝ) * A) / (M * N)) * l2Norm (dyadic Ng) βg * l2Norm (dyadic A) ν ≤
              Real.sqrt C_cb * Base ^ (ε / 2) *
              Real.sqrt (1 + ((ϑ.natAbs : ℝ) * A) / (M * N)) * l2Norm (dyadic N) β * l2Norm (dyadic A) ν := by
            have h1a := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (1 + ((ϑ.natAbs : ℝ) * A) / (M * N)))
            have h1b := mul_le_mul h1a hl2_β (l2Norm_nonneg _ _) (by positivity)
            exact mul_le_mul_of_nonneg_right h1b (l2Norm_nonneg _ _)
          exact mul_le_mul h2 (hMain_g.trans (mul_le_mul_of_nonneg_left hTarget_g_le (by norm_num)))
            (Real.sqrt_nonneg _)
            (mul_nonneg (mul_nonneg (by positivity) (l2Norm_nonneg _ _)) (l2Norm_nonneg _ _))
      _ = _ := by ring
  have hcard_le : ((ϑ.natAbs.divisors.filter (fun g : ℕ => (g : ℝ) ≤ N)).card : ℝ) ≤ C_d * Base ^ (ε / 2) := by
    have h1 : ((ϑ.natAbs.divisors.filter (fun g : ℕ => (g : ℝ) ≤ N)).card : ℝ) ≤ (ϑ.natAbs.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    have h2 := hDiv ϑ.natAbs hϑ_pos
    have hϑ_le_Base : (ϑ.natAbs : ℝ) ≤ Base := by
      dsimp [Base]
      have h1' : (0 : ℝ) ≤ A * M * N := by positivity
      have h2' : 2 ≤ M + N := by linarith only [hM, hN]
      nlinarith only [h1', h2', show (0 : ℝ) ≤ (ϑ.natAbs : ℝ) by positivity]
    have h3 : (ϑ.natAbs : ℝ) ^ (ε / 2) ≤ Base ^ (ε / 2) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hϑ_le_Base (by positivity)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hCd_pos.le))
  have hB_pow : Base ^ (ε / 2) * Base ^ (ε / 2) = Base ^ ε := by
    rw [← Real.rpow_add hBase_pos, add_halves]
  calc
    ‖∑ g ∈ ϑ.natAbs.divisors.filter (fun g : ℕ => (g : ℝ) ≤ N),
        sumBC A M (N / (g : ℝ)) (ϑ / (g : ℤ)) lam ν
          (fun m => if Nat.Coprime m g then α m else 0)
          (fun n' => if Nat.Coprime n' (ϑ.natAbs / g) then β (g * n') else 0)‖
      ≤ ∑ g ∈ ϑ.natAbs.divisors.filter (fun g : ℕ => (g : ℝ) ≤ N),
          ‖sumBC A M (N / (g : ℝ)) (ϑ / (g : ℤ)) lam ν
            (fun m => if Nat.Coprime m g then α m else 0)
            (fun n' => if Nat.Coprime n' (ϑ.natAbs / g) then β (g * n') else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ _g ∈ ϑ.natAbs.divisors.filter (fun g : ℕ => (g : ℝ) ≤ N),
          (2 * Real.sqrt C_cb * Base ^ (ε / 2) *
            l2Norm (dyadic A) ν * l2Norm (dyadic M) α * l2Norm (dyadic N) β *
            Real.sqrt (1 + ((Int.natAbs ϑ : ℝ) * A) / (M * N)) * Target) := Finset.sum_le_sum hg_term
    _ = ((ϑ.natAbs.divisors.filter (fun g : ℕ => (g : ℝ) ≤ N)).card : ℝ) *
          (2 * Real.sqrt C_cb * Base ^ (ε / 2) *
            l2Norm (dyadic A) ν * l2Norm (dyadic M) α * l2Norm (dyadic N) β *
            Real.sqrt (1 + ((Int.natAbs ϑ : ℝ) * A) / (M * N)) * Target) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C_d * Base ^ (ε / 2)) *
          (2 * Real.sqrt C_cb * Base ^ (ε / 2) *
            l2Norm (dyadic A) ν * l2Norm (dyadic M) α * l2Norm (dyadic N) β *
            Real.sqrt (1 + ((Int.natAbs ϑ : ℝ) * A) / (M * N)) * Target) :=
        mul_le_mul_of_nonneg_right hcard_le (by
          have := l2Norm_nonneg (dyadic A) ν
          have := l2Norm_nonneg (dyadic M) α
          have := l2Norm_nonneg (dyadic N) β
          dsimp [Target]; positivity)
    _ = C_all * (Base ^ (ε / 2) * Base ^ (ε / 2)) *
          l2Norm (dyadic A) ν * l2Norm (dyadic M) α * l2Norm (dyadic N) β *
          Real.sqrt (1 + ((Int.natAbs ϑ : ℝ) * A) / (M * N)) * Target := by
        dsimp [C_all]; ring
    _ = _ := by rw [hB_pow]

theorem sumBC_main_bound (hOb : OffDiagBoundProp) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (A M N : ℝ) (ϑ : ℤ) (ν α β : ℕ → ℂ),
      1 ≤ A → 1 ≤ M → 1 ≤ N → ϑ ≠ 0 →
      ‖sumBC A M N ϑ 0 ν α β‖ ≤
        C * ((((Int.natAbs ϑ : ℝ) + A * M * N) * (M + N)) ^ ε) *
          l2Norm (dyadic A) ν * l2Norm (dyadic M) α * l2Norm (dyadic N) β *
          Real.sqrt (1 + ((Int.natAbs ϑ : ℝ) * A) / (M * N)) *
          (((A * M * N) ^ ((7 : ℝ) / 20)) * ((M + N) ^ ((1 : ℝ) / 4)) +
           ((A * M * N) ^ ((3 : ℝ) / 8)) * ((A * N + A * M) ^ ((1 : ℝ) / 8))) := by
  obtain ⟨C, hC_pos, hB⟩ := sumBC_bound_le_MN hOb ε hε
  refine ⟨C, hC_pos, ?_⟩
  intro A M N ϑ ν α β hA hM hN hϑ
  rcases le_total N M with hNM | hMN
  · exact hB A M N ϑ 0 ν α β hA hM hN hNM hϑ (by norm_num)
  · rw [sumBC_swap_MN]
    have hsw := hB A N M (-ϑ) (-1) ν β α hA hN hM hMN (neg_ne_zero.mpr hϑ) (by norm_num)
    have habs : (-ϑ).natAbs = ϑ.natAbs := Int.natAbs_neg ϑ
    rw [habs] at hsw
    have heq :
        C * ((((ϑ.natAbs : ℝ) + A * N * M) * (N + M)) ^ ε) *
          l2Norm (dyadic A) ν * l2Norm (dyadic N) β * l2Norm (dyadic M) α *
          Real.sqrt (1 + ((ϑ.natAbs : ℝ) * A) / (N * M)) *
          (((A * N * M) ^ ((7 : ℝ) / 20)) * ((N + M) ^ ((1 : ℝ) / 4)) +
           ((A * N * M) ^ ((3 : ℝ) / 8)) * ((A * M + A * N) ^ ((1 : ℝ) / 8))) =
        C * ((((ϑ.natAbs : ℝ) + A * M * N) * (M + N)) ^ ε) *
          l2Norm (dyadic A) ν * l2Norm (dyadic M) α * l2Norm (dyadic N) β *
          Real.sqrt (1 + ((ϑ.natAbs : ℝ) * A) / (M * N)) *
          (((A * M * N) ^ ((7 : ℝ) / 20)) * ((M + N) ^ ((1 : ℝ) / 4)) +
           ((A * M * N) ^ ((3 : ℝ) / 8)) * ((A * N + A * M) ^ ((1 : ℝ) / 8))) := by
      have h1 : A * N * M = A * M * N := by ring
      have h2 : N + M = M + N := add_comm N M
      have h3 : N * M = M * N := mul_comm N M
      have h4 : A * M + A * N = A * N + A * M := add_comm _ _
      rw [h1, h2, h3, h4]; ring
    exact hsw.trans (le_of_eq heq)

theorem bettin_chandee_full (hOb : OffDiagBoundProp) :
    (∀ (ε : ℝ), 0 < ε →
      ∃ C_dfi : ℝ, 0 < C_dfi ∧
        ∀ (M N : ℝ) (a : ℤ) (α β : ℕ → ℂ),
          1 ≤ M → 1 ≤ N → a ≠ 0 →
          ‖sumDFI M N a α β‖ ≤
            C_dfi * ((((Int.natAbs a : ℝ) + M * N) * (M + N)) ^ ε) *
              l2Norm (dyadic M) α * l2Norm (dyadic N) β *
              (((Int.natAbs a : ℝ) + M * N) ^ ((3 : ℝ) / 8)) *
              ((M + N) ^ ((11 : ℝ) / 48))) ∧
    (∀ (ε : ℝ), 0 < ε →
      ∃ C_bc : ℝ, 0 < C_bc ∧
        ∀ (A M N : ℝ) (ϑ : ℤ) (ν α β : ℕ → ℂ),
          1 ≤ A → 1 ≤ M → 1 ≤ N → ϑ ≠ 0 →
          ‖sumBC A M N ϑ 0 ν α β‖ ≤
            C_bc * ((((Int.natAbs ϑ : ℝ) + A * M * N) * (M + N)) ^ ε) *
              l2Norm (dyadic A) ν * l2Norm (dyadic M) α * l2Norm (dyadic N) β *
              Real.sqrt (1 + ((Int.natAbs ϑ : ℝ) * A) / (M * N)) *
              (((A * M * N) ^ ((7 : ℝ) / 20)) * ((M + N) ^ ((1 : ℝ) / 4)) +
               ((A * M * N) ^ ((3 : ℝ) / 8)) * ((A * N + A * M) ^ ((1 : ℝ) / 8)))) :=
  ⟨dfi_of_bc_bound (sumBC_main_bound hOb), sumBC_main_bound hOb⟩

end BettinChandee

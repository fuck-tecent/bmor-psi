import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtSmallConductorParityBudget.ReflectedShift2
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtReflectedParityAnalytic
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint.Totient

namespace OneSidedOscSmallReflected
noncomputable section

open Complex Filter Set MeasureTheory Asymptotics
open scoped Topology
open SmallCondParityReflected

def Sfn24 (N : ℕ) (z : ℂ) : ℂ :=
  ∑ q ∈ N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 24), deltaFn q * (q : ℂ) ^ (-z) * Efn q z

def CS24 (N : ℕ) : ℝ :=
  ∑ q ∈ N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 24),
    ‖deltaFn q‖ * ((16 : ℝ) ^ q.primeFactors.card * Real.exp (∑' p, eulerMajorant p))

lemma CS24_nonneg (N : ℕ) : 0 ≤ CS24 N :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma differentiableOn_Sfn24 (N : ℕ) :
    DifferentiableOn ℂ (Sfn24 N) {z : ℂ | 0 < z.re} := by
  unfold Sfn24
  refine differentiableOn_finset_sum fun q hq => ?_
  have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2.1
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hcpow : DifferentiableOn ℂ (fun z : ℂ => (q : ℂ) ^ (-z)) {z : ℂ | 0 < z.re} :=
    fun z _ => (differentiableAt_id.neg.const_cpow (Or.inl hq0)).differentiableWithinAt
  exact ((differentiableOn_const (deltaFn q)).mul hcpow).mul (differentiableOn_Efn q)

lemma norm_Sfn24_le (N : ℕ) {z : ℂ} (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1 / 8) :
    ‖Sfn24 N z‖ ≤ CS24 N := by
  unfold Sfn24 CS24
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
  have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2.1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hq_pow : ‖(q : ℂ) ^ (-z)‖ ≤ 1 := by
    have h := Complex.norm_cpow_eq_rpow_re_of_pos hq_pos (-z)
    simp only [Complex.ofReal_natCast, Complex.neg_re] at h
    rw [h]
    exact Real.rpow_le_one_of_one_le_of_nonpos hq_ge1 (by linarith)
  rw [norm_mul, norm_mul]
  calc ‖deltaFn q‖ * ‖(q : ℂ) ^ (-z)‖ * ‖Efn q z‖
      ≤ ‖deltaFn q‖ * 1 * ((16 : ℝ) ^ q.primeFactors.card * Real.exp (∑' p, eulerMajorant p)) := by
        have h1 : ‖deltaFn q‖ * ‖(q : ℂ) ^ (-z)‖ ≤ ‖deltaFn q‖ * 1 :=
          mul_le_mul_of_nonneg_left hq_pow (norm_nonneg _)
        exact mul_le_mul h1 (norm_Efn_le q hz0 hz1) (norm_nonneg _) (by positivity)
    _ = ‖deltaFn q‖ * ((16 : ℝ) ^ q.primeFactors.card * Real.exp (∑' p, eulerMajorant p)) := by ring

lemma primeFactors_card_le_two_24 {q : ℕ} (hq3 : 3 ≤ q) (hq24 : q ≤ 24) :
    q.primeFactors.card ≤ 2 := by
  by_contra hgt
  have hge3 : 3 ≤ q.primeFactors.card := by omega
  have hprod_le : (∏ p ∈ q.primeFactors, p) ≤ q :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
  by_cases h2 : 2 ∈ q.primeFactors
  · have herase : (∏ p ∈ q.primeFactors, p) = 2 * ∏ p ∈ q.primeFactors.erase 2, p := by
      rw [← Finset.mul_prod_erase _ _ h2]
    have hge3p : ∀ p ∈ q.primeFactors.erase 2, 3 ≤ p := by
      intro p hp
      have hne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
      have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2).two_le
      omega
    by_cases h3 : 3 ∈ q.primeFactors.erase 2
    · have herase3 : (∏ p ∈ q.primeFactors.erase 2, p) =
          3 * ∏ p ∈ (q.primeFactors.erase 2).erase 3, p := by
        rw [← Finset.mul_prod_erase _ _ h3]
      have hge5p : ∀ p ∈ (q.primeFactors.erase 2).erase 3, 5 ≤ p := by
        intro p hp
        have hne3 : p ≠ 3 := (Finset.mem_erase.mp hp).1
        have hp' := Finset.mem_erase.mp hp
        have hne2 : p ≠ 2 := (Finset.mem_erase.mp hp'.2).1
        have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp'.2).2
        have h4 : p ≠ 4 := fun h => by rw [h] at hpr; exact absurd hpr (by decide)
        have hp2 := hpr.two_le
        omega
      have hcard : 1 ≤ ((q.primeFactors.erase 2).erase 3).card := by
        rw [Finset.card_erase_of_mem h3, Finset.card_erase_of_mem h2]; omega
      have hlow : 5 ^ ((q.primeFactors.erase 2).erase 3).card ≤
          ∏ p ∈ (q.primeFactors.erase 2).erase 3, p := by
        calc 5 ^ ((q.primeFactors.erase 2).erase 3).card
            = ∏ _p ∈ (q.primeFactors.erase 2).erase 3, 5 := by simp
          _ ≤ ∏ p ∈ (q.primeFactors.erase 2).erase 3, p := Finset.prod_le_prod hge5p
      have hpow : 5 ≤ 5 ^ ((q.primeFactors.erase 2).erase 3).card := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 5) hcard
      omega
    · have hge5p : ∀ p ∈ q.primeFactors.erase 2, 5 ≤ p := by
        intro p hp
        have hne3 : p ≠ 3 := fun h => h3 (h ▸ hp)
        have hne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
        have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
        have h4 : p ≠ 4 := fun h => by rw [h] at hpr; exact absurd hpr (by decide)
        have hp2 := hpr.two_le
        omega
      have hcard : 2 ≤ (q.primeFactors.erase 2).card := by
        rw [Finset.card_erase_of_mem h2]; omega
      have hlow : 5 ^ (q.primeFactors.erase 2).card ≤ ∏ p ∈ q.primeFactors.erase 2, p := by
        calc 5 ^ (q.primeFactors.erase 2).card
            = ∏ _p ∈ q.primeFactors.erase 2, 5 := by simp
          _ ≤ ∏ p ∈ q.primeFactors.erase 2, p := Finset.prod_le_prod hge5p
      have hpow : 5 ^ 2 ≤ 5 ^ (q.primeFactors.erase 2).card := Nat.pow_le_pow_right (by omega) hcard
      omega
  · have hge3p : ∀ p ∈ q.primeFactors, 3 ≤ p := by
      intro p hp
      have hne2 : p ≠ 2 := fun h => h2 (h ▸ hp)
      have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
      omega
    have hlow : 3 ^ q.primeFactors.card ≤ ∏ p ∈ q.primeFactors, p := by
      calc 3 ^ q.primeFactors.card
          = ∏ _p ∈ q.primeFactors, 3 := by simp
        _ ≤ ∏ p ∈ q.primeFactors, p := Finset.prod_le_prod hge3p
    have hpow : 3 ^ 3 ≤ 3 ^ q.primeFactors.card := Nat.pow_le_pow_right (by omega) hge3
    omega

lemma norm_Efn_24_le {q : ℕ} (hq3 : 3 ≤ q) (hq24 : q ≤ 24) {z : ℂ} (hz : z.re = 1 / 96) :
    ‖Efn q z‖ ≤ 4000 := by
  unfold Efn
  rw [norm_mul, norm_prod]
  have hB : ∏ p ∈ q.primeFactors, ‖Bfn p z‖ ≤ 100 := by
    calc ∏ p ∈ q.primeFactors, ‖Bfn p z‖
        ≤ ∏ _p ∈ q.primeFactors, (10 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            (fun p hp => norm_Bfn_small_le (Nat.prime_of_mem_primeFactors hp).two_le hz)
      _ = (10 : ℝ) ^ q.primeFactors.card := by simp
      _ ≤ (10 : ℝ) ^ (2 : ℕ) := pow_le_pow_right₀ (by norm_num) (primeFactors_card_le_two_24 hq3 hq24)
      _ = 100 := by norm_num
  have hT := norm_tailQ_small_le q (by linarith)
  nlinarith [Finset.prod_nonneg (s := q.primeFactors) (fun p _ => norm_nonneg (Bfn p z)),
    norm_nonneg (tailQ q z)]

private lemma norm_moebius_le_one (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]; simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp

private lemma norm_deltaFn_le_ite (q : ℕ) :
    ‖deltaFn q‖ ≤ if 2 ∣ q ∧ ¬ 4 ∣ q then (0 : ℝ) else 1 := by
  unfold deltaFn
  by_cases h2 : 2 ∣ q
  · rw [if_pos h2]
    by_cases h4 : 4 ∣ q
    · have hcond : ¬ (2 ∣ q ∧ ¬ 4 ∣ q) := fun h => h.2 h4
      rw [if_neg hcond]
      have hnsq : ¬ Squarefree q := by
        intro hsq
        have h22 : 2 * 2 ∣ q := h4
        have hu := hsq 2 h22
        exact absurd (Nat.isUnit_iff.mp hu) (by decide)
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
      simpa using norm_moebius_le_one (q / 2)
    · have hcond : 2 ∣ q ∧ ¬ 4 ∣ q := ⟨h2, h4⟩
      rw [if_pos hcond]
      have hqeq : q = 2 * (q / 2) := by omega
      have hcop : Nat.Coprime 2 (q / 2) := by
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        omega
      have hmul : ArithmeticFunction.moebius q =
          ArithmeticFunction.moebius 2 * ArithmeticFunction.moebius (q / 2) := by
        conv_lhs => rw [hqeq]
        exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
      have hmu2 : ArithmeticFunction.moebius 2 = -1 := by
        rw [ArithmeticFunction.moebius_apply_prime Nat.prime_two]
      rw [hmul, hmu2]
      simp
  · have hcond : ¬ (2 ∣ q ∧ ¬ 4 ∣ q) := fun h => h2 h.1
    rw [if_neg h2, if_neg hcond, add_zero]
    exact norm_moebius_le_one q

lemma sum_norm_delta_24_le (N : ℕ) :
    (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 24), ‖deltaFn q‖) ≤ 20 := by
  have hsub : N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 24) ⊆ Finset.Icc 3 24 := by
    intro q hq; exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hq).2
  have hnat : (∑ q ∈ Finset.Icc (3 : ℕ) 24, if 2 ∣ q ∧ ¬ 4 ∣ q then (0 : ℕ) else 1) ≤ 20 := by
    decide
  calc (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 24), ‖deltaFn q‖)
      ≤ ∑ q ∈ Finset.Icc 3 24, ‖deltaFn q‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
    _ ≤ ∑ q ∈ Finset.Icc 3 24, (if 2 ∣ q ∧ ¬ 4 ∣ q then (0 : ℝ) else 1) :=
        Finset.sum_le_sum fun q _ => norm_deltaFn_le_ite q
    _ = ((∑ q ∈ Finset.Icc (3 : ℕ) 24, if 2 ∣ q ∧ ¬ 4 ∣ q then (0 : ℕ) else 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
    _ ≤ 20 := by exact_mod_cast hnat

lemma norm_Sfn24_small_at_96 (N : ℕ) {z : ℂ} (hz : z.re = 1 / 96) :
    ‖Sfn24 N z‖ ≤ 80000 := by
  unfold Sfn24
  calc ‖∑ q ∈ N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 24), deltaFn q * (q : ℂ) ^ (-z) * Efn q z‖
      ≤ ∑ q ∈ N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 24), ‖deltaFn q * (q : ℂ) ^ (-z) * Efn q z‖ :=
        norm_sum_le _ _
    _ ≤ ∑ q ∈ N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 24), ‖deltaFn q‖ * 4000 := by
        refine Finset.sum_le_sum fun q hq => ?_
        obtain ⟨_, hq3, hq24⟩ := Finset.mem_filter.mp hq
        have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
        have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
        have hq_pow : ‖(q : ℂ) ^ (-z)‖ ≤ 1 := by
          have h := Complex.norm_cpow_eq_rpow_re_of_pos hq_pos (-z)
          simp only [Complex.ofReal_natCast, Complex.neg_re, hz] at h
          rw [h]
          exact Real.rpow_le_one_of_one_le_of_nonpos hq_ge1 (by norm_num)
        rw [norm_mul, norm_mul]
        have h1 : ‖deltaFn q‖ * ‖(q : ℂ) ^ (-z)‖ ≤ ‖deltaFn q‖ * 1 :=
          mul_le_mul_of_nonneg_left hq_pow (norm_nonneg _)
        have h2 := mul_le_mul h1 (norm_Efn_24_le hq3 hq24 hz) (norm_nonneg _) (by positivity)
        linarith
    _ = (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 24), ‖deltaFn q‖) * 4000 :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ 20 * 4000 := mul_le_mul_of_nonneg_right (sum_norm_delta_24_le N) (by norm_num)
    _ = 80000 := by norm_num

def Kfn24 (N : ℕ) (s t : ℂ) : ℂ :=
  (N : ℂ) ^ (s + t - 1) * Sfn24 N (s + t - 1) * Gfn s t

lemma differentiableOn_Kfn24_left {N : ℕ} (hN : 2 ≤ N) {t : ℂ} (ht : t ∈ Strip) :
    DifferentiableOn ℂ (fun s => Kfn24 N s t) Strip := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  intro s hs
  have hz_pos : 0 < (s + t - 1).re := by simp; linarith [hs.1, ht.1]
  have dz : DifferentiableAt ℂ (fun u : ℂ => u + t - 1) s :=
    (differentiableAt_id.add_const t).sub_const 1
  have dN : DifferentiableAt ℂ (fun u : ℂ => (N : ℂ) ^ (u + t - 1)) s :=
    dz.const_cpow (Or.inl hN0)
  have dS : DifferentiableAt ℂ (fun u : ℂ => Sfn24 N (u + t - 1)) s :=
    ((differentiableOn_Sfn24 N).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz_pos)).comp s dz
  have dG : DifferentiableAt ℂ (fun u : ℂ => Gfn u t) s := differentiableAt_Gfn_left hs ht
  change DifferentiableWithinAt ℂ (fun u : ℂ => (N : ℂ) ^ (u + t - 1) * Sfn24 N (u + t - 1) * Gfn u t) Strip s
  exact ((dN.mul dS).mul dG).differentiableWithinAt

lemma Kfn24_symm (N : ℕ) (s t : ℂ) : Kfn24 N s t = Kfn24 N t s := by
  unfold Kfn24 Gfn Rfn
  have h1 : s + t = t + s := add_comm s t
  rw [h1]
  ring

lemma differentiableOn_Kfn24_right {N : ℕ} (hN : 2 ≤ N) {s : ℂ} (hs : s ∈ Strip) :
    DifferentiableOn ℂ (fun t => Kfn24 N s t) Strip := by
  have heq : (fun t => Kfn24 N s t) = fun t => Kfn24 N t s := funext fun t => Kfn24_symm N s t
  rw [heq]
  exact differentiableOn_Kfn24_left hN hs

lemma continuous_Kfn24_lines {N : ℕ} (hN : 2 ≤ N) {σ τ : ℝ}
    (hσ0 : 1 / 2 < σ) (hσ1 : σ < 5 / 8) (hτ0 : 1 / 2 < τ) (hτ1 : τ < 5 / 8) :
    Continuous (fun p : ℝ × ℝ =>
      Kfn24 N ((σ : ℂ) + (p.1 : ℂ) * Complex.I) ((τ : ℂ) + (p.2 : ℂ) * Complex.I)) := by
  let s : ℝ × ℝ → ℂ := fun p => (σ : ℂ) + (p.1 : ℂ) * Complex.I
  let t : ℝ × ℝ → ℂ := fun p => (τ : ℂ) + (p.2 : ℂ) * Complex.I
  let z : ℝ × ℝ → ℂ := fun p => s p + t p - 1
  have hs_cont : Continuous s :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
  have ht_cont : Continuous t :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hz_cont : Continuous z := (hs_cont.add ht_cont).sub continuous_const
  have hN_cont : Continuous (fun p => (N : ℂ) ^ (z p)) :=
    continuous_const.cpow hz_cont fun _ => Or.inl (by simp; omega)
  have hS_cont : Continuous (fun p => Sfn24 N (z p)) :=
    (differentiableOn_Sfn24 N).continuousOn.comp_continuous hz_cont fun p => by
      change 0 < (z p).re; simp [z, s, t]; linarith
  have hGs1 : Continuous (fun p => Complex.Gamma (s p + 1 / 2)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (differentiableAt_Gamma_of_re_pos (by simp [s]; linarith)).continuousAt.comp
        (f := fun q => s q + 1 / 2) (hs_cont.add continuous_const).continuousAt
  have hGt1 : Continuous (fun p => Complex.Gamma (t p + 1 / 2)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (differentiableAt_Gamma_of_re_pos (by simp [t]; linarith)).continuousAt.comp
        (f := fun q => t q + 1 / 2) (ht_cont.add continuous_const).continuousAt
  have hGs : Continuous (fun p => Complex.Gamma (s p)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (differentiableAt_Gamma_of_re_pos (by simp [s]; linarith)).continuousAt.comp
        (f := s) hs_cont.continuousAt
  have hGt : Continuous (fun p => Complex.Gamma (t p)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (differentiableAt_Gamma_of_re_pos (by simp [t]; linarith)).continuousAt.comp
        (f := t) ht_cont.continuousAt
  have hR_cont : Continuous (fun p => Rfn (s p) (t p)) := by
    unfold Rfn
    refine (hGs1.mul hGt1).div ((hGs.mul hGt).mul (hs_cont.add ht_cont)) fun p => ?_
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact Complex.Gamma_ne_zero_of_re_pos (by simp [s]; linarith)
    · exact Complex.Gamma_ne_zero_of_re_pos (by simp [t]; linarith)
    · exact Complex.ne_zero_of_re_pos (by simp [s, t]; linarith)
  have hZ1 : Continuous (fun p => riemannZeta (z p)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (differentiableAt_riemannZeta fun h => by
        have := congrArg Complex.re h; simp [z, s, t] at this; linarith).continuousAt.comp
        (f := z) hz_cont.continuousAt
  have hZ2 : Continuous (fun p => riemannZeta (1 + z p)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (differentiableAt_riemannZeta fun h => by
        have := congrArg Complex.re h; simp [z, s, t] at this; linarith).continuousAt.comp
        (f := fun q => 1 + z q) (continuous_const.add hz_cont).continuousAt
  have hZ_cont : Continuous (fun p => riemannZeta (z p) * riemannZeta (1 + z p) / z p) :=
    (hZ1.mul hZ2).div hz_cont fun p => Complex.ne_zero_of_re_pos (by simp [z, s, t]; linarith)
  have hSin1 : Continuous (fun p => (Complex.sin ((Real.pi : ℂ) * s p))⁻¹) :=
    (Complex.continuous_sin.comp (continuous_const.mul hs_cont)).inv₀ fun p =>
      sin_pi_mul_ne_zero (by simp [s]; linarith) (by simp [s]; linarith)
  have hSin2 : Continuous (fun p => (Complex.sin ((Real.pi : ℂ) * t p))⁻¹) :=
    (Complex.continuous_sin.comp (continuous_const.mul ht_cont)).inv₀ fun p =>
      sin_pi_mul_ne_zero (by simp [t]; linarith) (by simp [t]; linarith)
  have hMel : Continuous (fun p => mellin wFn (s p + t p + 1)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (mellin_wFn_differentiableAt (by simp [s, t]; linarith)).continuousAt.comp
        (f := fun q => s q + t q + 1) ((hs_cont.add ht_cont).add continuous_const).continuousAt
  have hG_cont : Continuous (fun p => Gfn (s p) (t p)) :=
    ((((continuous_const.mul hR_cont).mul hZ_cont).mul (hSin1.add hSin2)).mul hMel)
  exact (hN_cont.mul hS_cont).mul hG_cont

lemma norm_Kfn24_le {N : ℕ} (hN : 2 ≤ N) {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1 / 8) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s t : ℂ,
      (1 + δ₀) / 2 ≤ s.re → s.re ≤ 9 / 16 →
      (1 + δ₀) / 2 ≤ t.re → t.re ≤ 9 / 16 →
      ‖Kfn24 N s t‖ ≤ M *
        (Real.exp (-|s.im|) * Real.exp (-(1 / 4) * |s.im + t.im|) +
          Real.exp (-|t.im|) * Real.exp (-(1 / 4) * |s.im + t.im|)) := by
  let Cbase : ℝ := (N : ℝ) * CS24 N * Real.pi * betaConst ^ 2 *
    ((8 / 7 + δ₀⁻¹) * (1 + δ₀⁻¹)) * mellinConst
  have hCbase : 0 ≤ Cbase := by
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    have hcs := CS24_nonneg N
    have hbc := betaConst_nonneg
    have hmc := mellinConst_nonneg
    dsimp [Cbase]
    positivity
  refine ⟨40 * Cbase, by positivity, ?_⟩
  intro s t hs0 hs1 ht0 ht1
  set z : ℂ := s + t - 1
  have hz_lo : δ₀ ≤ z.re := by simp [z]; linarith
  have hz_hi : z.re ≤ 1 / 8 := by simp [z]; linarith
  have hz_nn : 0 ≤ z.re := le_trans hδ0.le hz_lo
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hN_bd : ‖(N : ℂ) ^ z‖ ≤ (N : ℝ) := by
    have h := Complex.norm_cpow_eq_rpow_re_of_pos hN_pos z
    simp only [Complex.ofReal_natCast] at h
    rw [h]
    calc (N : ℝ) ^ z.re ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
      _ = (N : ℝ) := Real.rpow_one _
  have hS_bd : ‖Sfn24 N z‖ ≤ CS24 N := norm_Sfn24_le N hz_nn hz_hi
  have hR_bd : ‖Rfn s t‖ ≤ betaConst ^ 2 * (1 + |s.im|) * (1 + |t.im|) :=
    norm_Rfn_le (by linarith) (by linarith) (by linarith) (by linarith)
  have hZ_bd : ‖riemannZeta z * riemannZeta (1 + z) / z‖ ≤ (8 / 7 + δ₀⁻¹) * (1 + δ₀⁻¹) := by
    rw [mul_div_right_comm, norm_mul]
    exact mul_le_mul (norm_riemannZeta_div_le hδ0 hz_lo hz_hi)
      (norm_riemannZeta_one_add_le hδ0 hz_lo) (norm_nonneg _) (by positivity)
  have hSin_bd : ‖(Complex.sin ((Real.pi : ℂ) * s))⁻¹ + (Complex.sin ((Real.pi : ℂ) * t))⁻¹‖ ≤
      2 * Real.exp (-Real.pi * |s.im|) + 2 * Real.exp (-Real.pi * |t.im|) :=
    (norm_add_le _ _).trans (add_le_add
      (norm_inv_sin_strip_le (by linarith) hs1)
      (norm_inv_sin_strip_le (by linarith) ht1))
  have hMel_bd : ‖mellin wFn (s + t + 1)‖ ≤ mellinConst * Real.exp (-(1 / 2) * |s.im + t.im|) := by
    have him : (s + t + 1).im = s.im + t.im := by simp
    simpa [him] using norm_mellin_wFn_le (ζ := s + t + 1)
      (by simp; linarith) (by simp; linarith)
  have hK_norm : ‖Kfn24 N s t‖ =
      ‖(N : ℂ) ^ z‖ * ‖Sfn24 N z‖ * (Real.pi * ‖Rfn s t‖ *
        ‖riemannZeta z * riemannZeta (1 + z) / z‖ *
        ‖(Complex.sin ((Real.pi : ℂ) * s))⁻¹ + (Complex.sin ((Real.pi : ℂ) * t))⁻¹‖ *
        ‖mellin wFn (s + t + 1)‖) := by
    unfold Kfn24 Gfn
    simp only [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hterm1 := poly_exp_absorb s.im t.im
  have hterm2 : (1 + |s.im|) * (1 + |t.im|) * Real.exp (-Real.pi * |t.im|) *
      Real.exp (-(1 / 2) * |s.im + t.im|) ≤
      20 * (Real.exp (-|t.im|) * Real.exp (-(1 / 4) * |s.im + t.im|)) := by
    have h := poly_exp_absorb t.im s.im
    rw [add_comm t.im s.im] at h
    linarith
  have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
  have hcs_nn : 0 ≤ CS24 N := CS24_nonneg N
  have hNcs_nn : 0 ≤ (N : ℝ) * CS24 N := mul_nonneg hN_pos.le hcs_nn
  have hbc_nn : 0 ≤ betaConst := betaConst_nonneg
  have hmc_nn : 0 ≤ mellinConst := mellinConst_nonneg
  rw [hK_norm]
  calc ‖(N : ℂ) ^ z‖ * ‖Sfn24 N z‖ * (Real.pi * ‖Rfn s t‖ *
        ‖riemannZeta z * riemannZeta (1 + z) / z‖ *
        ‖(Complex.sin ((Real.pi : ℂ) * s))⁻¹ + (Complex.sin ((Real.pi : ℂ) * t))⁻¹‖ *
        ‖mellin wFn (s + t + 1)‖)
      ≤ (N : ℝ) * CS24 N * (Real.pi * (betaConst ^ 2 * (1 + |s.im|) * (1 + |t.im|)) *
          ((8 / 7 + δ₀⁻¹) * (1 + δ₀⁻¹)) *
          (2 * Real.exp (-Real.pi * |s.im|) + 2 * Real.exp (-Real.pi * |t.im|)) *
          (mellinConst * Real.exp (-(1 / 2) * |s.im + t.im|))) := by
        gcongr
    _ = 2 * Cbase *
          ((1 + |s.im|) * (1 + |t.im|) * Real.exp (-Real.pi * |s.im|) *
            Real.exp (-(1 / 2) * |s.im + t.im|) +
          (1 + |s.im|) * (1 + |t.im|) * Real.exp (-Real.pi * |t.im|) *
            Real.exp (-(1 / 2) * |s.im + t.im|)) := by
        dsimp [Cbase]; ring
    _ ≤ 2 * Cbase *
          (20 * (Real.exp (-|s.im|) * Real.exp (-(1 / 4) * |s.im + t.im|)) +
          20 * (Real.exp (-|t.im|) * Real.exp (-(1 / 4) * |s.im + t.im|))) := by
        exact mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
    _ = (40 * Cbase) *
          (Real.exp (-|s.im|) * Real.exp (-(1 / 4) * |s.im + t.im|) +
          Real.exp (-|t.im|) * Real.exp (-(1 / 4) * |s.im + t.im|)) := by ring

lemma main_invariance_24 :
    ∀ (N : ℕ), 2 ≤ N → ∀ d : ℝ, 0 < d → d ≤ 1 / 8 →
      MeasureTheory.Integrable (fun p : ℝ × ℝ => Kfn24 N (lineFn d p.1) (lineFn d p.2)) ∧
      (∫ p : ℝ × ℝ, Kfn24 N (lineFn d p.1) (lineFn d p.2)) =
        ∫ p : ℝ × ℝ, Kfn24 N (lineFn (1 / 96) p.1) (lineFn (1 / 96) p.2) := by
  intro N hN d hd0 hd1
  let d₁ : ℝ := 1 / 96
  let δ₀ : ℝ := min d d₁
  have hδ0 : 0 < δ₀ := lt_min hd0 (by norm_num)
  have hδ1 : δ₀ ≤ 1 / 8 := (min_le_left d d₁).trans hd1
  let σ₀ : ℝ := (1 + d) / 2
  let σ₁ : ℝ := (1 + d₁) / 2
  have hmin_ge : (1 + δ₀) / 2 ≤ min σ₀ σ₁ :=
    le_min
      (div_le_div_of_nonneg_right (add_le_add le_rfl (min_le_left d d₁)) (by norm_num))
      (div_le_div_of_nonneg_right (add_le_add le_rfl (min_le_right d d₁)) (by norm_num))
  have hmax_le : max σ₀ σ₁ ≤ 9 / 16 := max_le (by dsimp [σ₀]; linarith) (by dsimp [σ₁, d₁]; norm_num)
  have hmin_gt : (1 / 2 : ℝ) < min σ₀ σ₁ := by linarith
  have hmax_lt : max σ₀ σ₁ < (5 / 8 : ℝ) := by linarith
  rcases norm_Kfn24_le hN hδ0 hδ1 with ⟨M, hM0, hM⟩
  let H : ℝ → ℝ → ℝ × ℝ → ℂ := fun σ τ p =>
    Kfn24 N ((σ : ℂ) + (p.1 : ℂ) * Complex.I) ((τ : ℂ) + (p.2 : ℂ) * Complex.I)
  have hdom_int : Integrable (fun p : ℝ × ℝ =>
      M * (Real.exp (-|p.1|) * Real.exp (-(1 / 4) * |p.1 + p.2|) +
        Real.exp (-|p.2|) * Real.exp (-(1 / 4) * |p.1 + p.2|))) := by
    have h1 := integrable_exp_prod_left (a := 1) (b := 1 / 4) zero_lt_one (by norm_num)
    have h2 := integrable_exp_prod_right (a := 1) (b := 1 / 4) zero_lt_one (by norm_num)
    simpa [neg_one_mul] using (h1.add h2).const_mul M
  have hH_int : ∀ σ τ : ℝ, min σ₀ σ₁ ≤ σ → σ ≤ max σ₀ σ₁ →
      min σ₀ σ₁ ≤ τ → τ ≤ max σ₀ σ₁ → Integrable (H σ τ) := by
    intro σ τ hσ0 hσ1 hτ0 hτ1
    have hcont : Continuous (H σ τ) :=
      continuous_Kfn24_lines hN
        (lt_of_lt_of_le hmin_gt hσ0) (lt_of_le_of_lt hσ1 hmax_lt)
        (lt_of_lt_of_le hmin_gt hτ0) (lt_of_le_of_lt hτ1 hmax_lt)
    refine hdom_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    have hb := hM ((σ : ℂ) + (p.1 : ℂ) * Complex.I) ((τ : ℂ) + (p.2 : ℂ) * Complex.I)
      (by simp; exact le_trans hmin_ge hσ0) (by simp; exact le_trans hσ1 hmax_le)
      (by simp; exact le_trans hmin_ge hτ0) (by simp; exact le_trans hτ1 hmax_le)
    simpa [H] using hb
  have hInt00 : Integrable (H σ₀ σ₀) :=
    hH_int σ₀ σ₀ (min_le_left _ _) (le_max_left _ _) (min_le_left _ _) (le_max_left _ _)
  have hInt10 : Integrable (H σ₁ σ₀) :=
    hH_int σ₁ σ₀ (min_le_right _ _) (le_max_right _ _) (min_le_left _ _) (le_max_left _ _)
  have hInt11 : Integrable (H σ₁ σ₁) :=
    hH_int σ₁ σ₁ (min_le_right _ _) (le_max_right _ _) (min_le_right _ _) (le_max_right _ _)
  have hsubStrip : ∀ w : ℂ, min σ₀ σ₁ ≤ w.re → w.re ≤ max σ₀ σ₁ → w ∈ Strip :=
    fun w hlo hhi => ⟨lt_of_lt_of_le hmin_gt hlo, lt_of_le_of_lt hhi hmax_lt⟩
  have hstep1 : ∀ y : ℝ, (∫ x : ℝ, H σ₀ σ₀ (x, y)) = ∫ x : ℝ, H σ₁ σ₀ (x, y) := by
    intro y
    have htStrip : ((σ₀ : ℂ) + (y : ℂ) * Complex.I) ∈ Strip :=
      hsubStrip _ (by simp) (by simp)
    change (∫ x : ℝ, Kfn24 N ((σ₀ : ℂ) + (x : ℂ) * Complex.I) ((σ₀ : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ x : ℝ, Kfn24 N ((σ₁ : ℂ) + (x : ℂ) * Complex.I) ((σ₀ : ℂ) + (y : ℂ) * Complex.I)
    refine vertical_line_shift (f := fun s => Kfn24 N s ((σ₀ : ℂ) + (y : ℂ) * Complex.I))
      (C := 2 * M) (α := 1 / 4) (by norm_num)
      hsubStrip (differentiableOn_Kfn24_left hN htStrip) ?_
    intro σ x hσ0 hσ1
    have hb := hM ((σ : ℂ) + (x : ℂ) * Complex.I) ((σ₀ : ℂ) + (y : ℂ) * Complex.I)
      (by simp; exact le_trans hmin_ge hσ0) (by simp; exact le_trans hσ1 hmax_le)
      (by simp; exact le_trans hmin_ge (min_le_left σ₀ σ₁))
      (by simp; exact le_trans (le_max_left σ₀ σ₁) hmax_le)
    have him1 : ((σ : ℂ) + (x : ℂ) * Complex.I).im = x := by simp
    have him2 : ((σ₀ : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    rw [him1, him2] at hb
    calc ‖Kfn24 N ((σ : ℂ) + (x : ℂ) * Complex.I) ((σ₀ : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ M * (Real.exp (-|x|) * Real.exp (-(1 / 4) * |x + y|) +
            Real.exp (-|y|) * Real.exp (-(1 / 4) * |x + y|)) := hb
      _ ≤ M * (2 * Real.exp (-(1 / 4) * |x|)) :=
          mul_le_mul_of_nonneg_left (exp_dom_le_left x y) hM0
      _ = 2 * M * Real.exp (-(1 / 4) * |x|) := by ring
  have hstep2 : ∀ x : ℝ, (∫ y : ℝ, H σ₁ σ₀ (x, y)) = ∫ y : ℝ, H σ₁ σ₁ (x, y) := by
    intro x
    have hsStrip : ((σ₁ : ℂ) + (x : ℂ) * Complex.I) ∈ Strip :=
      hsubStrip _ (by simp) (by simp)
    change (∫ y : ℝ, Kfn24 N ((σ₁ : ℂ) + (x : ℂ) * Complex.I) ((σ₀ : ℂ) + (y : ℂ) * Complex.I)) =
      ∫ y : ℝ, Kfn24 N ((σ₁ : ℂ) + (x : ℂ) * Complex.I) ((σ₁ : ℂ) + (y : ℂ) * Complex.I)
    refine vertical_line_shift (f := fun t => Kfn24 N ((σ₁ : ℂ) + (x : ℂ) * Complex.I) t)
      (C := 2 * M) (α := 1 / 4) (by norm_num)
      hsubStrip (differentiableOn_Kfn24_right hN hsStrip) ?_
    intro τ y hτ0 hτ1
    have hb := hM ((σ₁ : ℂ) + (x : ℂ) * Complex.I) ((τ : ℂ) + (y : ℂ) * Complex.I)
      (by simp; exact le_trans hmin_ge (min_le_right σ₀ σ₁))
      (by simp; exact le_trans (le_max_right σ₀ σ₁) hmax_le)
      (by simp; exact le_trans hmin_ge hτ0) (by simp; exact le_trans hτ1 hmax_le)
    have him1 : ((σ₁ : ℂ) + (x : ℂ) * Complex.I).im = x := by simp
    have him2 : ((τ : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    rw [him1, him2] at hb
    have hdom_r : Real.exp (-|x|) * Real.exp (-(1 / 4) * |x + y|) +
        Real.exp (-|y|) * Real.exp (-(1 / 4) * |x + y|) ≤ 2 * Real.exp (-(1 / 4) * |y|) := by
      have h := exp_dom_le_left y x
      rw [add_comm y x] at h
      linarith
    calc ‖Kfn24 N ((σ₁ : ℂ) + (x : ℂ) * Complex.I) ((τ : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ M * (Real.exp (-|x|) * Real.exp (-(1 / 4) * |x + y|) +
            Real.exp (-|y|) * Real.exp (-(1 / 4) * |x + y|)) := hb
      _ ≤ M * (2 * Real.exp (-(1 / 4) * |y|)) :=
          mul_le_mul_of_nonneg_left hdom_r hM0
      _ = 2 * M * Real.exp (-(1 / 4) * |y|) := by ring
  refine ⟨hInt00, ?_⟩
  change (∫ p : ℝ × ℝ, H σ₀ σ₀ p ∂(volume.prod volume)) =
    ∫ p : ℝ × ℝ, H σ₁ σ₁ p ∂(volume.prod volume)
  calc (∫ p : ℝ × ℝ, H σ₀ σ₀ p ∂(volume.prod volume))
      = ∫ x : ℝ, ∫ y : ℝ, H σ₀ σ₀ (x, y) := MeasureTheory.integral_prod (H σ₀ σ₀) hInt00
    _ = ∫ y : ℝ, ∫ x : ℝ, H σ₀ σ₀ (x, y) :=
        MeasureTheory.integral_integral_swap (f := fun x y => H σ₀ σ₀ (x, y)) hInt00
    _ = ∫ y : ℝ, ∫ x : ℝ, H σ₁ σ₀ (x, y) :=
        MeasureTheory.integral_congr_ae (Eventually.of_forall hstep1)
    _ = ∫ x : ℝ, ∫ y : ℝ, H σ₁ σ₀ (x, y) :=
        (MeasureTheory.integral_integral_swap (f := fun x y => H σ₁ σ₀ (x, y)) hInt10).symm
    _ = ∫ x : ℝ, ∫ y : ℝ, H σ₁ σ₁ (x, y) :=
        MeasureTheory.integral_congr_ae (Eventually.of_forall hstep2)
    _ = ∫ p : ℝ × ℝ, H σ₁ σ₁ p ∂(volume.prod volume) :=
        (MeasureTheory.integral_prod (H σ₁ σ₁) hInt11).symm

theorem small_reflected_budget_24 (N : ℕ) (hN : 4000000000000000000 ≤ N)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 8) :
    MeasureTheory.Integrable (fun p : ℝ × ℝ => Kfn24 N (lineFn δ p.1) (lineFn δ p.2)) ∧
    ‖(∫ p : ℝ × ℝ, Kfn24 N (lineFn δ p.1) (lineFn δ p.2)) /
      (((N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ)‖ ≤ 1 / 4096 := by
  have hshift := main_invariance_24 N (by omega) δ hδ0 hδ1
  have hana := Conjectures.Goldbach.AlpogeRouteRatiosSqrtReflectedParityAnalytic
  dsimp only at hana
  have hG_eq :
      (fun p : ℝ × ℝ =>
        Gfn (lineFn (1 / 96) p.1) (lineFn (1 / 96) p.2)) =
      (fun p : ℝ × ℝ =>
        (Real.pi : ℂ) *
          (Complex.Gamma ((((1 + 1 / 96) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I + 1 / 2) *
            Complex.Gamma ((((1 + 1 / 96) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I + 1 / 2) /
            (Complex.Gamma ((((1 + 1 / 96) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I) *
              Complex.Gamma ((((1 + 1 / 96) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) *
              ((((1 + 1 / 96) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
                ((((1 + 1 / 96) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)))) *
          (riemannZeta ((((1 + 1 / 96) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
            ((((1 + 1 / 96) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) - 1) *
            riemannZeta (1 + ((((1 + 1 / 96) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
              ((((1 + 1 / 96) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) - 1)) /
            ((((1 + 1 / 96) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
              ((((1 + 1 / 96) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) - 1)) *
          ((Complex.sin ((Real.pi : ℂ) *
              ((((1 + 1 / 96) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I)))⁻¹ +
            (Complex.sin ((Real.pi : ℂ) *
              ((((1 + 1 / 96) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)))⁻¹) *
          mellin (fun x : ℝ => ((Real.exp (20 * (1 - x)) *
            (if x = 1 then 1 else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))) ^ 2 : ℝ) : ℂ))
            ((((1 + 1 / 96) / 2 : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I +
              ((((1 + 1 / 96) / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) + 1)) := by
    funext p
    have hw_eq : (fun x : ℝ => ((Real.exp (20 * (1 - x)) *
        (if x = 1 then 1 else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))) ^ 2 : ℝ) : ℂ)) =
        wFn := by
      funext x
      unfold wFn wR sincR
      by_cases hx : x = 1 <;> simp [hx]
    simp only [Gfn, Rfn, lineFn, hw_eq]
  have hG_int : MeasureTheory.Integrable (fun p : ℝ × ℝ =>
      Gfn (lineFn (1 / 96) p.1) (lineFn (1 / 96) p.2)) := by
    rw [hG_eq]; exact hana.1
  have hG_bd : (∫ p : ℝ × ℝ, ‖Gfn (lineFn (1 / 96) p.1) (lineFn (1 / 96) p.2)‖) /
      (2 * Real.pi) ^ 2 ≤ 570000000 := by
    simp_rw [congrFun hG_eq]
    exact hana.2
  have hK96_int : MeasureTheory.Integrable (fun p : ℝ × ℝ =>
      Kfn24 N (lineFn (1 / 96) p.1) (lineFn (1 / 96) p.2)) :=
    (main_invariance_24 N (by omega) (1 / 96) (by norm_num) (by norm_num)).1
  have hK96_norm : ∀ p : ℝ × ℝ,
      ‖Kfn24 N (lineFn (1 / 96) p.1) (lineFn (1 / 96) p.2)‖ ≤
      ((N : ℝ) ^ (1 / 96 : ℝ) * 80000) *
        ‖Gfn (lineFn (1 / 96) p.1) (lineFn (1 / 96) p.2)‖ := by
    intro p
    unfold Kfn24
    set s := lineFn (1 / 96) p.1
    set t := lineFn (1 / 96) p.2
    set z := s + t - 1
    have hzre : z.re = 1 / 96 := by
      dsimp only [z, s, t, lineFn]
      simp [Complex.mul_re]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hNz : ‖(N : ℂ) ^ z‖ = (N : ℝ) ^ (1 / 96 : ℝ) := by
      have h := Complex.norm_cpow_eq_rpow_re_of_pos hNpos z
      simp only [Complex.ofReal_natCast, hzre] at h
      exact h
    have hSbd : ‖Sfn24 N z‖ ≤ 80000 := norm_Sfn24_small_at_96 N hzre
    rw [norm_mul, norm_mul, hNz]
    have h1 : (N : ℝ) ^ (1 / 96 : ℝ) * ‖Sfn24 N z‖ ≤ (N : ℝ) ^ (1 / 96 : ℝ) * 80000 :=
      mul_le_mul_of_nonneg_left hSbd (by positivity)
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  refine ⟨hshift.1, ?_⟩
  rw [hshift.2, norm_div, Complex.norm_real, Real.norm_eq_abs]
  have hφ_pos : (0 : ℝ) < (N.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < N)
  have h2pi_pos : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
  rw [abs_of_pos (mul_pos hφ_pos h2pi_pos)]
  have h1 : ‖∫ p : ℝ × ℝ, Kfn24 N (lineFn (1 / 96) p.1) (lineFn (1 / 96) p.2)‖ ≤
      ∫ p : ℝ × ℝ, ‖Kfn24 N (lineFn (1 / 96) p.1) (lineFn (1 / 96) p.2)‖ :=
    MeasureTheory.norm_integral_le_integral_norm _
  have h2 : (∫ p : ℝ × ℝ, ‖Kfn24 N (lineFn (1 / 96) p.1) (lineFn (1 / 96) p.2)‖) ≤
      ((N : ℝ) ^ (1 / 96 : ℝ) * 80000) *
        ∫ p : ℝ × ℝ, ‖Gfn (lineFn (1 / 96) p.1) (lineFn (1 / 96) p.2)‖ := by
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_mono hK96_int.norm (hG_int.norm.const_mul _) hK96_norm
  have hdiv : ‖∫ p : ℝ × ℝ, Kfn24 N (lineFn (1 / 96) p.1) (lineFn (1 / 96) p.2)‖ /
      ((N.totient : ℝ) * (2 * Real.pi) ^ 2) ≤
      ((N : ℝ) ^ (1 / 96 : ℝ) * 80000 *
        ((∫ p : ℝ × ℝ, ‖Gfn (lineFn (1 / 96) p.1) (lineFn (1 / 96) p.2)‖) / (2 * Real.pi) ^ 2)) /
        (N.totient : ℝ) := by
    have h3 := div_le_div_of_nonneg_right (h1.trans h2) (mul_pos hφ_pos h2pi_pos).le
    have hre : ((N : ℝ) ^ (1 / 96 : ℝ) * 80000 *
        ∫ p : ℝ × ℝ, ‖Gfn (lineFn (1 / 96) p.1) (lineFn (1 / 96) p.2)‖) /
        ((N.totient : ℝ) * (2 * Real.pi) ^ 2) =
        ((N : ℝ) ^ (1 / 96 : ℝ) * 80000 *
          ((∫ p : ℝ × ℝ, ‖Gfn (lineFn (1 / 96) p.1) (lineFn (1 / 96) p.2)‖) / (2 * Real.pi) ^ 2)) /
          (N.totient : ℝ) := by ring
    linarith
  exact hdiv.trans (reflected_scalar_bound N hN
    (SqrtPrincipalEndpoint.totient_bound (by omega))
    ((∫ p : ℝ × ℝ, ‖Gfn (lineFn (1 / 96) p.1) (lineFn (1 / 96) p.2)‖) / (2 * Real.pi) ^ 2)
    (div_nonneg (MeasureTheory.integral_nonneg fun _ => norm_nonneg _) h2pi_pos.le)
    hG_bd)

end
end OneSidedOscSmallReflected

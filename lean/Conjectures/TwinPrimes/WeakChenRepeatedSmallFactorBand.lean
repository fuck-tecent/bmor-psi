import Mathlib
import Conjectures.TwinPrimes.CofactorTwoLinearSieve

/-!
# Second moment for shifted-prime witnesses sharing the smaller prime factor

Using `Conjectures.TwinPrimes.CofactorTwoLinearSieve` for the pointwise upper bound
`F(r) ≪ (X / r) / (log X)^2` together with Chebyshev's dyadic prime count bound
`π(2m) - π(m) ≤ (log 4) m / log m`, we prove
`∑_{r ∈ S} F(r) * (F(r) - 1) ≤ C * X^2 / (R * (log X)^5)` for all sufficiently large `X`.
-/

noncomputable section

namespace Conjectures.TwinPrimes.WeakChenRepeatedSmallFactorBand_aux

private lemma prod_primes_dvd_of_dvd {P : Finset ℕ} {n : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ∣ n) : (∏ p ∈ P, p) ∣ n := by
  classical
  induction P using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have haP := hP a (Finset.mem_insert_self a s)
    have hsDvd : (∏ p ∈ s, p) ∣ n := ih fun p hp => hP p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hpP := (hP p (Finset.mem_insert_of_mem hp)).1
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (Nat.coprime_primes haP.1 hpP).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd haP.2 hsDvd

private lemma prime_dvd_central_choose {m p : ℕ} (hp : p.Prime) (hm : m < p) (h2m : p ≤ 2 * m) :
    p ∣ Nat.choose (2 * m) m := by
  have hfac := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
  have hsub : 2 * m - m = m := by omega
  rw [hsub] at hfac
  have hdvd_2m : p ∣ (2 * m).factorial := hp.dvd_factorial.mpr h2m
  rw [← hfac] at hdvd_2m
  have hnot_m : ¬ p ∣ m.factorial := by
    intro h
    have := hp.dvd_factorial.mp h
    omega
  rcases hp.dvd_mul.mp hdvd_2m with h1 | h2
  · rcases hp.dvd_mul.mp h1 with hch | hm'
    · exact hch
    · exact absurd hm' hnot_m
  · exact absurd h2 hnot_m

private lemma choose_two_mul_le_four_pow (m : ℕ) : Nat.choose (2 * m) m ≤ 4 ^ m := by
  have hsum : ∑ k ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) k = 2 ^ (2 * m) :=
    Nat.sum_range_choose (2 * m)
  have hmem : m ∈ Finset.range (2 * m + 1) := Finset.mem_range.mpr (by omega)
  have hle : Nat.choose (2 * m) m ≤ ∑ k ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) k :=
    Finset.single_le_sum (f := fun k => Nat.choose (2 * m) k) (fun _ _ => Nat.zero_le _) hmem
  have hpow : 2 ^ (2 * m) = 4 ^ m := by
    rw [pow_mul]
    norm_num
  omega

private lemma dyadic_prime_count_Ico {m : ℕ} (hm : 2 ≤ m) :
    (((Finset.Ico m (2 * m)).filter Nat.Prime).card : ℝ) ≤
      (2 * Real.log 4) * (m : ℝ) / Real.log (m : ℝ) := by
  set P := (Finset.Ioc m (2 * m)).filter Nat.Prime
  have hP_dvd : (∏ p ∈ P, p) ∣ Nat.choose (2 * m) m := by
    refine prod_primes_dvd_of_dvd fun p hp => ?_
    have hp' := Finset.mem_filter.mp hp
    have hIoc := Finset.mem_Ioc.mp hp'.1
    exact ⟨hp'.2, prime_dvd_central_choose hp'.2 hIoc.1 hIoc.2⟩
  have hpos_ch : 0 < Nat.choose (2 * m) m := Nat.choose_pos (by omega)
  have hpow_le : m ^ P.card ≤ 4 ^ m := by
    calc
      m ^ P.card = ∏ _p ∈ P, m := by simp
      _ ≤ ∏ p ∈ P, p := by
        refine Finset.prod_le_prod fun p hp => ?_
        exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le
      _ ≤ Nat.choose (2 * m) m := Nat.le_of_dvd hpos_ch hP_dvd
      _ ≤ 4 ^ m := choose_two_mul_le_four_pow m
  have hpowR : (m : ℝ) ^ P.card ≤ (4 : ℝ) ^ m := by
    have h1 : ((m ^ P.card : ℕ) : ℝ) ≤ ((4 ^ m : ℕ) : ℝ) := by exact_mod_cast hpow_le
    simpa using h1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlog := Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow, Real.log_pow] at hlog
  have hP_card : (P.card : ℝ) ≤ Real.log 4 * (m : ℝ) / Real.log (m : ℝ) := by
    rw [le_div_iff₀ hlogm_pos]
    linarith
  have hIco_sub : (Finset.Ico m (2 * m)).filter Nat.Prime ⊆ insert m P := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hIco := Finset.mem_Ico.mp hp'.1
    rcases eq_or_lt_of_le hIco.1 with rfl | hlt
    · exact Finset.mem_insert_self m P
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlt, hIco.2.le⟩, hp'.2⟩)
  have hcard_Ico : ((Finset.Ico m (2 * m)).filter Nat.Prime).card ≤ P.card + 1 :=
    (Finset.card_le_card hIco_sub).trans (Finset.card_insert_le m P)
  have hlog4_ge1 : 1 ≤ Real.log 4 := by
    have h1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hlogm_le : Real.log (m : ℝ) ≤ (m : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hm_pos]
  have hone_le : (1 : ℝ) ≤ Real.log 4 * (m : ℝ) / Real.log (m : ℝ) := by
    rw [le_div_iff₀ hlogm_pos]
    nlinarith
  have hcardR : (((Finset.Ico m (2 * m)).filter Nat.Prime).card : ℝ) ≤ (P.card : ℝ) + 1 := by
    exact_mod_cast hcard_Ico
  have hsum_eq :
      Real.log 4 * (m : ℝ) / Real.log (m : ℝ) + Real.log 4 * (m : ℝ) / Real.log (m : ℝ) =
        (2 * Real.log 4) * (m : ℝ) / Real.log (m : ℝ) := by
    ring
  linarith

private lemma geom_half_sum_le_two (N : ℕ) :
    ∑ k ∈ Finset.range N, ((1 / 2 : ℝ) ^ k) ≤ 2 := by
  suffices h : ∑ k ∈ Finset.range N, ((1 / 2 : ℝ) ^ k) = 2 - 2 * (1 / 2 : ℝ) ^ N by
    rw [h]
    have : 0 ≤ 2 * (1 / 2 : ℝ) ^ N := by positivity
    linarith
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma rpow_nine_twentieths_le {X r : ℕ} (hXr : X ^ 9 ≤ r ^ 20) :
    (X : ℝ) ^ (9 / 20 : ℝ) ≤ (r : ℝ) := by
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := by positivity
  have hrnn : (0 : ℝ) ≤ (r : ℝ) := by positivity
  have hpow : (X : ℝ) ^ (9 : ℝ) ≤ (r : ℝ) ^ (20 : ℝ) := by
    have h1 : ((X ^ 9 : ℕ) : ℝ) ≤ ((r ^ 20 : ℕ) : ℝ) := by exact_mod_cast hXr
    simpa [Real.rpow_natCast] using h1
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hXnn 9) hpow (by norm_num : (0 : ℝ) ≤ 1 / 20)
  rw [← Real.rpow_mul hXnn, ← Real.rpow_mul hrnn] at h2
  norm_num at h2
  simpa using h2

private lemma r_le_rpow_49_100 {X r : ℕ} (hrX : r ^ 100 ≤ X ^ 49) :
    (r : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ) := by
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := by positivity
  have hrnn : (0 : ℝ) ≤ (r : ℝ) := by positivity
  have hpow : (r : ℝ) ^ (100 : ℝ) ≤ (X : ℝ) ^ (49 : ℝ) := by
    have h1 : ((r ^ 100 : ℕ) : ℝ) ≤ ((X ^ 49 : ℕ) : ℝ) := by exact_mod_cast hrX
    simpa [Real.rpow_natCast] using h1
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hrnn 100) hpow (by norm_num : (0 : ℝ) ≤ 1 / 100)
  rw [← Real.rpow_mul hrnn, ← Real.rpow_mul hXnn] at h2
  norm_num at h2
  simpa using h2

private lemma sum_biUnion_le_nonneg {ι α : Type*} [DecidableEq α] {s : Finset ι}
    {t : ι → Finset α} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hinter : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
    linarith

private lemma sum_inv_sq_dyadic {X R : ℕ} {S : Finset ℕ}
    (hX : 10 ^ 8 ≤ X) (hR2 : 2 ≤ R)
    (hR_ge : (X : ℝ) ^ (9 / 20 : ℝ) ≤ (R : ℝ))
    (hS : ∀ r ∈ S, r.Prime ∧ R ≤ r ∧ r ≤ X) :
    ∑ r ∈ S, (1 : ℝ) / ((r : ℝ) ^ 2) ≤
      (80 * Real.log 4 / 9) / ((R : ℝ) * Real.log (X : ℝ)) := by
  set K := Nat.log 2 X + 1
  let B : ℕ → Finset ℕ := fun k =>
    (Finset.Ico (2 ^ k * R) (2 ^ (k + 1) * R)).filter Nat.Prime
  have hS_sub : S ⊆ (Finset.range K).biUnion B := by
    intro r hr
    obtain ⟨hrP, hRr, hrX⟩ := hS r hr
    set k := Nat.log 2 (r / R)
    have hq_pos : 1 ≤ r / R := (Nat.le_div_iff_mul_le (by omega : 0 < R)).mpr (by omega)
    have hk_lt : k < K := by
      have hdiv_le : r / R ≤ X := (Nat.div_le_self r R).trans hrX
      have hlog_le : Nat.log 2 (r / R) ≤ Nat.log 2 X := Nat.log_mono_right hdiv_le
      omega
    have hpow_le : 2 ^ k ≤ r / R := Nat.pow_log_le_self 2 (by omega)
    have hlt_pow : r / R < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (r / R)
    have hlow : 2 ^ k * R ≤ r := by
      calc
        2 ^ k * R ≤ (r / R) * R := Nat.mul_le_mul_right R hpow_le
        _ ≤ r := Nat.div_mul_le_self r R
    have hhigh : r < 2 ^ (k + 1) * R := by
      have h1 : r < (r / R + 1) * R := by
        have hmod := Nat.div_add_mod r R
        have hlt := Nat.mod_lt r (by omega : 0 < R)
        nlinarith
      have h2 : (r / R + 1) * R ≤ 2 ^ (k + 1) * R := Nat.mul_le_mul_right R (by omega)
      omega
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlow, hhigh⟩, hrP⟩
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlogR_ge : (9 / 20 : ℝ) * Real.log (X : ℝ) ≤ Real.log (R : ℝ) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (X : ℝ)) _) hR_ge
    rwa [Real.log_rpow (by positivity : (0 : ℝ) < (X : ℝ))] at h1
  have hsum_step : ∑ r ∈ S, (1 : ℝ) / ((r : ℝ) ^ 2) ≤
      ∑ k ∈ Finset.range K, ∑ r ∈ B k, (1 : ℝ) / ((r : ℝ) ^ 2) := by
    calc
      ∑ r ∈ S, (1 : ℝ) / ((r : ℝ) ^ 2)
          ≤ ∑ r ∈ (Finset.range K).biUnion B, (1 : ℝ) / ((r : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => by positivity)
      _ ≤ ∑ k ∈ Finset.range K, ∑ r ∈ B k, (1 : ℝ) / ((r : ℝ) ^ 2) :=
            sum_biUnion_le_nonneg (fun _ => by positivity)
  have hblock : ∀ k ∈ Finset.range K,
      ∑ r ∈ B k, (1 : ℝ) / ((r : ℝ) ^ 2) ≤
        ((2 * Real.log 4) / ((R : ℝ) * Real.log (R : ℝ))) * ((1 / 2 : ℝ) ^ k) := by
    intro k _
    set m := 2 ^ k * R
    have hRm : R ≤ m := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      exact Nat.le_mul_of_pos_left R h1
    have hm2 : 2 ≤ m := hR2.trans hRm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hlogm_ge : Real.log (R : ℝ) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hRm)
    have hBk_eq : B k = (Finset.Ico m (2 * m)).filter Nat.Prime := by
      dsimp [B, m]
      have h2m : 2 ^ (k + 1) * R = 2 * (2 ^ k * R) := by ring
      rw [h2m]
    have hcard := dyadic_prime_count_Ico hm2
    rw [← hBk_eq] at hcard
    have hterm : ∀ r ∈ B k, (1 : ℝ) / ((r : ℝ) ^ 2) ≤ (1 : ℝ) / ((m : ℝ) ^ 2) := by
      intro r hr
      have hm_le_r : (m : ℝ) ≤ (r : ℝ) := by
        exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).1
      exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hm_pos 2)
        (pow_le_pow_left₀ hm_pos.le hm_le_r 2)
    have hm_cast : (m : ℝ) = (2 : ℝ) ^ k * (R : ℝ) := by
      dsimp [m]; push_cast; rfl
    calc
      ∑ r ∈ B k, (1 : ℝ) / ((r : ℝ) ^ 2)
          ≤ ∑ _r ∈ B k, (1 : ℝ) / ((m : ℝ) ^ 2) := Finset.sum_le_sum hterm
      _ = ((B k).card : ℝ) * ((1 : ℝ) / ((m : ℝ) ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * Real.log 4) * (m : ℝ) / Real.log (m : ℝ)) * ((1 : ℝ) / ((m : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (2 * Real.log 4) / ((m : ℝ) * Real.log (m : ℝ)) := by
            have hmne : (m : ℝ) ≠ 0 := hm_pos.ne'
            have hlmne : Real.log (m : ℝ) ≠ 0 := hlogm_pos.ne'
            field_simp
      _ ≤ (2 * Real.log 4) / ((m : ℝ) * Real.log (R : ℝ)) := by
            refine div_le_div_of_nonneg_left (by positivity) (mul_pos hm_pos hlogR_pos) ?_
            exact mul_le_mul_of_nonneg_left hlogm_ge hm_pos.le
      _ = ((2 * Real.log 4) / ((R : ℝ) * Real.log (R : ℝ))) * ((1 / 2 : ℝ) ^ k) := by
            rw [hm_cast, one_div_pow]
            have hRne : (R : ℝ) ≠ 0 := by positivity
            have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
            have hlRne : Real.log (R : ℝ) ≠ 0 := hlogR_pos.ne'
            field_simp
  calc
    ∑ r ∈ S, (1 : ℝ) / ((r : ℝ) ^ 2)
        ≤ ∑ k ∈ Finset.range K,
            ((2 * Real.log 4) / ((R : ℝ) * Real.log (R : ℝ))) * ((1 / 2 : ℝ) ^ k) :=
          hsum_step.trans (Finset.sum_le_sum hblock)
    _ = ((2 * Real.log 4) / ((R : ℝ) * Real.log (R : ℝ))) *
          ∑ k ∈ Finset.range K, ((1 / 2 : ℝ) ^ k) := by rw [← Finset.mul_sum]
    _ ≤ ((2 * Real.log 4) / ((R : ℝ) * Real.log (R : ℝ))) * 2 :=
          mul_le_mul_of_nonneg_left (geom_half_sum_le_two K) (by positivity)
    _ = (4 * Real.log 4) / ((R : ℝ) * Real.log (R : ℝ)) := by ring
    _ ≤ (4 * Real.log 4) / ((R : ℝ) * ((9 / 20 : ℝ) * Real.log (X : ℝ))) := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          exact mul_le_mul_of_nonneg_left hlogR_ge (by positivity)
    _ = (80 * Real.log 4 / 9) / ((R : ℝ) * Real.log (X : ℝ)) := by ring

private lemma single_r_bound {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hSieve : ∀ (Y r : ℕ), 3 ≤ Y → r.Prime → 2 < r →
      ((((Finset.Ioc Y (2 * Y)).filter (fun s => s.Prime ∧ (r * s - 2).Prime)).card : ℕ) : ℝ) ≤
        C₁ * (Y : ℝ) / (Real.log (Y : ℝ)) ^ 2)
    {X r : ℕ} (hX : 10 ^ 8 ≤ X) (hrP : r.Prime) (hXr : X ^ 9 ≤ r ^ 20) (hrX : r ^ 100 ≤ X ^ 49) :
    let F_r := ((Finset.range (X + 1)).filter (fun q =>
      r < q ∧ q.Prime ∧ (r * q - 2).Prime ∧ X < 2 * (r * q) ∧ r * q ≤ X)).card
    ((F_r * (F_r - 1) : ℕ) : ℝ) ≤
      (8 * C₁ + 1) ^ 2 * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4) * ((1 : ℝ) / ((r : ℝ) ^ 2)) := by
  intro F_r
  have hr_gt2 : 2 < r := by
    by_contra hle2
    have hr2 : r ≤ 2 := by omega
    have h1 : r ^ 20 ≤ 2 ^ 20 := Nat.pow_le_pow_left hr2 20
    have h2 : (10 ^ 8) ^ 9 ≤ X ^ 9 := Nat.pow_le_pow_left hX 9
    have h3 : 2 ^ 20 < (10 ^ 8) ^ 9 := by norm_num
    omega
  have h64r : 64 ^ 100 ≤ X ^ 26 := by
    have h1 : (64 : ℕ) ^ 100 = (64 ^ 4) ^ 25 := by rw [← pow_mul]
    have h2 : (64 ^ 4 : ℕ) ≤ 10 ^ 8 := by norm_num
    have h3 : (64 ^ 4) ^ 25 ≤ (10 ^ 8) ^ 25 := Nat.pow_le_pow_left h2 25
    have h4 : (10 ^ 8) ^ 25 ≤ (10 ^ 8) ^ 26 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    have h5 : (10 ^ 8) ^ 26 ≤ X ^ 26 := Nat.pow_le_pow_left hX 26
    omega
  have h6r_le_X : 6 * r ≤ X := by
    have h1 : (6 * r) ^ 100 ≤ X ^ 100 := by
      calc
        (6 * r) ^ 100 = 6 ^ 100 * r ^ 100 := mul_pow 6 r 100
        _ ≤ 64 ^ 100 * X ^ 49 := Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) 100) hrX
        _ ≤ X ^ 26 * X ^ 49 := Nat.mul_le_mul_right _ h64r
        _ = X ^ 75 := (pow_add X 26 49).symm
        _ ≤ X ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
    exact le_of_pow_le_pow_left₀ (by norm_num : 100 ≠ 0) (Nat.zero_le _) h1
  set Y := X / (2 * r)
  have hY3 : 3 ≤ Y := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * r)).mpr (by omega)
  have hY_le_real : (Y : ℝ) ≤ (X : ℝ) / (2 * (r : ℝ)) := by
    have h1 : ((X / (2 * r) : ℕ) : ℝ) ≤ (X : ℝ) / ((2 * r : ℕ) : ℝ) := Nat.cast_div_le
    simpa [Y] using h1
  have hY_ge_X4r : (X : ℝ) / (4 * (r : ℝ)) ≤ (Y : ℝ) := by
    have hnat : X < 2 * r * (Y + 1) := by
      have hdiv := Nat.div_add_mod X (2 * r)
      have hmod := Nat.mod_lt X (by omega : 0 < 2 * r)
      dsimp [Y]
      nlinarith
    have hreal : (X : ℝ) < 2 * (r : ℝ) * ((Y : ℝ) + 1) := by exact_mod_cast hnat
    have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y)
    have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (r : ℝ))]
    nlinarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hr_rpow : (r : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ) := r_le_rpow_49_100 hrX
  have h64_rpow : (64 : ℝ) ≤ (X : ℝ) ^ (26 / 100 : ℝ) := by
    have h1 : (64 : ℝ) ^ (100 : ℝ) ≤ (X : ℝ) ^ (26 : ℝ) := by
      have h100 : (100 : ℝ) = ((100 : ℕ) : ℝ) := by norm_num
      have h26 : (26 : ℝ) = ((26 : ℕ) : ℝ) := by norm_num
      rw [h100, h26, Real.rpow_natCast, Real.rpow_natCast]
      exact_mod_cast h64r
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 100)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 64), ← Real.rpow_mul hXpos.le] at h2
    have hL : (100 : ℝ) * (1 / 100 : ℝ) = 1 := by norm_num
    have hR : (26 : ℝ) * (1 / 100 : ℝ) = 26 / 100 := by norm_num
    rw [hL, hR, Real.rpow_one] at h2
    exact h2
  have hY_ge_rpow : (X : ℝ) ^ (1 / 4 : ℝ) ≤ (Y : ℝ) := by
    have h4r_le : 4 * (r : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) := by
      calc
        4 * (r : ℝ) ≤ 64 * (X : ℝ) ^ (49 / 100 : ℝ) := by nlinarith [hr_rpow]
        _ ≤ (X : ℝ) ^ (26 / 100 : ℝ) * (X : ℝ) ^ (49 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_right h64_rpow (by positivity)
        _ = (X : ℝ) ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_add hXpos]; norm_num
    have hdiv : (X : ℝ) ^ (1 / 4 : ℝ) ≤ (X : ℝ) / (4 * (r : ℝ)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (r : ℝ))]
      calc
        (X : ℝ) ^ (1 / 4 : ℝ) * (4 * (r : ℝ))
            ≤ (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_left h4r_le (by positivity)
        _ = (X : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
    exact hdiv.trans hY_ge_X4r
  have hlogY_ge : (1 / 4 : ℝ) * Real.log (X : ℝ) ≤ Real.log (Y : ℝ) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hXpos _) hY_ge_rpow
    rwa [Real.log_rpow hXpos] at h1
  have hsub :
      (Finset.range (X + 1)).filter (fun q =>
        r < q ∧ q.Prime ∧ (r * q - 2).Prime ∧ X < 2 * (r * q) ∧ r * q ≤ X) ⊆
      insert (2 * Y + 1) ((Finset.Ioc Y (2 * Y)).filter (fun s => s.Prime ∧ (r * s - 2).Prime)) := by
    intro q hq
    have hq' := (Finset.mem_filter.mp hq).2
    have hYq : Y < q := by
      have h1 : 2 * r * Y ≤ X := Nat.mul_div_le X (2 * r)
      have h2 : 2 * r * Y < 2 * r * q := by linarith [hq'.2.2.2.1]
      exact (Nat.mul_lt_mul_left (by omega : 0 < 2 * r)).mp h2
    have hq_le : q ≤ 2 * Y + 1 := by
      have h1 : X < 2 * r * (Y + 1) := by
        have hdiv := Nat.div_add_mod X (2 * r)
        have hmod := Nat.mod_lt X (by omega : 0 < 2 * r)
        dsimp [Y]
        nlinarith
      have h2 : r * q < r * (2 * Y + 2) := by linarith [hq'.2.2.2.2]
      have h3 : q < 2 * Y + 2 := (Nat.mul_lt_mul_left (by omega : 0 < r)).mp h2
      omega
    rcases eq_or_lt_of_le hq_le with rfl | hlt
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hYq, by omega⟩, ?_⟩)
      exact ⟨hq'.2.1, hq'.2.2.1⟩
  have hF_nat : F_r ≤ ((Finset.Ioc Y (2 * Y)).filter (fun s => s.Prime ∧ (r * s - 2).Prime)).card + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hF_sieve := hSieve Y r hY3 hrP hr_gt2
  have hlogX_rpow : Real.log (X : ℝ) ≤ 8 * (X : ℝ) ^ (1 / 8 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hXpos (1 / 8 : ℝ))
    rw [Real.log_rpow hXpos] at h1
    linarith
  have hone_le_term : (1 : ℝ) ≤ (X : ℝ) / ((r : ℝ) * (Real.log (X : ℝ)) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hlog2 : (Real.log (X : ℝ)) ^ 2 ≤ 64 * (X : ℝ) ^ (1 / 4 : ℝ) := by
      calc
        (Real.log (X : ℝ)) ^ 2 ≤ (8 * (X : ℝ) ^ (1 / 8 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hlogX_pos.le hlogX_rpow 2
        _ = 64 * ((X : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := by ring
        _ = 64 * (X : ℝ) ^ (1 / 4 : ℝ) := by
          congr 1
          rw [← Real.rpow_natCast ((X : ℝ) ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hXpos.le]
          norm_num
    calc
      1 * ((r : ℝ) * (Real.log (X : ℝ)) ^ 2)
          ≤ (X : ℝ) ^ (49 / 100 : ℝ) * (64 * (X : ℝ) ^ (1 / 4 : ℝ)) := by
            simpa using mul_le_mul hr_rpow hlog2 (by positivity) (by positivity)
      _ = 64 * ((X : ℝ) ^ (49 / 100 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ ≤ (X : ℝ) ^ (26 / 100 : ℝ) * ((X : ℝ) ^ (49 / 100 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right h64_rpow (by positivity)
      _ = (X : ℝ) := by
            rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
            norm_num
  have hF_real : (F_r : ℝ) ≤ (8 * C₁ + 1) * ((X : ℝ) / ((r : ℝ) * (Real.log (X : ℝ)) ^ 2)) := by
    have h1 : (F_r : ℝ) ≤
        ((((Finset.Ioc Y (2 * Y)).filter (fun s => s.Prime ∧ (r * s - 2).Prime)).card : ℕ) : ℝ) + 1 := by
      exact_mod_cast hF_nat
    have h2 : C₁ * (Y : ℝ) / (Real.log (Y : ℝ)) ^ 2 ≤
        8 * C₁ * ((X : ℝ) / ((r : ℝ) * (Real.log (X : ℝ)) ^ 2)) := by
      have hnum : C₁ * (Y : ℝ) ≤ C₁ * ((X : ℝ) / (2 * (r : ℝ))) :=
        mul_le_mul_of_nonneg_left hY_le_real hC₁.le
      have hden : ((1 / 4 : ℝ) * Real.log (X : ℝ)) ^ 2 ≤ (Real.log (Y : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlogY_ge 2
      have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
      calc
        C₁ * (Y : ℝ) / (Real.log (Y : ℝ)) ^ 2
            ≤ C₁ * ((X : ℝ) / (2 * (r : ℝ))) / ((1 / 4 : ℝ) * Real.log (X : ℝ)) ^ 2 := hdiv
        _ = 8 * C₁ * ((X : ℝ) / ((r : ℝ) * (Real.log (X : ℝ)) ^ 2)) := by
            have hrne : (r : ℝ) ≠ 0 := by positivity
            have hlne : Real.log (X : ℝ) ≠ 0 := hlogX_pos.ne'
            field_simp
            ring
    have h3 : (F_r : ℝ) ≤ 8 * C₁ * ((X : ℝ) / ((r : ℝ) * (Real.log (X : ℝ)) ^ 2)) + 1 := by
      linarith
    linarith
  have hFsq : ((F_r * (F_r - 1) : ℕ) : ℝ) ≤ (F_r : ℝ) ^ 2 := by
    have hnat : F_r * (F_r - 1) ≤ F_r * F_r := Nat.mul_le_mul_left F_r (Nat.sub_le F_r 1)
    have hreal : ((F_r * (F_r - 1) : ℕ) : ℝ) ≤ ((F_r * F_r : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [sq] using hreal
  calc
    ((F_r * (F_r - 1) : ℕ) : ℝ) ≤ (F_r : ℝ) ^ 2 := hFsq
    _ ≤ ((8 * C₁ + 1) * ((X : ℝ) / ((r : ℝ) * (Real.log (X : ℝ)) ^ 2))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hF_real 2
    _ = (8 * C₁ + 1) ^ 2 * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4) * ((1 : ℝ) / ((r : ℝ) ^ 2)) := by
        ring

end Conjectures.TwinPrimes.WeakChenRepeatedSmallFactorBand_aux

theorem Conjectures.TwinPrimes.WeakChenRepeatedSmallFactorBand :
  (by
    classical
    exact
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
        let R : ℕ := ⌈(X : ℝ)^(9/20 : ℝ)⌉₊
        let S := (Finset.range (X+1)).filter (fun r => r.Prime ∧ X^9 ≤ r^20 ∧ r^100 ≤ X^49)
        let F := fun r : ℕ => ((Finset.range (X+1)).filter (fun q =>
          r < q ∧ q.Prime ∧ (r*q-2).Prime ∧ X < 2*(r*q) ∧ r*q ≤ X)).card
        ((∑ r ∈ S, F r * (F r - 1) : ℕ) : ℝ) ≤
          C * (X : ℝ)^2 / ((R : ℝ)*(Real.log (X : ℝ))^5)) := by
  obtain ⟨C₁, hC₁, hSieve⟩ := Conjectures.TwinPrimes.CofactorTwoLinearSieve
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨(8 * C₁ + 1) ^ 2 * (80 * Real.log 4 / 9), by positivity, 10 ^ 8, by norm_num, ?_⟩
  intro X hX R S F
  have hR_ge : (X : ℝ) ^ (9 / 20 : ℝ) ≤ (R : ℝ) := Nat.le_ceil _
  have hR2 : 2 ≤ R := by
    have h2 : (2 : ℝ) ≤ (X : ℝ) ^ (9 / 20 : ℝ) := by
      have h1 : (2 : ℝ) ^ (20 : ℝ) ≤ (X : ℝ) ^ (9 : ℝ) := by
        have hn : 2 ^ 20 ≤ X ^ 9 := by
          have ha : (2 ^ 20 : ℕ) ≤ (10 ^ 8) ^ 9 := by norm_num
          exact ha.trans (Nat.pow_le_pow_left hX 9)
        have h20 : (20 : ℝ) = ((20 : ℕ) : ℝ) := by norm_num
        have h9 : (9 : ℝ) = ((9 : ℕ) : ℝ) := by norm_num
        rw [h20, h9, Real.rpow_natCast, Real.rpow_natCast]
        exact_mod_cast hn
      have h3 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 20)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (X : ℝ))] at h3
      have hL : (20 : ℝ) * (1 / 20 : ℝ) = 1 := by norm_num
      have hR : (9 : ℝ) * (1 / 20 : ℝ) = 9 / 20 := by norm_num
      rw [hL, hR, Real.rpow_one] at h3
      exact h3
    have h2R : (2 : ℝ) ≤ (R : ℝ) := h2.trans hR_ge
    exact_mod_cast h2R
  have hS_props : ∀ r ∈ S, r.Prime ∧ R ≤ r ∧ r ≤ X := by
    intro r hr
    have hr' := Finset.mem_filter.mp hr
    have hrX : r ≤ X := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr'.1)
    have hRr : R ≤ r := Nat.ceil_le.mpr
      (Conjectures.TwinPrimes.WeakChenRepeatedSmallFactorBand_aux.rpow_nine_twentieths_le hr'.2.2.1)
    exact ⟨hr'.2.1, hRr, hrX⟩
  have hsum_inv :=
    Conjectures.TwinPrimes.WeakChenRepeatedSmallFactorBand_aux.sum_inv_sq_dyadic
      hX hR2 hR_ge hS_props
  have hterm : ∀ r ∈ S,
      ((F r * (F r - 1) : ℕ) : ℝ) ≤
        (8 * C₁ + 1) ^ 2 * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4) * ((1 : ℝ) / ((r : ℝ) ^ 2)) := by
    intro r hr
    have hr' := (Finset.mem_filter.mp hr).2
    have h :=
      Conjectures.TwinPrimes.WeakChenRepeatedSmallFactorBand_aux.single_r_bound
        hC₁ hSieve hX hr'.1 hr'.2.1 hr'.2.2
    convert h using 2
  have hlogX_pos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 10 ^ 8) hX)
  calc
    ((∑ r ∈ S, F r * (F r - 1) : ℕ) : ℝ)
        = ∑ r ∈ S, ((F r * (F r - 1) : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ∑ r ∈ S,
          (8 * C₁ + 1) ^ 2 * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4) * ((1 : ℝ) / ((r : ℝ) ^ 2)) :=
        Finset.sum_le_sum hterm
    _ = (8 * C₁ + 1) ^ 2 * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4) *
          ∑ r ∈ S, (1 : ℝ) / ((r : ℝ) ^ 2) := by rw [← Finset.mul_sum]
    _ ≤ (8 * C₁ + 1) ^ 2 * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 4) *
          ((80 * Real.log 4 / 9) / ((R : ℝ) * Real.log (X : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_inv (by positivity)
    _ = (8 * C₁ + 1) ^ 2 * (80 * Real.log 4 / 9) * (X : ℝ) ^ 2 /
          ((R : ℝ) * (Real.log (X : ℝ)) ^ 5) := by
        have hRne : (R : ℝ) ≠ 0 := by positivity
        have hlne : Real.log (X : ℝ) ≠ 0 := hlogX_pos.ne'
        field_simp
